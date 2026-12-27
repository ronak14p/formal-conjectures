/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Erdős Problem 1111

*References:*
- [erdosproblems.com/1111](https://www.erdosproblems.com/1111)
- [ElEr85] El-Zahar, M. and Erdős, P., *On the existence of two non-neighboring subgraphs in a
  graph*. Combinatorica 5 (1985), 295-300.
- [LiMe26] Chenghua Liu and Boning Meng, *A disproof of the El-Zahar-Erdős conjecture*,
  [arXiv:2611.24735](https://arxiv.org/abs/2611.24735) (2026).
- [NSS24] Nguyen, T., Scott, A. and Seymour, P., *On a problem of El-Zahar and Erdős*.
  J. Combin. Theory Ser. B 165 (2024), 211-222. [arXiv:2303.13449](https://arxiv.org/abs/2303.13449)
- [Wa80b] Wagon, S., *A bound on the chromatic number of graphs without certain induced
  subgraphs*. J. Combin. Theory Ser. B 29 (1980), 345-346.
-/

@[expose] public section

namespace Erdos1111

/-- Two sets `A` and `B` of vertices of `G` are *anticomplete* if they are disjoint and `G` has
no edge between `A` and `B`. -/
def Anticomplete {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

/-- Anticomplete sets stay anticomplete when the two sets are swapped. -/
@[category API, AMS 5]
theorem Anticomplete.symm {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (h : Anticomplete G A B) : Anticomplete G B A := by
  obtain ⟨hd, h⟩ := h
  exact ⟨hd.symm, fun b hb a ha hba ↦ h a ha b hb hba.symm⟩

/--
If $G$ is a finite graph and $A,B$ are disjoint sets of vertices then we call $A,B$ anticomplete
if there are no edges between $A$ and $B$.

If $t,c\geq 1$ then there exists $d\geq 1$ such that if $\chi(G)\geq d$ and $\omega(G)<t$ then
there are anticomplete sets $A,B$ with $\chi(A)\geq \chi(B)\geq c$.

El-Zahar and Erdős [ElEr85] pose this as a question. Here $\chi(A)$ is the chromatic number of
the induced subgraph $G[A]$. Swapping $A$ and $B$, the conclusion says that both $\chi(A)$ and
$\chi(B)$ are at least $c$.

Chenghua Liu and Boning Meng [LiMe26] disproved the assertion even for triangle-free graphs
of arbitrarily large girth. The [Lean formalization](https://github.com/tokengr1nder/Erdos1111/blob/326ab9ea0594146bf470437eff01ef0959742175/Submission/Official.lean#L35-L48)
of their [paper](https://arxiv.org/abs/2611.24735) covers the weaker case $t=4$ and $c=7$,
which suffices for the negative answer.
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000086"]
theorem erdos_1111 :
    ¬(∀ t c : ℕ, 1 ≤ t → 1 ≤ c → ∃ d : ℕ, 1 ≤ d ∧
      ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
        (d : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree t →
          ∃ A B : Set V, Anticomplete G A B ∧
            (c : ℕ∞) ≤ (G.induce A).chromaticNumber ∧
            (c : ℕ∞) ≤ (G.induce B).chromaticNumber) := by
  sorry

/--
El-Zahar and Erdős note that a result of Wagon [Wa80b] implies $d(t,2)\leq \binom{t}{2}+1$, where
$d(t,c)$ is the minimal $d$ in the problem.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-14-000024"]
theorem erdos_1111.variants.wagon (t : ℕ) :
    ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
      ((t.choose 2 + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree t →
        ∃ A B : Set V, Anticomplete G A B ∧
          2 ≤ (G.induce A).chromaticNumber ∧ 2 ≤ (G.induce B).chromaticNumber := by
  sorry

/--
El-Zahar and Erdős [ElEr85] proved the case $c = 3$: $d(t,3)$ exists for every $t$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000005"]
theorem erdos_1111.variants.el_zahar_erdos :
    ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, 1 ≤ d ∧
      ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
        (d : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree t →
          ∃ A B : Set V, Anticomplete G A B ∧
            3 ≤ (G.induce A).chromaticNumber ∧ 3 ≤ (G.induce B).chromaticNumber := by
  sorry

/--
El-Zahar and Erdős [ElEr85] proved $d(3,3)\leq 8$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000005"]
theorem erdos_1111.variants.three_three :
    ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
      8 ≤ G.chromaticNumber → G.CliqueFree 3 →
        ∃ A B : Set V, Anticomplete G A B ∧
          3 ≤ (G.induce A).chromaticNumber ∧ 3 ≤ (G.induce B).chromaticNumber := by
  sorry

/--
Nguyen, Scott, and Seymour [NSS24] prove that if $t,c\geq 1$ then there exists $d\geq 1$ such
that if $\chi(G)\geq d$ and $\omega(G)<t$ then there are anticomplete sets $A,B$ with
$\chi(B)\geq c$ and such that the minimum degree of the induced graph on $A$ is at least $c$.
-/
@[category research solved, AMS 5]
theorem erdos_1111.variants.nguyen_scott_seymour :
    ∀ t c : ℕ, 1 ≤ t → 1 ≤ c → ∃ d : ℕ, 1 ≤ d ∧
      ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
        (d : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree t →
          ∃ A B : Set V, Anticomplete G A B ∧
            A.Nonempty ∧ (∀ v ∈ A, c ≤ (A ∩ G.neighborSet v).ncard) ∧
            (c : ℕ∞) ≤ (G.induce B).chromaticNumber := by
  rintro t c - hc
  let f (b : ℕ) : ℕ → ℕ := Nat.rec c fun _ r ↦ c + (40*c+1) * (b + r)
  let d : ℕ → ℕ := Nat.rec 1 fun _ b ↦ 12*c+1 + f b (12 * c)
  refine ⟨d t + 1, Nat.succ_pos _, fun V _ G hχ ht ↦ ?_⟩
  classical
  open Finset SimpleGraph in
  cases nonempty_fintype V
  by_contra bad
  let C (S : Finset V) (n : ℕ) := ∃ g : V → ℕ, ∀ x ∈ S, g x < n ∧ ∀ y ∈ S, G.Adj x y → g x ≠ g y
  suffices main : ∀ U : Finset V, G.CliqueFreeOn U t → C U (d t) by
    obtain ⟨g, h⟩ := main univ ht.cliqueFreeOn
    simp only [mem_univ, forall_const] at h
    exact Nat.not_succ_le_self _ (le_chromaticNumber_iff_colorable.mp hχ _ ⟨Coloring.mk
      (fun v ↦ ⟨g v, (h v).1⟩) fun e ↦ mt (congrArg Fin.val) ((h _).2 _ e)⟩)
  let D (S : Finset V) v := #(S.filter (G.Adj v))
  let w (S T : Finset V) := ∑ v ∈ T, D S v
  let E (S) := w S S
  have join {S T W : Finset V} {m n} (h : W ⊆ S ∪ T) : C S m → C T n → C W (m+n) :=
    fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨fun x ↦ if x ∈ S then a x else m + b x, by grind⟩
  have mono {S : Finset V} {m n : ℕ} (h : C S m) (l : m ≤ n) : C S n :=
    h.imp fun g hg x hx ↦ ⟨(hg x hx).1.trans_le l, (hg x hx).2⟩
  have low {S : Finset V} (hs : S.Nonempty) (e : E S ≤ (12*c)* #S) : ∃ v ∈ S, D S v ≤ 12*c :=
    exists_le_of_sum_le (g := fun _ ↦ 12*c) hs (by simpa [mul_comm, E, w] using e)
  have greedy (S : Finset V) (h : ∀ T ⊆ S, E T ≤ 10*c* #T) : C S (12*c+1) := by
    induction S using Finset.strongInductionOn with | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl | hs
      · exact ⟨fun _ ↦ 0, by simp⟩
      obtain ⟨v, hv, hl⟩ := low hs (by nlinarith only [h S Subset.rfl])
      obtain ⟨g, hg⟩ := ih _ (erase_ssubset hv) fun T ht ↦ h T (ht.trans (erase_subset ..))
      obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card (t := range (12*c+1))
        ((card_image_le (f := g)).trans_lt (show D S v < _ by simpa using Nat.lt_succ_of_le hl))
      exact ⟨fun x ↦ if x = v then z else g x, by grind [G.adj_comm, G.loopless]⟩
  have sub {S T} (h : T ⊆ S) v : D (S\T) v+D T v=D S v := by simp only [D,card_filter,sum_sdiff h]
  have cut {S T} (h : T ⊆ S) : E (S \ T) + w (S \ T) T + w S T = E S := by
    have cross : w (S \ T) T = w T (S \ T) := by
      simp only [w, D, card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ if_congr (G.adj_comm y x) rfl rfl
    simp_rw [cross, E, w, ← sum_add_distrib, sub h, sum_sdiff h]
  have del {S : Finset V} {v} (hv : v ∈ S) : E (S.erase v) + D S v + D S v = E S := by
    simpa [sdiff_singleton_eq_erase, w, D, filter_erase, erase_eq_of_notMem] using
      cut (singleton_subset_iff.mpr hv)
  have small {U} {P : Finset V → Prop} (hp : ∃ S ⊆ U, P S) :
      ∃ A ⊆ U, P A ∧ ∀ T ⊆ U, #T < #A → ¬P T := by
    obtain ⟨A, ⟨h, p⟩, m⟩ := Set.exists_min_image {T | T ⊆ U ∧ P T} card (Set.toFinite _) hp
    exact ⟨A, h, p, fun T ht l ht' ↦ l.not_ge (m T ⟨ht, ht'⟩)⟩
  have anti {S W : Finset V} (he : 2*c* #S < E S) (hw : ∀ x ∈ W, x ∉ S ∧ D S x = 0) : C W c := by
    obtain ⟨A, ha, h, m⟩ := small (P := fun T ↦ 2*c* #T < E T) ⟨S, Subset.rfl, he⟩
    by_contra nc
    refine bad ⟨A, W, ⟨Set.disjoint_left.mpr fun x hx h' ↦ (hw x h').1 (ha hx),
      fun x hx y hy e ↦ filter_eq_empty_iff.mp (card_eq_zero.mp (hw y hy).2) (ha hx) e.symm⟩,
      coe_nonempty.mpr (nonempty_iff_ne_empty.mpr fun e ↦ by simp [e, E, w] at h), (fun v hv ↦ ?_),
      le_chromaticNumber_iff_colorable.mpr fun n ⟨g⟩ ↦ le_of_not_gt fun l ↦ nc ⟨
        fun x ↦ if hx : x ∈ W then (g ⟨x,hx⟩).val else 0, fun x hx ↦ ?_⟩⟩
    case refine_2 =>
      simp only [dite_eq_left hx]
      refine ⟨(g _).isLt.trans l, fun y hy e ↦ ?_⟩
      simpa only [dite_eq_left hy] using mt Fin.ext (g.valid (v := ⟨x,hx⟩) (w := ⟨y,hy⟩) e)
    have hm := le_of_not_gt (m _ ((erase_subset v A).trans ha) (card_erase_lt_of_mem hv))
    refine (show c ≤ D A v by nlinarith only [del hv, hm, h, card_erase_add_one hv]).trans_eq ?_
    exact (Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard (coe_filter (G.Adj v) A))
  clear ht hχ
  induction t with
  | zero => exact fun U h ↦ (h (t := ∅) (by simp) ⟨by simp, rfl⟩).elim
  | succ t ih =>
    intro U h
    by_cases dense : ∃ S ⊆ U, 10*c* #S < E S
    case neg => exact mono (greedy U (by grind only)) (Nat.le_add_right ..)
    obtain ⟨B, hb, eb, m⟩ := small dense
    obtain ⟨A, ⟨ha, ab⟩, mx⟩ := Set.exists_max_image {T | T ⊆ U ∧ #T = #B} E
      (Set.toFinite _) ⟨B, hb, rfl⟩
    have ea : 10*c* #A < E A := ab.symm ▸ eb.trans_le (mx B ⟨hb, rfl⟩)
    have ne : A.Nonempty := nonempty_iff_ne_empty.mpr fun e ↦ by simp [e, E, w] at ea
    have up {T} (ht : T ⊂ A) := le_of_not_gt (m T (ht.1.trans ha) ((card_lt_card ht).trans_eq ab))
    have loss (x : V) : D A x ≤ #A := card_filter_le ..
    obtain ⟨u,hu,lu⟩ := low ne (by
      obtain ⟨x,hx⟩ := ne
      nlinarith only [hc, loss x, up (erase_ssubset hx), card_erase_add_one hx, del hx])
    let Z := A.erase u
    have za : Z ⊂ A := erase_ssubset hu
    refine join (T := U \ Z) (by grind) (greedy Z fun T ht ↦ up (ht.trans_ssubset za)) ?_
    have outside (v : V) (hv : v ∈ U \ Z) : D Z v ≤ 12*c := by
      obtain ⟨hv, hn⟩ := mem_sdiff.mp hv
      have mm := mx (insert v Z) ⟨insert_subset hv (za.1.trans ha),
        (card_insert_of_notMem hn).trans ((card_erase_add_one hu).trans ab)⟩
      have e := del (mem_insert_self v Z)
      rw [erase_insert hn] at e
      have p : D Z v ≤ D (insert v Z) v := card_le_card (filter_subset_filter _ (subset_insert ..))
      linarith only [mm, e, p, lu, show E Z + D A u + D A u = E A from del hu]
    have bound (k : ℕ) (S W : Finset V) (hs : S ⊆ Z) (he : (4*c+k)* #A < 2*E S)
        (hw : W ⊆ U \ Z) (hd : ∀ v ∈ W, D S v ≤ k) : C W (f (d t) k) := by
      induction k generalizing S W
      all_goals have z : 2*c* #S < E S := by nlinarith only [he, card_le_card (hs.trans za.1)]
      case zero => exact anti z fun v hv ↦ ⟨by grind, Nat.eq_zero_of_le_zero (hd v hv)⟩
      case succ k step =>
        let H (T : Finset V) := W.filter fun v ↦ 0 < D T v
        have split {R T m n} (ht : T ⊆ R) : C (H T) m → C (H (R \ T)) n → C (H R) (m+n) :=
          join fun v hv ↦ by
            simp only [H, mem_union, mem_filter, ← sub ht v] at hv ⊢
            grind only
        have part (T : Finset V) (ht : T ⊆ S) (l : 4*w S T < #A) : C (H T) (f (d t) k) := by
          refine step (S\T) _ (sdiff_subset.trans hs) ?_ ((filter_subset ..).trans hw) fun v hv ↦ ?_
          · have a : w (S \ T) T ≤ w S T :=
              sum_le_sum fun v _ ↦ (Nat.le_add_right ..).trans_eq (sub ht v)
            linarith only [he, a, cut ht, l]
          · linarith only [sub ht v, hd v (mem_filter.mp hv).1, (mem_filter.mp hv).2]
        have cover n R (hr : R ⊆ S) (l : 4*w S R < n* #A) : C (H R) (n*(d t + f (d t) k)) := by
          induction n generalizing R with
          | zero => simp at l
          | succ n prev =>
            rw [Nat.succ_mul n, Nat.add_comm] at l ⊢
            by_cases r : 4*w S R < #A
            · exact mono (part R hr r) ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
            obtain ⟨T,ht,lT,m⟩ := small (P := fun Y ↦ #A ≤ 4*w S Y) ⟨R, Subset.rfl, le_of_not_gt r⟩
            have eq : w S (R \ T) + w S T = w S R := sum_sdiff ht
            refine split ht ?_ (prev (R \ T) (sdiff_subset.trans hr) (by omega))
            obtain ⟨x,hx⟩ := T.eq_empty_or_nonempty.resolve_left fun e ↦ by
              simp [e,w,ne.ne_empty] at lT
            refine split (singleton_subset_iff.mpr hx) (ih _ ?_) ?_
            · refine CliqueFreeOn.subset G ?_ (h.of_succ G (ha (za.1 (hs (hr (ht hx))))))
              exact fun v hv ↦ ⟨(mem_sdiff.mp (hw (mem_filter.mp hv).1)).1,
                (show G.Adj v x by simpa [D,filter_nonempty_iff] using (mem_filter.mp hv).2).symm⟩
            simpa [sdiff_singleton_eq_erase] using part _ ((erase_subset ..).trans (ht.trans hr))
              (lt_of_not_ge (m _ ((erase_subset x T).trans ht) (card_erase_lt_of_mem hx)))
        have l : 4*E S < (40*c+1)* #A := by
          nlinarith only [up (hs.trans_ssubset za), card_le_card (hs.trans za.1), card_pos.mpr ne]
        refine join (S := W \ H S) (by grind only [mem_union,mem_sdiff,subset_iff]) (anti z ?_)
          (cover _ S Subset.rfl l)
        simp only [H, mem_sdiff, mem_filter]
        grind only [subset_iff, mem_sdiff]
    refine bound _ Z _ Subset.rfl ?_ Subset.rfl outside
    nlinarith only [ea, show E Z + D A u + D A u = E A from del hu, loss u, hc]

end Erdos1111
