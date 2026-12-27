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
# The overfull conjecture (Chetwynd–Hilton 1986)

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Overfull_graph)
* [CH86] Chetwynd, A. G. and Hilton, A. J. W. (1986). "Star multigraphs with three vertices of
  maximum degree." *Math. Proc. Cambridge Philos. Soc.* 100, pp. 303--317.
  [PDF](https://eprints.lancs.ac.uk/id/eprint/19968/1/download2.pdf)
* [Vi64] Vizing, V. G. (1964). "On an estimate of the chromatic class of a p-graph."
  *Diskret. Analiz* 3, pp. 25--30.
* [CKLOT16] Csaba, B., Kühn, D., Lo, A., Osthus, D. and Treglown, A. (2016). "Proof of the
  1-factorization and Hamilton decomposition conjectures." *Mem. Amer. Math. Soc.* 244.
  [arXiv:1401.4159](https://arxiv.org/abs/1401.4159)
* [Pl98] Plantholt, M. (1998). "Overfull conjecture for graphs with high minimum degree."
  *J. Graph Theory* 47, pp. 73--80.
-/

@[expose] public section

open SimpleGraph Finset

namespace OverfullConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A graph is **overfull** if it has more than $\Delta \lfloor n/2 \rfloor$ edges, so that no
$\Delta$ colour classes (each a matching of size at most $\lfloor n/2 \rfloor$) can cover it. -/
def IsOverfull (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.maxDegree * (Fintype.card V / 2) < G.edgeFinset.card

open Classical in
/-- `G` **contains an overfull subgraph of the same maximum degree**: some induced subgraph on a
vertex set `S` is overfull and has maximum degree `Δ(G)`. -/
def HasOverfullSubgraph (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ S : Finset V, (G.induce (S : Set V)).maxDegree = G.maxDegree ∧
    IsOverfull (G.induce (S : Set V))

/--
**The overfull conjecture (Chetwynd–Hilton [CH86]).**

If $\Delta(G) > n/3$ then $G$ is class $1$ (its chromatic index equals $\Delta(G)$) if and
only if $G$ contains no overfull subgraph with the same maximum degree.
-/
@[category research open, AMS 5]
theorem overfull_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V < 3 * G.maxDegree →
      (G.chromaticIndex = G.maxDegree ↔ ¬ HasOverfullSubgraph G) := by
  sorry

/--
**Vizing's theorem (1964).**

Every finite simple graph satisfies $\Delta(G) \le \chi'(G) \le \Delta(G) + 1$.

*Reference:* [Vi64].
-/
@[category research solved, AMS 5]
theorem overfull_conjecture.variants.vizing
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree ≤ G.chromaticIndex ∧ G.chromaticIndex ≤ G.maxDegree + 1 := by
  classical
  constructor
  · obtain ⟨c, hc⟩ : G.EdgeColorable G.chromaticIndex :=
      Nat.sInf_mem (show {n | G.EdgeColorable n}.Nonempty from
        ⟨_, G.edgeColorable_card_edgeFinset⟩)
    apply G.maxDegree_le_of_forall_degree_le
    intro v
    let f : G.neighborSet v → G.edgeSet := fun w => ⟨s(v, w.val), w.property⟩
    have hinj : Function.Injective (fun w => c (f w)) := by
      intro u w h
      have he : f u = f w := by
        by_contra hne
        exact hc _ _ hne ⟨v, by simp [f], by simp [f]⟩ h
      exact Subtype.ext (Sym2.congr_right.mp (congrArg Subtype.val he))
    simpa only [card_neighborSet_eq_degree, Fintype.card_fin] using
      Fintype.card_le_of_injective _ hinj
  -- Maximize the set of edges carrying a color. Use none for uncolored pairs.
  let K := Fin (G.maxDegree + 1)
  let Good (c : V → V → Option K) :=
    (∀ u v, c u v = c v u) ∧
    (∀ u v i, c u v = some i → G.Adj u v) ∧
    ∀ u v w i, c u v = some i → c u w = some i → v = w
  let dom (c : V → V → Option K) (u v : V) := c u v ≠ none
  obtain ⟨p, hp, hmax⟩ := Set.Finite.exists_maximalFor dom {c | Good c}
    (Set.toFinite _) ⟨fun _ _ => none, by simp [Good]⟩
  change Good p at hp
  have full : ∀ u v, G.Adj u v → p u v ≠ none := by
    by_contra! hole
    obtain ⟨x, t, ht, hpt⟩ := hole
    let Missing (c : V → V → Option K) (u : V) (i : K) := ∀ v, c u v ≠ some i
    have spare (c : V → V → Option K) (hc : Good c) (u : V) :
        ∃ i, Missing c u i := by
      let f := fun v => (c u v).getD 0
      have hcard : #((G.neighborFinset u).image f) < #(univ : Finset K) := by
        simpa [K] using card_image_le.trans_lt (Nat.lt_succ_of_le (G.degree_le_maxDegree u))
      obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hcard
      refine ⟨i, fun v hv => hi (mem_image.mpr ⟨v, ?_, by simp [f, hv]⟩)⟩
      exact (G.mem_neighborFinset _ _).mpr (hc.2.1 _ _ _ hv)
    obtain ⟨a, ha⟩ := spare p hp x
    -- Keep the edges of p together with xt, leaving a single gap xy.
    let B (u v : V) := dom p u v ∨ s(u, v) = s(x, t)
    let State (c : V → V → Option K) (y : V) :=
      Good c ∧ G.Adj x y ∧ B x y ∧ Missing c x a ∧
      ∀ u v, dom c u v ↔ B u v ∧ s(u, v) ≠ s(x, y)
    have init : State p t := by
      refine ⟨hp, ht, Or.inr rfl, ha, fun u v => ?_⟩
      simp only [B, dom, Sym2.eq_iff]
      have := hp.1 t x
      grind
    let H (c : V → V → Option K) (b : K) : SimpleGraph V :=
      { Adj := fun u v => G.Adj u v ∧
          (c u v = some a ∨ c u v = some b) ∧ (c v u = some a ∨ c v u = some b)
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h => h.1.ne rfl⟩ }
    -- Otherwise swapping a and b on the component of x frees b at both ends.
    have link (c : V → V → Option K) (y : V) (sc : State c y) (b : K)
        (hb : Missing c y b) : (H c b).Reachable x y := by
      obtain ⟨⟨cs, cg, ci⟩, xy, bxy, ca, cd⟩ := sc
      by_contra hn
      let R := (H c b).Reachable x
      let σ (u : V) := if R u then Equiv.swap (some a) (some b) else Equiv.refl (Option K)
      have fix (u : V) (i : Option K) (ha : i ≠ some a) (hb : i ≠ some b) : σ u i = i := by
        unfold σ
        split
        · exact Equiv.swap_apply_of_ne_of_ne ha hb
        · rfl
      have sym (u v : V) : σ u (c u v) = σ v (c v u) := by
        rw [cs v u]
        by_cases h : c u v = some a ∨ c u v = some b
        · have e : (H c b).Adj u v := by
            refine ⟨?_, h, by simpa only [cs v u] using h⟩
            rcases h with h | h
            · exact cg _ _ _ h
            · exact cg _ _ _ h
          have eq : R u ↔ R v :=
            ⟨fun r => r.trans e.reachable, fun r => r.trans e.symm.reachable⟩
          simp only [σ, eq]
        push Not at h
        rw [fix _ _ h.1 h.2, fix _ _ h.1 h.2]
      have mx (v : V) : σ x (c x v) ≠ some b := by
        have rx : R x := .rfl
        rw [show σ x = Equiv.swap (some a) (some b) by simp [σ, rx]]
        exact fun h => ca v ((Equiv.swap _ _).injective (h.trans (Equiv.swap_apply_left _ _).symm))
      have my (v : V) : σ y (c y v) ≠ some b := by
        have ry : ¬R y := hn
        simpa [σ, ry] using hb v
      let d (u v : V) := if s(u, v) = s(x, y) then some b else σ u (c u v)
      have dn (u v : V) : σ u (c u v) = none ↔ c u v = none :=
        (σ u).injective.eq_iff' (fix u none (by simp) (by simp))
      have gd : Good d := by
        refine ⟨fun u v => ?_, fun u v i hi => ?_, fun u v w i hv hw => ?_⟩
        · unfold d
          rw [Sym2.eq_swap (a := u) (b := v), sym u v]
        · have yx := xy.symm
          simp only [d, Sym2.eq_iff] at hi
          have gn : c u v ≠ none → G.Adj u v := fun h => by
            obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp h
            exact cg _ _ _ hj
          have := dn u v
          grind
        · have inj : σ u (c u v) = σ u (c u w) → σ u (c u v) = some i → v = w := by
            intro he hi
            have eq := (σ u).injective he
            obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp
              (show c u v ≠ none from fun h => by simpa [hi] using (dn u v).mpr h)
            exact ci _ _ _ _ hj (eq.symm.trans hj)
          simp only [d, Sym2.eq_iff] at hv hw
          grind
      have bd (u v : V) (h : B u v) : dom d u v := by
        simp only [dom, d]
        split
        · simp
        · exact mt (dn u v).mp ((cd u v).mpr ⟨h, by assumption⟩)
      exact hmax gd (fun u v h => bd u v (.inl h)) x t (bd x t (.inr rfl)) hpt
    -- A connected graph of maximum degree two has at most two degree-one vertices.
    have uniqueEnd (c : V → V → Option K) (y : V) (sc : State c y) (b : K)
        (hb : Missing c y b) (z : V) (hz : Missing c z b) (zx : z ≠ x)
        (rz : (H c b).Reachable x z) : y = z := by
      by_contra yz
      let C := (H c b).connectedComponentMk x
      let D := C.toSimpleGraph
      let X : C := ⟨x, rfl⟩
      let Y : C := ⟨y, ConnectedComponent.sound (link c y sc b hb).symm⟩
      let Z : C := ⟨z, ConnectedComponent.sound rz.symm⟩
      have xy : X ≠ Y := fun h => sc.2.1.ne (congrArg Subtype.val h)
      have xz : X ≠ Z := fun h => zx (congrArg Subtype.val h.symm)
      have yz' : Y ≠ Z := fun h => yz (congrArg Subtype.val h)
      let S : Finset C := {X, Y, Z}
      have hS : #S = 3 := by simp [S, xy, xz, yz']
      have bound (u : C) : D.degree u + (if u ∈ S then 1 else 0) ≤ 2 := by
        let f := fun v : C => c u.val v.val
        let T := (D.neighborFinset u).image f
        have col (v : C) (hv : v ∈ D.neighborFinset u) :
            f v = some a ∨ f v = some b := by
          have h : (H c b).Adj u.val v.val := (D.mem_neighborFinset u v).mp hv
          exact h.2.1
        have eq : #T = D.degree u := by
          apply card_image_of_injOn
          intro v hv w _ he
          apply Subtype.ext
          rcases col v hv with h | h
          · exact sc.1.2.2 _ _ _ _ h (he.symm.trans h)
          · exact sc.1.2.2 _ _ _ _ h (he.symm.trans h)
        rw [← eq]
        have sub : T ⊆ {some a, some b} := by
          intro i hi
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
          simpa using col v hv
        split
        next hu =>
          have miss : Missing c u.val a ∨ Missing c u.val b := by
            simp only [S, mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact Or.inl sc.2.2.2.1
            · exact Or.inr hb
            · exact Or.inr hz
          have small : #T ≤ 1 := by
            apply card_le_one.mpr
            intro i hi j hj
            obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
            obtain ⟨w, hw, rfl⟩ := mem_image.mp hj
            have h := col v hv
            have h' := col w hw
            unfold Missing at miss
            unfold f at *
            grind
          omega
        next => exact (Nat.add_zero _).le.trans ((card_le_card sub).trans card_le_two)
      have hsum := Finset.sum_le_sum (s := univ) (fun u _ => bound u)
      rw [Finset.sum_add_distrib, D.sum_degrees_eq_twice_card_edges] at hsum
      simp only [sum_boole, filter_mem_eq_inter, univ_inter, hS, sum_const, card_univ,
        smul_eq_mul] at hsum
      have hconn : D.Connected := C.connected_toSimpleGraph
      have hcard := hconn.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at hcard
      omega
    -- Record each moved color and certify that its former neighbor is still an endpoint.
    let Fan (S : Set K) := ∃ c y, State c y ∧
      (∀ z i, c x z = some i → i ∉ S → p x z = some i) ∧
      ∀ i ∈ S, i ≠ a ∧ ∃ z, z ≠ x ∧ p x z = some i ∧ Missing c z i ∧
        (H c i).Reachable x z
    obtain ⟨S, ⟨c, y, sc, old, seen⟩, maximal⟩ := Set.Finite.exists_maximal
      (Set.toFinite {S | Fan S}) ⟨∅, p, t, init, by simp⟩
    have xy := sc.2.1
    have cy : c x y = none := by
      by_contra hn
      exact ((sc.2.2.2.2 x y).mp hn).2 rfl
    -- Exclude the original color of xy as well as all colors now used at y.
    let f (v : V) := if v = x then (p x y).getD 0 else (c y v).getD 0
    have hcard : #((G.neighborFinset y).image f) < #(univ : Finset K) := by
      simpa [K] using card_image_le.trans_lt (Nat.lt_succ_of_le (G.degree_le_maxDegree y))
    obtain ⟨b, _, hfree⟩ := exists_mem_notMem_of_card_lt_card hcard
    have pb : p x y ≠ some b := fun h =>
      hfree (mem_image.mpr ⟨x, (G.mem_neighborFinset _ _).mpr xy.symm, by simp [f, h]⟩)
    have hb : Missing c y b := by
      intro v hv
      have ne : v ≠ x := by
        rintro rfl
        rw [sc.1.1, cy] at hv
        contradiction
      exact hfree (mem_image.mpr ⟨v, (G.mem_neighborFinset _ _).mpr
        (sc.1.2.1 _ _ _ hv), by simp [f, ne, hv]⟩)
    have fresh : b ∉ S := by
      intro h
      obtain ⟨_, z, zx, pz, hz, rz⟩ := seen b h
      exact pb ((uniqueEnd c y sc b hb z hz zx rz).symm ▸ pz)
    obtain ⟨z, cz⟩ : ∃ z, c x z = some b := by
      obtain ⟨w⟩ := link c y sc b hb
      cases w with
      | nil => exact (xy.ne rfl).elim
      | cons h _ => exact ⟨_, h.2.1.resolve_left (sc.2.2.2.1 _)⟩
    have xz := sc.1.2.1 _ _ _ cz
    have yz : y ≠ z := fun e => pb (e.symm ▸ old z b cz fresh)
    have ba : b ≠ a := fun h => sc.2.2.2.1 z (h ▸ cz)
    -- Move b from xz to xy. No previously recorded two-color graph changes.
    let d (u v : V) := if s(u, v) = s(x, y) then some b
      else if s(u, v) = s(x, z) then none else c u v
    have fixed (u v : V) (i : K) (hi : i ≠ b) : d u v = some i ↔ c u v = some i := by
      have cy' := sc.1.1 y x
      have cz' := sc.1.1 z x
      simp only [d, Sym2.eq_iff]
      grind
    have db (u v : V) : d u v = some b ↔
        s(u, v) = s(x, y) ∨ (s(u, v) ≠ s(x, z) ∧ c u v = some b) := by
      unfold d
      grind
    have sd : State d z := by
      refine ⟨⟨?_, ?_, ?_⟩, xz, ((sc.2.2.2.2 x z).mp (by simp [dom, cz])).1, ?_, ?_⟩
      · intro u v
        unfold d
        rw [Sym2.eq_swap (a := u) (b := v), sc.1.1 u v]
      · intro u v i hi
        by_cases ib : i = b
        · subst i
          rcases (db u v).mp hi with e | h
          · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact xy
            · exact xy.symm
          exact sc.1.2.1 _ _ _ h.2
        exact sc.1.2.1 _ _ _ ((fixed u v i ib).mp hi)
      · intro u v w i hv hw
        by_cases ib : i = b
        · subst i
          rw [db] at hv hw
          simp only [Sym2.eq_iff] at hv hw
          have hz : ∀ r, c x r = some b → r = z := fun r h => sc.1.2.2 _ _ _ _ h cz
          have inj := sc.1.2.2 u v w b
          unfold Missing at hb
          grind
        exact sc.1.2.2 _ _ _ _ ((fixed _ _ i ib).mp hv) ((fixed _ _ i ib).mp hw)
      · exact fun v h => sc.2.2.2.1 v ((fixed _ _ _ ba.symm).mp h)
      · intro u v
        have bc := sc.2.2.2.2 u v
        have byx : B y x := by
          have := sc.2.2.1
          unfold B dom at this ⊢
          rw [hp.1 y x, Sym2.eq_swap (a := y) (b := x)]
          exact this
        have sep : s(x, y) ≠ s(x, z) := mt Sym2.congr_right.mp yz
        unfold dom d
        split
        next h =>
          have buv : B u v := by
            rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact sc.2.2.1
            · exact byx
          simp [buv, h, sep]
        next h =>
          split
          next e => simp [e]
          next e => exact ⟨fun k => ⟨(bc.mp k).1, e⟩, fun k => bc.mpr ⟨k.1, h⟩⟩
    have hz : Missing d z b := by
      intro v hv
      have h := (db z v).mp hv
      have e := sc.1.1 z x
      have inj := sc.1.2.2 z v x b
      have ne := xz.ne
      simp only [Sym2.eq_iff] at h
      grind
    apply fresh
    refine maximal (y := insert b S) ?_ (Set.subset_insert _ _) (Set.mem_insert _ _)
    refine ⟨d, z, sd, ?_, ?_⟩
    · intro v i hi h
      simp only [Set.mem_insert_iff, not_or] at h
      exact old v i ((fixed _ _ _ h.1).mp hi) h.2
    intro i hi
    rcases Set.mem_insert_iff.mp hi with rfl | h
    · exact ⟨ba, z, xz.ne.symm, old z _ cz fresh, hz, link d z sd _ hz⟩
    obtain ⟨ia, w, wx, pw, mw, rw'⟩ := seen i h
    have ib : i ≠ b := fun e => fresh (e ▸ h)
    refine ⟨ia, w, wx, pw, fun v h => mw v ((fixed _ _ _ ib).mp h), rw'.mono ?_⟩
    intro u v
    simp only [H, fixed _ _ _ ba.symm, fixed _ _ _ ib, imp_self]
  let f := Sym2.lift ⟨fun u v => (p u v).getD 0, fun u v => by simp only [hp.1 u v]⟩
  refine Nat.sInf_le (show G.EdgeColorable (G.maxDegree + 1) from ⟨fun e => f e.val, ?_⟩)
  rintro ⟨e, he⟩ ⟨d, hd⟩ hne ⟨u, hu, hu'⟩ h
  obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hu
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hu'
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (full u v he)
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp (full u w hd)
  change (p u v).getD 0 = (p u w).getD 0 at h
  simp only [hi, hj, Option.getD_some] at h
  subst j
  exact hne (Subtype.ext (by simp [hp.2.2 _ _ _ _ hi hj]))

/--
**The 1-factorization conjecture (proved for large $n$ by Csaba, Kühn, Lo, Osthus and
Treglown 2016).**

Every $d$-regular graph on an even number $n$ of vertices with $d \ge 2\lceil n/4 \rceil - 1$
is class $1$, i.e. decomposes into perfect matchings. The overfull conjecture would imply this
for all $n$.

*Reference:* [CKLOT16].
-/
@[category research solved, AMS 5]
theorem overfull_conjecture.variants.one_factorization :
    ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), n₀ ≤ Fintype.card V → Even (Fintype.card V) → (∀ v, G.degree v = d) →
      2 * ((Fintype.card V + 3) / 4) - 1 ≤ d → G.chromaticIndex = d := by
  sorry

/-- A colour class of a proper edge colouring consists of pairwise disjoint edges, hence has at
most `⌊n / 2⌋` edges. -/
@[category API, AMS 5]
lemma card_colour_class_le (G : SimpleGraph V) [Fintype G.edgeSet] {α : Type*} [DecidableEq α]
    {c : G.edgeSet → α} (hc : G.IsProperEdgeColoring c) (a : α) :
    (univ.filter fun e => c e = a).card ≤ Fintype.card V / 2 := by
  set S := univ.filter fun e => c e = a
  have h2 : ∀ e ∈ S, e.val.toFinset.card = 2 :=
    fun e _ => Sym2.card_toFinset_of_not_isDiag e.val (G.not_isDiag_of_mem_edgeSet e.property)
  have hdisj : (S : Set G.edgeSet).PairwiseDisjoint fun e => e.val.toFinset := by
    intro e he f hf hef
    refine Finset.disjoint_left.mpr fun v hv hv' => ?_
    exact hc e f hef ⟨v, Sym2.mem_toFinset.mp hv, Sym2.mem_toFinset.mp hv'⟩
      ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)
  have hsum : 2 * S.card = (S.biUnion fun e => e.val.toFinset).card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle := Finset.card_le_univ (S.biUnion fun e => e.val.toFinset)
  omega

/--
**An overfull graph is class 2 [CH86].**

If $G$ is overfull then $\chi'(G) > \Delta(G)$: each colour class is a matching with at most
$\lfloor n/2 \rfloor$ edges. This is the easy direction of the conjecture (with $S = V$).
-/
@[category research solved, AMS 5]
theorem overfull_conjecture.variants.class_two_of_isOverfull
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : IsOverfull G) : G.maxDegree < G.chromaticIndex := by
  by_contra hle
  push Not at hle
  -- The chromatic index is attained by some proper edge colouring.
  have hne : {n | G.EdgeColorable n}.Nonempty := ⟨_, G.edgeColorable_card_edgeFinset⟩
  obtain ⟨c, hc⟩ : G.EdgeColorable G.chromaticIndex := Nat.sInf_mem hne
  change G.edgeSet → Fin G.chromaticIndex at c
  -- Count the edges fibrewise over the colours.
  have hcount : G.edgeFinset.card =
      ∑ a : Fin G.chromaticIndex, (univ.filter fun e => c e = a).card := by
    rw [← edgeSet_univ_card]
    exact Finset.card_eq_sum_card_fiberwise (f := c) fun _ _ => Finset.mem_univ _
  have hbound : G.edgeFinset.card ≤ G.chromaticIndex * (Fintype.card V / 2) := by
    rw [hcount]
    calc ∑ a : Fin G.chromaticIndex, (univ.filter fun e => c e = a).card
        ≤ ∑ _a : Fin G.chromaticIndex, Fintype.card V / 2 :=
          Finset.sum_le_sum fun a _ => card_colour_class_le G hc a
      _ = G.chromaticIndex * (Fintype.card V / 2) := by simp
  unfold IsOverfull at h
  have := Nat.mul_le_mul_right (Fintype.card V / 2) hle
  omega

end OverfullConjecture
