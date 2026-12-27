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
# Erdős Problem 813

*References:*
- [erdosproblems.com/813](https://www.erdosproblems.com/813)
- [Er91] Erdős, P., *Problems and results in combinatorial analysis and combinatorial number
  theory*. Graph theory, combinatorics, and applications, Vol. 1 (Kalamazoo, MI, 1988) (1991),
  397-406.
- [BuSu23] Bucić, M. and Sudakov, B., *Large independent sets from local considerations*.
  Combinatorica 43 (2023), 505-546. [arXiv:2007.03667](https://arxiv.org/abs/2007.03667)
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos813

/--
Every set of $7$ vertices of `G` contains a triangle, that is, three pairwise adjacent
vertices. For $n < 7$ there is no such set, so the condition is vacuous.
-/
def EverySevenHasTriangle {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), S.card = 7 → ∃ t ⊆ S, G.IsNClique 3 t

/--
`h n` is $h(n)$: the smallest clique number of a graph on $n$ vertices in which every set of
$7$ vertices contains a triangle. The complete graph satisfies the condition, so the set is
never empty and `sInf` is a true minimum.
-/
noncomputable def h (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ G : SimpleGraph (Fin n), EverySevenHasTriangle G ∧ G.cliqueNum = k}

/-- The complete graph on $n$ vertices satisfies the condition. -/
@[category test, AMS 5]
theorem everySevenHasTriangle_top (n : ℕ) :
    EverySevenHasTriangle (⊤ : SimpleGraph (Fin n)) := by
  intro S hS
  obtain ⟨t, htS, ht⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
  exact ⟨t, htS, ⟨(SimpleGraph.isClique_univ.2 rfl).subset (Set.subset_univ _), ht⟩⟩

/-- For $n = 7$ the graph must contain a triangle, and a triangle plus $4$ isolated vertices
has clique number $3$, so $h(7) = 3$. -/
@[category test, AMS 5]
theorem h_seven : h 7 = 3 := by
  -- The triangle on `{0, 1, 2}` together with four isolated vertices.
  set G : SimpleGraph (Fin 7) :=
    { Adj := fun v w => v ≠ w ∧ v.val < 3 ∧ w.val < 3
      symm := by constructor; intro v w h; exact ⟨h.1.symm, h.2.2, h.2.1⟩
      loopless := by constructor; intro v h; exact h.1 rfl } with hG
  have hmem3 : ∀ a : Fin 7, a ∈ ({0, 1, 2} : Finset (Fin 7)) ↔ a.val < 3 := by decide
  have htri : G.IsNClique 3 ({0, 1, 2} : Finset (Fin 7)) := by
    constructor
    · intro a ha b hb hab
      exact ⟨hab, (hmem3 a).1 ha, (hmem3 b).1 hb⟩
    · decide
  have hclique : G.cliqueNum = 3 := by
    refine le_antisymm ?_ (htri.card_eq ▸ htri.isClique.card_le_cliqueNum)
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    by_cases hcard : s.card ≤ 1
    · omega
    · have hsub : s ⊆ ({0, 1, 2} : Finset (Fin 7)) := by
        intro v hv
        obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) v
        exact (hmem3 v).2 (hs.isClique hv hw hne.symm).2.1
      simpa using Finset.card_le_card hsub
  have hESH : EverySevenHasTriangle G := by
    intro S hS
    have hU : S = Finset.univ := S.eq_univ_of_card (by simp [hS])
    exact ⟨{0, 1, 2}, hU ▸ Finset.subset_univ _, htri⟩
  have h3 : (3 : ℕ) ∈
      {k : ℕ | ∃ G : SimpleGraph (Fin 7), EverySevenHasTriangle G ∧ G.cliqueNum = k} :=
    ⟨G, hESH, hclique⟩
  refine le_antisymm (Nat.sInf_le h3) (le_csInf ⟨3, h3⟩ ?_)
  rintro k ⟨G', hG', rfl⟩
  obtain ⟨t, -, ht⟩ := hG' Finset.univ (by simp)
  exact ht.card_eq ▸ ht.isClique.card_le_cliqueNum

/--
Let $h(n)$ be minimal such that every graph on $n$ vertices where every set of $7$ vertices
contains a triangle must contain a clique on at least $h(n)$ vertices. Estimate $h(n)$. In
particular, do there exist constants $c_1, c_2 > 0$ such that
$$n^{1/3+c_1} \ll h(n) \ll n^{1/2-c_2}?$$

The lower half has a positive answer (`Erdos813.erdos_813.variants.lower`); the upper half is
`Erdos813.erdos_813.variants.upper`.
-/
@[category research open, question, AMS 5]
theorem erdos_813 :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 + c₁ : ℝ)) =O[atTop] (fun n ↦ (h n : ℝ)) ∧
        (fun n : ℕ ↦ (h n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 - c₂ : ℝ)) := by
  sorry

/--
Erdős and Hajnal proved (see [Er91]) that
$$n^{1/3} \ll h(n) \ll n^{1/2}.$$
-/
@[category research solved, AMS 5]
theorem erdos_813.variants.erdos_hajnal :
    (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ)) =O[atTop] (fun n ↦ (h n : ℝ)) ∧
      (fun n : ℕ ↦ (h n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) := by
  sorry

/--
Bucić and Sudakov [BuSu23] proved that $h(n) \gg n^{5/12-o(1)}$. Their result is stated for
graphs in which every $7$ vertices contain an independent set of size $3$; it applies to $h$
by taking complements.
-/
@[category research solved, AMS 5]
theorem erdos_813.variants.bucic_sudakov :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (5 / 12 - ε : ℝ) ≤ (h n : ℝ) := by
  sorry

/--
The lower half of `Erdos813.erdos_813` has a positive answer: there is a constant $c_1 > 0$
with $n^{1/3+c_1} \ll h(n)$. This follows from the bound $h(n) \gg n^{5/12-o(1)}$ of Bucić and
Sudakov [BuSu23], since $5/12 > 1/3$.
-/
@[category research solved, question, AMS 5]
theorem erdos_813.variants.lower :
    ∃ c₁ > (0 : ℝ), (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 + c₁ : ℝ)) =O[atTop] (fun n ↦ (h n : ℝ)) := by
  classical
  open Finset SimpleGraph in
  refine ⟨1/15, by norm_num, IsBigO.of_bound 4 ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨G,hG,hg⟩ : ∃ G : SimpleGraph (Fin n), EverySevenHasTriangle G ∧ G.cliqueNum = h n :=
    Nat.sInf_mem (s := {k | ∃ G : SimpleGraph (Fin n), EverySevenHasTriangle G ∧ G.cliqueNum = k})
      ⟨_, ⊤, everySevenHasTriangle_top n, rfl⟩
  let H := Gᶜ
  let T (x y z : Fin n) := H.Adj x y ∧ H.Adj x z ∧ H.Adj y z
  have seven {v x y z i j k} (t : T x y z) (s : T i j k) (vx : H.Adj v x) (vy : H.Adj v y)
      (vz : v ≠ z) (hd : Disjoint {v,x,y,z} ({i,j,k} : Finset _)) :
      G.Adj v z ∧ (H.Adj v i → H.Adj v j → G.Adj z k) := by
    have tc {a b c} (e : T a b c) : #({a,b,c} : Finset _) = 3 :=
      card_eq_three.mpr ⟨a,b,c,e.1.ne,e.2.1.ne,e.2.2.ne,rfl⟩
    obtain ⟨C, sub, hC⟩ := hG _ ((card_union_of_disjoint hd).trans (by
      rw [card_insert_of_notMem (by simp [vx.ne,vy.ne,vz]), tc t, tc s]))
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp hC.card_eq
    have adj := hC.isClique
    simp [isClique_insert, ab, ac, bc] at adj
    simp [insert_subset_iff] at sub
    simp only [T,H,compl_adj] at t s vx vy ⊢
    grind (splits := 30) only [G.adj_comm]
  let a := G.cliqueNum
  have ha : 0 < a := (cliqueNum_ne_zero_of_finite G).pos
  let N (S X : Finset (Fin n)) := S.filter fun y ↦ ∃ x ∈ X, ¬G.Adj x y
  have expand (d : ℕ) (S : Finset (Fin n)) :
      ∃ E ⊆ S, #S ≤ #E + d*a ∧ ∀ Y ⊆ E, G.IsClique Y → d* #Y ≤ #(N E Y) := by
    obtain ⟨X, ⟨xs, xc, xn⟩, m⟩ := Set.exists_max_image
      {X | X ⊆ S ∧ G.IsClique X ∧ #(N S X) ≤ d* #X} card (Set.toFinite _) ⟨∅, by simp [N]⟩
    let E := S \ N S X
    have cross (y) (hy : y ∈ E) (x) (hx : x ∈ X) : G.Adj x y := by_contra fun e ↦
      (Finset.mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1,x,hx,e⟩)
    refine ⟨E, sdiff_subset, card_le_card_sdiff_add_card.trans
      (Nat.add_le_add_left (xn.trans (Nat.mul_le_mul_left d xc.card_le_cliqueNum)) _),
      fun Y ys yc ↦ le_of_not_gt fun bad ↦ ?_⟩
    have dis := Finset.disjoint_left.mpr fun x hx hy ↦ (cross x (ys hy) x hx).ne rfl
    have sub : N S (X ∪ Y) ⊆ N S X ∪ N E Y := by
      simp only [subset_iff, E, N, mem_filter, Finset.mem_sdiff, mem_union]
      grind only
    have l := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add xn bad.le))
    rw [← mul_add, ← card_union_of_disjoint dis] at l
    have p := m (X ∪ Y) ⟨union_subset xs (ys.trans sdiff_subset), ?_, l⟩
    · rw [card_union_of_disjoint dis] at p
      simp [show #Y = 0 by omega] at bad
    simp only [IsClique, Set.Pairwise, coe_union, mem_coe, Set.mem_union, subset_iff] at xc yc ys ⊢
    grind only [G.adj_comm]
  have cover (v : Fin n) : ∃ B : Finset (Fin n), #B ≤ 3*a ∧
      ∀ x y z, T x y z → H.Adj v x → H.Adj v y → v ≠ z → x ∈ B ∨ y ∈ B ∨ z ∈ B := by
    let P (B : Finset (Fin n)) z :=
      z ∈ B ∧ v ≠ z ∧ ∃ x ∈ B, ∃ y ∈ B, T x y z ∧ H.Adj v x ∧ H.Adj v y
    obtain ⟨Z, ⟨c, B, b, w⟩, m⟩ := Set.exists_max_image
      {Z : Finset (Fin n) | G.IsClique Z ∧ ∃ B, #B ≤ 3* #Z ∧ ∀ z ∈ Z, P B z} card
      (Set.toFinite _) ⟨∅, by simp⟩
    refine ⟨B, b.trans (Nat.mul_le_mul_left _ c.card_le_cliqueNum), fun x y z t vx vy vz ↦ ?_⟩
    by_contra! h
    have nz : z ∉ Z := fun hz ↦ h.2.2 (w z hz).1
    refine (card_lt_card (ssubset_insert nz)).not_ge
      (m (insert z Z) ⟨?_, insert x (insert y (insert z B)), ?_, ?_⟩)
    · rw [coe_insert,isClique_insert]
      refine ⟨c, fun k hk _ ↦ ?_⟩
      obtain ⟨kb,vk,i,ib,j,jb,s,vi,vj⟩ := w k hk
      refine (seven t s vx vy vz ?_).2 vi vj
      simp only [Finset.disjoint_left, mem_insert, mem_singleton]
      grind only [Adj.ne]
    · rw [card_insert_of_notMem nz]
      linarith only [b, card_insert_le x (insert y (insert z B)),
        card_insert_le y (insert z B),card_insert_le z B]
    intro k hk
    rcases mem_insert.mp hk with rfl | hz
    · exact ⟨by simp, vz, x, by simp, y, by simp, t, vx, vy⟩
    obtain ⟨kb,vk,i,ib,j,jb,s⟩ := w k hz
    exact ⟨by simp [kb], vk, i, by simp [ib], j, by simp [jb], s⟩
  obtain ⟨W, size, free⟩ : ∃ W : Finset (Fin n), n ≤ #W + 3 ∧
      ∀ v ∈ W, ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, T x y z → H.Adj v x → H.Adj v y → ¬H.Adj v z := by
    by_cases h : ∃ i j k, T i j k
    · obtain ⟨i,j,k,s⟩ := h
      let L : Finset (Fin n) := {i,j,k}
      refine ⟨univ \ L, ?_, fun v hv x hx y hy z hz t vx vy vz ↦ vz.2 (seven t s vx vy vz.ne ?_).1⟩
      · simpa [L,s.1.ne,s.2.1.ne,s.2.2.ne] using
          (card_le_card_sdiff_add_card (s := univ) (t := L))
      simp only [Finset.mem_sdiff, L, Finset.disjoint_left, mem_insert, mem_singleton]
        at hv hx hy hz ⊢
      grind only
    exact ⟨univ, by simp, fun _ _ x _ y _ z _ t ↦ (h ⟨x,y,z,t⟩).elim⟩
  have common {v w : Fin n} {S : Finset (Fin n)} (hv : v ∈ W) (hw : w ∈ W) (vw : H.Adj v w)
      (hs : ∀ u ∈ S, u ∈ W ∧ H.Adj v u ∧ H.Adj u w) : G.IsClique S := by
    intro x hx y hy ne
    exact by_contra fun e ↦ free v hv x (hs x hx).1 y (hs y hy).1 w hw
      ⟨⟨ne,e⟩,(hs x hx).2.2,(hs y hy).2.2⟩ (hs x hx).2.1 (hs y hy).2.1 vw
  let d := 2 * (a.sqrt + 1)
  have ds : 3*a + 1 < d*d := by
    unfold d
    nlinarith only [Nat.lt_succ_sqrt a]
  obtain ⟨A, aw, bound, ex⟩ := expand ((3*d+4)*a+2) W
  have deg {S : Finset (Fin n)} {k} (e : ∀ Y ⊆ S, G.IsClique Y → k* #Y ≤ #(N S Y))
      {x} (h : x ∈ S) : k ≤ #(S.filter (H.Adj x)) + 1 := by
    have b := e _ (singleton_subset_iff.mpr h) (by simp)
    rw [card_singleton, mul_one] at b
    refine b.trans ((card_le_card ?_).trans (card_insert_le x _))
    simp only [subset_iff, mem_insert, mem_filter, N, H, compl_adj, mem_singleton]
    grind only
  choose E sub sz expandE using fun u ↦ expand (2*d+1) (A.filter (H.Adj u))
  have mem {u v} (h : v ∈ E u) := mem_filter.mp (sub u h)
  have empty : A = ∅ := by
    by_contra hn
    obtain ⟨v, hv, large⟩ : ∃ v ∈ A, (d+3)*a < #(A.filter fun u ↦ v ∈ E u) := by
      by_contra! small
      have q := card_mul_le_card_mul (fun u v ↦ v ∈ E u) (s := A) (t := A)
        (m := (d+3)*a+1) (n := (d+3)*a) (fun u hu ↦ ?_) small
      · simp [mul_add,hn] at q
      refine le_trans ?_ (card_le_card (s := E u) fun w hw ↦ mem_filter.mpr ⟨(mem hw).1,hw⟩)
      linarith only [deg ex hu, sz u]
    obtain ⟨B, b, hit⟩ := cover v
    let S := (A.filter fun u ↦ v ∈ E u) \ B
    have big : d*a < #S := by
      unfold S
      linarith only [large,b,card_le_card_sdiff_add_card (s := A.filter fun u ↦ v ∈ E u) (t := B)]
    have good {u} (hu : u ∈ S) := (mem_filter.mp (Finset.mem_sdiff.mp hu).1)
    let R (u w : Fin n) := w ∈ E u ∧ H.Adj v w
    have hi (w) (_ : w ∈ B) : #(S.bipartiteBelow R w) ≤ a := by
      rcases (S.bipartiteBelow R w).eq_empty_or_nonempty with e | ⟨x,hx⟩
      · simp [e]
      obtain ⟨_,we,vw⟩ := (mem_bipartiteBelow R).mp hx
      refine (common (aw hv) (aw (mem we).1) vw fun u hu ↦ ?_).card_le_cliqueNum
      obtain ⟨us,wu,_⟩ := (mem_bipartiteBelow R).mp hu
      exact ⟨aw (good us).1,(mem (good us).2).2.symm,(mem wu).2⟩
    have lo (u) (hu : u ∈ S) : d ≤ #(B.bipartiteAbove R u) := by
      obtain ⟨ua,ve⟩ := good hu
      let D := (E u).filter (H.Adj v) \ B.bipartiteAbove R u
      have dm {w} (hw : w ∈ D) : w ∈ E u ∧ H.Adj v w ∧ w ∉ B := by
        obtain ⟨we,vw⟩ := mem_filter.mp (Finset.mem_sdiff.mp hw).1
        exact ⟨we,vw,fun wb ↦ (Finset.mem_sdiff.mp hw).2 (mem_filter.mpr ⟨wb,we,vw⟩)⟩
      have dc : G.IsClique D := common (aw hv) (aw ua) (mem ve).2.symm fun w hw ↦
        ⟨aw (mem (dm hw).1).1,(dm hw).2.1,(mem (dm hw).1).2.symm⟩
      have l := expandE u D (fun _ hw ↦ (dm hw).1) dc
      have r : N (E u) D ⊆ insert v (D ∪ B) := by
        intro z hz
        obtain ⟨ze,w,wd,wz⟩ := mem_filter.mp hz
        obtain ⟨we,vw,wb⟩ := dm wd
        simp only [mem_insert,mem_union]
        by_contra! h
        have ne : w ≠ z := fun e ↦ h.2.1 (e ▸ wd)
        have t : T u w z := ⟨(mem we).2,(mem ze).2,⟨ne,wz⟩⟩
        exact h.2.2 (((hit u w z t (mem ve).2.symm vw h.1.symm).resolve_left
          (Finset.mem_sdiff.mp hu).2).resolve_left wb)
      have dl : #D ≤ d := by
        have e := (card_le_card r).trans (card_insert_le ..)
        by_contra! f
        nlinarith only [l,e,card_union_le D B,b,ds,Nat.mul_le_mul_left d f.le]
      have e := deg (expandE u) ve
      have := card_le_card_sdiff_add_card (s := (E u).filter (H.Adj v)) (t := B.bipartiteAbove R u)
      unfold D at dl
      omega
    have q := card_mul_le_card_mul R lo hi
    nlinarith only [ha,q,Nat.mul_le_mul_right a b,Nat.mul_le_mul_right a ds.le,
      Nat.mul_le_mul_right d big.le]
  rw [empty, card_empty] at bound
  have root : 1 ≤ a.sqrt := Nat.le_sqrt.mpr ha
  have l : n ≤ 32 * a.sqrt * a ^ 2 := by
    unfold d at bound
    linarith only [bound, size, Nat.mul_le_mul_right (a^2) root, Nat.le_mul_self a, ha]
  have q : n^2 ≤ 4^5 * a^5 := by
    linarith only [Nat.pow_le_pow_left l 2, Nat.mul_le_mul_right (a^4) (Nat.sqrt_le' a)]
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Nat.abs_cast, ← hg]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by positivity), mul_pow]
  norm_num
  exact_mod_cast q

/--
The upper half of `Erdos813.erdos_813`: is there a constant $c_2 > 0$ with
$h(n) \ll n^{1/2-c_2}$?
-/
@[category research open, question, AMS 5]
theorem erdos_813.variants.upper :
    ∃ c₂ > (0 : ℝ), (fun n : ℕ ↦ (h n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 - c₂ : ℝ)) := by
  sorry

end Erdos813
