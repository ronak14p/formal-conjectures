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
# The Enomoto–Ota conjecture

*References:*
- [EnOt00] H. Enomoto and K. Ota, *Partitions of a graph into paths with prescribed endvertices
  and lengths*, J. Graph Theory **34** (2000), no. 2, 163–169.
  [doi:10.1002/1097-0118(200006)34:2<163::AID-JGT5>3.0.CO;2-K](https://doi.org/10.1002/1097-0118(200006)34:2<163::AID-JGT5>3.0.CO;2-K)
- [CHMS14] V. Coll, A. Halperin, C. Magnant, and P. Salehi Nowbandegani,
  *Enomoto and Ota's conjecture holds for large graphs*, Graphs Combin. **34** (2018), no. 6,
  1619–1635; arXiv:1408.0408 (2014).
  [doi:10.1007/s00373-018-1956-y](https://doi.org/10.1007/s00373-018-1956-y),
  [arXiv:1408.0408](https://arxiv.org/abs/1408.0408)
- [Or60] O. Ore, *Note on Hamilton circuits*, Amer. Math. Monthly **67** (1960), 55.
-/

@[expose] public section

open Filter SimpleGraph

namespace EnomotoOtaConjecture

/--
A finite simple graph `G` satisfies the **Ore degree-sum condition** `σ₂(G) ≥ b` if every pair
of distinct non-adjacent vertices has degree sum at least `b`.
-/
def OreDegreeCondition {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → b ≤ G.degree u + G.degree v

/--
A family of vertex sequences `p : (i : Fin k) → Fin (m i) → V` is an **endvertex path partition**
of `G` with prescribed start vertices `v : Fin k → V` and positive orders `m : Fin k → ℕ` if:
1. each sequence starts at `v i`,
2. consecutive vertices in each sequence are adjacent in `G`, and
3. the combined map `(i, j) ↦ p i j` is a bijection onto `V` (so the sequences form `k`
   vertex-disjoint simple paths partitioning `V`).
-/
def IsEndvertexPathPartition {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (v : Fin k → V) (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (p : (i : Fin k) → Fin (m i) → V) : Prop :=
  (∀ i, p i ⟨0, hm i⟩ = v i) ∧
  (∀ i (j : ℕ) (hj : j + 1 < m i),
    G.Adj (p i ⟨j, Nat.lt_of_succ_lt hj⟩) (p i ⟨j + 1, hj⟩)) ∧
  Function.Bijective (fun x : Σ i : Fin k, Fin (m i) => p x.1 x.2)

/--
**The Enomoto–Ota conjecture (2000).**

Let $G$ be a finite simple graph on $n$ vertices satisfying $\sigma_2(G) \ge n + k - 1$ for an
integer $k \ge 1$. Then for any $k$ distinct vertices $v_1, \dots, v_k$ of $G$ and any positive
integers $m_1, \dots, m_k$ with $\sum_{i=1}^k m_i = n$, there exists a partition of $V(G)$ into
$k$ vertex-disjoint paths $P_1, \dots, P_k$ such that each $P_i$ has $m_i$ vertices and has $v_i$
as an endvertex.

*Reference:* [EnOt00].
-/
@[category research open, AMS 5]
theorem enomoto_ota_conjecture :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (k : ℕ), 1 ≤ k →
      ∀ (v : Fin k → V), Function.Injective v →
      ∀ (m : Fin k → ℕ) (hm : ∀ i, 0 < m i),
        (∑ i, m i = Fintype.card V) →
        OreDegreeCondition G (Fintype.card V + k - 1) →
        ∃ p : (i : Fin k) → Fin (m i) → V,
          IsEndvertexPathPartition G v m hm p := by
  sorry

/--
**Asymptotic resolution (Coll–Halperin–Magnant–Salehi Nowbandegani, 2014):** For every fixed
$k \ge 1$, the Enomoto–Ota conjecture holds for all sufficiently large graphs.

*Reference:* [CHMS14].
-/
@[category research solved, AMS 5]
theorem enomoto_ota_conjecture.variants.large_n :
    ∀ k : ℕ, 1 ≤ k →
      ∀ᶠ n : ℕ in atTop,
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
          (v : Fin k → Fin n), Function.Injective v →
        ∀ (m : Fin k → ℕ) (hm : ∀ i, 0 < m i),
          (∑ i, m i = n) →
          OreDegreeCondition G (n + k - 1) →
          ∃ p : (i : Fin k) → Fin (m i) → Fin n,
            IsEndvertexPathPartition G v m hm p := by
  sorry

/--
**The $k = 1$ case (Ore 1960):** Every graph on $n \ge 1$ vertices with $\sigma_2(G) \ge n$
admits a Hamiltonian path starting at any prescribed vertex.

*Reference:* [Or60].
-/
@[category research solved, AMS 5]
theorem enomoto_ota_conjecture.variants.k_eq_one :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (v : Fin 1 → V) (m : Fin 1 → ℕ) (hm : ∀ i, 0 < m i),
      (∑ i, m i = Fintype.card V) →
      OreDegreeCondition G (Fintype.card V) →
      ∃ p : (i : Fin 1) → Fin (m i) → V,
        IsEndvertexPathPartition G v m hm p := by
  classical
  intro V _ G _ v m hm hsum hore
  have path (l : ℕ) (hl : 0 < l) (hc : l = Fintype.card V) (x : V) :
      ∃ p : Fin l ≃ V, p ⟨0, hl⟩ = x ∧ ∀ j (hj : j + 1 < l),
        G.Adj (p ⟨j, Nat.lt_of_succ_lt hj⟩) (p ⟨j + 1, hj⟩) := by
    cases l with
    | zero => omega
    | succ n =>
      -- Minimize the set of missing edges in a cyclic ordering.
      let bad (p : Fin (n + 1) ≃ V) :=
        Set.range (fun i => s(p i, p (i + 1))) \ G.edgeSet
      have hne : (Finset.univ : Finset (Fin (n + 1) ≃ V)).Nonempty :=
        ⟨Fintype.equivOfCardEq (by simpa using hc), Finset.mem_univ _⟩
      obtain ⟨p, hp⟩ := Finset.exists_minimalFor bad _ hne
      have cycle (a : Fin (n + 1)) (ha : a ≠ a + 1) : G.Adj (p a) (p (a + 1)) := by
        by_contra hgap
        -- Cut the ordering at the missing edge, placing its endpoints last and first.
        let e := (Equiv.addLeft (a + 1)).trans p
        have e0 : e 0 = p (a + 1) := by simp [e]
        have el : e (Fin.last n) = p a := by
          change p (a + 1 + Fin.last n) = p a
          rw [add_assoc, add_comm 1, Fin.last_add_one, add_zero]
        have hxy : ¬ G.Adj (e (Fin.last n)) (e 0) := by rwa [el, e0]
        have hdeg := hore (by rw [el, e0]; exact p.injective.ne ha) hxy
        -- The last position belongs to neither set, so the degree sum forces overlap.
        let f := (Equiv.addRight (1 : Fin (n + 1))).trans e
        let A := (G.neighborFinset (e (Fin.last n))).map e.symm.toEmbedding
        let B := (G.neighborFinset (e 0)).map f.symm.toEmbedding
        have hA (i) : i ∈ A ↔ G.Adj (e (Fin.last n)) (e i) := by
          rw [Finset.mem_map_equiv, Equiv.symm_symm, mem_neighborFinset]
        have hB (i) : i ∈ B ↔ G.Adj (e 0) (e (i + 1)) := by
          rw [Finset.mem_map_equiv, Equiv.symm_symm, mem_neighborFinset]
          rfl
        have hu : Fin.last n ∉ A ∪ B := by simp [Finset.mem_union, hA, hB]
        have hcard := Finset.card_lt_univ_of_notMem hu
        rw [Fintype.card_fin] at hcard
        have hs := Finset.card_union_add_card_inter A B
        have ca : A.card = G.degree (e (Fin.last n)) := by
          simp only [A, Finset.card_map, card_neighborFinset_eq_degree]
        have cb : B.card = G.degree (e 0) := by
          simp only [B, Finset.card_map, card_neighborFinset_eq_degree]
        rw [ca, cb] at hs
        obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < (A ∩ B).card by omega)
        obtain ⟨hk₁, hk₂⟩ := Finset.mem_inter.mp hk
        have hlast := (hA k).mp hk₁
        have hfirst := (hB k).mp hk₂
        have hkl : k < Fin.last n := lt_of_le_of_ne k.le_last
          (fun h => hlast.ne (congrArg e h.symm))
        -- Reverse the prefix ending at k, joining both cuts by genuine edges.
        let r (i : Fin (n + 1)) := if i ≤ k then k - i else i
        have hr : Function.Involutive r := by
          intro i
          by_cases hi : i ≤ k
          · have hi' : k - i ≤ k := by
              rw [Fin.le_def, Fin.coe_sub_iff_le.mpr hi]; exact Nat.sub_le _ _
            simp [r, hi, hi']
          · simp [r, hi]
        let q := (Function.Involutive.toPerm r hr).trans e
        have hold : ∀ z ∈ bad q, ∃ j : Fin (n + 1), j < Fin.last n ∧
            s(e j, e (j + 1)) = z := by
          rintro _ ⟨⟨i, rfl⟩, hi⟩
          change ¬ G.Adj (e (r i)) (e (r (i + 1))) at hi
          change ∃ j : Fin (n + 1), j < Fin.last n ∧
            s(e j, e (j + 1)) = s(e (r i), e (r (i + 1)))
          by_cases hil : i = Fin.last n
          · subst i
            exact False.elim (hi (by simpa [r, hkl.not_ge] using hlast))
          have il := lt_of_le_of_ne i.le_last hil
          have ii : i < i + 1 := by rw [Fin.lt_def, Fin.val_add_one_of_lt il]; omega
          rcases lt_trichotomy i k with h | rfl | h
          · have hle := Fin.add_one_le_of_lt h
            have hsub : k - (i + 1) ≤ k := by
              rw [Fin.le_def, Fin.coe_sub_iff_le.mpr hle]; exact Nat.sub_le _ _
            refine ⟨k - (i + 1), hsub.trans_lt hkl, ?_⟩
            rw [show k - (i + 1) + 1 = k - i by abel, Sym2.eq_swap]
            simp [r, h.le, hle]
          · exact False.elim (hi (by simpa [r, ii.not_ge] using hfirst))
          · exact ⟨i, il, by simp [r, h.not_ge, (h.trans ii).not_ge]⟩
        have hsub : bad q ⊆ bad p := by
          intro z hz
          obtain ⟨j, _, hj⟩ := hold z hz
          refine ⟨⟨a + 1 + j, ?_⟩, hz.2⟩
          simpa [e, add_assoc] using hj
        have hmemb : s(e (Fin.last n), e 0) ∈ bad p := by
          rw [el, e0]
          exact ⟨⟨a, rfl⟩, hgap⟩
        obtain ⟨j, hj, he⟩ := hold _ (hp.2 (Finset.mem_univ q) hsub hmemb)
        rcases Sym2.eq_iff.mp he with h | h
        · exact hj.ne (e.injective h.1)
        · have hzero := e.injective h.1
          have hnext := e.injective h.2
          have hk0 : k ≠ 0 := fun h => hxy (h ▸ hlast)
          have hn : j.val + 1 = n :=
            (Fin.val_add_one_of_lt hj).symm.trans (congrArg Fin.val hnext)
          rw [hzero, Fin.val_zero] at hn
          have hpos : 0 < k.val := Fin.pos_of_ne_zero hk0
          have hlt : k.val < n := hkl
          exact (Nat.not_lt_of_ge hpos) (hlt.trans_eq hn.symm)
      let b := p.symm x
      refine ⟨(Equiv.addLeft b).trans p, by simp [b], ?_⟩
      intro j hj
      let i : Fin (n + 1) := ⟨j, Nat.lt_of_succ_lt hj⟩
      have hi : i + 1 = ⟨j + 1, hj⟩ := Fin.ext (Fin.val_add_one_of_lt (i := i) (by
        change j < n
        omega))
      change G.Adj (p (b + i)) (p (b + ⟨j + 1, hj⟩))
      rw [← hi, ← add_assoc]
      apply cycle
      rw [add_assoc, ne_eq, add_right_inj, hi]
      exact fun h => Nat.ne_of_lt (Nat.lt_succ_self j) (congrArg Fin.val h)
  have hc (i : Fin 1) : m i = Fintype.card V := by
    simpa [Subsingleton.elim i 0] using hsum
  choose p hp hadj using fun i => path (m i) (hm i) (hc i) (v i)
  refine ⟨fun i => p i, hp, hadj, ?_, ?_⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain rfl : i = i' := Subsingleton.elim _ _
    exact congrArg (Sigma.mk i) ((p i).injective h)
  · intro y
    exact ⟨⟨0, (p 0).symm y⟩, (p 0).apply_symm_apply y⟩

/-- Every complete graph vacuously satisfies `OreDegreeCondition ⊤ b` for any bound `b`. -/
@[category API, AMS 5]
theorem oreDegreeCondition_top {V : Type*} [Fintype V] [DecidableEq V] (b : ℕ) :
    OreDegreeCondition (⊤ : SimpleGraph V) b := by
  intro u v huv hnot
  exact absurd huv hnot

/-- Any endvertex path partition forces the path orders to sum to `Fintype.card V`. -/
@[category API, AMS 5]
theorem sum_eq_card_of_isEndvertexPathPartition {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (v : Fin k → V) (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (p : (i : Fin k) → Fin (m i) → V) (hp : IsEndvertexPathPartition G v m hm p) :
    ∑ i, m i = Fintype.card V := by
  have heq := Fintype.card_of_bijective hp.2.2
  simpa using heq

/--
When every prescribed path has order `1` (so `k = |V|`), every graph trivially admits an
endvertex path partition consisting of single-vertex paths.
-/
@[category test, AMS 5]
theorem exists_endvertexPathPartition_all_ones {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (v : Fin k → V) (hv : Function.Injective v)
    (hk : k = Fintype.card V) :
    ∃ p : (i : Fin k) → Fin 1 → V,
      IsEndvertexPathPartition G v (fun _ => 1) (fun _ => Nat.zero_lt_one) p := by
  refine ⟨fun i _ => v i, fun _ => rfl, fun _ j hj => by dsimp at hj; omega, ?_⟩
  have hbij_v : Function.Bijective v := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hv, by simpa using hk⟩
  constructor
  · intro x y hxy
    have hi : x.1 = y.1 := hv hxy
    cases x; cases y
    simp only at hi
    subst hi
    congr
    exact Subsingleton.elim _ _
  · intro u
    obtain ⟨i, rfl⟩ := hbij_v.2 u
    exact ⟨⟨i, 0⟩, rfl⟩

/--
For `n = 2` and `k = 1`, the Ore degree-sum condition `σ₂(G) ≥ 2` forces the two vertices
to be adjacent, yielding a Hamiltonian path of order `2` from any prescribed vertex.
-/
@[category test, AMS 5]
theorem exists_endvertexPathPartition_two_one (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj]
    (v : Fin 1 → Fin 2) (hore : OreDegreeCondition G 2) :
    ∃ p : (i : Fin 1) → Fin 2 → Fin 2,
      IsEndvertexPathPartition G v (fun _ => 2) (fun _ => by decide) p := by
  -- The two vertices of `Fin 2` are distinct and exhaust `Fin 2`.
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hall : ∀ w : Fin 2, w = 0 ∨ w = 1 := by decide
  -- If they were not adjacent, both would have degree `0`, contradicting the Ore condition.
  have hadj : G.Adj 0 1 := by
    by_contra hnot
    have hdeg : ∀ w : Fin 2, G.degree w = 0 := fun w => by
      rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      rcases hall w with rfl | rfl <;> rcases hall u with rfl | rfl
      · exact G.ne_of_adj hu rfl
      · exact hnot hu
      · exact hnot hu.symm
      · exact G.ne_of_adj hu rfl
    have := hore hne hnot
    rw [hdeg, hdeg] at this
    omega
  -- Send the prescribed start vertex to position `0` and the other vertex to position `1`.
  refine ⟨fun _ k => if k = 0 then v 0 else v 0 + 1, fun i => ?_, ?_, ?_, ?_⟩
  · simp [Subsingleton.elim i 0]
  · intro i k hk
    obtain rfl : k = 0 := by dsimp at hk; omega
    rcases hall (v 0) with h | h <;> simp [h, hadj, hadj.symm]
  · rintro ⟨i, k⟩ ⟨i', k'⟩ h
    obtain rfl : i = i' := Subsingleton.elim _ _
    fin_cases k <;> fin_cases k' <;>
      rcases hall (v 0) with h0 | h0 <;> simp_all
  · intro u
    by_cases hu : u = v 0
    · exact ⟨⟨0, 0⟩, by simp [hu]⟩
    · refine ⟨⟨0, 1⟩, ?_⟩
      rcases hall u with h | h <;> rcases hall (v 0) with h0 | h0 <;> simp_all

end EnomotoOtaConjecture
