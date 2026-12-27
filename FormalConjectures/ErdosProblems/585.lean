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
# Erdős Problem 585

*References:*
- [erdosproblems.com/585](https://www.erdosproblems.com/585)
- [CJMM24] Chakraborti, D. and Janzer, O. and Methuku, A. and Montgomery, R., _Edge-disjoint
  cycles with the same vertex set_. [arXiv:2404.07190](https://arxiv.org/abs/2404.07190) (2024).
- [Er76b] Erdős, P., _Problems and results in graph theory and combinatorial analysis_.
  Proceedings of the Fifth British Combinatorial Conference (Univ. Aberdeen, Aberdeen, 1975)
  (1976), 169-192.
- [PRS95] Pyber, L. and Rödl, V. and Szemerédi, E., _Dense graphs without 3-regular subgraphs_.
  Journal of Combinatorial Theory, Series B 63 (1995), 41-54.
-/

@[expose] public section

open SimpleGraph Filter

namespace Erdos585

/--
`G` contains two edge-disjoint cycles with the same vertex set: cycles `p` and `q` of `G` that
visit the same vertices and traverse no common edge.
-/
def HasTwoEdgeDisjointCyclesSameVertexSet {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (u v : V) (p : G.Walk u u) (q : G.Walk v v), p.IsCycle ∧ q.IsCycle ∧
    {w | w ∈ p.support} = {w | w ∈ q.support} ∧ List.Disjoint p.edges q.edges

/--
`maxEdges n` is the maximum number of edges of a graph on `n` vertices that does not contain two
edge-disjoint cycles with the same vertex set. The set of edge counts contains `0` (the edgeless
graph) and is bounded by `n.choose 2`, so the supremum is attained.
-/
noncomputable def maxEdges (n : ℕ) : ℕ :=
  sSup {m | ∃ G : SimpleGraph (Fin n), ¬ HasTwoEdgeDisjointCyclesSameVertexSet G ∧
    G.edgeSet.ncard = m}

def erdos_585.answer (n : ℕ) : ℕ := sorry

/--
What is the maximum number of edges that a graph on $n$ vertices can have if it does not contain
two edge-disjoint cycles with the same vertex set?
-/
@[category research open, question value, AMS 5]
theorem erdos_585 : ∀ n, maxEdges n = erdos_585.answer n := by
  sorry

def erdos_585.variants.isTheta.answer : ℕ → ℝ := sorry

/--
What is the maximum number of edges that a graph on $n$ vertices can have if it does not contain
two edge-disjoint cycles with the same vertex set? Here the question asks for the order of growth.
-/
@[category research open, question value, AMS 5]
theorem erdos_585.variants.isTheta :
    (fun n ↦ (maxEdges n : ℝ)) =Θ[atTop] erdos_585.variants.isTheta.answer := by
  sorry

/--
Pyber, Rödl, and Szemerédi [PRS95] constructed such a graph with $\gg n\log\log n$ edges.

Their graphs have no $4$-regular subgraph, and two edge-disjoint cycles with the same vertex set
form a $4$-regular graph [CJMM24].
-/
@[category research solved, AMS 5]
theorem erdos_585.variants.lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      ¬ HasTwoEdgeDisjointCyclesSameVertexSet G ∧
      c * (n : ℝ) * Real.log (Real.log n) ≤ G.edgeSet.ncard := by
  classical
  open Finset in
  · refine ⟨1 / 1024, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop (2 ^ 256 : ℕ)] with n hn
    have hn' : 1 < n := by omega
    have np : 0 < n := by omega
    let t := Nat.log 256 (Nat.log 2 n)
    have hL := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
    have ht : 1 ≤ t := Nat.le_log_of_pow_le (by decide) (by simpa using hL)
    let D (i : Fin t) : ℕ := 2 ^ (16 ^ (t + i.val + 1))
    let K (i : Fin t) := n / D i
    have low (i) : 32 * 2 ^ t ≤ D i := by
      change 2 ^ 5 * 2 ^ t ≤ _
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [pow_succ]
      have a : t + i.val < 16 ^ (t + i.val) := Nat.lt_pow_self (by decide)
      omega
    have lo (i) : 32 ≤ D i := (Nat.le_mul_of_pos_right 32 (by positivity)).trans (low i)
    have dp (i) : 0 < D i := lt_of_lt_of_le (by decide) (lo i)
    have hk (i) : 0 < K i := by
      refine Nat.div_pos (le_trans ?_ (Nat.pow_log_le_self 2 np.ne')) (dp i)
      apply Nat.pow_le_pow_right (by decide)
      refine le_trans ?_ (Nat.pow_log_le_self 256 (show Nat.log 2 n ≠ 0 by omega))
      change 16 ^ (t + i.val + 1) ≤ (16 ^ 2) ^ t
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have up (i) : 4 * K i ≤ n :=
      (Nat.mul_le_mul_right _ ((show 4 ≤ 32 by decide).trans (lo i))).trans (Nat.mul_div_le _ _)
    have gap (i l : Fin t) (hil : i < l) : K l * D i ^ 15 ≤ K i := by
      apply (Nat.le_div_iff_mul_le (dp i)).mpr
      rw [mul_assoc, ← pow_succ]
      refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.div_mul_le_self n (D l))
      unfold D
      rw [← pow_mul, ← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
    have sep (i l : Fin t) (hil : i < l) : 2 * K l ≤ K i := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ ((show 2 ≤ 32 ^ 15 by decide).trans
        (Nat.pow_le_pow_left (lo i) 15))).trans (gap i l hil)
    let Z (k : ℕ) := insert (⟨0, ht⟩ : Fin t) (univ.filter fun i => k < 32 * K i)
    let j (k) := (Z k).max' (insert_nonempty _ _)
    have sm (k) (i) (hi : j k < i) : 32 * K i ≤ k := by
      by_contra! h
      exact hi.not_ge (le_max' (Z k) i (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h⟩)))
    have big (k) (i) (hi : i < j k) : k * (8 * 2 ^ t * n) ^ 4 ≤ K i ^ 5 := by
      have kj : k ≤ 32 * K (j k) := by
        have a : j k ∈ Z k := max'_mem _ _
        simp only [Z, mem_insert, mem_filter, mem_univ, true_and] at a
        exact (a.resolve_left fun e => Nat.not_lt_zero i.val (e ▸ hi : i < ⟨0, ht⟩)).le
      have a : n < (K i + 1) * D i := (Nat.div_lt_iff_lt_mul (dp i)).mp (Nat.lt_succ_self _)
      have m : 8 * 2 ^ t * n ≤ 2 * D i ^ 2 * K i := by
        have u := (Nat.mul_le_mul_right (2 ^ t) (show 8 ≤ 32 by decide)).trans (low i)
        have e : K i + 1 ≤ 2 * K i := by linarith [hk i]
        exact (Nat.mul_le_mul u (a.le.trans (Nat.mul_le_mul_right _ e))).trans_eq (by ring)
      have w : k * (2 * D i ^ 2) ^ 4 ≤ K i := by
        calc
          _ ≤ 32 * K (j k) * (2 * D i ^ 2) ^ 4 := Nat.mul_le_mul_right _ kj
          _ = K (j k) * ((32 * 2 ^ 4) * D i ^ 8) := by ring
          _ ≤ K (j k) * (D i ^ 7 * D i ^ 8) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
            ((show 32 * 2 ^ 4 ≤ 32 ^ 7 by decide).trans (Nat.pow_le_pow_left (lo i) 7)))
          _ ≤ K i := by simpa only [← pow_add] using gap i (j k) hi
      refine (Nat.mul_le_mul_left k (Nat.pow_le_pow_left m 4)).trans ?_
      rw [mul_pow, ← mul_assoc, pow_succ' (K i) 4]
      exact Nat.mul_le_mul_right _ w
    have size : 1 / 1024 * n * Real.log (Real.log n) ≤ (n - n / 2 : ℕ) * (t : ℝ) := by
      have a := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      have b : Nat.log 2 n + 1 ≤ 256 ^ (t + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 256) _
      have c : Real.log n ≤ (256 : ℝ) ^ (t + 1) := by
        have d := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr np)
          (show (n : ℝ) ≤ 2 ^ (Nat.log 2 n + 1) by exact_mod_cast a.le)
        rw [Real.log_pow] at d
        exact d.trans ((mul_le_of_le_one_right (by positivity)
          (by linarith [Real.log_two_lt_d9])).trans (by exact_mod_cast b))
      have d := Real.log_le_log (Real.log_pos (by exact_mod_cast hn')) c
      rw [Real.log_pow] at d
      have e : Real.log (Real.log n) ≤ 512 * t := by
        refine d.trans ((mul_le_mul_of_nonneg_left (Real.log_le_self (by norm_num : (0 : ℝ) ≤ 256))
          (by positivity)).trans ?_)
        push_cast
        linarith [show (1 : ℝ) ≤ t by exact_mod_cast ht]
      have f : (n : ℝ) ≤ 2 * ↑(n - n / 2) := by exact_mod_cast (show n ≤ 2 * (n - n / 2) by omega)
      linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n),
        mul_le_mul_of_nonneg_right f (Nat.cast_nonneg t)]
    clear_value j K t
    let v (i) : Fin (K i) ↪ Fin n :=
      ⟨fun a => ⟨K i + a.val, by linarith [up i, a.isLt]⟩,
        fun a b hab => Fin.ext (Nat.add_left_cancel (congrArg Fin.val hab))⟩
    let F := ∀ z : Fin n × Fin t, Fin (K z.2)
    let T (S : Finset (Fin n)) (f : F) := (univ : Finset (Fin n × Fin t)).filter fun z =>
      z.1 ∈ S ∧ z.2 < j S.card ∧ v z.2 (f z) ∈ S
    have random : ∃ f : F, ∀ S : Finset (Fin n), S.Nonempty →
        4 * (T S f).card < 5 * S.card := by
      let C := (Fintype.card F : ℝ)
      have ne : Nonempty F := ⟨fun z => ⟨0, hk z.2⟩⟩
      have cp : 0 < C := Nat.cast_pos.mpr Fintype.card_pos
      let bad (S : Finset (Fin n)) (f : F) : ℝ := if 5 * S.card ≤ 4 * (T S f).card then 1 else 0
      have bound (S : Finset (Fin n)) :
          (n.choose S.card : ℝ) * ∑ f, bad S f ≤ (1 / 2) ^ S.card * C := by
        by_cases h0 : S.card = 0
        · simp [bad, h0, C]
        have kp : (0 : ℝ) < S.card := by positivity
        have kn : S.card ≤ n := by simpa using card_le_univ S
        let M := 8 * (2 : ℝ) ^ t * n / S.card
        have m1 : 1 ≤ M := by
          refine (one_le_div kp).mpr ((Nat.cast_le.mpr kn).trans ?_)
          exact le_mul_of_one_le_left (by positivity)
            (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))
        let b := (M ^ 4) ^ ((5 : ℕ)⁻¹ : ℝ)
        have bp : 0 ≤ b := by positivity
        have be : b ^ 5 = M ^ 4 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
        have b1 : 1 ≤ b := Real.one_le_rpow (one_le_pow₀ m1) (by positivity)
        let w (z : Fin n × Fin t) (a : Fin (K z.2)) :=
          if z.1 ∈ S ∧ z.2 < j S.card ∧ v z.2 a ∈ S then b else 1
        have wb (z : Fin n × Fin t) :
            ∑ a, w z a ≤ (if z.1 ∈ S then 2 else 1) * (K z.2 : ℝ) := by
          by_cases hz : z.1 ∈ S
          · rw [ite_eq_left hz]
            by_cases hi : z.2 < j S.card
            · have bk : b * S.card ≤ K z.2 := by
                apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
                rw [mul_pow, be]
                calc
                  _ = S.card * (8 * (2 : ℝ) ^ t * n) ^ 4 := by
                    unfold M
                    field_simp
                  _ ≤ _ := by exact_mod_cast big S.card z.2 hi
              let U := univ.filter fun a => v z.2 a ∈ S
              have uc : U.card ≤ S.card :=
                card_le_card_of_injOn (v z.2) (fun a ha => (mem_filter.mp ha).2)
                  (v z.2).injective.injOn
              simp only [w, hz, hi, true_and]
              rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
              have uc' : (U.card : ℝ) ≤ S.card := Nat.cast_le.mpr uc
              have um := card_filter_le (univ : Finset (Fin (K z.2))) (fun a => v z.2 a ∉ S)
              rw [card_univ, Fintype.card_fin] at um
              dsimp only [U] at uc'
              linarith [mul_le_mul_of_nonneg_right uc' bp, Nat.cast_le (α := ℝ) |>.mpr um]
            · simp [w, hi, two_mul]
          · simp [w, hz]
        have moment : (∑ f : F, ∏ z, w z (f z)) ≤ (2 ^ t) ^ S.card * C := by
          rw [← Fintype.prod_sum w]
          refine (prod_le_prod₀ (fun z _ => sum_nonneg fun a _ => ?_) (fun z _ => wb z)).trans_eq ?_
          · exact ite_nonneg bp zero_le_one
          rw [prod_mul_distrib]
          congr 1
          · rw [Fintype.prod_prod_type, Finset.prod_comm]
            change (∏ _ : Fin t, ∏ x : Fin n, if x ∈ S then (2 : ℝ) else 1) = _
            rw [prod_const, card_univ, Fintype.card_fin, Fintype.prod_ite_mem S (fun _ => (2 : ℝ)),
              prod_const, ← pow_mul, ← pow_mul, mul_comm]
          · simp [C, F, Fintype.card_pi]
        have bd : M ^ S.card * ∑ f, bad S f ≤ (2 ^ t) ^ S.card * C := by
          rw [mul_sum]
          refine le_trans (sum_le_sum ?_) moment
          intro f _
          simp only [bad, w, ← prod_filter, prod_const]
          change M ^ S.card * (if 5 * S.card ≤ 4 * (T S f).card then 1 else 0) ≤ b ^ (T S f).card
          split
          · rename_i lt
            rw [mul_one]
            apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
            rw [← pow_mul, mul_comm S.card, pow_mul, ← be, ← pow_mul, ← pow_mul]
            exact pow_le_pow_right₀ b1 (by omega)
          · rw [mul_zero]
            positivity
        have ce : (n.choose S.card : ℝ) ≤ (Real.exp 1 / S.card * n) ^ S.card :=
          (single_le_sum (f := fun i => (n.choose i : ℝ)) (fun _ _ => by positivity)
            (mem_range.mpr (Nat.lt_succ_self _))).trans (Real.sum_choose_le_exp_pow kn)
        have cm : (n.choose S.card : ℝ) * (2 ^ t) ^ S.card ≤ (1 / 2) ^ S.card * M ^ S.card := by
          refine (mul_le_mul_of_nonneg_right ce (by positivity)).trans ?_
          rw [← mul_pow, ← mul_pow]
          apply pow_le_pow_left₀ (by positivity)
          unfold M
          field_simp
          linarith [Real.exp_one_lt_three]
        apply le_of_mul_le_mul_right _ (show 0 < M ^ S.card by positivity)
        linarith only [mul_le_mul_of_nonneg_right cm cp.le,
          mul_le_mul_of_nonneg_left bd (Nat.cast_nonneg (α := ℝ) (n.choose S.card))]
      by_contra! h
      have lower (f : F) : 2 ≤ ∑ S ∈ univ.powerset, bad S f := by
        obtain ⟨S, hs, a⟩ := h f
        have sub : ({S, ∅} : Finset (Finset (Fin n))) ⊆ univ.powerset :=
          fun _ _ => mem_powerset.mpr (subset_univ _)
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
          (fun i _ _ => ?_) (f := fun i => bad i f))
        · norm_num [sum_pair hs.ne_empty, bad, a]
        · exact ite_nonneg zero_le_one le_rfl
      have total := sum_le_sum (s := univ) (fun f _ => lower f)
      rw [sum_comm, sum_powerset, card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul] at total
      have upper : ∑ k ∈ range (n + 1), ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
          ∑ f, bad S f ≤ ∑ k ∈ range (n + 1), (1 / 2) ^ k * C := by
        refine sum_le_sum fun k hk' => ?_
        apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr
          (Nat.choose_pos (mem_range_succ_iff.mp hk')) : (0 : ℝ) < n.choose k)
        rw [mul_sum]
        refine (sum_le_sum (g := fun _ => (1 / 2 : ℝ) ^ k * C) fun S hS => ?_).trans_eq ?_
        · exact (mem_powersetCard.mp hS).2 ▸ bound S
        · rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
      rw [← sum_mul] at upper
      have g : ∑ i ∈ range (n + 1), (1 / 2 : ℝ) ^ i < 2 := by
        linarith [geom_sum_mul (1 / 2 : ℝ) (n + 1),
          show (0 : ℝ) < (1 / 2) ^ (n + 1) by positivity]
      exact (mul_lt_mul_of_pos_right g cp).not_ge ((mul_comm 2 C).le.trans (total.trans upper))
    obtain ⟨f, h⟩ := random
    let y (x : Fin n) (i : Fin t) := v i (f (x, i))
    let P (x : Fin n) := n / 2 ≤ x.val
    have rangeY (x i) : K i ≤ (y x i).val ∧ (y x i).val < 2 * K i :=
      ⟨Nat.le_add_right _ _, (Nat.add_lt_add_left (f (x, i)).isLt (K i)).trans_eq (two_mul _).symm⟩
    have hy (x i) : ¬P (y x i) := not_le.mpr ((rangeY x i).2.trans_le
      ((Nat.le_div_iff_mul_le (by decide)).mpr (by linarith [up i])))
    have hs (k x i) (hi : j k < i) : (y x i).val < k / 16 :=
      (rangeY x i).2.trans_le ((Nat.le_div_iff_mul_le (by decide)).mpr (by linarith [sm k i hi]))
    let G := fromRel (fun x z => P x ∧ ∃ i, y x i = z)
    refine ⟨G, ?_, ?_⟩
    · rintro ⟨u, v, p, q, hp, hq, he, hd⟩
      let H := p.toSubgraph.spanningCoe ⊔ q.toSubgraph.spanningCoe
      let S := p.support.toFinset
      have hv (x) : x ∈ S ↔ x ∈ p.support := List.mem_toFinset
      have hw (x) : x ∈ S ↔ x ∈ q.support := (hv x).trans (Set.ext_iff.mp he x)
      have deg (x) (hx : x ∈ S) : H.degree x = 4 := by
        rw [← ncard_neighborSet, neighborSet_sup, Subgraph.neighborSet_spanningCoe,
          Subgraph.neighborSet_spanningCoe, Set.ncard_union_eq,
          hp.ncard_neighborSet_toSubgraph_eq_two ((hv x).mp hx),
          hq.ncard_neighborSet_toSubgraph_eq_two ((hw x).mp hx)]
        exact Set.disjoint_left.mpr fun z a b => hd (Walk.adj_toSubgraph_iff_mem_edges.mp a)
            (Walk.adj_toSubgraph_iff_mem_edges.mp b)
      have mem {x z} (a : H.Adj x z) : x ∈ S :=
        a.elim (fun b => (hv x).mpr (Walk.mem_support_of_adj_toSubgraph b))
          (fun b => (hw x).mpr (Walk.mem_support_of_adj_toSubgraph b))
      have sub : H ≤ G := sup_le p.toSubgraph.spanningCoe_le q.toSubgraph.spanningCoe_le
      let X := S.filter P
      let Y := S.filter fun x => ¬P x
      have bip : H.IsBipartiteWith X Y := by
        refine ⟨Set.disjoint_left.mpr fun x a b => (mem_filter.mp b).2 (mem_filter.mp a).2, ?_⟩
        intro x z a
        simp only [mem_coe, X, Y, mem_filter, mem a, mem a.symm, true_and]
        rcases (sub a).2 with ⟨px, i, rfl⟩ | ⟨pz, i, rfl⟩
        · exact .inl ⟨px, hy x i⟩
        · exact .inr ⟨hy z i, pz⟩
      have count (A : Finset (Fin n)) (ha : A ⊆ S) : ∑ x ∈ A, H.degree x = A.card * 4 := by
        rw [sum_congr rfl (fun x hx => deg x (ha hx)), sum_const, smul_eq_mul]
      have l := isBipartiteWith_sum_degrees_eq_card_edges bip
      have r := isBipartiteWith_sum_degrees_eq_card_edges' bip
      rw [count X (filter_subset _ _)] at l
      rw [count Y (filter_subset _ _)] at r
      have xy : X.card + Y.card = S.card := card_filter_add_card_filter_not _
      let B := S.filter fun x => x.val < S.card / 16
      have hb : B.card ≤ S.card / 16 := by
        rw [← card_range (S.card / 16)]
        exact card_le_card_of_injOn Fin.val (fun x hx =>
          mem_range.mpr (mem_filter.mp hx).2) Fin.val_injective.injOn
      have small := card_biUnion_le (s := B) (t := (fun v => H.incidenceFinset v))
      simp_rw [card_incidenceFinset_eq_degree] at small
      rw [count B (filter_subset _ _)] at small
      let E := (B.biUnion (fun v => H.incidenceFinset v) ∪ X.image fun x => s(x, y x (j S.card))) ∪
        (T S f).image fun z => s(z.1, y z.1 z.2)
      have cover {x z} (a : H.Adj x z) (b : P x ∧ ∃ i, y x i = z) : s(x, z) ∈ E := by
        obtain ⟨px, i, rfl⟩ := b
        rcases lt_trichotomy i (j S.card) with hi | hi | hi
        · exact mem_union_right _ (mem_image.mpr ⟨(x, i),
            mem_filter.mpr ⟨mem_univ _, mem a, hi, mem a.symm⟩, rfl⟩)
        · exact mem_union_left _ (mem_union_right _
            (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem a, px⟩, by rw [hi]⟩))
        · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨y x i,
            mem_filter.mpr ⟨mem a.symm, hs S.card x i hi⟩,
            mem_incidenceFinset.mpr (H.mk'_mem_incidenceSet_right_iff.mpr a)⟩))
      have le : H.edgeFinset ⊆ E := by
        intro e
        refine Sym2.inductionOn e fun x z hx => ?_
        have a : H.Adj x z := mem_edgeFinset.mp hx
        exact (sub a).2.elim (cover a) fun b => Sym2.eq_swap.symm ▸ cover a.symm b
      have ub : H.edgeFinset.card ≤ B.card * 4 + X.card + (T S f).card :=
        (card_le_card le).trans ((card_union_le _ _).trans (Nat.add_le_add
          ((card_union_le _ _).trans (Nat.add_le_add small card_image_le)) card_image_le))
      have ub' := h S ⟨u, (hv u).mpr p.start_mem_support⟩
      simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at l r ub
      omega
    · let L := Finset.Ici (⟨n / 2, by omega⟩ : Fin n)
      have anti (x) : StrictAnti (y x) := fun i l hil =>
        (rangeY x l).2.trans_le ((sep i l hil).trans (rangeY x i).1)
      have edge : (n - n / 2) * t ≤ G.edgeSet.ncard := by
        let A := L ×ˢ (univ : Finset (Fin t))
        have ca : (A : Set (Fin n × Fin t)).ncard = (n - n / 2) * t := by
          rw [Set.ncard_coe_finset, card_product, Fin.card_Ici, card_univ, Fintype.card_fin]
        rw [← ca]
        have left {x i} (hx : (x, i) ∈ A) : P x :=
          show (⟨n / 2, by omega⟩ : Fin n) ≤ x from mem_Ici.mp (mem_product.mp hx).1
        apply Set.ncard_le_ncard_of_injOn (fun z => s(z.1, y z.1 z.2))
        · rintro ⟨x, i⟩ hx
          change G.Adj x (y x i)
          exact ⟨fun a => hy x i (a ▸ left hx), .inl ⟨left hx, i, rfl⟩⟩
        · rintro ⟨x, i⟩ hx ⟨z, l⟩ _ eq
          rcases Sym2.eq_iff.mp eq with ⟨e, e'⟩ | ⟨e, _⟩
          · change x = z at e
            subst z
            exact Prod.ext rfl ((anti x).injective e')
          · exact (hy z l ((show x = y z l from e) ▸ left hx)).elim
      exact size.trans (by exact_mod_cast edge)

/--
Chakraborti, Janzer, Methuku, and Montgomery [CJMM24] have shown that such a graph can have at
most $n(\log n)^{O(1)}$ many edges. Indeed, they prove that there exists a constant $C>0$ such
that for any $k\geq 2$ there is a $c_k$ such that if a graph has $n$ vertices and at least
$c_kn(\log n)^{C}$ many edges then it contains $k$ pairwise edge-disjoint cycles with the same
vertex set.

This is the case $k = 2$ of [CJMM24, Theorem 2], with $t = C$ and $c = c_2$.
-/
@[category research solved, AMS 5]
theorem erdos_585.variants.upper_bound :
    ∃ t c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      c * (n : ℝ) * (Real.log n) ^ t ≤ G.edgeSet.ncard →
      HasTwoEdgeDisjointCyclesSameVertexSet G := by
  sorry

/--
The complete graph $K_5$ contains two edge-disjoint cycles with the same vertex set: it is the
union of the Hamiltonian cycles $0\,1\,2\,3\,4$ and $0\,2\,4\,1\,3$.
-/
@[category test, AMS 5]
theorem hasTwoEdgeDisjointCyclesSameVertexSet_top_five :
    HasTwoEdgeDisjointCyclesSameVertexSet (⊤ : SimpleGraph (Fin 5)) := by
  refine ⟨0, 0,
    .cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 0 1)
      (.cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 1 2)
        (.cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 2 3)
          (.cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 3 4)
            (.cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 4 0) .nil)))),
    .cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 0 2)
      (.cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 2 4)
        (.cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 4 1)
          (.cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 1 3)
            (.cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 3 0) .nil)))),
    ?_, ?_, ?_, ?_⟩
  · rw [Walk.isCycle_def, Walk.isTrail_def]
    exact ⟨by decide, by simp, by decide⟩
  · rw [Walk.isCycle_def, Walk.isTrail_def]
    exact ⟨by decide, by simp, by decide⟩
  · ext w
    fin_cases w <;> simp
  · exact List.disjoint_toFinset_iff_disjoint.mp (by decide)

end Erdos585
