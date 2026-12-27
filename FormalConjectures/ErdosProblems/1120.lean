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
# Erdős Problem 1120

*References:*
- [erdosproblems.com/1120](https://www.erdosproblems.com/1120)
- [Ha74] Hayman, W. K., *Research problems in function theory: new problems*. Proceedings of
  the Symposium on Complex Analysis (Canterbury, 1973), London Math. Soc. Lecture Note Ser. 12
  (1974), 155--180.
-/

@[expose] public section

open Polynomial MeasureTheory ENNReal Filter Topology

namespace Erdos1120

/-- The length of a subset of $\mathbb{C}$: its one-dimensional Hausdorff measure, as in
`Erdos1041`. -/
noncomputable def length (s : Set ℂ) : ℝ≥0∞ := μH[1] s

/-- The shortest length of a path in $E = \{z : \lvert f(z)\rvert \le 1\}$ joining $0$ to the unit
circle. -/
noncomputable def L (f : ℂ[X]) : ℝ≥0∞ :=
  ⨅ (w : ℂ) (_ : ‖w‖ = 1) (γ : Path (0 : ℂ) w) (_ : Set.range γ ⊆ {z | ‖f.eval z‖ ≤ 1}),
    length (Set.range γ)

/-- The worst case of `L f` over monic polynomials of degree $n$ with all roots in
$\lvert z\rvert \le 1$. -/
noncomputable def W (n : ℕ) : ℝ≥0∞ :=
  ⨆ (f : ℂ[X]) (_ : f.Monic ∧ f.natDegree = n ∧ f.rootSet ℂ ⊆ Metric.closedBall 0 1), L f

def erdos_1120.answer : ℕ → ℝ≥0∞ := by sorry

/--
Let $f \in \mathbb{C}[z]$ be monic of degree $n$, with all roots satisfying $\lvert z\rvert \le 1$.
Let $E = \{z : \lvert f(z)\rvert \le 1\}$. What is the shortest length of a path in $E$ joining
$z = 0$ to $\lvert z\rvert = 1$?

This is Problem 4.22 of [Ha74], where it is attributed to Erdős. We formalize the worst case over
all such $f$ of degree $n$, which is the quantity of interest on the problem page.
-/
@[category research open, question value, AMS 30]
theorem erdos_1120 (n : ℕ) : W n = erdos_1120.answer n := by
  sorry

/-- Erdős wrote that the worst-case length "presumably tends to infinity with $n$". -/
@[category research open, AMS 30]
theorem erdos_1120.variants.tendsto_top : Tendsto W atTop (𝓝 ⊤) := by
  sorry

/-- Clunie and Netanyahu (personal communication, reported in [Ha74]): $E$ always contains a path
joining $0$ to the unit circle. -/
@[category research solved, AMS 30]
theorem erdos_1120.variants.exists_path (f : ℂ[X]) (hf : f.Monic)
    (hroots : f.rootSet ℂ ⊆ Metric.closedBall 0 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∃ γ : Path (0 : ℂ) w, Set.range γ ⊆ {z | ‖f.eval z‖ ≤ 1} := by
  let r := fun i : Fin f.roots.toList.length => f.roots.toList[i.val]
  let g := fun z : ℂ => ∏ i, (1 - z * star (r i))
  have hr (i) : ‖r i‖ ≤ 1 := by
    have hi : r i ∈ f.roots := Multiset.mem_toList.mp (List.getElem_mem i.isLt)
    simpa using hroots (hf.mem_rootSet.mpr (by simpa [IsRoot] using (mem_roots hf.ne_zero).mp hi : aeval (r i) f = 0))
  have le (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖f.eval z‖ ≤ ‖g z‖ := by
    unfold g; rw [(IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hf, ← Multiset.prod_map_toList,
      ← Fin.prod_univ_fun_getElem, norm_prod, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    change ‖z - r i‖ ≤ ‖1 - z * star (r i)‖
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_sub]; simp only [Complex.normSq_eq_norm_sq]
    nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hz (n := 2))) (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (hr i) (n := 2)))]
  let P := pathComponentIn {z | ‖f.eval z‖ ≤ 1} 0; simp only [Set.range_subset_iff]
  have dg : Differentiable ℂ g := by unfold g; fun_prop
  have ag : AnalyticOnNhd ℂ g Set.univ := fun z _ => dg.analyticAt z
  by_cases hc : ∀ᶠ z in 𝓝 (0 : ℂ), 1 - g z = 0
  · have e : g = fun _ => 1 := ag.eq_of_eventuallyEq analyticOnNhd_const (z₀ := 0) (hc.mono fun _ h => (sub_eq_zero.mp h).symm)
    exact ⟨1, norm_one, (Metric.isPathConnected_closedBall (x := (0 : ℂ)) zero_le_one).subset_pathComponentIn (by simp)
      (fun z hz => (le z (by simpa using hz)).trans (by simp [e])) (by simp)⟩
  obtain ⟨n, a, ha, h0, he⟩ := (analyticAt_const.sub (dg.analyticAt 0)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hc
  have hn : n ≠ 0 := fun h => h0 (by simpa [h, g] using he.self_of_nhds.symm)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (a 0)⁻¹ (Nat.pos_of_ne_zero hn)
  let u := fun t : ℝ => (t : ℂ) * v; have cu : Continuous u := by unfold u; fun_prop
  have hu : Tendsto u (𝓝 0) (𝓝 0) := by simpa [u] using cu.tendsto 0
  have hb : Tendsto (fun t => v ^ n * a (u t)) (𝓝 0) (𝓝 1) := by simpa [hv, h0, Function.comp_def] using (ha.continuousAt.tendsto.comp hu).const_mul (v ^ n)
  have ray : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖u t‖ < 1 ∧ ‖g (u t)‖ < 1 := by
    have h := (((tendsto_id (x := 𝓝 (0 : ℝ))).pow n).mul (Complex.continuous_normSq.tendsto 1 |>.comp hb)).eventually_lt (((Complex.continuous_re.tendsto 1).comp hb).const_mul 2) (by simp [hn])
    filter_upwards [self_mem_nhdsWithin, hu.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1)) |>.filter_mono nhdsWithin_le_nhds,
      h.filter_mono nhdsWithin_le_nhds, (hu.eventually he).filter_mono nhdsWithin_le_nhds] with t ht ht' h' e
    refine ⟨ht', ?_⟩; change 0 < t at ht
    have E : g (u t) = 1 - (↑(t ^ n : ℝ) : ℂ) * (v ^ n * a (u t)) := by simp [u, mul_pow, mul_assoc] at e ⊢; linear_combination -e
    rw [E, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_sub, map_mul, Complex.normSq_ofReal, Complex.normSq_one, one_mul, Complex.conj_re, Complex.re_ofReal_mul]
    have H := mul_lt_mul_of_pos_left h' (pow_pos ht n); simp only [Function.comp_apply, id_eq] at H; nlinarith only [H]
  obtain ⟨t, ht, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ray
  have hp : u t ∈ P := by
    have j := (((convex_Icc (0 : ℝ) t).isPathConnected (Set.nonempty_Icc.mpr ht.le)).joinedIn 0 (by simp [ht.le]) t (by simp [ht.le])).map cu.continuousOn
    rw [show u 0 = 0 by simp [u]] at j; apply j.mono; rintro _ ⟨s, hs, rfl⟩; rcases hs.1.eq_or_lt with e | l
    · subst s; simpa [u, g] using le 0 (by simp)
    exact (le _ (h ⟨l, hs.2⟩).1.le).trans (h ⟨l, hs.2⟩).2.le
  have ht' : u t ∈ closure P ∩ Metric.closedBall 0 1 := ⟨subset_closure hp, by simpa using (h ⟨ht, le_rfl⟩).1.le⟩
  obtain ⟨x, ⟨hx, hx'⟩, hm⟩ := ((isCompact_closedBall _ _).inter_left isClosed_closure).exists_isMinOn ⟨_, ht'⟩ dg.continuous.norm.continuousOn
  have h1 : ‖g x‖ < 1 := (hm ht').trans_lt (h ⟨ht, le_rfl⟩).2
  have hnP := pathComponentIn_mem_nhds (show {z | ‖f.eval z‖ ≤ 1} ∈ 𝓝 x from f.continuous.norm.continuousAt.eventually (ge_mem_nhds ((le x (mem_closedBall_zero_iff.mp hx')).trans_lt h1)))
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp hx _ hnP
  have H : P ∈ 𝓝 x := by unfold P at hy' ⊢; rwa [← pathComponentIn_congr hy', pathComponentIn_congr hy]
  rcases (mem_closedBall_zero_iff.mp hx').eq_or_lt with e | l; · exact ⟨x, e, mem_of_mem_nhds H⟩
  rcases Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm (Eventually.of_forall dg) (hm.isLocalMin (inter_mem (mem_of_superset H subset_closure) (Metric.closedBall_mem_nhds_of_mem (by simpa using l)))) with e | e
  · exact False.elim (h1.ne (by rw [← show g 0 = g x from congrFun (ag.eq_of_eventuallyEq analyticOnNhd_const e) 0]; simp [g]))
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp e; have hi' := congrArg norm (sub_eq_zero.mp hi)
  rw [norm_one, norm_mul, norm_star] at hi'; exact absurd hi' ((mul_le_of_le_one_right (norm_nonneg _) (hr i)).trans_lt l).ne'

end Erdos1120
