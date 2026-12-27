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
# Crouzeix's conjecture

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Crouzeix%27s_conjecture)
* [LS26] Lorist, E. and Schwenninger, F. L. (2026). "A solution to Crouzeix’s conjecture."
  [arXiv:2608.03841v2](https://arxiv.org/abs/2608.03841v2).
* [Cr04] Crouzeix, M. (2004). "Bounds for analytical functions of matrices."
  *Integral Equations Operator Theory* 48, pp. 461--477.
* [Cr07] Crouzeix, M. (2007). "Numerical range and functional calculus in Hilbert space."
  *J. Funct. Anal.* 244, pp. 668--690.
* [CP17] Crouzeix, M. and Palencia, C. (2017). "The numerical range is a $(1+\sqrt{2})$-spectral
  set." *SIAM J. Matrix Anal. Appl.* 38, pp. 649--655.
-/

@[expose] public section

open Polynomial ComplexInnerProductSpace

namespace CrouzeixConjecture

/-- The **numerical range** `W(T)` of an operator `T` on a finite-dimensional complex Hilbert
space: the set of values `⟪x, T x⟫` over unit vectors `x`. -/
def numericalRange {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) : Set ℂ :=
  {z | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧ ⟪x, T x⟫ = z}

/--
**Crouzeix's conjecture (2004).**

For every complex square matrix `T` (viewed as an operator on `ℂⁿ`) and every polynomial `p`,
$$\|p(T)\| \le 2 \sup_{z \in W(T)} |p(z)|,$$
where `W(T)` is the numerical range of `T` and the left-hand side is the operator norm.
Crouzeix [Cr07] proved the inequality with constant `11.08`; Crouzeix and Palencia [CP17]
improved this to `1 + √2`. Lorist and Schwenninger [LS26, Theorem 3] proved the bound with constant $2$.
The constant $2$ is optimal (see `variants.sharp`).
-/
@[category research solved, AMS 15 47]
theorem crouzeix_conjecture {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (p : ℂ[X]) :
    ‖aeval T p‖ ≤ 2 * sSup ((fun z => ‖p.eval z‖) '' numericalRange T) := by
  sorry

/--
**Crouzeix–Palencia (2017): the numerical range is a `(1 + √2)`-spectral set.**

For every operator `T` on `ℂⁿ` and every polynomial `p`,
$$\|p(T)\| \le (1 + \sqrt{2}) \sup_{z \in W(T)} |p(z)|.$$

*Reference:* [CP17].
-/
@[category research solved, AMS 15 47]
theorem crouzeix_conjecture.variants.crouzeix_palencia {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (p : ℂ[X]) :
    ‖aeval T p‖ ≤ (1 + Real.sqrt 2) * sSup ((fun z => ‖p.eval z‖) '' numericalRange T) := by
  sorry

/--
**Crouzeix (2007): the numerical range is a `11.08`-spectral set.**

For every operator `T` on `ℂⁿ` and every polynomial `p`,
$$\|p(T)\| \le 11.08 \sup_{z \in W(T)} |p(z)|.$$

*Reference:* [Cr07].
-/
@[category research solved, AMS 15 47]
theorem crouzeix_conjecture.variants.crouzeix {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (p : ℂ[X]) :
    ‖aeval T p‖ ≤ 11.08 * sSup ((fun z => ‖p.eval z‖) '' numericalRange T) := by
  sorry

/--
**The `2 × 2` case (Crouzeix 2004).**

Crouzeix's conjecture holds for `2 × 2` matrices: for every operator `T` on `ℂ²` and every
polynomial `p`, $\|p(T)\| \le 2 \sup_{z \in W(T)} |p(z)|$.

*Reference:* [Cr04].
-/
@[category research solved, AMS 15 47]
theorem crouzeix_conjecture.variants.two_by_two
    (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (p : ℂ[X]) :
    ‖aeval T p‖ ≤ 2 * sSup ((fun z => ‖p.eval z‖) '' numericalRange T) := by
  open ComplexConjugate Metric in
    let E := EuclideanSpace ℂ (Fin 2)
    have dim : Module.finrank ℂ E = 2 := finrank_euclideanSpace_fin
    have expand (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u, v⟫ = 0) (x : E) :
        ⟪u, x⟫ • u + ⟪v, x⟫ • v = x := by
      have ho : Orthonormal ℂ ![u, v] := by simp [hu, hv, h]
      have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank
        ((Fintype.card_fin 2).trans dim.symm)
      simpa [Fin.sum_univ_two] using (OrthonormalBasis.mk ho hs.ge).sum_repr' x
    -- Rotate an eigenbasis of T + T* to make the two diagonal entries equal.
    have frame : ∃ (u v : E), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
        ⟪u, T u⟫ = ⟪v, T v⟫ ∧ ‖⟪v, T u⟫‖ ≤ ‖⟪u, T v⟫‖ := by
      have hs : IsSelfAdjoint (T + star T) := IsSelfAdjoint.add_star_self T
      let e := hs.isSymmetric.eigenvectorBasis dim
      let x := e 0
      let y := e 1
      have hx : ‖x‖ = 1 := e.orthonormal.1 0
      have hy : ‖y‖ = 1 := e.orthonormal.1 1
      have hxy : ⟪x, y⟫ = 0 := e.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
      have hc : ⟪x, T y⟫ + conj ⟪y, T x⟫ = 0 := by
        rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, ← inner_add_right]
        change ⟪x, (T + star T).toLinearMap (e 1)⟫ = 0
        rw [hs.isSymmetric.apply_eigenvectorBasis dim, inner_smul_right]
        exact mul_eq_zero_of_right _ hxy
      obtain ⟨s, hs1, hs2⟩ : ∃ s : ℂ, ‖s‖ = 1 ∧ s * ⟪x, T y⟫ = conj (s * ⟪x, T y⟫) := by
        generalize ⟪x, T y⟫ = z
        by_cases hz : z = 0
        · exact ⟨1, norm_one, by simp [hz]⟩
        refine ⟨conj z / ‖z‖, by simp [hz], ?_⟩
        rw [div_mul_eq_mul_div, Complex.conj_mul']
        simp
      let w := s • y
      have hw : ‖w‖ = 1 := by simp [w, norm_smul, hy, hs1]
      have hxw : ⟪x, w⟫ = 0 := by simp [w, hxy]
      have hwx : ⟪w, x⟫ = 0 := inner_eq_zero_symm.mp hxw
      have hcross : ⟪x, T w⟫ + ⟪w, T x⟫ = 0 := by
        rw [map_mul, show ⟪x, T y⟫ = -conj ⟪y, T x⟫ from eq_neg_of_add_eq_zero_left hc,
          map_neg, starRingEnd_self_apply] at hs2
        simp only [w, map_smul, inner_smul_right, inner_smul_left]
        rw [eq_neg_of_add_eq_zero_left hc, hs2, mul_neg, neg_add_cancel]
      let r : ℂ := (↑(Real.sqrt 2))⁻¹
      have hr : ‖r‖ ^ 2 = 1 / 2 := by
        simp [r, norm_inv, inv_pow, Real.sq_sqrt]
      let u := r • (x + w)
      let v := r • (x - w)
      have hu : ‖u‖ = 1 := by
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        unfold u
        rw [norm_smul, mul_pow, hr, @norm_add_sq ℂ, hxw, hx, hw]
        norm_num
      have hv : ‖v‖ = 1 := by
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        unfold v
        rw [norm_smul, mul_pow, hr, @norm_sub_sq ℂ, hxw, hx, hw]
        norm_num
      have huv : ⟪u, v⟫ = 0 := by
        simp [u, v, inner_self_eq_norm_sq_to_K, hx, hw, hxw, hwx]
      have he : ⟪u, T u⟫ = ⟪v, T v⟫ := by
        simp only [u, v, map_smul, map_add, map_sub, inner_smul_left, inner_smul_right,
          inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
        rw [eq_neg_of_add_eq_zero_left hcross]
        ring
      rcases le_total ‖⟪v, T u⟫‖ ‖⟪u, T v⟫‖ with h | h
      · exact ⟨u, v, hu, hv, huv, he, h⟩
      · exact ⟨v, u, hv, hu, inner_eq_zero_symm.mp huv, he.symm, h⟩
    obtain ⟨u, v, hu, hv, huv, he, hle⟩ := frame
    let a := ⟪u, T v⟫
    let c := ⟪u, T u⟫
    let t := ⟪v, T u⟫ / a
    have ht : ‖t‖ ≤ 1 := by
      rw [show t = ⟪v, T u⟫ / a from rfl, norm_div]
      exact div_le_one_of_le₀ hle (norm_nonneg a)
    have hTu : T u = c • u + (a * t) • v := by
      have h : a * t = ⟪v, T u⟫ := by
        by_cases ha : a = 0
        · have hz : ⟪v, T u⟫ = 0 := by
            apply norm_le_zero_iff.mp
            exact hle.trans (show ‖a‖ ≤ 0 by rw [ha, norm_zero])
          simp [ha, hz]
        · exact mul_div_cancel₀ _ ha
      rw [h]
      exact (expand u v hu hv huv _).symm
    have hTv : T v = a • u + c • v := by
      unfold c
      rw [he]
      exact (expand u v hu hv huv _).symm
    have hn (x y : ℂ) : ‖x • u + y • v‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [@norm_add_sq ℂ]
      rw [inner_smul_left, inner_smul_right, huv]
      simp [norm_smul, hu, hv]
    -- Realize the affine image of the closed unit disk using unit vectors.
    have ellipse (z : ℂ) (hz : ‖z‖ ≤ 1) :
        c + a / 2 * (z + t * conj z) ∈ numericalRange T := by
      obtain ⟨x, hx, h⟩ := intermediate_value_Icc' (show (1 : ℝ) / 2 ≤ 1 by norm_num)
        (show ContinuousOn (fun x : ℝ => 4 * x * (1 - x)) _ by fun_prop)
        (show ‖z‖ ^ 2 ∈ Set.Icc (4 * 1 * (1 - 1 : ℝ)) (4 * (1 / 2) * (1 - 1 / 2)) by
          constructor
          · nlinarith [sq_nonneg ‖z‖]
          · nlinarith [norm_nonneg z])
      let r := Real.sqrt x
      have hr : 0 < r := Real.sqrt_pos.2 (by linarith [hx.1])
      have hr2 : r ^ 2 = x := Real.sq_sqrt (by linarith [hx.1])
      let y : ℂ := z / (2 * r)
      have hy : r ^ 2 + ‖y‖ ^ 2 = 1 := by
        simp only [y, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
          Complex.norm_ofNat, div_pow, mul_pow, hr2]
        change 4 * x * (1 - x) = ‖z‖ ^ 2 at h
        rw [← h]
        have hxp : 0 < x := by linarith [hx.1]
        field_simp
        ring
      have hz1 : (r : ℂ) * y = z / 2 := by
        dsimp [y]
        have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        field_simp
      have hz2 := congrArg (starRingEnd ℂ) hz1
      simp only [map_mul, Complex.conj_ofReal, map_div₀, map_ofNat] at hz2
      have h1 : (r : ℂ) ^ 2 + conj y * y = 1 := by
        rw [Complex.conj_mul']
        exact_mod_cast hy
      refine ⟨(r : ℂ) • u + y • v, ?_, ?_⟩
      · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        rw [hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hy, one_pow]
      · have hvu : ⟪v, u⟫ = 0 := inner_eq_zero_symm.mp huv
        simp only [map_add, map_smul, hTu, hTv, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, Complex.conj_ofReal, huv, hvu,
          inner_self_eq_norm_sq_to_K, hu, hv, RCLike.ofReal_one]
        linear_combination c * h1 + a * hz1 + a * t * hz2
    let D := closedBall (0 : ℂ) 1
    -- Scale the first coordinate by d. The resulting matrix at q has off-diagonal
    -- entries f(q) and q f(q). When q is interior, interpolate on the whole circle.
    have disk : ∃ (d : ℝ) (q : ℂ) (f : ℂ → ℂ), 1 / 2 ≤ d ∧ d ≤ 1 ∧
        q ∈ D ∧ q * (d : ℂ) ^ 2 = t ∧ AnalyticOnNhd ℂ f D ∧ f q = a * d ∧
        ∀ w : ℂ, ‖w‖ = 1 → (w ^ 2 = q ∨ ‖q‖ < 1) → c + f (w ^ 2) * w ∈ numericalRange T := by
      rcases le_or_gt ‖t‖ (1 / 4) with h | h
      -- The rational map w ↦ k w / (1 - conj t * w²) fits inside the ellipse.
      · let k := 1 - 4 * ‖t‖ ^ 2
        have hk : 0 < k := by
          unfold k
          nlinarith [norm_nonneg t]
        have hd (z : ℂ) (hz : z ∈ D) : 1 - conj t * z ≠ 0 := by
          have h1 : ‖z‖ ≤ 1 := by simpa [D, mem_closedBall] using hz
          apply sub_ne_zero.mpr
          intro he
          have he' := congrArg norm he
          rw [norm_one, norm_mul, RCLike.norm_conj] at he'
          nlinarith [norm_nonneg t]
        have hq : 4 * t ∈ D := by
          simp only [D, mem_closedBall, dist_zero_right, norm_mul, Complex.norm_ofNat]
          linarith
        refine ⟨1 / 2, 4 * t, fun z => a / 2 * (k / (1 - conj t * z)), by norm_num,
          by norm_num, hq, by
            push_cast
            ring, ?_, ?_, ?_⟩
        · exact analyticOnNhd_const.mul (analyticOnNhd_const.div
            (analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)) hd)
        · have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
          dsimp only
          rw [show 1 - conj t * (4 * t) = (k : ℂ) by
            unfold k
            push_cast
            rw [← Complex.conj_mul']
            ring, div_self hk']
          push_cast
          ring
        intro w hw _
        let s := t * (conj w) ^ 2
        have hs : ‖s‖ = ‖t‖ := by simp [s, norm_pow, hw]
        have hc : conj s = conj t * w ^ 2 := by simp [s]
        have hw1 : conj w * w = 1 := by simp [Complex.conj_mul', hw]
        have hs1 : 1 - s ≠ 0 := sub_ne_zero.mpr fun e => by
          rw [← e, norm_one] at hs
          linarith
        have hs2 : 1 - conj s ≠ 0 := by
          simpa using (map_ne_zero (starRingEnd ℂ)).mpr hs1
        let g := (k : ℂ) / (1 - conj s) * w
        let l := 1 - ‖t‖ ^ 2
        have hl : 0 < l := by
          unfold l
          nlinarith [norm_nonneg t]
        let z := (g - t * conj g) / l
        have hz : z + t * conj z = g := by
          have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
          simp only [z, map_div₀, map_sub, map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
          field_simp
          unfold l
          push_cast
          rw [← Complex.conj_mul']
          ring
        have hz1 : ‖z‖ ≤ 1 := by
          have iden : g - t * conj g =
              (k : ℂ) * w * ((1 - s) ^ 2 + s * (conj s - s)) /
                ((1 - s) * (1 - conj s)) := by
            simp only [g, map_mul, map_div₀, map_sub, map_one, Complex.conj_ofReal,
              starRingEnd_self_apply]
            rw [show t * ((↑k / (1 - s)) * conj w) = ↑k / (1 - s) * w * s by
              unfold s
              linear_combination -(↑k / (1 - t * conj w ^ 2)) * t * conj w * hw1]
            field_simp
            ring
          have hb : 1 - ‖t‖ ≤ ‖1 - s‖ := by simpa [hs] using norm_sub_norm_le 1 s
          have hp : 0 < ‖1 - s‖ := norm_pos_iff.mpr hs1
          have hc1 : ‖1 - conj s‖ = ‖1 - s‖ := by
            simpa using RCLike.norm_conj (1 - s)
          unfold z
          rw [iden, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl,
            div_le_iff₀ hl, one_mul, norm_div, norm_mul (1 - s), hc1, div_le_iff₀ (by positivity),
            norm_mul, norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
          have hc2 : ‖conj s - s‖ ≤ ‖t‖ + ‖t‖ := by simpa [hs] using norm_sub_le (conj s) s
          refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hk.le) ?_
          rw [norm_pow, norm_mul, hs]
          refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right
            (mul_le_mul_of_nonneg_left hc2 (norm_nonneg t)) _) hk.le) ?_
          unfold k l
          have h2 : 2 * (1 - 4 * ‖t‖ ^ 2) ≤ 3 * ‖1 - s‖ ^ 2 := by
            nlinarith [sq_nonneg (1 - 3 * ‖t‖)]
          linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖t‖)]
        dsimp only
        rw [← hc, mul_assoc]
        have hm := ellipse z hz1
        rw [hz] at hm
        exact hm
      -- For larger ‖t‖ take q on the circle, so only the two eigenvalues are needed.
      · let d := Real.sqrt ‖t‖
        have hd : d ^ 2 = ‖t‖ := Real.sq_sqrt (norm_nonneg _)
        have hd1 : 1 / 2 ≤ d := by nlinarith [Real.sqrt_nonneg ‖t‖]
        let q := t / (d : ℂ) ^ 2
        have hdp : 0 < d := by linarith
        have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hdp.ne'
        have hq : ‖q‖ = 1 := by
          rw [show q = t / (d : ℂ) ^ 2 from rfl, norm_div, norm_pow, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hdp, hd, div_self (by linarith)]
        refine ⟨d, q, fun _ => a * d, hd1, by nlinarith, by simp [D, mem_closedBall, hq],
          div_mul_cancel₀ _ (pow_ne_zero _ hd0), analyticOnNhd_const, rfl, ?_⟩
        intro w hw h1
        have hwq : w ^ 2 = q := h1.resolve_right (by linarith)
        have htw : t = (d : ℂ) ^ 2 * w ^ 2 := by rw [hwq, mul_div_cancel₀ _ (pow_ne_zero _ hd0)]
        have hw1 : conj w * w = 1 := by simp [Complex.conj_mul', hw]
        let z := (2 * d / (1 + (d : ℂ) ^ 2)) * w
        have hz : ‖z‖ ≤ 1 := by
          have h1 : 0 < 1 + d ^ 2 := by positivity
          rw [show z = (↑(2 * d / (1 + d ^ 2) : ℝ) : ℂ) * w by simp [z], norm_mul, hw,
            mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          exact (div_le_one h1).mpr (by nlinarith [sq_nonneg (d - 1)])
        convert ellipse z hz using 2
        simp only [z, htw, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, map_add,
          map_one, map_pow]
        have hp : 1 + (d : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (show 1 + d ^ 2 ≠ 0 by positivity)
        field_simp
        ring_nf
        grind
    obtain ⟨d, q, f, hd, hd1, hq, hqt, hf, hfq, hb⟩ := disk
    specialize expand u v hu hv huv
    let M := sSup ((fun z => ‖p.eval z‖) '' numericalRange T)
    have hM : 0 ≤ M := Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ norm_nonneg _
    have hmax (z : ℂ) (hz : z ∈ numericalRange T) : ‖p.eval z‖ ≤ M := by
      have hc : IsCompact (numericalRange T) := by
        have h : numericalRange T = (fun x => ⟪x, T x⟫) '' sphere (0 : E) 1 := by
          ext w
          simp [numericalRange]
        rw [h]
        exact (isCompact_sphere _ _).image (by fun_prop)
      exact le_csSup (hc.image (show Continuous fun z => ‖p.eval z‖ by fun_prop)).bddAbove
        ⟨z, hz, rfl⟩
    have hd0 : 0 < d := by linarith
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    let α := ⟪u, x⟫
    let β := ⟪v, x⟫
    have hx : α • u + β • v = x := expand x
    -- Track the coordinates of r(T)x at q and the scalar evaluations at w².
    have rep (r : ℂ[X]) : ∃ A B : ℂ → ℂ, AnalyticOnNhd ℂ A D ∧ AnalyticOnNhd ℂ B D ∧
        aeval T r x = A q • u + B q • v ∧
        ∀ w : ℂ, B (w ^ 2) + w * d * A (w ^ 2) =
          r.eval (c + f (w ^ 2) * w) * (β + w * d * α) := by
      induction r using Polynomial.induction_on with
      | C k =>
        refine ⟨fun _ => k * α, fun _ => k * β, analyticOnNhd_const, analyticOnNhd_const, ?_, ?_⟩
        · rw [aeval_C, Algebra.algebraMap_eq_smul_one]
          change k • x = _
          rw [← hx, smul_add, smul_smul, smul_smul]
        · intro w
          rw [eval_C]
          ring
      | add r s hr hs =>
        obtain ⟨A, B, ha, hb', he, hw⟩ := hr
        obtain ⟨F, G, hf', hg, he', hw'⟩ := hs
        refine ⟨_, _, ha.add hf', hb'.add hg, ?_, ?_⟩
        · rw [map_add, add_apply, he, he', Pi.add_apply, Pi.add_apply, add_smul, add_smul]
          abel
        · intro w
          rw [eval_add, add_mul, ← hw, ← hw', Pi.add_apply, Pi.add_apply]
          ring
      | monomial n k ih =>
        obtain ⟨A, B, ha, hb', he, hw⟩ := ih
        refine ⟨fun z => c * A z + f z / d * B z, fun z => c * B z + f z * d * z * A z,
          (analyticOnNhd_const.mul ha).add ((hf.div analyticOnNhd_const fun _ _ => hd').mul hb'),
          (analyticOnNhd_const.mul hb').add
            (((hf.mul analyticOnNhd_const).mul analyticOnNhd_id).mul ha), ?_, ?_⟩
        · dsimp only
          rw [pow_succ' X n, ← mul_assoc, mul_comm (C k), mul_assoc, map_mul, aeval_X,
            mul_apply_eq_comp, he, map_add, map_smul, map_smul, hTu, hTv, hfq,
            mul_div_cancel_right₀ _ hd', show a * d * d * q = a * t by
              rw [← hqt]
              ring]
          module
        · intro w
          dsimp only
          rw [pow_succ' X n, ← mul_assoc, mul_comm (C k), mul_assoc X, eval_mul, eval_X,
            mul_assoc (c + _), ← hw]
          field_simp
          ring
    obtain ⟨A, B, ha, hb', he, hw⟩ := rep p
    let F := fun z => (d * A z : ℂ) • u + B z • v
    have hF : AnalyticOnNhd ℂ F D :=
      ((analyticOnNhd_const.mul ha).smul analyticOnNhd_const).add
        (hb'.smul analyticOnNhd_const)
    have hsq (z : ℂ) : ‖F z‖ ^ 2 = d ^ 2 * ‖A z‖ ^ 2 + ‖B z‖ ^ 2 := by
      unfold F
      rw [hn, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hx2 : ‖x‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := hx ▸ hn α β
    -- Combine evaluations at w and -w by the parallelogram law.
    have bound (z : ℂ) (hz : ‖z‖ = 1) (hzq : z = q ∨ ‖q‖ < 1) :
        ‖F z‖ ≤ M * ‖x‖ := by
      obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
      rw [norm_pow] at hz
      have hw1 : ‖w‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hz)
      have bnd (s : ℂ) (hs : ‖s‖ = 1) (hsw : s ^ 2 = w ^ 2) :
          ‖B (w ^ 2) + s * d * A (w ^ 2)‖ ^ 2 ≤ M ^ 2 * ‖β + s * d * α‖ ^ 2 := by
        rw [← hsw, hw, norm_mul, mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact (sq_le_sq₀ (norm_nonneg _) hM).mpr (hmax _ (hb s hs (hsw.symm ▸ hzq)))
      have b1 := bnd w hw1 rfl
      have b2 := bnd (-w) ((norm_neg _).trans hw1) (neg_sq _)
      simp only [neg_mul, ← sub_eq_add_neg] at b2
      have b3 := add_le_add b1 b2
      rw [← mul_add, parallelogram_law_with_norm ℂ, parallelogram_law_with_norm ℂ] at b3
      simp only [norm_mul, hw1, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at b3
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [hsq, mul_pow, hx2]
      have hda := mul_le_mul_of_nonneg_right (show d ^ 2 ≤ 1 by nlinarith) (sq_nonneg ‖α‖)
      linarith only [b3, mul_le_mul_of_nonneg_left hda (sq_nonneg M)]
    have hq1 : ‖q‖ ≤ 1 := by simpa [D, mem_closedBall] using hq
    -- Apply the maximum principle in the scaled coordinates, then undo the scaling.
    have b : ‖F q‖ ≤ M * ‖x‖ := by
      rcases hq1.eq_or_lt with h | h
      · exact bound q h (Or.inl rfl)
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        (hF.differentiableOn.diffContOnCl_ball subset_rfl) ?_ ?_
      · intro z hz
        rw [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right] at hz
        exact bound z hz (Or.inr h)
      · rw [closure_ball _ one_ne_zero]
        exact hq
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [he, hn, mul_assoc, mul_pow]
    have b' := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr b
    rw [hsq] at b'
    have hd2 : 1 ≤ 4 * d ^ 2 := by nlinarith
    linarith only [b', mul_le_mul_of_nonneg_right hd2 (sq_nonneg ‖A q‖), sq_nonneg ‖B q‖]

/-- The nilpotent shift `(x₀, x₁) ↦ (x₁, 0)` on `ℂ²`, i.e. the matrix `!![0, 1; 0, 0]`. -/
noncomputable def shift : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => EuclideanSpace.single 0 (x 1)
      map_add' := fun x y => by
        ext j
        by_cases hj : j = 0 <;> simp [hj]
      map_smul' := fun c x => by
        ext j
        simp [PiLp.single_apply] }

@[category API, AMS 15 47, simp]
lemma shift_apply (x : EuclideanSpace ℂ (Fin 2)) :
    shift x = EuclideanSpace.single 0 (x 1) := rfl

/-- Every element of the numerical range of the shift has absolute value at most `1 / 2`. -/
@[category API, AMS 15 47]
lemma norm_le_half_of_mem_numericalRange_shift {z : ℂ} (hz : z ∈ numericalRange shift) :
    ‖z‖ ≤ 1 / 2 := by
  obtain ⟨x, hx, rfl⟩ := hz
  have hinner : ⟪x, shift x⟫ = x 1 * (starRingEnd ℂ) (x 0) := by
    simp [PiLp.inner_apply, RCLike.inner_apply, PiLp.single_apply]
  have hnorm : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq x
    rw [hx] at h
    simpa [Fin.sum_univ_two] using h.symm
  rw [hinner]
  have : ‖x 1 * (starRingEnd ℂ) (x 0)‖ = ‖x 1‖ * ‖x 0‖ := by
    rw [norm_mul, RCLike.norm_conj]
  rw [this]
  nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)]

/--
**The constant $2$ is optimal.**

Any constant `C` for which $\|p(T)\| \le C \sup_{z \in W(T)} |p(z)|$ holds for all operators
and polynomials satisfies `2 ≤ C`. The witness is the nilpotent shift `T = !![0, 1; 0, 0]`
with `p = X`: its operator norm is `1` while its numerical range is the disc of radius `1 / 2`.
-/
@[category test, AMS 15 47]
theorem crouzeix_conjecture.variants.sharp (C : ℝ)
    (hC : ∀ (n : ℕ) (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (p : ℂ[X]),
      ‖aeval T p‖ ≤ C * sSup ((fun z => ‖p.eval z‖) '' numericalRange T)) :
    2 ≤ C := by
  set s : ℝ := sSup ((fun z => ‖z‖) '' numericalRange shift) with hs_def
  -- The numerical range of the shift lies in the disc of radius `1 / 2`.
  have hs_half : s ≤ 1 / 2 := by
    refine Real.sSup_le ?_ (by norm_num)
    rintro r ⟨z, hz, rfl⟩
    exact norm_le_half_of_mem_numericalRange_shift hz
  have hs_nonneg : 0 ≤ s :=
    Real.sSup_nonneg fun r hr => by
      obtain ⟨z, -, rfl⟩ := hr
      exact norm_nonneg z
  -- The operator norm of the shift is at least `1`.
  have h_norm : (1 : ℝ) ≤ ‖aeval shift (X : ℂ[X])‖ := by
    rw [aeval_X]
    have h := shift.le_opNorm (EuclideanSpace.single 1 (1 : ℂ))
    rw [shift_apply] at h
    simpa [PiLp.norm_single, PiLp.single_apply] using h
  -- Instantiate the hypothesis at the shift and `p = X`.
  have h_ineq := hC 2 shift X
  simp only [eval_X] at h_ineq
  rw [← hs_def] at h_ineq
  have h1 : (1 : ℝ) ≤ C * s := h_norm.trans h_ineq
  have hC_nonneg : 0 ≤ C := by
    by_contra h
    push Not at h
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hs_half hC_nonneg]

end CrouzeixConjecture
