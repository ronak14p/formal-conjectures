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
# Erdős Problem 1039

*References:*
- [erdosproblems.com/1039](https://www.erdosproblems.com/1039)
- [EHP58] P. Erdős, F. Herzog and G. Piranian, *Metric properties of polynomials*,
  J. Analyse Math. 6 (1958), 125–148.
- [Po61] Ch. Pommerenke, *On metric properties of complex polynomials*, Michigan Math. J. 8
  (1961), 97–115.
- [KLR25] M. Krishnapur, E. Lundberg and K. Ramachandran, *On the area of polynomial
  lemniscates*, [arXiv:2503.18270](https://arxiv.org/abs/2503.18270) (2025).
-/

@[expose] public section

namespace Erdos1039

/-- The radius $\rho$ of the largest open disc contained in $\{w : \lvert\prod_i (w - z_i)\rvert < 1\}$.
-/
noncomputable def ρ {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ c : ℂ, Metric.ball c r ⊆ {w : ℂ | ‖∏ i, (w - z i)‖ < 1}}

/--
Let $f(z) = \prod_{i=1}^n (z - z_i) \in \mathbb{C}[z]$ with $\lvert z_i\rvert \le 1$ for all $i$.
Let $\rho(f)$ be the radius of the largest disc contained in $\{z : \lvert f(z)\rvert < 1\}$.
Is $\rho(f) \gg 1/n$?
-/
@[category research open, question, AMS 30]
theorem erdos_1039 : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) → c / n ≤ ρ z := by
  sorry

/-- Erdős, Herzog and Piranian [EHP58]: for $f(z) = z^n - 1$, $\rho(f) \le (\pi/2)/n$. Here the
$z_i$ are the $n$-th roots of unity. So $1/n$ would be the right order. -/
@[category research solved, AMS 30]
theorem erdos_1039.variants.roots_of_unity (n : ℕ) (hn : 1 ≤ n) :
    ρ (fun i : Fin n => Complex.exp (2 * Real.pi * Complex.I * i / n)) ≤ Real.pi / 2 / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have factor (w : ℂ) :
      (∏ i : Fin n, (w - Complex.exp (2 * Real.pi * Complex.I * i / n))) = w ^ n - 1 := by
    have h := X_pow_sub_C_eq_prod (Complex.isPrimitiveRoot_exp n (Nat.ne_of_gt hn)) hn (one_pow n)
    apply_fun Polynomial.eval w at h
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod, mul_one, ← Fin.prod_univ_eq_prod_range] at h
    rw [h]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Complex.exp_nat_mul]
    congr 2
    ring
  apply csSup_le
  · exact ⟨0, 0, by simp⟩
  rintro r ⟨c, hc⟩
  by_contra! hr
  have inside (w : ℂ) (hw : ‖w - c‖ < r) : ‖w ^ n - 1‖ < 1 := by
    rw [← factor]
    exact hc (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
  -- A radial step of length 1/n would already force the nth power outside the disc.
  have hcenter : ‖c‖ ≤ 1 := by
    by_contra! h
    have hc' : 0 < ‖c‖ := by linarith
    let t := 1 / (n : ℝ) / ‖c‖
    have ht : 0 < t := by unfold t; positivity
    have ht' : t * ‖c‖ = 1 / n := div_mul_cancel₀ _ hc'.ne'
    have hw := inside ((1 + t) • c) (by
      rw [add_smul, one_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht, ht']
      exact lt_trans ((div_lt_div_iff_of_pos_right hn').2 (by linarith [Real.pi_gt_three])) hr)
    have hnorm := norm_sub_norm_le (((1 + t) • c) ^ n) (1 : ℂ)
    rw [norm_pow, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), add_mul,
      one_mul, ht', norm_one] at hnorm
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / n by linarith [one_div_pos.mpr hn']) n
    rw [mul_one_div, div_self hn'.ne'] at hb
    linarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + 1 / n)
      (add_le_add_left h.le (1 / (n : ℝ))) n]
  -- The two rotations have opposite nth powers, both in the right half-plane.
  let θ := Real.pi / 2 / n
  have hθ : 0 < θ := by unfold θ; positivity
  have rotate (x : ℝ) (hx : |x| = θ) :
      0 < (c ^ n * Complex.exp (n * (Complex.I * x))).re := by
    have hw := inside (c * Complex.exp (Complex.I * x)) (by
      rw [← mul_sub_one, norm_mul]
      refine lt_of_le_of_lt (mul_le_mul hcenter Real.norm_exp_I_mul_ofReal_sub_one_le
        (norm_nonneg _) zero_le_one) ?_
      rwa [one_mul, Real.norm_eq_abs, hx])
    rw [norm_sub_rev, mul_pow, ← Complex.exp_nat_mul] at hw
    have h := lt_of_le_of_lt (Complex.re_le_norm _) hw
    rw [Complex.sub_re, Complex.one_re] at h
    linarith
  have hp := rotate θ (abs_of_pos hθ)
  have hm := rotate (-θ) (by rw [abs_neg, abs_of_pos hθ])
  have ha : (n : ℂ) * (Complex.I * θ) = Real.pi / 2 * Complex.I := by
    unfold θ
    push_cast
    field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hn)]
  rw [ha, Complex.exp_pi_div_two_mul_I] at hp
  rw [Complex.ofReal_neg, mul_neg, mul_neg, ha, ← neg_mul, ← neg_div,
    Complex.exp_neg_pi_div_two_mul_I, mul_neg, Complex.neg_re] at hm
  linarith

/-- Pommerenke [Po61]: $\rho(f) \ge \frac{1}{2en^2}$. -/
@[category research solved, AMS 30]
theorem erdos_1039.variants.pommerenke (n : ℕ) (hn : 1 ≤ n) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) : 1 / (2 * Real.exp 1 * n ^ 2) ≤ ρ z := by
  sorry

/-- Krishnapur, Lundberg and Ramachandran [KLR25]: $\rho(f) \gg \frac{1}{n\sqrt{\log n}}$. -/
@[category research solved, AMS 30]
theorem erdos_1039.variants.klr : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) → c / (n * Real.sqrt (Real.log n)) ≤ ρ z := by
  sorry

end Erdos1039
