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
public import FormalConjectures.ErdosProblems.«1129»

/-!
# Erdős Problem 1130

*References:*
- [erdosproblems.com/1130](https://www.erdosproblems.com/1130)
- [dBPi78] de Boor, C. and Pinkus, A., *Proof of the conjectures of Bernstein and Erdős
  concerning the optimal nodes for polynomial interpolation*. J. Approx. Theory 24 (1978),
  289-303.
- [Er47] Erdős, P., *Some remarks on polynomials*. Bull. Amer. Math. Soc. 53 (1947), 1169-1176.
  [PDF](https://www.renyi.hu/~p_erdos/1947-08.pdf)
- [Er61c] Erdős, P., *Problems and results on the theory of interpolation. II*. Acta Math.
  Acad. Sci. Hungar. 12 (1961), 235-244. [PDF](https://www.renyi.hu/~p_erdos/1961-20.pdf)
- [Er67] Erdős, P., *Problems and results on the convergence and divergence properties of the
  Lagrange interpolation polynomials and some extremal problems*. Mathematica (Cluj) (1967),
  65-73. [PDF](https://www.renyi.hu/~p_erdos/1967-20.pdf)
- [Ib16] Ibrahimoglu, B. A., *Lebesgue functions and Lebesgue constants in polynomial
  interpolation*. J. Inequal. Appl. (2016), Paper No. 93.
  [DOI](https://doi.org/10.1186/s13660-016-1030-3)
- [Ki77] Kilgore, T. A., *Optimization of the norm of the Lagrange interpolation operator*.
  Bull. Amer. Math. Soc. 83 (1977), 1069-1071.
- [Ki78] Kilgore, T. A., *A characterization of the Lagrange interpolating projection with
  minimal Tchebycheff norm*. J. Approx. Theory 24 (1978), 273-288.

The definitions (nodes, Lebesgue function, canonical node sets, equioscillation) are in
`FormalConjectures.ErdosProblems.«1129»`, the file of
[erdosproblems.com/1129](https://www.erdosproblems.com/1129).
-/

@[expose] public section

open Erdos1129

namespace Erdos1130

/-- $\Upsilon(x)=\min_{0\le i\le n}\max_{t\in[x_i,x_{i+1}]}L_x(t)$ with $x_0=-1$ and $x_{n+1}=1$:
the smallest of the $n+1$ local maxima `gapMax x i`, $0\le i\le n$. If $x_1=-1$ or $x_n=1$ then an
outer gap is a single point, where the Lebesgue function is $1$, and $\Upsilon(x)=1$. -/
noncomputable def upsilon {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ⨅ i : Fin (n + 1), gapMax x (i : ℕ)

/-- The smallest of the $n-1$ local maxima $\lambda_1,\dots,\lambda_{n-1}$ of the Lebesgue function
between consecutive nodes. For a canonical node set this is the smallest local maximum of the
Lebesgue function (the quantity $m_n(X)$ of [Ib16, Section 2.1 (c)]). It is meaningful for
$n\ge 2$. -/
noncomputable def minInteriorGapMax {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ⨅ i : Fin (n - 1), gapMax x ((i : ℕ) + 1)

/--
For $x_1,\ldots,x_n\in [-1,1]$ let
$$l_k(x)=\frac{\prod_{i\neq k}(x-x_i)}{\prod_{i\neq k}(x_k-x_i)},$$
which are such that $l_k(x_k)=1$ and $l_k(x_i)=0$ for $i\neq k$.

Let $x_0=-1$ and $x_{n+1}=1$ and
$$\Upsilon(x_1,\ldots,x_n)=\min_{0\leq i\leq n}\max_{x\in[x_i,x_{i+1}]}
\sum_k \lvert l_k(x)\rvert.$$
Is it true that
$$\Upsilon(x_1,\ldots,x_n)\ll \log n?$$

This is the first part, a question of Erdős [Er67, p. 66], who could prove only
$\Upsilon<\sqrt n$ [Er47, Theorem 2]. We read $\ll$ as: there is an absolute constant $C$ with
$\Upsilon(x_1,\ldots,x_n)\le C\log n$ for all $n\ge 2$ and all nodes
$-1\le x_1<\cdots<x_n\le 1$. The answer is yes: $\Upsilon(x)$ is at most the minimal Lebesgue
constant (`erdos_1130.variants.erdos_inequality`, from [Ki77], [Ki78] and [dBPi78]), and the
Chebyshev nodes show that this is $<\frac2\pi\log n+O(1)$ [Er61c, p. 236].
-/
@[category research solved, question, AMS 41]
theorem erdos_1130.parts.i :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : Fin n → ℝ), 2 ≤ n → IsNodeSet x →
      upsilon x ≤ C * Real.log n := by
  exact open Finset Polynomial Lagrange in ⟨8, by norm_num, fun n x hn hx ↦ by
    let w := nodalWeight univ x
    let b i := C (if w i < 0 then -1 else 1) * Lagrange.basis univ x i
    let g (s : Finset (Fin n)) := (∑ i ∈ s, b i) ^ 2
    let L (s : Finset (Fin n)) (t : ℝ) := ∑ i ∈ s, |(b i).eval t|
    have hi := hx.1.injective.injOn (s := (univ : Finset (Fin n)))
    have gd s : (g s).natDegree ≤ 2 * (n - 1) := by
      simp only [g, natDegree_pow]
      exact Nat.mul_le_mul_left _ (natDegree_sum_le_of_forall_le _ _ fun i h ↦
        (natDegree_C_mul_le ..).trans (by simp [natDegree_basis hi (mem_univ i)]))
    have gv s j : (g s).eval (x j) = if j ∈ s then 1 else 0 := by
      have h i : (b i).eval (x j) = if i = j then if w i < 0 then -1 else 1 else 0 := by
        by_cases e : i = j
        · simp [b, e, eval_basis_self hi (mem_univ j)]
        simp [b, e, eval_basis_of_ne e (mem_univ j)]
      simp only [g, eval_pow, eval_finsetSum, h, sum_ite_eq']
      split_ifs
      all_goals norm_num
    have gs s t (ht : ∀ i, t ≠ x i) (hs : (∀ i ∈ s, x i ≤ t) ∨ ∀ i ∈ s, t ≤ x i) :
        2 * L s t ≤ (g s).eval t + 1 := by
      have e : |∑ i ∈ s, (b i).eval t| = L s t := by
        have h i : (b i).eval t = (nodal univ x).eval t * |w i| * (t - x i)⁻¹ := by
          unfold b
          rw [eval_mul, eval_C, eval_basis_not_at_node (mem_univ i) (ht i)]
          change _ * (_ * (w i * _)) = _
          split
          · rw [abs_of_neg (by assumption)]
            ring
          rw [abs_of_nonneg (le_of_not_gt (by assumption))]
          ring
        unfold L
        simp_rw [h]
        simp only [mul_assoc ((nodal univ x).eval t), ← mul_sum, abs_mul ((nodal univ x).eval t)]
        congr 1
        rcases hs with hs | hs
        · have hp i (hi : i ∈ s) := mul_nonneg (abs_nonneg (w i))
            (inv_nonneg.mpr (sub_nonneg.mpr (hs i hi)))
          exact (abs_sum_of_nonneg hp).trans
            (sum_congr rfl fun i hi ↦ (abs_of_nonneg (hp i hi)).symm)
        have hp i (hi : i ∈ s) := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg (w i))
          (inv_nonpos.mpr (sub_nonpos.mpr (hs i hi)))
        rw [abs_of_nonpos (sum_nonpos hp), ← sum_neg_distrib]
        exact sum_congr rfl fun i hi ↦ (abs_of_nonpos (hp i hi)).symm
      unfold g
      rw [eval_pow, eval_finsetSum, ← e]
      nlinarith [sq_nonneg (|∑ i ∈ s, (b i).eval t| - 1), sq_abs (∑ i ∈ s, (b i).eval t)]
    have tree (m a : ℕ) (s : Finset (Fin n)) (hs : ∀ i ∈ s, a ≤ i.val ∧ i.val < a + 2 ^ m) :
        ∃ q : Polynomial ℝ, q.natDegree ≤ 2 * (n - 1) ∧
          (∀ j, q.eval (x j) = if j ∈ s then (m : ℝ) + 1 else 0) ∧
          ∀ t, (∀ i, t ≠ x i) → (g s).eval t ≤ q.eval t ∧
            2 * L s t ≤ q.eval t + m + 1 := by
      induction m generalizing a s with
      | zero =>
        refine ⟨g s, gd s, by simpa using gv s, fun t ht ↦ ⟨le_rfl, ?_⟩⟩
        simp only [Nat.cast_zero, add_zero]
        apply gs s t ht
        simp only [pow_zero] at hs
        grind [Fin.ext]
      | succ m ih =>
        let p (i : Fin n) := i.val < a + 2 ^ m
        have lt (i j : Fin n) (h : p i) (h' : ¬ p j) : x i < x j := hx.1 (by grind [Fin.lt_def])
        simp only [pow_succ] at hs
        obtain ⟨u, du, hu, eu⟩ := ih a (s.filter p) (by grind)
        obtain ⟨v, dv, hv, ev⟩ := ih (a + 2 ^ m) (s.filter (¬ p ·)) (by grind)
        refine ⟨g s + (u + v), natDegree_add_le_of_degree_le (gd s)
          (natDegree_add_le_of_degree_le du dv), fun j ↦ ?_, fun t ht ↦ ?_⟩
        · simp only [eval_add, gv, hu, hv, mem_filter, Nat.cast_succ]
          split_ifs
          all_goals grind
        have gu := (eu t ht).1
        have gv' := (ev t ht).1
        have gn (z) : 0 ≤ (g z).eval t := by simp only [g, eval_pow, sq_nonneg]
        have he : L (s.filter p) t + L (s.filter (¬ p ·)) t = L s t :=
          sum_filter_add_sum_filter_not ..
        simp only [eval_add, Nat.cast_succ, ← he]
        constructor
        · exact le_add_of_nonneg_right (add_nonneg ((gn _).trans gu) ((gn _).trans gv'))
        by_cases h : ∀ i ∈ s.filter p, x i ≤ t
        · linarith only [gs _ _ ht (Or.inl h), gu, (ev t ht).2, gn s]
        have h' : ∀ i ∈ s.filter (¬ p ·), t ≤ x i := by grind
        linarith only [gs _ _ ht (Or.inr h'), gv', (eu t ht).2, gn s]
    let m := Nat.log 2 n + 1
    obtain ⟨q, dq, hq, eq⟩ := tree m 0 univ fun i _ ↦
      ⟨by omega, by simpa [m] using i.isLt.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)⟩
    have hlog := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ n by exact_mod_cast hn)
    have hm : (m : ℝ) + 2 ≤ 8 * Real.log n := by
      have d := Real.natLog_le_logb n 2
      norm_num [Real.logb] at d
      rw [le_div_iff₀ (by linarith [Real.log_two_gt_d9])] at d
      simp only [m, Nat.cast_add, Nat.cast_one]
      nlinarith [Real.log_two_gt_d9]
    let r : Polynomial ℝ := q - C ((m : ℝ) + 2)
    have rx i : r.eval (x i) < 0 := by simp [r, hq]
    by_contra! h
    have peak (i : Fin (n + 1)) :
        ∃ t ∈ Set.Icc (extendedNodes x i) (extendedNodes x (i.val + 1)), 0 < r.eval t := by
      by_contra! z
      apply h.not_ge
      refine ciInf_le_of_le (Set.finite_range _).bddBelow i (Real.sSup_le ?_ (by linarith))
      rintro _ ⟨t, ht, rfl⟩
      have e : lebesgueFunction x t = L univ t := by
        unfold lebesgueFunction L
        refine sum_congr rfl fun j _ ↦ ?_
        simp only [b, eval_mul, eval_C]
        split
        all_goals simp
      rw [e]
      by_cases ht' : ∀ j, t ≠ x j
      · have := z t ht
        simp only [r, eval_sub, eval_C] at this
        linarith [(eq t ht').2]
      push Not at ht'
      obtain ⟨j, rfl⟩ := ht'
      rw [← e, lebesgueFunction, sum_eq_single j, eval_basis_self hi (mem_univ j), abs_one]
      · linarith
      · exact fun k hk hkj ↦ by simp [eval_basis_of_ne hkj (mem_univ j)]
      simp
    choose y hy py using peak
    have roots (i : Fin n) :
        ∃ a b, (y i.castSucc < a ∧ a < x i ∧ r.eval a = 0) ∧
          (x i < b ∧ b < y i.succ ∧ r.eval b = 0) := by
      have he : extendedNodes x (i.val + 1) = x i := by
        simp [extendedNodes, show i.val + 1 ≤ n from i.isLt]
      have hl := (hy i.castSucc).2
      have hr := (hy i.succ).1
      rw [Fin.val_castSucc, he] at hl
      rw [Fin.val_succ, he] at hr
      obtain ⟨a, ⟨ha, ha'⟩, ea⟩ :=
        intermediate_value_Ioo' hl r.continuousOn ⟨rx i, py _⟩
      obtain ⟨b, ⟨hb, hb'⟩, eb⟩ :=
        intermediate_value_Ioo hr r.continuousOn ⟨rx i, py _⟩
      exact ⟨a, b, ⟨ha, ha', ea⟩, hb, hb', eb⟩
    choose a b hab using roots
    have ys : StrictMono y :=
      Fin.strictMono_iff_lt_succ.mpr fun i ↦ by grind
    let f (p : Fin n × Bool) := if p.2 then b p.1 else a p.1
    have hlt (i j : Fin n) (hij : i < j) : b i < a j :=
      (hab i).2.2.1.trans_le (ys.monotone (show i.succ ≤ j.castSucc from hij)) |>.trans (hab j).1.1
    have inj : Function.Injective f := by
      rintro ⟨i, u⟩ ⟨j, v⟩
      rcases lt_trichotomy i j with h' | h' | h'
      all_goals simp [f]
      all_goals grind
    have nr : r ≠ 0 := fun h0 ↦ by simpa [h0] using py 0
    have hc : (univ.image f).card ≤ r.natDegree := by
      apply card_le_degree_of_subset_roots
      intro t ht
      obtain ⟨⟨i, u⟩, _, rfl⟩ := mem_image.mp (show t ∈ univ.image f from ht)
      apply (mem_roots nr).mpr
      simp [IsRoot, f]
      grind
    simp [card_image_of_injective _ inj] at hc
    have dr := natDegree_sub_le q (C ((m : ℝ) + 2))
    rw [natDegree_C, max_eq_left (Nat.zero_le _)] at dr
    change r.natDegree ≤ q.natDegree at dr
    omega⟩

/-- The set of all node sets that maximise $\Upsilon$. The cited sources describe the maximisers
only among canonical node sets, with $\Upsilon$ replaced (`erdos_1130.variants.canonical`), so it
is left as `sorry`. -/
def erdos_1130.parts.ii.answer (n : ℕ) : Set (Fin n → ℝ) := sorry

/--
For $x_1,\ldots,x_n\in [-1,1]$ let
$$l_k(x)=\frac{\prod_{i\neq k}(x-x_i)}{\prod_{i\neq k}(x_k-x_i)},$$
which are such that $l_k(x_k)=1$ and $l_k(x_i)=0$ for $i\neq k$.

Let $x_0=-1$ and $x_{n+1}=1$ and
$$\Upsilon(x_1,\ldots,x_n)=\min_{0\leq i\leq n}\max_{x\in[x_i,x_{i+1}]}
\sum_k \lvert l_k(x)\rvert.$$
Describe which choice of $x_i$ maximise $\Upsilon(x_1,\ldots,x_n)$.

This is the second part. Erdős [Er47, p. 1172], [Er67, p. 66] conjectured that the maximisers are
the node sets of [erdosproblems.com/1129](https://www.erdosproblems.com/1129), characterised by
equal local maxima. This was proved by Kilgore [Ki77], [Ki78] and by de Boor and Pinkus [dBPi78]
for canonical node sets, with the smallest local maximum between consecutive nodes in place of
$\Upsilon$ (see [Ib16, Section 3.7]); this is `erdos_1130.variants.canonical`.

Here, as in the question, $\Upsilon$ includes the two outer gaps and the maximisers range over
all node sets in $[-1,1]$. A maximiser is then not unique in general, and it need not have all
$n+1$ local maxima $\lambda_0,\ldots,\lambda_n$ equal: for $n=3$ the nodes $-s,0,s$ with
$0<s\le\frac{2\sqrt2}{3}$ all give $\Upsilon=\frac54$, the largest possible value, and for
$s=\frac12$ the four local maxima are $7,\frac54,\frac54,7$. The cited sources do not describe the
whole set of maximisers, so `erdos_1130.parts.ii.answer` is left as `sorry`.
-/
@[category research solved, question value, AMS 41]
theorem erdos_1130.parts.ii (n : ℕ) :
    {x : Fin n → ℝ | IsNodeSet x ∧ ∀ y : Fin n → ℝ, IsNodeSet y → upsilon y ≤ upsilon x} =
      erdos_1130.parts.ii.answer n := by
  sorry

/--
The theorem of Kilgore [Ki77], [Ki78] and de Boor and Pinkus [dBPi78] in the form of
[Ib16, Section 3.7]: among canonical node sets ($x_1=-1$, $x_n=1$), the ones at which the smallest
of the $n-1$ local maxima between consecutive nodes is largest are exactly the canonical node sets
whose local maxima between consecutive nodes are all equal, that is, the canonical minimisers of
$\Lambda$ (`Erdos1129.erdos_1129.variants.canonical`). For canonical nodes the two outer gaps are
single points and the literal $\Upsilon$ is $1$, which is why $\Upsilon$ is replaced by
`minInteriorGapMax` here.
-/
@[category research solved, AMS 41]
theorem erdos_1130.variants.canonical (n : ℕ) :
    {x : Fin n → ℝ | IsCanonical x ∧
      ∀ y : Fin n → ℝ, IsCanonical y → minInteriorGapMax y ≤ minInteriorGapMax x} =
        {x | IsCanonical x ∧ Equioscillates x} := by
  sorry

/--
The inequality conjectured by Erdős and proved by Kilgore [Ki77], [Ki78] and by de Boor and
Pinkus [dBPi78] (stated in
[Ib16, Section 3.7] as $m_n(X)\le \Lambda_n(X^*)$ for every node set $X$): the smallest local
maximum of the Lebesgue function of any node set is at most the minimal Lebesgue constant. Here
$y$ is a minimiser of $\Lambda$. For nodes that contain neither $-1$ nor $1$, $\Upsilon$ is this
smallest local maximum [Ib16, Section 2.1 (b), (c)]; otherwise $\Upsilon=1$.
-/
@[category research solved, AMS 41]
theorem erdos_1130.variants.erdos_inequality (n : ℕ) (x y : Fin n → ℝ)
    (hx : IsNodeSet x) (hy : IsMinimiser y) :
    upsilon x ≤ lebesgueConstant y := by
  sorry

/--
The same inequality for a canonical node set `x`, in the form of [Ib16, Section 3.7]: the smallest
of the local maxima between consecutive nodes is at most the minimal Lebesgue constant.
-/
@[category research solved, AMS 41]
theorem erdos_1130.variants.erdos_inequality_canonical (n : ℕ) (x y : Fin n → ℝ)
    (hx : IsCanonical x) (hy : IsMinimiser y) :
    minInteriorGapMax x ≤ lebesgueConstant y := by
  sorry

/--
It follows from `erdos_1130.variants.erdos_inequality` and the bound for Chebyshev nodes in
[Er61c, p. 236] that
$$\Upsilon(x_1,\ldots,x_n)\le\frac{2}{\pi}\log n+O(1).$$
-/
@[category research solved, AMS 41]
theorem erdos_1130.variants.log_bound :
    ∃ C : ℝ, ∀ (n : ℕ) (x : Fin n → ℝ), 1 ≤ n → IsNodeSet x →
      upsilon x ≤ 2 / Real.pi * Real.log n + C := by
  sorry

/--
Erdős [Er47, Theorem 2, pp. 1171-1172] proved that for nodes $x_1\le\cdots\le x_n$ in $[-1,1]$
there is an $i$ with $\max_{x\in[x_i,x_{i+1}]}\sum_k\lvert l_k(x)\rvert<\sqrt n$, that is,
$\Upsilon(x_1,\ldots,x_n)<\sqrt n$. The paper allows coinciding nodes (then it calls the claim
obvious); here the nodes are distinct. We take $n\ge 2$: for $n=1$ the sum is identically $1$.
-/
@[category research solved, AMS 41, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000049"]
theorem erdos_1130.variants.erdos_sqrt (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ)
    (hx : IsNodeSet x) :
    upsilon x < Real.sqrt n := by
  sorry

end Erdos1130
