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
# Open Quantum Problem 18: Qubit bi-negativity

**Problem:** Prove that $\lvert \sigma^{T_2} \rvert^{T_2} \succeq 0$ for every two-qubit state
$\sigma$. Here $T_2$ is the partial transpose on the second qubit and $\lvert X \rvert$ is the
operator absolute value. The operator $\lvert \sigma^{T_2} \rvert^{T_2}$ is the *bi-negativity* of
$\sigma$.

Audenaert, De Moor, Vollbrecht and Werner [ADVW02] introduced the problem. Ishizaka [Is04] solved
it: the bi-negativity of every two-qubit state is positive semidefinite.

*References:*
- Open Quantum Problems, Problem 18: <https://oqp.iqoqi.oeaw.ac.at/qubit-bi-negativity>
- Formal Conjectures issue #3433:
  <https://github.com/google-deepmind/formal-conjectures/issues/3433>
- [ADVW02] K. Audenaert, B. De Moor, K. G. H. Vollbrecht and R. F. Werner,
  *Asymptotic relative entropy of entanglement for orthogonally invariant states*,
  Phys. Rev. A 66, 032310 (2002), [arXiv:quant-ph/0204143](https://arxiv.org/abs/quant-ph/0204143).
- [Is04] S. Ishizaka, *Binegativity and geometry of entangled states in two qubits*,
  Phys. Rev. A 69, 020301(R) (2004), [arXiv:quant-ph/0308056](https://arxiv.org/abs/quant-ph/0308056).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace OpenQuantumProblem18

variable {n m : Type*}

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose $X^{T_2}$ on the second factor, defined by
$(A \otimes B)^{T_2} = A \otimes B^\intercal$ on simple tensors and extended linearly. -/
def partialTranspose (X : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => X (i.1, j.2) (j.1, i.2)

/-- The partial transpose is an involution. -/
@[category test, AMS 15 81]
theorem partialTranspose_partialTranspose (X : Matrix (n × m) (n × m) ℂ) :
    partialTranspose (partialTranspose X) = X := by
  ext i j
  simp [partialTranspose]

/-- The partial transpose of a Hermitian matrix is Hermitian, so its absolute value is defined by
the functional calculus. -/
@[category test, AMS 15 81]
theorem IsHermitian.partialTranspose {X : Matrix (n × m) (n × m) ℂ} (hX : X.IsHermitian) :
    (partialTranspose X).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by
    simpa [OpenQuantumProblem18.partialTranspose] using hX.apply (i.1, j.2) (j.1, i.2)

/--
**Open Quantum Problem 18.** For every two-qubit state $\sigma$, the bi-negativity
$\lvert \sigma^{T_2} \rvert^{T_2}$ is positive semidefinite. This was proved by Ishizaka [Is04].

The absolute value $\lvert X \rvert$ of the Hermitian matrix $X = \sigma^{T_2}$ is given by the
functional calculus for $x \mapsto \lvert x \rvert$. It equals $\sqrt{X^\dagger X}$.
-/
@[category research solved, AMS 15 81]
theorem qubit_binegativity :
    ∀ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsDensityMatrix σ →
      (partialTranspose (cfc (fun x : ℝ => |x|) (partialTranspose σ))).PosSemidef := by
  intro σ hσ
  let I := Fin 2 × Fin 2
  let X := partialTranspose σ
  have h : X.IsHermitian := IsHermitian.partialTranspose hσ.1.isHermitian
  let v (i : I) := (h.eigenvectorBasis i).ofLp
  let e := h.eigenvalues
  let V := I → ℂ
  let D (p : V) := p (0,0)*p (1,1) - p (0,1)*p (1,0)
  have prod (p : V) (hp : D p = 0) : 0 ≤ star p ⬝ᵥ X *ᵥ p := by
    by_cases hz : p = 0
    · simp [hz]
    obtain ⟨⟨a,b⟩,hab⟩ := Function.ne_iff.mp hz
    let s (y : Fin 2) := p (a,y) / p (a,b)
    have hf : p = fun j => p (j.1,b) * s j.2 := by
      funext ⟨x,y⟩
      simp only [s,← mul_div_assoc,eq_div_iff hab]
      unfold D at hp
      fin_cases a,b,x,y
      all_goals first | rfl | exact mul_comm _ _ |
        linear_combination (norm := ring1!) hp | linear_combination (norm := ring1!) -hp
    rw [hf]
    convert hσ.1.dotProduct_mulVec_nonneg (fun i => p (i.1,b) * star (s i.2)) using 1
    simp [I,X,partialTranspose,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]
    ring
  have orth (i j : I) : star (v i) ⬝ᵥ v j = if i = j then 1 else 0 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, v] using
      orthonormal_iff_ite.mp h.eigenvectorBasis.orthonormal i j
  have eig : ∀ i, X *ᵥ v i = e i • v i := h.mulVec_eigenvectorBasis
  have spec (f : ℝ → ℝ) (a b : I) : h.cfc f a b = ∑ k, v k a * (f (e k) : ℂ) * star (v k b) := by
    rw [Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,Matrix.mul_apply]
    simp [Matrix.mul_diagonal,v,e,I]
  have hx : X = h.cfc id := h.spectral_theorem
  change (partialTranspose (cfc _ X)).PosSemidef
  have herm := IsHermitian.partialTranspose (Matrix.isHermitian_iff_isSelfAdjoint.mpr
    (cfc_predicate (fun x : ℝ => |x|) X))
  rw [h.cfc_eq] at herm ⊢
  by_cases hn : ∀ i, 0 ≤ e i
  · suffices h.cfc (fun x : ℝ => |x|) = X from this.symm ▸ hσ.1
    exact Eq.trans (Matrix.ext fun a b => by simp [spec,abs_of_nonneg (hn _)]) hx.symm
  obtain ⟨i,hi⟩ := (not_forall.mp hn).imp fun _ h0 => lt_of_not_ge h0
  let p := v i
  have di : D p ≠ 0 := fun hd => by
    simpa [p,eig,dotProduct_smul,orth,Complex.real_smul,hi.not_ge] using prod _ hd
  have unique (j : I) (hj : j ≠ i) : 0 ≤ e j := by
    let q := v j
    let b := p (0,0)*q (1,1) + q (0,0)*p (1,1) - p (0,1)*q (1,0) - q (0,1)*p (1,0)
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim (D p) b (D q)) zero_lt_two
    let t := (-b+s)/(2*D p)
    have ht := (quadratic_eq_zero_iff di (by rw [← hs, sq] : discrim (D p) b (D q) = s*s)
      t).mpr (Or.inl rfl)
    have hw := prod (t • p + q) (by
      unfold b D at ht
      simp only [D,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination ht)
    simp [p,q,Matrix.mulVec_add,Matrix.mulVec_smul,eig,dotProduct_add,add_dotProduct,
      dotProduct_smul,smul_dotProduct,orth,hj,hj.symm,Complex.real_smul] at hw
    rw [mul_left_comm, mul_comm (↑(e i) : ℂ)] at hw
    exact Complex.zero_le_real.mp (hw.trans (add_le_of_nonpos_left
      (mul_nonpos_of_nonneg_of_nonpos (mul_star_self_nonneg t) (by exact_mod_cast hi.le))))
  let l := -e i
  have corr : h.cfc (fun x : ℝ => |x|) = X + (2 * (l : ℂ)) • Matrix.vecMulVec p (star p) := by
    ext a b
    rw [spec,Matrix.add_apply,congrArg (fun M => M a b) hx,spec,← sub_eq_iff_eq_add',
      ← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [abs_of_neg hi,l,Matrix.vecMulVec,p]
      ring
    · exact fun j _ hj => by simp [abs_of_nonneg (unique j hj)]
  rw [corr] at herm ⊢
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨herm, fun z => ?_⟩
  let n (x : ℂ) := star x * x
  let t (A : V) := A (0,0) + A (1,1)
  let L (A : V) := n (t A) - star A ⬝ᵥ A
  let F (A : V) (x : I) : ℂ := A x*star (t A)-A (x.1,0)*star (A (x.2,0))-A (x.1,1)*star (A (x.2,1))
  let H : I → ℂ := fun (a,b) => p (a,0)*star (p (b,0)) + p (a,1)*star (p (b,1))
  let B : V := fun (a,b) => p (a,0)*star (z (b,1)) - p (a,1)*star (z (b,0))
  let U (w : V) : V := fun (a,b) => ![w (a,0)*p (1,0)+w (a,1)*p (1,1),
    -(w (a,0)*p (0,0)+w (a,1)*p (0,1))] b
  let G (C : V) := L B * t C - star (F B) ⬝ᵥ C - star (star (F B) ⬝ᵥ C)
  let R : V := fun (a,b) => B (a,0)*H (0,b)+B (a,1)*H (1,b)-H (a,0)*B (0,b)-H (a,1)*B (1,b)
  let Q := partialTranspose (Matrix.vecMulVec p (star p))
  have ht : t H = 1 := by
    simpa [t,H,p,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,I,mul_comm] using orth i i
  have key : G H + 2*n (D p)*(star z ⬝ᵥ Q *ᵥ z) = star R ⬝ᵥ R - 2*n (D p)*L B := by
    rw [← one_mul (G H), ← ht]
    simp [R,G,B,H,F,t,L,n,D,Q,partialTranspose,Matrix.vecMulVec,Matrix.mulVec,
      dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,I]
    ring
  obtain ⟨T,hT⟩ : ∃ T, σ = star T * T := by open MatrixOrder Matrix.Norms.L2Operator in
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hσ.1.nonneg
  let w (k : I) : V := fun x => star (T k x)
  have gram (x y : I) : σ x y = ∑ k, w k x * star (w k y) := by simp [hT,Matrix.mul_apply,w,I]
  have quad : star z ⬝ᵥ σ *ᵥ z = ∑ k, n (star z ⬝ᵥ w k) := by
    rw [hT, Matrix.star_eq_conjTranspose, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    simp [Matrix.mulVec, w, n, dotProduct, star_sum, mul_comm, I]
  have fs : ∑ k, F (U (w k)) = (l : ℂ) • H := by
    funext ⟨a,b⟩
    trans -((X *ᵥ p) (a,0)*star (p (b,0)) + (X *ᵥ p) (a,1)*star (p (b,1)))
    · simp only [Finset.sum_apply,X,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,
        partialTranspose,gram,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      fin_cases a,b
      all_goals simp [F,t,U]
      all_goals ring
    rw [show X *ᵥ p = e i • p from eig i]
    simp [H,l,Complex.real_smul,mul_add,mul_assoc,add_comm]
  have ls : ∑ k, L (U (w k)) = (l : ℂ) := by
    have ft (A : V) : L A = t (F A) := by
      simp [L,F,t,n,I,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]
      ring
    simp only [ft,t,Finset.sum_add_distrib,← Finset.sum_apply,fs,Pi.smul_apply,smul_eq_mul,
      ← mul_add,show H (0,0)+H (1,1) = 1 from ht,mul_one]
  have gs : ∑ k, G (F (U (w k))) = (l : ℂ) * G H := by
    simp only [G,t,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← star_sum,
      ← dotProduct_sum,← Finset.sum_apply,fs,Pi.smul_apply,dotProduct_smul,smul_eq_mul,star_mul,
      show star (l : ℂ) = (l : ℂ) from Complex.conj_ofReal l]
    ring
  have nn (x : ℂ) : 0 ≤ n x := star_mul_self_nonneg _
  have cancel (x y : ℂ) (hx : x ≠ 0) (hy : 0 ≤ n x * y) : 0 ≤ y := by
    have hp : 0 < n x := star_mul_self_pos_iff.mpr hx
    simpa only [inv_mul_cancel_left₀ hp.ne'] using mul_nonneg (RCLike.inv_pos.mpr hp).le hy
  have bound : 2 * n (D p) ≤ 1 := by
    rw [← sub_nonneg,← one_mul (1 : ℂ),← ht]
    convert dotProduct_star_self_nonneg H using 1
    simp [D,H,n,t,I,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]
    ring
  have lp : 0 ≤ (l : ℂ) := Complex.zero_le_real.mpr (neg_nonneg.mpr hi.le)
  have main : 2 * n (D p) * L B * (l : ℂ) ≤ ∑ k, n (star B ⬝ᵥ U (w k)) := by
    have him : 0 = (L B).im := by simp [L,← (nn (t B)).2,← (dotProduct_star_self_nonneg B).2]
    rcases le_or_gt (L B).re 0 with hneg | hpos
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg zero_le_two (nn _)) (show L B ≤ 0 from ⟨hneg,him.symm⟩)) lp).trans
        (Finset.sum_nonneg fun _ _ => nn _)
    have hb : 0 < L B := ⟨hpos,him⟩
    refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hb.le bound) lp).trans ?_
    rw [← ls, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => sub_nonneg.mp ?_
    let C := U (w k)
    apply cancel (t B) _ (fun hz => by
      simp [L,hz,n,not_lt_of_ge (dotProduct_star_self_nonneg B)] at hb)
    let E : V := fun (a,b) => t B*C (a,b) + t C*B (a,b) - if a = b then t B*t C else 0
    convert add_nonneg (mul_nonneg hb.le (dotProduct_star_self_nonneg E))
      (nn (t B*(star B ⬝ᵥ C) - L B*t C)) using 1
    simp [E,C,t,n,L,I,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]
    ring
  have swap (u : V) : n (D p)*n (star z ⬝ᵥ u) = n (star B ⬝ᵥ U u) + G (F (U u)) := by
    simp [G,F,t,n,L,B,D,U,I,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]
    ring
  change 0 ≤ star z ⬝ᵥ (σ + (2 * (l : ℂ)) • Q) *ᵥ z
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  apply cancel _ _ di
  simp only [mul_add,quad,Finset.mul_sum,swap,Finset.sum_add_distrib,gs]
  convert add_nonneg (sub_nonneg.mpr main) (mul_nonneg lp (dotProduct_star_self_nonneg R)) using 1
  linear_combination (l : ℂ) * key

end OpenQuantumProblem18
