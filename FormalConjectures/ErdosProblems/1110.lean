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
public import FormalConjectures.ErdosProblems.«246»

/-!
# Erdős Problem 1110

*References:*
- [erdosproblems.com/1110](https://www.erdosproblems.com/1110)
- [ErLe96] Erdős, P. and Lewin, Mordechai, *$d$-complete sequences of integers*. Math. Comp. 65
  (1996), 837--840.
- [Cr26] Cresswell, Ben with OpenAI Codex, *The density of sums of divisibility antichains*.
  [Diderot preprint](https://projectdiderot.com/papers/5ef2a6c6-85ae-4841-8e13-0d1aeac5a521) (2026).
- [Ap26] Apiros3, *Erdős Problem 1110* (2026). Lean formalisation,
  [github.com/Apiros3/erdos1110](https://github.com/Apiros3/erdos1110/tree/6d66854a3d940490c25a802b9aed54fe896ec8ec).
- [Ka26] Kamegai, Tadayoshi, *Pairwise coprime nonrepresentable integers for two coprime bases*.
  [Preprint](https://apiros3.github.io/Notes/publication/pairwise-coprime-nonrepresentable-integers.pdf) (2026).
- [YuCh22] Yu, Wang-Xing and Chen, Yong-Gao, *On a conjecture of Erdős and Lewin*. J. Number
  Theory 238 (2022), 763--778.
-/

@[expose] public section

namespace Erdos1110

open Filter Topology

/--
$n$ is representable with respect to $p$ and $q$ if it is the sum of a finite
divisibility antichain of terms of the form $p^kq^l$.
-/
def Representable (p q n : ℕ) : Prop :=
  ∃ s : Finset ℕ,
    (s : Set ℕ) ⊆ Erdos246.Gamma p q ∧
    IsAntichain (· ∣ ·) (s : Set ℕ) ∧
    s.sum id = n

/-- Natural density of the non-representable integers for coprime $p > q \geq 2$. -/
noncomputable def erdos_1110.parts.i.answer (p q : ℕ) : ℝ :=
  match p, q with
  | 3, 2 | 5, 2 | 5, 3 => 0
  | 7, 2 => 1 / 2
  | 9, 2 => 1 / 4
  | 4, 3 => 2 / 3
  | _, _ => 1

open scoped Classical in
/--
Let $p>q\geq 2$ be two coprime integers. We call $n$ representable if it is the sum of
integers of the form $p^kq^l$, none of which divide each other.

If $\{p,q\}\neq \{2,3\}$ then what can be said about the density of non-representable
numbers? Are there infinitely many coprime non-representable numbers?

For the first question of Erdős and Lewin [ErLe96, p. 840], Yu and Chen
[YuCh22, Theorem 1.1] proved that the density is one except possibly for five pairs.
The exact densities for those pairs are given in [Cr26].
-/
@[category research solved, question value, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000016&version=1"]
theorem erdos_1110.parts.i (p q : ℕ) (hpq : q < p) (hq : 2 ≤ q)
    (hc : Nat.Coprime p q) (hne : ¬(p = 3 ∧ q = 2)) :
    Tendsto (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n ↦ ¬Representable p q n).card : ℝ) / N)
      atTop (𝓝 (erdos_1110.parts.i.answer p q)) := by
  sorry

/--
For the second question, are there infinitely many pairwise coprime non-representable
integers for coprime $p>q\geq 2$ with $(p,q)\neq(3,2)$?

The answer is yes. Yu and Chen [YuCh22, Corollary 1.2] proved it for all pairs
except $(p, q) = (5, 2)$, $(9, 2)$ and $(5, 3)$. For these three pairs, take $c = 3$, $5$ and $2$
respectively. Then $p^a + c q^M$ is non-representable for all $a, M \geq 1$ with $p^a < q^M$ and
$c q^M < (p - 1) p^a$, and infinitely many of these numbers are pairwise coprime [Ap26].
Kamegai [Ka26, Theorem 1] gives a proof for these three pairs.
-/
@[category research solved, question, AMS 5 11]
theorem erdos_1110.parts.ii :
    ∀ (p q : ℕ), q < p → 2 ≤ q →
      Nat.Coprime p q → ¬(p = 3 ∧ q = 2) →
      ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧
        ∀ n ∈ A, ¬Representable p q n := by
  -- Approximate a ratio of powers from above using an irrational rotation.
  have closePowers (x y k : ℕ) (hx : 1 < x) (hy : 1 < y) (hc : x.Coprime y) (hk : 0 < k) :
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ y^b < x^a ∧ k*x^a < (k+1)*y^b := by
    have X := Real.log_pos (show (1:ℝ) < x by exact_mod_cast hx)
    have Y := Real.log_pos (show (1:ℝ) < y by exact_mod_cast hy)
    have irr : Irrational (Real.log x / Real.log y) := by
      rintro ⟨r, hr⟩
      rw [Rat.cast_def, div_eq_div_iff (by positivity) Y.ne'] at hr
      have hpos : (0:ℝ) < r.num := pos_of_mul_pos_left (hr.symm ▸
        (show (0:ℝ) < Real.log x * r.den by positivity)) Y.le
      have e : x^r.den = y^r.num.toNat := by
        suffices (x:ℝ)^r.den = (y:ℝ)^r.num.toNat by exact_mod_cast this
        apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
          (Set.mem_Ioi.mpr (by positivity))
        rw [Real.log_pow, Real.log_pow, show (r.num.toNat:ℝ) = r.num by
          exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ r.num by exact_mod_cast hpos.le)]
        exact (mul_comm _ _).trans hr.symm
      exact (Nat.one_lt_pow r.den_ne_zero hx).ne'
        ((hc.pow _ _).eq_one_of_dvd (dvd_of_eq e))
    let : Fact (0 < Real.log y) := ⟨Y⟩
    have hd := (denseRange_zsmul_iff_nsmul (G := AddCircle (Real.log y))).mp
      (AddCircle.denseRange_zsmul_coe_iff.mpr irr)
    let d := min (min (Real.log x) (Real.log y)) (Real.log (((k:ℝ)+1)/k))
    have dp : 0 < d := lt_min (lt_min X Y) (Real.log_pos (by
      rw [lt_div_iff₀ (by positivity)]
      linarith))
    obtain ⟨a, t, ht, ha⟩ := hd.exists_mem_open
      (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (Real.log y)) _
        (isOpen_Ioo (a := 0) (b := d))) ((Set.nonempty_Ioo.mpr dp).image _)
    obtain ⟨ht0, ht⟩ := Set.mem_Ioo.mp ht
    simp only [d, lt_min_iff] at ht
    have ap : 0 < a := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, zero_smul] at ha
      obtain ⟨n, en⟩ := (AddCircle.coe_eq_zero_of_pos_iff _ Y ht0).mp ha
      rw [nsmul_eq_mul] at en
      by_cases h : n = 0
      · simp [h, ht0.ne] at en
      · nlinarith [show (1:ℝ) ≤ n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h]
    have l := le_mul_of_one_le_left X.le (show (1:ℝ) ≤ a by exact_mod_cast ap)
    obtain ⟨b, hb⟩ := (AddCircle.coe_eq_zero_of_pos_iff _ Y
      (sub_pos.mpr (ht.1.1.trans_le l))).mp (by
        rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul, sub_eq_zero]
        exact ha.symm)
    rw [nsmul_eq_mul] at hb
    refine ⟨a,b,ap, Nat.pos_of_ne_zero fun e => ?_, ?_, ?_⟩
    · simp only [e, Nat.cast_zero, zero_mul] at hb
      linarith [ht.1.1]
    · suffices (y:ℝ)^b < (x:ℝ)^a by exact_mod_cast this
      rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      linarith
    · suffices (k:ℝ)*x^a < (k+1)*y^b by exact_mod_cast this
      rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      rw [Real.log_div (by positivity) (by positivity)] at ht
      linarith [ht.2]
  -- Remove the term of smallest q-exponent. It must fit inside the first summand.
  have obstacle (p q a b c : ℕ) (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
      (cp : 0 < c) (cl : c < p)
      (hn : p^a + c*q^b < p^(a+1)) (hm : p^a + c*q^b < p*q^(b+1))
      (avoid : ∀ j, c*q^b ≤ q^j → q^j ≤ p^a + c*q^b → False) :
      ¬ Representable p q (p^a + c*q^b) := by
    rintro ⟨s, hs, ht, he⟩
    choose! i j h using (show ∀ x ∈ s, ∃ i j : ℕ, x = p^i*q^j from fun _ hx => hs hx)
    have u (x) (hx : x ∈ s) : p ^ i x ∣ p ^ a := by
      have l := (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx).trans_eq he
      have w : p^i x ≤ x :=
        (Nat.le_mul_of_pos_right _ (by positivity : 0 < q^j x)).trans_eq (h x hx).symm
      exact pow_dvd_pow p (Nat.le_of_lt_succ
        ((pow_lt_pow_iff_right₀ hp).mp (w.trans_lt (l.trans_lt hn))))
    have key (t : Finset ℕ) (sub : t ⊆ s) (A : ℕ) (e : t.sum id = A + c*q^b)
        (d : ∀ x ∈ t, p ^ i x ∣ A) : False := by
      induction t using Finset.strongInductionOn generalizing A with
      | _ t ih =>
      obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image t j (Finset.nonempty_of_sum_ne_zero
        (f := id) (by
          rw [e]
          positivity))
      have xx := h x (sub hx)
      have l : x ≤ p^a + c*q^b := (Finset.single_le_sum (f := id)
        (fun _ _ => Nat.zero_le _) (sub hx)).trans_eq he
      have small (y) (hy : y ∈ t.erase x) : i y < i x ∧ j x < j y := by
        obtain ⟨ne, hy⟩ := Finset.mem_erase.mp hy
        have f := ht (sub hy) (sub hx) ne
        have g := ht (sub hx) (sub hy) ne.symm
        rw [xx, h y (sub hy)] at f g
        exact ⟨lt_of_not_ge fun w => g (mul_dvd_mul (pow_dvd_pow _ w) (pow_dvd_pow _ (hmin y hy))),
          (hmin y hy).lt_of_ne fun w => (le_total (i x) (i y)).elim
            (fun r => g (mul_dvd_mul (pow_dvd_pow _ r) (pow_dvd_pow _ w.le)))
            fun r => f (mul_dvd_mul (pow_dvd_pow _ r) (pow_dvd_pow _ w.ge))⟩
      have ip : 0 < i x := by
        by_contra! hi
        have z : t.erase x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy =>
          (Nat.not_lt_of_ge (show i x ≤ i y by omega)) (small y hy).1
        rw [← Finset.sum_erase_add _ _ hx, z, Finset.sum_empty, zero_add, id_eq] at e
        rw [show i x = 0 by omega, pow_zero, one_mul] at xx
        exact avoid (j x) (by omega) (by omega)
      have jb : j x ≤ b := by
        by_contra! hj
        exact hm.not_ge ((Nat.mul_le_mul (Nat.le_self_pow ip.ne' _) (Nat.pow_le_pow_right
          (by omega : q > 0) hj)).trans (xx ▸ l))
      have r : q^(j x+1) ∣ (t.erase x).sum id := Finset.dvd_sum fun y hy =>
        (pow_dvd_pow q (small y hy).2).trans
          (dvd_mul_left _ _ |>.trans (dvd_of_eq (h y (sub (Finset.mem_erase.mp hy).2)).symm))
      rw [← Finset.sum_erase_add _ _ hx, id_eq] at e
      have dv := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (pow_dvd_pow q jb) c)).mpr
        (e ▸ dvd_add ((pow_dvd_pow q (Nat.le_succ _)).trans r)
          ((dvd_mul_left _ _).trans (dvd_of_eq xx.symm)))
      have pos : 0 < A := by
        by_contra! ha
        rw [Nat.eq_zero_of_le_zero ha, zero_add] at e
        have jb' : j x < b := lt_of_not_ge fun le => by
          have := Nat.mul_le_mul (Nat.le_self_pow ip.ne' p)
            (Nat.pow_le_pow_right (by omega : 0 < q) le)
          have z := Nat.mul_lt_mul_of_pos_right cl (show 0 < q^b by positivity)
          omega
        have := (Nat.dvd_add_iff_right r).mpr
          (e ▸ dvd_mul_of_dvd_right (pow_dvd_pow q jb') c)
        have eq := this.trans (dvd_of_eq xx)
        rw [pow_succ, mul_comm (p^i x)] at eq
        exact hq.ne' (hc.symm.pow_right (i x) |>.eq_one_of_dvd
          (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < q^j x) eq))
      have xa := (xx ▸ (hc.pow (i x) (j x)).mul_dvd_of_dvd_of_dvd (d x hx) dv : x ∣ A)
      have := Nat.le_of_dvd pos xa
      exact ih _ (Finset.erase_ssubset hx) ((Finset.erase_subset _ _).trans sub) (A - x) (by
          change (∑ y ∈ t.erase x, id y) = _
          omega)
        fun y hy => Nat.dvd_sub (d y (Finset.mem_erase.mp hy).2)
          ((pow_dvd_pow p (small y hy).1.le).trans ((dvd_mul_right _ _).trans (dvd_of_eq xx.symm)))
    exact key s (by simp) _ he u
  let Good (p q : ℕ) := ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧
    ∀ n ∈ A, ¬Representable p q n

  -- Choose both exponents divisible by the totient of the product of previous terms.
  have buildGood (p q c : ℕ) (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
      (cp : 1 < c) (pc : p.Coprime c) (notpow : ∀ i : ℕ, q^i ≠ c)
      (casesC : c+1 = p ∨ c+2 = p ∧ ∃ r : ℕ, c+1 = q^r) : Good p q := by
    have cl : c < p := by omega
    let P (n : ℕ) := 1 < n ∧ p.Coprime n ∧ q.Coprime n ∧ ¬ Representable p q n
    suffices ∀ s : Finset ℕ, (∀ x ∈ s, P x) → ∃ y, P y ∧ ∀ x ∈ s, x.Coprime y by
      obtain ⟨f,h,g⟩ := exists_seq_of_forall_finset_exists' P Nat.Coprime this
      refine ⟨Set.range f, Set.infinite_range_of_injective ?_, ?_, ?_⟩
      · intro i j e
        by_contra ne
        have v : (f i).Coprime (f j) := g ne
        exact (h j).1.ne' ((Nat.coprime_self _).mp (e ▸ v : (f j).Coprime (f j)))
      · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
        exact g (ne ∘ congrArg f)
      · rintro _ ⟨i,rfl⟩
        exact (h i).2.2.2
    intro s hs
    let m := ∏ x ∈ s, x
    have pm : p.Coprime m := Nat.Coprime.prod_right fun i hi => (hs i hi).2.1
    have qm : q.Coprime m := Nat.Coprime.prod_right fun i hi => (hs i hi).2.2.1
    let M := Nat.totient m
    have hφ : 0 < M := Nat.totient_pos.mpr (show 0 < m from Finset.prod_pos fun i hi =>
      lt_trans zero_lt_one (hs i hi).1)
    have hp' : 1 < p^M := Nat.one_lt_pow hφ.ne' hp
    have hq' : 1 < q^M := Nat.one_lt_pow hφ.ne' hq
    have pq := hc.pow M M
    obtain ⟨a,b,ha,hb,l,u⟩ : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
        c*(q^M)^b < (p-1)*(p^M)^a ∧
        (p^M)^a + c*(q^M)^b < (if c+1=p then p+1 else c+1)*(q^M)^b := by
      rcases casesC with h | ⟨h,-⟩
      · obtain ⟨a,b,ha,hb,l,u⟩ := closePowers _ _ 1 hp' hq' pq zero_lt_one
        refine ⟨a,b,ha,hb,?_,?_⟩
        · rw [show p-1 = c by omega]
          exact Nat.mul_lt_mul_of_pos_left l (by omega)
        · rw [ite_eq_left h, show p+1=c+2 by omega]
          nlinarith
      · obtain ⟨b,a,hb,ha,l,u⟩ := closePowers _ _ c hq' hp' pq.symm (by omega)
        refine ⟨a,b,ha,hb,?_,?_⟩
        · rwa [show p-1 = c+1 by omega]
        · rw [ite_eq_right (show c+1 ≠ p by omega)]
          nlinarith
    rw [← pow_mul, ← pow_mul] at l u
    let A := M * a
    let B := M * b
    have a0 : 0 < A := Nat.mul_pos hφ ha
    have b0 : 0 < B := Nat.mul_pos hφ hb
    have v := Nat.one_lt_pow a0.ne' hp
    change c * q^B < (p-1) * p^A at l
    change p^A + c*q^B < (if c+1=p then p+1 else c+1)*q^B at u
    have upper := u.trans_le (Nat.mul_le_mul_right _ (show (if c+1=p then p+1 else c+1) ≤ p+1 by
        split
        all_goals omega))
    refine ⟨p^A + c*q^B, ⟨by omega, ?_, ?_, obstacle p q A B c hp hq hc (by omega) cl ?_ ?_ ?_⟩, ?_⟩
    · exact (Nat.coprime_add_iff_right (dvd_pow_self p a0.ne')).mpr (pc.mul_right (hc.pow_right _))
    · exact (Nat.coprime_add_iff_left (dvd_mul_of_dvd_right (dvd_pow_self q b0.ne') c)).mpr
        (hc.symm.pow_right _)
    · rw [pow_succ, mul_comm (p^A)]
      rw [Nat.sub_mul, one_mul] at l
      omega
    · rw [pow_succ]
      rw [mul_comm (q^B), ← mul_assoc]
      exact upper.trans_le (Nat.mul_le_mul_right _ (by nlinarith))
    · intro j lo hi
      have le : B ≤ j := (pow_le_pow_iff_right₀ hq).mp
        ((Nat.le_mul_of_pos_left _ (by omega : 0 < c)).trans lo)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
      rw [pow_add, mul_comm (q^B)] at lo hi
      have v1 := Nat.le_of_mul_le_mul_right lo (by positivity)
      have v2 := Nat.lt_of_mul_lt_mul_right (hi.trans_lt u)
      have ne : q^d ≠ p := fun e => hp.ne' ((hc.pow_right d).eq_one_of_dvd (dvd_of_eq e.symm))
      exact notpow d (by
        split at v2
        all_goals omega)
    · have cop : (1+c).Coprime m := by
        rw [add_comm]
        exact casesC.elim (fun h => h.symm ▸ pm) fun ⟨_,r,e⟩ => e.symm ▸ qm.pow_left r
      have w := ((Nat.ModEq.pow_totient pm).pow a).add
        (((Nat.ModEq.pow_totient qm).pow b).mul_left c)
      rw [← pow_mul, ← pow_mul, one_pow, one_pow, mul_one] at w
      have z : (p^A + c*q^B).Coprime m := w.gcd_eq.trans cop
      exact fun i hi => (Nat.coprime_prod_right_iff.mp z i hi).symm

  -- Swap the bases for q > 2. For q = 2, avoid a power of two as the coefficient.
  intro p q hpq hq hc hne
  have hp : 1 < p := by omega
  have ordinary (x y : ℕ) (hx : 2 < x) (hy : 1 < y) (h : x.Coprime y)
      (no : ∀ i : ℕ, y^i ≠ x-1) : Good x y :=
    buildGood x y (x-1) (by omega) hy h (by omega)
      ((Nat.coprime_self_sub_right (by omega)).mpr (by simp)) no (.inl (by omega))
  by_cases h : q = 2
  · subst q
    by_cases e : ∃ i : ℕ, 2^i = p-1
    · obtain ⟨i, hi⟩ := e
      refine buildGood p 2 (p-2) hp hq hc (by omega)
        ((Nat.coprime_self_sub_right (by omega)).mpr hc) ?_ (.inr ⟨by omega,i,by omega⟩)
      intro j hj
      have hpos : 0 < j := Nat.pos_of_ne_zero fun e => by
        rw [e, pow_zero] at hj
        omega
      have d := dvd_pow_self 2 hpos.ne'
      rw [hj] at d
      exact (by omega : 2 ≠ 1) (hc.symm.eq_one_of_dvd (by omega))
    · exact ordinary p 2 (by omega) hq hc (not_exists.mp e)
  · obtain ⟨A,ha,hb,hc'⟩ := ordinary q p (by omega) hp hc.symm (by
      rintro (_ | i)
      · simp only [pow_zero]
        omega
      · exact ne_of_gt (lt_of_lt_of_le (by omega : q-1 < p) (Nat.le_self_pow (by omega) p)))
    refine ⟨A,ha,hb,?_⟩
    rintro n hn ⟨s,hs,ht,he⟩
    apply hc' n hn
    refine ⟨s, ?_, ht, he⟩
    intro x hx
    obtain ⟨i,j,e⟩ := hs hx
    exact ⟨j,i,e.trans (mul_comm _ _)⟩

end Erdos1110
