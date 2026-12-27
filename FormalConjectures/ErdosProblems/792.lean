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
# Erdős Problem 792

*References:*
- [erdosproblems.com/792](https://www.erdosproblems.com/792)
- [Ben Green's Open Problem 1](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#section.1):
  a related question for sets of positive integers; see `Green1.green_1` in
  `FormalConjectures.GreensOpenProblems.«1»`.
- [AlKl90] Alon, N. and Kleitman, D. J., *Sum-free subsets*. A tribute to Paul Erdős (1990),
  13-26.
  [PDF](https://web.math.princeton.edu/~nalon/PDFS/Publications2/Sum-free%20subsets.pdf)
- [Be25b] Bedert, B., *Large sum-free subsets of sets of integers via $L^1$-estimates for
  trigonometric series*. [arXiv:2502.08624](https://arxiv.org/abs/2502.08624) (2025).
- [Bo97] Bourgain, Jean, *Estimates related to sumfree subsets of sets of integers*. Israel J.
  Math. 97 (1997), 71-92.
  [DOI](https://doi.org/10.1007/BF02774027)
- [EGM14] Eberhard, Sean and Green, Ben and Manners, Freddie, *Sets of integers with no large
  sum-free subset*. Ann. of Math. (2) 180 (2014), 621-652.
- [Er65] Erdős, P., *Extremal problems in number theory*. Proc. Sympos. Pure Math., Vol. VIII
  (1965), 181-189. [PDF](https://www.renyi.hu/~p_erdos/1965-02.pdf)
- [Er73] Erdős, P., *Problems and results on combinatorial number theory*. A survey of
  combinatorial theory (Proc. Internat. Sympos., Colorado State Univ., Fort Collins, Colo.,
  1971) (1973), 117-138. [PDF](https://www.renyi.hu/~p_erdos/1973-21.pdf)
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos792

/--
The largest size we can guarantee for a sum-free subset of any set of `n` integers.

Zero is allowed, as in the problem's wording. This gives `f 1 = 0`.
The same number can be used twice in a sum, so `a + a = c` is forbidden too.
-/
noncomputable def f (n : ℕ) : ℕ :=
  sSup {m : ℕ |
    ∀ A : Finset ℤ, A.card = n →
      ∃ B : Finset ℤ,
        B ⊆ A ∧ IsSumFree (B : Set ℤ) ∧ m ≤ B.card}

/-- The set `{0}` has no nonempty sum-free subset, so `f 1 = 0`. -/
@[category test, AMS 5 11]
theorem f_one : f 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold f
  apply csSup_le
  · -- The empty subset shows that zero is a valid guarantee.
    refine ⟨0, ?_⟩
    intro A _
    refine ⟨∅, ?_, ?_, ?_⟩
    · exact Finset.empty_subset A
    · simp [IsSumFree]
    · simp
  · -- Apply the guarantee to {0}, whose only sum-free subset is empty.
    intro m h_guarantee
    obtain ⟨B, h_subset, h_sum_free, h_size⟩ := h_guarantee {0} (by simp)
    have h_cases : B = ∅ ∨ B = {0} :=
      Finset.subset_singleton_iff.mp h_subset
    rcases h_cases with h_empty | h_zero
    · rw [h_empty] at h_size
      simpa using h_size
    · -- But {0} is not sum-free: 0 + 0 = 0.
      rw [h_zero] at h_sum_free
      simp [isSumFree_iff] at h_sum_free

/-- The set `{1, 2}` is not sum-free because `1 + 1 = 2`. -/
@[category test, AMS 5 11]
theorem not_isSumFree_one_two : ¬ IsSumFree ({1, 2} : Set ℤ) := by
  rw [isSumFree_iff]
  norm_num

/-- The set `{1, 3}` is sum-free, even when we use the same number twice. -/
@[category test, AMS 5 11]
theorem isSumFree_one_three : IsSumFree ({1, 3} : Set ℤ) := by
  rw [isSumFree_iff]
  norm_num

def erdos_792.answer : ℕ → ℝ := by
  sorry

/--
Let $f(n)$ be maximal such that in any $A\subset \mathbb{Z}$ with $\lvert A\rvert=n$ there exists
some sum-free subset $B\subseteq A$ with $\lvert B\rvert \geq f(n)$, so that there are no
solutions to
$$a+b=c$$
with $a,b,c\in B$, allowing $a=b$. Estimate $f(n)$.

Since $f(n) = n/3 + o(n)$ is known, we interpret "estimate" as
determining the order of magnitude of the excess $f(n) - n/3$.
-/
@[category research open, question value, AMS 5 11]
theorem erdos_792 :
    (fun n : ℕ => (f n : ℝ) - n / 3) =Θ[atTop] erdos_792.answer := by
  sorry

/--
Alon and Kleitman [AlKl90, Proposition 1.1] improved the lower bound to $(n+1)/3$.
Here we restrict to sets of $n \geq 3$ positive integers, to match Bourgain's bound below.
-/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000051"]
theorem erdos_792.variants.alon_kleitman (A : Finset ℤ)
    (h_positive : ∀ a ∈ A, 0 < a) (h_card : 3 ≤ A.card) :
    ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ A.card + 1 ≤ 3 * B.card := by
  sorry

/--
Bourgain [Bo97, Proposition 1.3] further improved the lower bound to $(n+2)/3$
for sets of $n \geq 3$ positive integers. The size restriction appears in the proof on p. 76;
the set $\{1,2\}$ shows why it cannot be omitted.
-/
@[category research solved, AMS 5 11]
theorem erdos_792.variants.bourgain (A : Finset ℤ)
    (h_positive : ∀ a ∈ A, 0 < a) (h_card : 3 ≤ A.card) :
    ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ A.card + 2 ≤ 3 * B.card := by
  -- Pull back the sum-free interval [1, 2) modulo 3.
  let hit (x : ℚ) (a : ℤ) : ℕ := if ⌊a * x⌋ % 3 = 1 then 1 else 0
  let S (B : Finset ℤ) (x : ℚ) := ∑ a ∈ B, hit x a
  suffices ∃ x, A.card + 2 ≤ 3 * S A x by
    obtain ⟨x, hx⟩ := this
    refine ⟨A.filter (fun a => ⌊a * x⌋ % 3 = 1), Finset.filter_subset _ _, ?_, ?_⟩
    · rw [isSumFree_iff]
      simp only [Finset.mem_coe, Finset.mem_filter, Int.cast_add, add_mul]
      rintro a ⟨-, ha⟩ b ⟨-, hb⟩ ⟨-, hab⟩
      have := Int.le_floor_add (a * x) (b * x)
      have := Int.le_floor_add_floor (a * x) (b * x)
      omega
    · simpa [S, hit, ← Finset.sum_filter] using hx
  have one (a : ℤ) (x : ℚ) (h : 1 ≤ a * x) (h' : a * x < 2) : hit x a = 1 := by
    have hf : ⌊a * x⌋ = 1 := by
      rw [Int.floor_eq_iff, Int.cast_one]
      exact ⟨h, by linarith⟩
    simp [hit, hf]
  obtain ⟨N, hN⟩ := exists_nat_gt (A.max' (Finset.card_pos.mp (by omega)))
  have bound : ∀ a ∈ A, a < (N : ℤ) := fun a ha => (A.le_max' a ha).trans_lt hN
  clear hN
  induction N generalizing A with
  | zero =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    exact False.elim ((h_positive a ha).asymm (by simpa using bound a ha))
  | succ N ih =>
    by_contra! bad
    let D := A.filter (fun a => 3 ∣ a)
    -- Each element outside D contributes exactly once across the three shifts.
    have shift (x : ℚ) :
        S A x + S A (x + 1) + S A (x - 1) + D.card = A.card + 3 * S D x := by
      simp only [S, D, Finset.card_filter, Finset.sum_filter, Finset.mul_sum]
      have card : A.card = ∑ _a ∈ A, (1 : ℕ) := by simp
      rw [card]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hit, mul_add, mul_sub, mul_one, Int.floor_add_intCast, Int.floor_sub_intCast]
      split_ifs
      all_goals omega
    have small (x : ℚ) : 3 * S D x ≤ D.card + 1 := by
      have := shift x
      have := bad x
      have := bad (x + 1)
      have := bad (x - 1)
      omega
    -- If D had at least three elements, dividing it by 3 would contradict induction.
    have few : D.card < 3 := by
      by_contra! hd
      let E := D.image (fun a => a / 3)
      have inj : Set.InjOn (fun a => a / 3) (D : Set ℤ) := by
        intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp at h
        omega
      have he : E.card = D.card := Finset.card_image_of_injOn inj
      obtain ⟨x, hx⟩ := ih E (by
        intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨ha, h3⟩ := Finset.mem_filter.mp ha
        have := h_positive a ha
        omega) (by omega) (by
        intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨ha, h3⟩ := Finset.mem_filter.mp ha
        have := bound a ha
        have := h_positive a ha
        omega)
      have eq : S E x = S D (x / 3) := by
        unfold S E
        rw [Finset.sum_image inj]
        refine Finset.sum_congr rfl fun a ha => ?_
        have h3 := (Finset.mem_filter.mp ha).2
        have hc : ((a / 3 : ℤ) : ℚ) * 3 = a := by
          exact_mod_cast Int.ediv_mul_cancel h3
        simp only [hit, show ((a / 3 : ℤ) : ℚ) * x = a * (x / 3) by
          rw [← hc]
          ring]
      have := small (x / 3)
      omega
    -- Selecting any multiple of 3 forces equality at all three shifts.
    have sat (x : ℚ) (hx : 0 < S D x) : D.card = 2 ∧ 3 * S A x = A.card + 1 := by
      have := shift x
      have := bad x
      have := bad (x + 1)
      have := bad (x - 1)
      omega
    have witness (a : ℤ) (ha : a ∈ D) (x : ℚ) (hx : hit x a = 1) : 0 < S D x :=
      Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨a, ha, by omega⟩
    have atZero : S A 0 = 0 := by simp [S, hit]
    have two : D.card = 2 := by
      have h := shift 0
      have := bad (0 + 1)
      have := bad (0 - 1)
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
      have ha' : (0 : ℚ) < a := by
        exact_mod_cast h_positive a (Finset.mem_filter.mp ha).1
      have eq : (a : ℚ) * (1 / a) = 1 := by field_simp
      exact (sat _ (witness a ha _ (one _ _ eq.ge (by linarith)))).1
    obtain ⟨a, b, hab, hd⟩ : ∃ a b : ℤ, a < b ∧ D = {a, b} := by
      obtain ⟨a, b, h, hd⟩ := Finset.card_eq_two.mp two
      rcases h.lt_or_gt with h | h
      · exact ⟨a, b, h, hd⟩
      · exact ⟨b, a, h, hd.trans (Finset.pair_comm a b)⟩
    have ha : a ∈ D := hd.symm ▸ Finset.mem_insert_self _ _
    have hb : b ∈ D := by simp [hd]
    have ap : (0 : ℚ) < a := by exact_mod_cast h_positive a (Finset.mem_filter.mp ha).1
    have ab : (a : ℚ) < b := by exact_mod_cast hab
    have bp := ap.trans ab
    have noPair (x : ℚ) (ha' : hit x a = 1) (hb' : hit x b = 1) : False := by
      have h := small x
      simp [S, hd, hab.ne, ha', hb'] at h
    -- Unless b = 2a, the two elements of D can be selected together.
    have double : (b : ℚ) = 2 * a := by
      rcases lt_trichotomy (b : ℚ) (2 * a) with h | h | h
      · exfalso
        apply noPair (1 / a)
        · apply one
          all_goals field_simp
          all_goals linarith
        · apply one
          all_goals field_simp
          all_goals linarith
      · exact h
      let j := ⌊((b : ℚ) / a + 1) / 3⌋
      have hj : (j : ℚ) ≤ ((b : ℚ) / a + 1) / 3 := Int.floor_le _
      have hj' : ((b : ℚ) / a + 1) / 3 < j + 1 := Int.lt_floor_add_one _
      field_simp at hj hj'
      let x := max (1 / (a : ℚ)) ((3 * j + 1) / (b : ℚ))
      exfalso
      apply noPair x
      · apply one
        · rw [← div_le_iff₀' ap]
          exact le_max_left _ _
        · rw [← lt_div_iff₀' ap, max_lt_iff, div_lt_div_iff₀ ap ap, div_lt_div_iff₀ bp ap]
          constructor
          all_goals linarith
      · have hf : ⌊b * x⌋ = 3 * j + 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          rw [← div_le_iff₀' bp, ← lt_div_iff₀' bp]
          refine ⟨le_max_right _ _, max_lt ?_ ?_⟩
          · rw [div_lt_div_iff₀ ap bp]
            linarith
          · exact (div_lt_div_iff_of_pos_right bp).mpr (by linarith)
        simp only [hit, hf]
        split
        · rfl
        · omega
    let m := A.max' (Finset.card_pos.mp (by omega))
    have hm : m ∈ A := A.max'_mem _
    have mp : (0 : ℚ) < m := by exact_mod_cast h_positive m hm
    -- At x = 1 / m only the maximum is selected, so it cannot belong to D.
    have bm : (b : ℚ) < m := by
      by_contra! h
      have e : (b : ℚ) * (1 / b) = 1 := by field_simp
      have eq := (sat _ (witness b hb _ (one _ _ e.ge (by linarith)))).2
      have mb : m = b := by
        have h' : m ≤ b := by exact_mod_cast h
        exact le_antisymm h' (A.le_max' _ (Finset.mem_filter.mp hb).1)
      have low : S A (1 / b) ≤ 1 := by
        unfold S
        rw [← Finset.sum_erase_add _ _ (Finset.mem_filter.mp hb).1, Finset.sum_eq_zero]
        · rw [one b _ e.ge (by linarith)]
        intro c hc
        obtain ⟨hne, hc⟩ := Finset.mem_erase.mp hc
        have cp : (0 : ℚ) < c := by exact_mod_cast h_positive c hc
        have cb : (c : ℚ) < b := by
          exact_mod_cast lt_of_le_of_ne ((A.le_max' c hc).trans_eq mb) hne
        have h0 : ⌊c * (1 / (b : ℚ))⌋ = 0 := by
          rw [Int.floor_eq_iff, Int.cast_zero]
          constructor
          · positivity
          · field_simp
            linarith
        simp only [hit, h0]
        decide
      omega
    have nd : ¬ (3 : ℤ) ∣ m := by
      intro h
      have hmem : m ∈ D := Finset.mem_filter.mpr ⟨hm, h⟩
      rw [hd, Finset.mem_insert, Finset.mem_singleton] at hmem
      have : b < m := by exact_mod_cast bm
      omega
    -- Choose a power p of 3 with 1 < b * p / m < 3. Only m gives an integral product.
    obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div bp).mpr bm.le)
      (show (1 : ℚ) < 3 by norm_num)
    let p : ℤ := 3 ^ (k + 1)
    let x : ℚ := p / (m : ℚ)
    have sym (c : ℤ) (hc : c ∈ A) (hne : c ≠ m) :
        (c : ℚ) * x ∉ Set.range Int.cast := by
      rintro ⟨z, hz⟩
      unfold x at hz
      rw [← mul_div_assoc, eq_div_iff mp.ne'] at hz
      have dv : m ∣ c * p := by
        refine ⟨z, ?_⟩
        rw [mul_comm m]
        exact_mod_cast hz.symm
      have prime : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      have cop : IsCoprime m p := (prime.coprime_iff_not_dvd.mpr nd).symm.pow_right
      exact hne (le_antisymm (A.le_max' _ hc)
        (Int.le_of_dvd (h_positive c hc) (cop.dvd_of_dvd_mul_right dv)))
    have big : 1 < b * x := by
      dsimp [x, p]
      push_cast
      rw [← mul_div_assoc, lt_div_iff₀ mp]
      rw [div_lt_iff₀ bp] at hk'
      linarith
    have top : b * x < 3 := by
      have hle : b * x ≤ 3 := by
        dsimp [x, p]
        push_cast
        rw [← mul_div_assoc, div_le_iff₀ mp, pow_succ]
        rw [le_div_iff₀ bp] at hk
        linarith
      exact hle.lt_of_ne fun e => sym b (Finset.mem_filter.mp hb).1
        (by exact_mod_cast bm.ne) ⟨3, by norm_num [e]⟩
    -- Negating y preserves every selection except m, yet both counts must be maximal.
    let y := x + 1
    have flip (c : ℤ) (hc : c ∈ A) (hne : c ≠ m) : hit (-y) c = hit y c := by
      have hh := (Int.ceil_eq_floor_add_one_iff_notMem _).mpr (sym c hc hne)
      simp only [hit, y, mul_neg, mul_add, mul_one, Int.floor_neg, Int.ceil_add_intCast,
        Int.floor_add_intCast, hh]
      split_ifs
      all_goals omega
    obtain ⟨c, hc, hc'⟩ : ∃ c ∈ D, hit x c = 1 := by
      by_cases h : b * x < 2
      · exact ⟨b, hb, one _ _ big.le h⟩
      · rw [double] at h top
        exact ⟨a, ha, one _ _ (by linarith) (by linarith)⟩
    have cm : c ≠ m := fun h => nd (h ▸ (Finset.mem_filter.mp hc).2)
    have hy : hit y c = 1 := by
      have h3 := (Finset.mem_filter.mp hc).2
      simp only [hit, y, mul_add, mul_one, Int.floor_add_intCast] at hc' ⊢
      split_ifs at hc' ⊢
      all_goals omega
    have hplus := (sat y (witness c hc _ hy)).2
    have hminus := (sat (-y) (witness c hc _
      ((flip c (Finset.mem_filter.mp hc).1 cm).trans hy))).2
    have eq : S A (-y) = S A y := by omega
    unfold S at eq
    rw [← Finset.sum_erase_add _ _ hm, ← Finset.sum_erase_add A (hit y) hm] at eq
    have same : ∑ c ∈ A.erase m, hit (-y) c = ∑ c ∈ A.erase m, hit y c := by
      refine Finset.sum_congr rfl fun c hc => ?_
      exact flip c (Finset.mem_erase.mp hc).2 (Finset.mem_erase.mp hc).1
    rw [same, Nat.add_left_cancel_iff] at eq
    have my : (m : ℚ) * y = ((p + m : ℤ) : ℚ) := by
      dsimp [y, x]
      push_cast
      field_simp
    have divp : 3 ∣ p := dvd_pow_self _ (by omega)
    simp only [hit, mul_neg, my, ← Int.cast_neg, Int.floor_intCast] at eq
    split_ifs at eq
    all_goals omega

/-- Bourgain's bound [Bo97] implies Alon and Kleitman's bound [AlKl90] on this domain. -/
@[category test, AMS 5 11]
theorem erdos_792.variants.bourgain_implies_alon_kleitman :
    type_of% erdos_792.variants.bourgain →
    type_of% erdos_792.variants.alon_kleitman := by
  intro h A h_positive h_card
  obtain ⟨B, h_subset, h_sum_free, h_size⟩ := h A h_positive h_card
  refine ⟨B, h_subset, h_sum_free, ?_⟩
  omega

end Erdos792
