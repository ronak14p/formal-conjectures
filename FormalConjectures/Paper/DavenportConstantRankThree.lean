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
# The Davenport Constant Conjecture for Rank-Three Finite Abelian Groups

For a finite additive abelian group $G$, the *Davenport constant* $\mathsf{D}(G)$ is the smallest
positive integer $d$ such that every sequence of length at least $d$ over $G$ contains a nonempty
subsequence whose terms sum to $0$.

Writing $G \cong \mathbb{Z}/n_1\mathbb{Z} \oplus \dots \oplus \mathbb{Z}/n_r\mathbb{Z}$ with
$1 < n_1 \mid n_2 \mid \dots \mid n_r$, the elementary lower bound
$$
  \mathsf{D}(G) \ge 1 + \sum_{i=1}^r (n_i - 1)
$$
always holds. Olson (1969) proved equality for all finite abelian $p$-groups and for all groups of
rank $r \le 2$. Geroldinger and Schneider (1992) showed that equality can fail for rank $r \ge 4$.
Whether equality holds for every finite abelian group of rank $3$ remains a central open conjecture
in zero-sum theory.

*References:*
- [Wikipedia: Davenport constant](https://en.wikipedia.org/wiki/Davenport_constant)
- [arXiv:2611.20197](https://arxiv.org/abs/2611.20197) *Integral zero-sum incidence identities and
  Davenport constants in rank three* (2026).
- J. E. Olson, *A combinatorial problem on finite Abelian groups, I*, J. Number Theory 1(1)
  (1969), 8–10. [doi:10.1016/0022-314X(69)90021-3](https://doi.org/10.1016/0022-314X(69)90021-3)
- J. E. Olson, *A combinatorial problem on finite Abelian groups, II*, J. Number Theory 1(2)
  (1969), 195–199. [doi:10.1016/0022-314X(69)90037-7](https://doi.org/10.1016/0022-314X(69)90037-7)
- A. Geroldinger and R. Schneider, *On Davenport's constant*, J. Combin. Theory Ser. A 61(1)
  (1992), 147–152.
  [doi:10.1016/0097-3165(92)90061-X](https://doi.org/10.1016/0097-3165(92)90061-X)
-/

@[expose] public section

namespace DavenportConstantRankThree

/-- A sequence `s : List G` contains a nonempty zero-sum subsequence. -/
def HasNonemptyZeroSumSublist {G : Type*} [AddCommGroup G] (s : List G) : Prop :=
  ∃ t : List G, t.Sublist s ∧ t ≠ [] ∧ t.sum = 0

/-- The Davenport constant $\mathsf{D}(G)$ of an additive abelian group $G$: the least natural
number $d$ such that every list over $G$ of length at least $d$ has a nonempty zero-sum sublist. -/
noncomputable def davenportConstant (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {d : ℕ | ∀ s : List G, d ≤ s.length → HasNonemptyZeroSumSublist s}

/--
**The Davenport Constant Conjecture for Rank-Three Finite Abelian Groups**.

For all positive integers $n_1, n_2, n_3 \ge 1$ with $n_1 \mid n_2$ and $n_2 \mid n_3$,
$$
  \mathsf{D}(\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z} \times \mathbb{Z}/n_3\mathbb{Z})
    = n_1 + n_2 + n_3 - 2.
$$
-/
@[category research open, AMS 11 20]
theorem davenport_constant_rank_three (n₁ n₂ n₃ : ℕ)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hn₃ : 1 ≤ n₃) (h12 : n₁ ∣ n₂) (h23 : n₂ ∣ n₃) :
    davenportConstant (ZMod n₁ × ZMod n₂ × ZMod n₃) = n₁ + n₂ + n₃ - 2 := by
  sorry

/--
**Olson's theorem for rank-three $p$-groups** (Olson 1969).

For every prime $p$ and exponents $a \le b \le c$,
$$
  \mathsf{D}(\mathbb{Z}/p^a\mathbb{Z} \times \mathbb{Z}/p^b\mathbb{Z} \times \mathbb{Z}/p^c\mathbb{Z})
    = p^a + p^b + p^c - 2.
$$
-/
@[category research solved, AMS 11 20]
theorem davenport_constant_rank_three.variants.prime_power (p a b c : ℕ)
    (hp : p.Prime) (hab : a ≤ b) (hbc : b ≤ c) :
    davenportConstant (ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c)) =
      p ^ a + p ^ b + p ^ c - 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let G := ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c)
  let R := AddMonoidAlgebra (ZMod p) G
  let X : G → R := fun g => AddMonoidAlgebra.single g 1
  let e : G := (1, 0, 0)
  let f : G := (0, 1, 0)
  let g : G := (0, 0, 1)
  let D : G → R := fun x => 1 - X x
  let P := fun s : List G => (s.map D).prod
  have ha := pow_pos hp.pos a
  have hb := ha.trans_le (Nat.pow_le_pow_right hp.pos hab)
  have hc := hb.trans_le (Nat.pow_le_pow_right hp.pos hbc)
  let : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    simp [R, AddMonoidAlgebra.natCast_def])
  have nilpotent (x : G) (n : ℕ) (h : p ^ n • x = 0) : D x ^ p ^ n = 0 := by
    unfold D X
    rw [sub_pow_char_pow (p := p), one_pow, AddMonoidAlgebra.single_pow,
      h, one_pow, ← AddMonoidAlgebra.one_def, sub_self]
  have generate (x : G) : x.1.val • e + x.2.1.val • f + x.2.2.val • g = x := by
    simp [G, e, f, g, nsmul_eq_mul]
  have Xadd (u v : G) : X (u + v) = X u * X v := by
    unfold X
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
  -- An element fixed by the three generators is fixed by every translation.
  have fixed (z : R) (x : G) (he : D e * z = 0) (hf : D f * z = 0)
      (hg : D g * z = 0) : D x * z = 0 := by
    have aux (y : G) (hy : D y * z = 0) (n : ℕ) : X (n • y) * z = z := by
      have hy' : X y * z = z := by simpa [D, sub_mul, sub_eq_zero, eq_comm] using hy
      induction n with
      | zero => simp [X, ← AddMonoidAlgebra.one_def]
      | succ n ih =>
        rw [succ_nsmul, Xadd, mul_assoc, hy', ih]
    have hx : X x = X (x.1.val • e) * (X (x.2.1.val • f) * X (x.2.2.val • g)) := by
      rw [← Xadd, ← Xadd, ← add_assoc, generate x]
    rw [show D x = 1 - X x from rfl, sub_mul, one_mul, hx, mul_assoc, mul_assoc,
      aux g hg, aux f hf, aux e he, sub_self]
  -- Each remaining factor uses up one unit of the total degree.
  have vanish (s : List G) (i j k : ℕ) (h : p ^ a + p ^ b + p ^ c ≤
      s.length + i + j + k + 2) : D e ^ i * D f ^ j * D g ^ k * P s = 0 := by
    induction s generalizing i j k with
    | nil =>
      simp only [List.length_nil] at h
      by_cases hi : p ^ a ≤ i
      · rw [pow_eq_zero_of_le hi (nilpotent e a (by simp [G, e, nsmul_eq_mul, -Nat.cast_pow]))]
        simp
      by_cases hj : p ^ b ≤ j
      · rw [pow_eq_zero_of_le hj (nilpotent f b (by simp [G, f, nsmul_eq_mul, -Nat.cast_pow]))]
        simp
      have hk : p ^ c ≤ k := by omega
      rw [pow_eq_zero_of_le hk (nilpotent g c (by simp [G, g, nsmul_eq_mul, -Nat.cast_pow]))]
      simp
    | cons x s ih =>
      simp only [List.length_cons] at h
      rw [show P (x :: s) = D x * P s from rfl, mul_left_comm]
      apply fixed
      · rw [← ih (i + 1) j k (by omega), pow_succ]
        ac_rfl
      · rw [← ih i (j + 1) k (by omega), pow_succ]
        ac_rfl
      · rw [← ih i j (k + 1) (by omega), pow_succ]
        ac_rfl
  -- In the absence of a nonempty sublist summing to y, only the empty sublist contributes.
  have coeff (s : List G) (y : G) (h : ∀ t : List G, t.Sublist s → t ≠ [] → t.sum ≠ y) :
      (P s).coeff y = (1 : R).coeff y := by
    induction s generalizing y with
    | nil => rfl
    | cons x s ih =>
      have h' (t : List G) (ht : t.Sublist s) : t.sum ≠ -x + y := by
        intro heq
        apply h (x :: t) (ht.cons_cons x) (by simp)
        simp [heq]
      have hne : (0 : G) ≠ -x + y := h' [] (List.nil_sublist _)
      rw [show P (x :: s) = (1 - X x) * P s from rfl, sub_mul, one_mul,
        AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ih y (fun t ht => h t (ht.cons x))]
      unfold X
      rw [AddMonoidAlgebra.coeff_single_mul_apply, ih _ (fun t ht _ => h' t ht),
        one_mul, sub_eq_self]
      exact Finsupp.single_eq_of_ne (b := (1 : ZMod p)) hne.symm
  have upper (s : List G) (hs : p ^ a + p ^ b + p ^ c - 2 ≤ s.length) :
      HasNonemptyZeroSumSublist s := by
    by_contra h
    have hz : P s = 0 := by simpa using vanish s 0 0 0 (by omega)
    have heq := coeff s 0 (fun t ht hn he => h ⟨t, ht, hn, he⟩)
    simp [hz] at heq
  refine le_antisymm (Nat.sInf_le upper) (le_csInf ⟨_, upper⟩ fun d hd => ?_)
  by_contra! h
  let s := List.replicate (p ^ a - 1) e ++ List.replicate (p ^ b - 1) f ++
    List.replicate (p ^ c - 1) g
  obtain ⟨t, ht, hn, hz⟩ := hd s (by
    simp only [s, List.length_append, List.length_replicate]
    omega)
  obtain ⟨u, v, rfl, hu, hv⟩ := List.sublist_append_iff.mp ht
  obtain ⟨w, r, rfl, hw, hr⟩ := List.sublist_append_iff.mp hu
  obtain ⟨i, hi, rfl⟩ := List.sublist_replicate_iff.mp hw
  obtain ⟨j, hj, rfl⟩ := List.sublist_replicate_iff.mp hr
  obtain ⟨k, hk, rfl⟩ := List.sublist_replicate_iff.mp hv
  simp [e, f, g, List.sum_replicate, nsmul_eq_mul, Prod.mk_eq_zero,
    ZMod.natCast_eq_zero_iff] at hz
  have hzero (m n : ℕ) (hm : 0 < m) (h : n ≤ m - 1) (hd : m ∣ n) : n = 0 := by
    by_contra! hn
    have := Nat.le_of_dvd (by omega : 0 < n) hd
    omega
  simp [hzero _ _ ha hi hz.1, hzero _ _ hb hj hz.2.1, hzero _ _ hc hk hz.2.2] at hn

/--
**Olson's theorem for rank-two finite abelian groups** (Olson 1969).

For all positive integers $n_1, n_2 \ge 1$ with $n_1 \mid n_2$,
$$
  \mathsf{D}(\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z}) = n_1 + n_2 - 1.
$$
-/
@[category research solved, AMS 11 20]
theorem davenport_constant_rank_three.variants.rank_two (n₁ n₂ : ℕ)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (h12 : n₁ ∣ n₂) :
    davenportConstant (ZMod n₁ × ZMod n₂) = n₁ + n₂ - 1 := by
  sorry

/-- The Davenport constant of the trivial group $\mathbb{Z}/1\mathbb{Z}^3$ is $1$. -/
@[category test, AMS 11 20]
theorem davenportConstant_trivial :
    davenportConstant (ZMod 1 × ZMod 1 × ZMod 1) = 1 := by
  rw [davenportConstant]
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le ?_
    intro s hs
    cases s with
    | nil => simp at hs
    | cons x xs =>
      refine ⟨[x], ?_, by simp, ?_⟩
      · exact List.Sublist.cons_cons x (List.nil_sublist xs)
      · simp [Subsingleton.elim x 0]
  · refine le_csInf ?_ ?_
    · refine ⟨1, fun s hs => ?_⟩
      cases s with
      | nil => simp at hs
      | cons x xs =>
        exact ⟨[x], List.Sublist.cons_cons x (List.nil_sublist xs), by simp,
          by simp [Subsingleton.elim x 0]⟩
    · intro d hd
      by_contra hlt
      have hd0 : d = 0 := by omega
      subst hd0
      obtain ⟨t, hsub, hne, _⟩ := hd [] (le_refl 0)
      exact hne (List.sublist_nil.mp hsub)

/-- For $\mathbb{Z}/2\mathbb{Z}$, the Davenport constant is $2$. -/
@[category test, AMS 11 20]
theorem davenportConstant_zmod_two :
    davenportConstant (ZMod 2) = 2 := by
  have h2 : ∀ s : List (ZMod 2), 2 ≤ s.length → HasNonemptyZeroSumSublist s := by
    intro s hs
    match s with
    | [] | [_] => simp at hs
    | a :: b :: rest =>
      fin_cases a <;> fin_cases b
      · exact ⟨[0], List.Sublist.cons_cons 0 (List.nil_sublist _), by simp, by simp⟩
      · exact ⟨[0], List.Sublist.cons_cons 0 (List.nil_sublist _), by simp, by simp⟩
      · exact ⟨[0], List.Sublist.cons 1 (List.Sublist.cons_cons 0 (List.nil_sublist _)), by simp,
          by simp⟩
      · exact ⟨[1, 1], List.Sublist.cons_cons 1 (List.Sublist.cons_cons 1 (List.nil_sublist _)),
          by simp, by decide⟩
  rw [davenportConstant]
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨2, h2⟩ fun d hd => ?_)
  by_contra hlt
  have h1 : d ≤ 1 := by omega
  obtain ⟨t, hsub, hne, hsum⟩ := hd [1] (by simpa using h1)
  have ht : t = [1] := by
    rcases List.sublist_cons_iff.mp hsub with h | ⟨t', rfl, h'⟩
    · exact absurd (List.sublist_nil.mp h) hne
    · rw [List.sublist_nil.mp h']
  subst ht
  simp at hsum

end DavenportConstantRankThree
