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
# Erdős Problem 186

*References:*
- [erdosproblems.com/186](https://www.erdosproblems.com/186)
- [Bo89] Bosznay, Á. P., *On the lower estimation of nonaveraging sets*. Acta Math. Hungar.
  (1989), 155-157.
- [ErSa90] Erdős, P. and Sárközy, A., *On a problem of Straus*. Disorder in physical systems
  (1990), 55-66.
- [PhZa24] Pham, H. T. and Zakharov, D., *Sharp bound for the Erdős–Straus non-averaging set
  problem*. [arXiv:2410.14624](https://arxiv.org/abs/2410.14624) (2024).
-/

@[expose] public section

open Filter Topology

namespace Erdos186

/-- A finite set $A$ of natural numbers is *non-averaging* if no $a \in A$ is the arithmetic mean
of at least two other elements of $A$: there is no $S \subseteq A \setminus \{a\}$ with
$|S| \geq 2$ and $\sum_{x \in S} x = |S| \cdot a$. This agrees with [PhZa24] ("a nonempty subset of
$A$ not containing $a$"), since a single element other than $a$ never has mean $a$. -/
def NonAveraging (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ S ⊆ A.erase a, 2 ≤ S.card → (∑ x ∈ S, x) ≠ S.card * a

instance (A : Finset ℕ) : Decidable (NonAveraging A) := by
  unfold NonAveraging; infer_instance

/-- $F(N)$ is the maximal size of a non-averaging subset of $\{1, \dots, N\}$. -/
def F (N : ℕ) : ℕ :=
  (((Finset.Icc 1 N).powerset).filter NonAveraging).sup Finset.card

/-- Every non-averaging $A \subseteq \{1, \dots, N\}$ has at most $F(N)$ elements. -/
@[category API, AMS 11]
theorem card_le_F {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hna : NonAveraging A) :
    A.card ≤ F N :=
  Finset.le_sup (f := Finset.card) (by simp [hA, hna])

/-- $\{1, 2, 3\}$ is not non-averaging, since $2$ is the mean of $1$ and $3$. -/
@[category test, AMS 11]
theorem not_nonAveraging_one_two_three : ¬ NonAveraging {1, 2, 3} := by
  decide

/-- $\{1, 2, 4\}$ is non-averaging. -/
@[category test, AMS 11]
theorem nonAveraging_one_two_four : NonAveraging {1, 2, 4} := by
  decide

/--
Let $F(N)$ be the maximal size of $A\subseteq \{1,\ldots,N\}$ which is 'non-averaging', so that
no $n\in A$ is the arithmetic mean of at least two elements in $A$. What is the order of growth
of $F(N)$?

It is known that $N^{1/4}\ll F(N) \ll N^{1/4+o(1)}$: the lower bound is due to Bosznay [Bo89] and
the upper bound to Pham and Zakharov [PhZa24, Theorem 1]. So $\log F(N)/\log N\to 1/4$.
-/
@[category research solved, AMS 11]
theorem erdos_186 :
    Tendsto (fun N : ℕ ↦ Real.log (F N) / Real.log N) atTop (𝓝 (1 / 4)) := by
  sorry

/--
Pham and Zakharov [PhZa24, Theorem 1] proved that every non-averaging subset of
$\{1,\ldots,N\}$ has size at most $N^{1/4+o(1)}$.
-/
@[category research solved, AMS 11]
theorem erdos_186.variants.pham_zakharov :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (F N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4 + ε) := by
  sorry

/-- The lower bound $N^{1/4}\ll F(N)$ is due to Bosznay [Bo89]. -/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000051"]
theorem erdos_186.variants.bosznay :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ F N := by
  sorry

/-- The original upper bound of Erdős and Sárközy [ErSa90] was $F(N)\ll (N\log N)^{1/2}$. -/
@[category research solved, AMS 11]
theorem erdos_186.variants.erdos_sarkozy :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, (F N : ℝ) ≤ C * Real.sqrt ((N : ℝ) * Real.log N) := by
  open Finset in
  classical
  refine ⟨40, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)] with N hN hl
  change 1 ≤ Real.log N at hl
  obtain ⟨A, ha, hF⟩ := exists_mem_eq_sup (((Icc 1 N).powerset).filter NonAveraging)
    ⟨∅, by simp [NonAveraging]⟩ card
  obtain ⟨hA, h⟩ := mem_filter.mp ha
  let k := (#A - 1) / 6
  suffices k * k ≤ 12 * N by
    rw [F, hF, ← Real.sqrt_sq (show 0 ≤ (#A : ℝ) by positivity), ← Real.sqrt_sq (by norm_num :
      (0 : ℝ) ≤ 40), ← Real.sqrt_mul (by norm_num), Real.sqrt_le_sqrt_iff (by positivity)]
    have hk : #A ^ 2 ≤ 1600 * N := by
      have ht : #A ≤ 6 * k + 6 := by
        unfold k
        omega
      nlinarith [Nat.pow_le_pow_left ht 2, Nat.mul_self_le_mul_self ht,
        show k ≤ k * k by nlinarith]
    nlinarith [show (#A : ℝ) ^ 2 ≤ 1600 * N by exact_mod_cast hk]
  by_cases hk : k = 0
  · simp [hk]
  let e := A.orderEmbOfFin rfl
  let m : Fin #A := ⟨3 * k, by
    unfold k at *
    omega⟩
  let a := e m
  have he (i) : e i ∈ A := A.orderEmbOfFin_mem rfl i
  let f (x : ℕ) := (x : ℤ) - a
  have hzero {S : Finset ℕ} (hs : S ⊆ A.erase a) (hz : S.sum f = 0) : S = ∅ := by
    simp only [f, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_eq_zero] at hz
    by_cases hc : 2 ≤ #S
    · exact (h a (he m) S hs hc (by exact Nat.cast_injective (R := ℤ) (by simpa using hz))).elim
    by_contra hn
    obtain ⟨x, rfl⟩ := card_eq_one.mp (show #S = 1 by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
      omega)
    simp at hz
    exact (mem_erase.mp (hs (mem_singleton_self _))).1 hz
  let L := (Iio m).image e
  let R := (Ioi m).image e
  have hL : #L = 3 * k := by simp [L, card_image_of_injective _ e.injective, m]
  have hR : 3 * k ≤ #R := by
    simp [R, card_image_of_injective _ e.injective, m]
    unfold k
    omega
  have hsub : L ∪ R ⊆ A.erase a := by
    simp only [subset_iff, mem_union, L, R, mem_image, mem_Iio, mem_Ioi]
    rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact mem_erase.mpr ⟨(e.strictMono hi).ne, he i⟩
    · exact mem_erase.mpr ⟨(e.strictMono hi).ne', he i⟩
  have hl' : ∀ x ∈ L, f x < 0 := by
    simp [L, f, a, sub_neg]
  have hr' : ∀ x ∈ R, 0 < f x := by
    simp [R, f, a]
  obtain ⟨B, C, g, hg, hB, hC, hU, ht, hK⟩ : ∃ (B C : Finset ℕ) (g : ℕ → ℤ),
      (g = f ∨ g = -f) ∧ (∀ x ∈ B, 0 < g x) ∧ (∀ x ∈ C, g x < 0) ∧
      B ∪ C ⊆ A.erase a ∧ B.sum g + C.sum g ≤ 0 ∧ 3 * k ≤ #B := by
    rcases le_total (R.sum f + L.sum f) 0 with h1 | h1
    · exact ⟨R, L, f, .inl rfl, hr', hl', union_comm L R ▸ hsub, h1, hR⟩
    exact ⟨L, R, -f, .inr rfl, by simpa, by simpa, hsub, by
      simp
      linarith, hL.ge⟩
  have hb {x} (hx : x ∈ B ∪ C) : -(N : ℤ) ≤ g x ∧ g x ≤ N := by
    have := (mem_Icc.mp (mem_powerset.mp hA (mem_of_mem_erase (hU hx)))).2
    have ha' := (mem_Icc.mp (mem_powerset.mp hA (he m))).2
    rcases hg with rfl | rfl
    all_goals simp only [Pi.neg_apply, f]
    all_goals omega
  let D (S : Finset ℕ) := C.filter fun x ↦ 0 ≤ S.sum g + (C.filter (· ≤ x)).sum g
  let P (S : Finset ℕ) := S ∪ D S
  have mono {S T : Finset ℕ} (hst : S ⊆ T) (htb : T ⊆ B) : P S ⊆ P T := by
    have := sum_le_sum_of_subset_of_nonneg hst (f := g) fun i hi _ ↦ (hB _ (htb hi)).le
    unfold P D
    exact union_subset_union hst (fun x hx ↦ mem_filter.mpr ⟨(mem_filter.mp hx).1,
      add_le_add_left this _ |>.trans' (mem_filter.mp hx).2⟩)
  have bound {S : Finset ℕ} (hs : S ⊆ B) : 0 ≤ (P S).sum g ∧ (P S).sum g ≤ N := by
    have dc : D S ⊆ C := filter_subset ..
    rw [show P S = _ from rfl, sum_union (show Disjoint S (D S) from
      disjoint_left.mpr fun x hx hy ↦ (hB x (hs hx)).not_ge (hC x (dc hy)).le)]
    constructor
    · rcases eq_empty_or_nonempty (D S) with hd | hd
      · simpa [hd] using sum_nonneg (s := S) (f := g) fun i hi ↦ (hB _ (hs hi)).le
      obtain ⟨x, hx, hm⟩ := exists_max_image _ id hd
      have sub : D S ⊆ C.filter (· ≤ x) := fun i hi ↦ mem_filter.mpr ⟨dc hi, hm i hi⟩
      have := sum_le_sum_of_subset_of_nonneg sub (f := -g) fun i hi _ ↦ by
        simpa using (hC i (mem_filter.mp hi).1).le
      simp at this
      linarith [(mem_filter.mp hx).2]
    by_cases hh : C ⊆ D S
    · rw [Subset.antisymm dc hh]
      linarith [sum_le_sum_of_subset_of_nonneg hs (f := g) fun i hi _ ↦ (hB _ hi).le]
    obtain ⟨x,hx,hm⟩ := exists_min_image (C \ D S) id (sdiff_nonempty.mpr hh)
    obtain ⟨hc,hn⟩ := mem_sdiff.mp hx
    have sub : C.filter (· ≤ x) ⊆ insert x (D S) := by
      intro i hi
      simp only [mem_filter, mem_insert] at *
      by_contra! hn'
      have : x ≤ i := hm i (mem_sdiff.mpr ⟨hi.1, hn'.2⟩)
      omega
    have := sum_le_sum_of_subset_of_nonneg sub (f := -g) fun i hi _ ↦ by
      simpa using (hC i ((insert_subset hc dc) hi)).le
    simp [sum_insert hn] at this
    linarith [not_le.mp (fun h' ↦ hn (mem_filter.mpr ⟨hc,h'⟩)), (hb (mem_union_right B hc)).1]
  let E := B.orderEmbOfFin rfl
  let W (s : Equiv.Perm (Fin #B)) (t : ℕ) := (univ.filter fun i : Fin #B ↦ i.val < t).image (E ∘ s)
  have wb (s t) : W s t ⊆ B := by
    simp [W, image_subset_iff, E, orderEmbOfFin_mem]
  let H (S : Finset ℕ) (y : ℤ) := ∃ T ⊆ P S, T.sum g = y
  have hm {S T y} (ht : T ⊆ B) (hs : S ⊆ T) (hy : H S y) : H T y := by
    obtain ⟨u, hu, hy⟩ := hy
    exact ⟨u, hu.trans (mono hs ht), hy⟩
  let X := Equiv.Perm (Fin #B) × Fin k × Fin k
  let I (z : X) := k + z.2.1.val
  let l (z : X) : Fin #B := ⟨z.2.2.val, by omega⟩
  let r (z : X) : Fin #B := ⟨2 * k + z.2.2.val, by omega⟩
  let t (z : X) : Fin #B := ⟨I z, by
    unfold I
    omega⟩
  let u (z : X) : Fin #B := ⟨I z + 1, by
    unfold I
    omega⟩
  let S (z : X) := W z.1 (I z + 1)
  let b (z : X) := E (z.1 (l z))
  let c (z : X) := E (z.1 (r z))
  let y (z : X) := (P (S z)).sum g - g (b z) + g (c z)
  let Q (z : X) := H (S z) (y z)
  let π (z : X) := z.1 * (if Q z then Equiv.swap (l z) (t z) else Equiv.swap (r z) (u z))
  have mem (z : X) (j : Fin #B) (n : ℕ) :
      E (z.1 j) ∈ W (π z) n ↔
      ((if Q z then Equiv.swap (l z) (t z) else Equiv.swap (r z) (u z)) j).val < n := by
    unfold W π
    simp only [mem_image, Function.comp_apply, Equiv.Perm.mul_apply,
      E.injective.eq_iff, (z.1).injective.eq_iff, mem_filter, mem_univ, true_and]
    split
    all_goals
      constructor
      · rintro ⟨i, hi, rfl⟩
        simpa using hi
      · exact fun h' ↦ ⟨_, h', by simp⟩
  have base (z : X) (j : Fin #B) : E (z.1 j) ∈ S z ↔ j.val < I z + 1 := by
    simp [S, W, E.injective.eq_iff, (z.1).injective.eq_iff]
  have rep (z : X) {x : ℕ} (hx : x ∈ B) : ∃ j, x = E (z.1 j) := by
    obtain ⟨i, rfl⟩ := (B.range_orderEmbOfFin rfl ▸ hx : x ∈ Set.range E)
    exact ⟨z.1.symm i, by simp [E]⟩
  have fixed (z : X) : W (π z) (I z + 1) = S z := by
    have eq (j : Fin #B) : E (z.1 j) ∈ W (π z) (I z + 1) ↔ E (z.1 j) ∈ S z := by
      rw [mem, base]
      split
      all_goals rw [Equiv.swap_apply_def]
      all_goals split_ifs
      all_goals simp only [t, u, l, r, I, Fin.ext_iff] at *
      all_goals omega
    ext x
    by_cases hx : x ∈ B
    · obtain ⟨j,rfl⟩ := rep z hx
      exact eq j
    exact iff_of_false (mt (@wb (π z) (I z + 1) x) hx) (mt (@wb z.1 (I z + 1) x) hx)
  have hb' (z : X) : b z ∈ S z := (base z _).mpr (by
    simp [l, I]
    omega)
  have hc' (z : X) : c z ∉ S z := mt (base z _).mp (by
    simp [r, I]
    omega)
  have unique {U V : Finset ℕ} (hs : U ⊆ V) (hv : V ⊆ A.erase a) (hy : U.sum g = V.sum g) :
      V ⊆ U := by
    have hz : (V \ U).sum g = 0 := by rw [sum_sdiff_eq_sub hs, hy, sub_self]
    apply sdiff_eq_empty_iff_subset.mp
    exact hzero (sdiff_subset.trans hv) (by
      rcases hg with rfl | rfl
      all_goals simpa using hz)
  have wm (s) {i j : ℕ} (hij : i ≤ j) : W s i ⊆ W s j :=
    image_mono _ fun _ hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans_le hij⟩
  have step (z : X) :
      (Q z → ¬H (W (π z) (I z)) (y z)) ∧ (¬Q z → H (W (π z) (I z + 2)) (y z)) := by
    let V := insert (c z) ((P (S z)).erase (b z))
    have hc : c z ∈ B := B.orderEmbOfFin_mem rfl _
    have hn : c z ∉ P (S z) := fun h' ↦ (mem_union.mp h').elim (hc' z)
      fun hh ↦ (hB _ hc).not_ge (hC _ (mem_filter.mp hh).1).le
    have hv : V.sum g = y z := by
      rw [show V = _ from rfl, sum_insert (mt mem_of_mem_erase hn),
        sum_erase_eq_sub (show b z ∈ P (S z) from mem_union_left _ (hb' z)), add_comm]
    constructor
    · rintro hq ⟨T,hT,heq⟩
      have sub : W (π z) (I z) ⊆ S z := fixed z ▸ wm (π z) (Nat.le_succ _)
      have nb : b z ∉ W (π z) (I z) := by simp [b, mem, hq, t]
      have nt : b z ∉ P (W (π z) (I z)) := fun h' ↦ (mem_union.mp h').elim nb
        fun hh ↦ (hB _ (wb _ _ (hb' z))).not_ge (hC _ (mem_filter.mp hh).1).le
      have ts := hT.trans (mono sub (wb _ _))
      have tv : T ⊆ V := fun i hi ↦ mem_insert_of_mem (mem_erase.mpr
        ⟨fun h' ↦ nt (h' ▸ hT hi), ts hi⟩)
      have vs : V ⊆ B ∪ C := insert_subset (mem_union_left _ hc)
        (erase_subset _ _ |>.trans (union_subset_union (wb _ _) (filter_subset ..)))
      exact hn (ts (unique tv (vs.trans hU) (heq.trans hv.symm) (mem_insert_self ..)))
    intro hq
    have sub : S z ⊆ W (π z) (I z + 2) := by
      rw [← fixed z]
      exact wm _ (by omega)
    refine ⟨V, insert_subset (mem_union_left _ ?_)
      ((erase_subset _ _).trans (mono sub (wb _ _))), hv⟩
    simp [c, mem, hq, u]
  have ord {z z' : X} (hp : π z = π z') (hy : y z = y z') (hq : Q z ↔ Q z') :
      I z' ≤ I z := by
    by_contra! hi
    by_cases hqz : Q z
    · apply (step z').1 (hq.mp hqz)
      rw [← hp, ← hy]
      apply hm (wb _ _) (wm _ hi)
      rw [fixed]
      exact hqz
    apply mt hq.mpr hqz
    unfold Q
    rw [← fixed z', ← hp, ← hy]
    exact hm (wb _ _) (wm _ (show I z + 2 ≤ I z' + 1 by omega)) ((step z).2 hqz)
  have gi : Function.Injective g := by
    intro x x' hx
    rcases hg with rfl | rfl
    all_goals simp [f] at hx
    all_goals omega
  have pair (z : X) :
      (Q z → b z = E (π z (t z)) ∧ c z = E (π z (r z))) ∧
      (¬Q z → c z = E (π z (u z)) ∧ b z = E (π z (l z))) := by
    have hrl : r z ≠ l z := by
      simp [r,l]
      omega
    have hrt : r z ≠ t z := by
      simp [r,t,I]
      omega
    have hlu : l z ≠ u z := by
      simp [l,u,I]
      omega
    constructor
    · intro hh
      simp [π, hh, b, c, Equiv.swap_apply_of_ne_of_ne hrl hrt]
    intro hh
    simp [π, hh, b, c, Equiv.swap_apply_of_ne_of_ne hrl.symm hlu]
  let J := Icc (-(N : ℤ) * 2) ((N : ℤ) * 3)
  have hyb (z : X) : y z ∈ J := by
    have := bound (wb z.1 (I z + 1))
    have hbz := hb (mem_union_left C (show b z ∈ B from B.orderEmbOfFin_mem rfl _))
    have hcz := hb (mem_union_left C (show c z ∈ B from B.orderEmbOfFin_mem rfl _))
    unfold J y S
    rw [mem_Icc]
    omega
  let G (z : X) : Equiv.Perm (Fin #B) × Bool × ↥J := (π z, decide (Q z), ⟨y z, hyb z⟩)
  have inj : Function.Injective G := by
    intro z w heq
    simp only [G, Prod.mk.injEq, Subtype.mk.injEq, decide_eq_decide] at heq
    obtain ⟨hp, hq, hy⟩ := heq
    have hi := le_antisymm (ord hp.symm hy.symm hq.symm) (ord hp hy hq)
    have hs : S z = S w := by rw [← fixed z, ← fixed w, hi, hp]
    unfold y at hy
    rw [hs] at hy
    have hlr : z.2.2 = w.2.2 := by
      by_cases hz : Q z
      · obtain ⟨h1,h2⟩ := (pair z).1 hz
        obtain ⟨h3,h4⟩ := (pair w).1 (hq.mp hz)
        rw [h1,h2,h3,h4,hp,show t z = t w from Fin.ext hi] at hy
        have := (π w).injective (E.injective (gi (add_left_cancel hy)))
        exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val this))
      obtain ⟨h1,h2⟩ := (pair z).2 hz
      obtain ⟨h3,h4⟩ := (pair w).2 (mt hq.mpr hz)
      rw [h1,h2,h3,h4,hp,show u z = u w from Fin.ext (congrArg (· + 1) hi)] at hy
      exact Fin.ext (congrArg (@Fin.val #B) ((π w).injective
        (E.injective (gi (sub_right_inj.mp (add_right_cancel hy))))))
    refine Prod.ext ?_ (Prod.ext (Fin.ext (Nat.add_left_cancel hi)) hlr)
    simpa only [π, t, u, l, r, hi, hlr, hq, mul_left_inj] using hp
  have hcard := Fintype.card_le_of_injective G inj
  simp only [X, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe,
    J, Int.card_Icc] at hcard
  have := Nat.le_of_mul_le_mul_left hcard (Fintype.card_pos (α := Equiv.Perm (Fin #B)))
  omega

end Erdos186
