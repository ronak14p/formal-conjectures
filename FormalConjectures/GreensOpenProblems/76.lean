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
# Ben Green's Open Problem 76

*References:*
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.76)
- [AES10] Aronov, Boris, Esther Ezra, and Micha Sharir. "Small-size $\varepsilon$-nets for
  axis-parallel rectangles and boxes." SIAM Journal on Computing 39.7 (2010): 3248-3282.
  [doi:10.1137/090762968](https://doi.org/10.1137/090762968)
- [PT11] Pach, János. "Boxes and the art of $\varepsilon$-net maintenance." Invited problems,
  2nd Emléktábla Workshop (2011), Problem 5 (Pach and Tardos).
  [PDF](https://www.renyi.hu/~emlektab/emlektabla2withresults.pdf)
- [PT13] Pach, János, and Gábor Tardos. "Tight lower bounds for the size of epsilon-nets."
  Journal of the American Mathematical Society 26.3 (2013): 645-658.
  [doi:10.1090/S0894-0347-2012-00759-0](https://doi.org/10.1090/S0894-0347-2012-00759-0),
  [arXiv:1012.1240](https://arxiv.org/abs/1012.1240)
-/

@[expose] public section

open scoped Finset

namespace Green76

/--
`HitsRichRectangles k A A'` says that every closed axis-parallel rectangle that contains at least
$k$ points of $A$ also contains a point of $A'$.

For $a = (a_1, a_2)$ and $b = (b_1, b_2)$, `Set.Icc a b` is the rectangle
$[a_1, b_1] \times [a_2, b_2]$. It is empty if $a_1 > b_1$ or $a_2 > b_2$, and it can be a segment
or a point.
-/
def HitsRichRectangles (k : ℕ) (A A' : Finset (ℝ × ℝ)) : Prop :=
  ∀ a b : ℝ × ℝ, k ≤ #{p ∈ A | p ∈ Set.Icc a b} → ∃ p ∈ A', p ∈ Set.Icc a b

/--
Let $A$ be a set of $n$ points in the plane. Can one select a set $A'$ of $n/2$ points, with the
property that any axis-parallel rectangle containing $1000$ points of $A$ contains at least one
point of $A'$?

We read "a set of $n/2$ points" as at most $\lfloor n/2 \rfloor$ points, and "containing $1000$
points" as containing at least $1000$ points. The points of $A'$ need not lie in $A$. If
$A' \subseteq A$ is required, then the answer is no; see `green_76.variants.subset`.
-/
@[category research open, question, AMS 5 52]
theorem green_76 :
    ∀ A : Finset (ℝ × ℝ), ∃ A', #A' ≤ #A / 2 ∧ HitsRichRectangles 1000 A A' := by
  sorry

/--
Is there a constant $k$ such that the answer to `green_76` is yes with $1000$ replaced by $k$?
[PT11, Problem 5] asks this in an equivalent form, with $k = C + 1$: is there a constant $C$ such
that every set of $n$ points in the plane has a set $Y$ of $n/2$ points such that every
axis-parallel rectangle disjoint from $Y$ contains at most $C$ of the $n$ points?

Each of `green_76` and `green_76.variants.weak_net` implies this.
-/
@[category research open, question, AMS 5 52]
theorem green_76.variants.exists_constant :
    ∃ k : ℕ, ∀ A : Finset (ℝ × ℝ), ∃ A', #A' ≤ #A / 2 ∧ HitsRichRectangles k A A' := by
  sorry

/--
Do weak $\varepsilon$-nets of size $O(1/\varepsilon)$ exist for axis-parallel rectangles in the
plane? [Gr24] believes that `green_76` is an instance of this question, which he states for
axis-parallel boxes. With $k = \varepsilon n$: is there a constant $C$ such that, for every
$k \ge 1$, every set $A$ of $n$ points in the plane has a set $A'$ of at most $Cn/k$ points that
meets every axis-parallel rectangle containing at least $k$ points of $A$?

A positive answer implies `green_76.variants.exists_constant`, and it implies `green_76` if the
constant $C$ is at most $500$. [AES10, Theorem 2.2] gives such sets of size
$O(\varepsilon^{-1} \log \log \varepsilon^{-1})$, even with $A' \subseteq A$. When
$A' \subseteq A$ is required, this size is optimal [PT13, Theorem 4].
-/
@[category research open, question, AMS 5 52]
theorem green_76.variants.weak_net :
    ∃ C : ℝ, ∀ k : ℕ, 0 < k → ∀ A : Finset (ℝ × ℝ),
      ∃ A', #A' ≤ C * #A / k ∧ HitsRichRectangles k A A' := by
  sorry

/--
If $A'$ is required to be a subset of $A$, then the answer to `green_76` is no, even with $1000$
replaced by any constant. [Gr24] attributes this remark to Alon. It follows from
[PT13, Lemma 4.1], which [Gr24] cites as Lemma 3.1, its number in the arXiv version.
-/
@[category research solved, AMS 5 52]
theorem green_76.variants.subset :
    ¬ ∃ k : ℕ, ∀ A : Finset (ℝ × ℝ), ∃ A' ⊆ A, #A' ≤ #A / 2 ∧ HitsRichRectangles k A A' := by
  open Finset in
  classical
  rintro ⟨k, h⟩
  -- A true bit denotes a point omitted from the hitting set.
  let m := 3 * k + 1
  let I := Fin m
  let M := (Fintype.card (I → Bool) : ℝ)
  have hm : 0 < m := by omega
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 1 < r ∧ r ^ (3*m) < 1 + 1/M := by
    have H := (continuousAt_id.pow (3*m) (x := (1 : ℝ))).eventually
      (gt_mem_nhds (show (1 : ℝ) ^ (3*m) < 1 + 1/M by simp [hM]))
    exact (Filter.Eventually.and (show ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Ioi 1), 1 < x from
      self_mem_nhdsWithin) (H.filter_mono nhdsWithin_le_nhds)).exists
  let w (b : Bool) := if b then r ^ 3 else 1
  have hw (b : Bool) : 0 ≤ w b := by simp [w, show 0 ≤ r by linarith, ite_nonneg]
  let ok (c t : I → Bool) : Prop := k ≤ #{i | c i} → t ≠ c
  -- A column with at least k omissions loses one of the M possible masks.
  have col (c : I → Bool) :
      (∑ t : I → Bool, if ok c t then ∏ i, w (c i) else 0) ≤ M * r ^ m := by
    let a := #{i | c i}
    have e : (∏ i, w (c i)) = r ^ (3*a) := by simp [w, prod_ite, pow_mul, a]
    rw [← sum_filter, sum_const, nsmul_eq_mul, e]
    by_cases ha : k ≤ a
    · have ha' : a ≤ m := by simpa [I] using card_le_univ (univ.filter fun i ↦ c i)
      have e' : #{t | ok c t} + 1 ≤ Fintype.card (I → Bool) :=
        card_lt_univ_of_notMem (x := c) (by simp [ok, show k ≤ #{i | c i} from ha])
      have le : (#{t | ok c t} : ℝ) + 1 ≤ M := by
        simpa [M] using (Nat.cast_le (α := ℝ)).mpr e'
      apply le_trans _ (le_mul_of_one_le_right hM.le (one_le_pow₀ hr.le))
      apply le_trans (mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ hr.le (by omega : 3*a ≤ 3*m)).trans hr'.le) (by positivity))
      field_simp
      nlinarith
    · exact mul_le_mul (Nat.cast_le.mpr (card_le_univ _))
        (pow_le_pow_right₀ hr.le (by omega)) (by positivity) hM.le
  let good {α : Type} [Fintype α] (x y : α → ℕ) (c : α → Bool) :=
    ∀ a b l u : ℕ, k ≤ #{i | a ≤ x i ∧ x i ≤ b ∧ l ≤ y i ∧ y i ≤ u} →
      ∃ i, a ≤ x i ∧ x i ≤ b ∧ l ≤ y i ∧ y i ≤ u ∧ c i = false
  -- At depth d, each omitted point contributes a factor r^(3d) to the weight.
  have build (d : ℕ) : ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (x y : α → ℕ)
      (C : Finset (α → Bool)), Function.Injective x ∧ (∀ c, good x y c → c ∈ C) ∧
      (∑ c ∈ C, ∏ i, w (c i) ^ d) ≤ (2 * r ^ d) ^ Fintype.card α := by
    induction d with
    | zero => exact ⟨Unit, inferInstance, inferInstance, fun _ ↦ 0, fun _ ↦ 0, univ,
        Function.injective_of_subsingleton _, fun _ _ ↦ mem_univ _, by simp⟩
    | succ d ih =>
      obtain ⟨α, f, ne, x, y, C, hx, hc, hsum⟩ := ih
      let D := Fintype.piFinset fun _ : I ↦ C
      let E (t : α → I → Bool) := D.filter fun c ↦ ∀ j, ok (fun i ↦ c i j) (t j)
      let W (c : I → α → Bool) (n : ℕ) := ∏ i, ∏ j, w (c i j) ^ n
      have hW (c : I → α → Bool) (n : ℕ) : 0 ≤ W c n :=
        prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ pow_nonneg (hw _) _
      -- Average independently over the masks of all columns.
      obtain ⟨t, -, ht⟩ : ∃ t ∈ (univ : Finset (α → I → Bool)),
          (∑ c ∈ E t, W c (d+1)) ≤ (2 * r ^ (d+1)) ^ Fintype.card (I × α) := by
        apply exists_le_of_sum_le univ_nonempty
        simp only [E, sum_filter]
        rw [sum_comm]
        calc
          _ ≤ ∑ c ∈ D, W c d * (M * r ^ m) ^ Fintype.card α := by
            refine sum_le_sum fun c _ ↦ ?_
            have b := prod_le_prod₀ (s := univ) (fun j _ ↦
              sum_nonneg (fun t _ ↦ ite_nonneg (prod_nonneg fun i _ ↦ hw (c i j)) le_rfl))
              (fun j _ ↦ col (fun i ↦ c i j))
            rw [Fintype.prod_sum, prod_const, card_univ] at b
            refine le_trans ?_ (mul_le_mul_of_nonneg_left b (hW c d))
            rw [mul_sum]
            refine sum_le_sum fun t _ ↦ ?_
            by_cases e : ∀ j, ok (fun i ↦ c i j) (t j)
            · rw [ite_eq_left e, prod_ite_of_true (fun j _ ↦ e j),
                prod_comm (s := univ) (t := univ)]
              simp [W, pow_succ, prod_mul_distrib]
            · rw [ite_eq_right e]
              exact mul_nonneg (hW c d) (prod_nonneg fun _ _ ↦
                ite_nonneg (prod_nonneg fun _ _ ↦ hw _) le_rfl)
          _ ≤ _ := by
            have a := pow_le_pow_left₀ (sum_nonneg fun c _ ↦ prod_nonneg fun _ _ ↦
              pow_nonneg (hw (c _)) d) hsum m
            rw [sum_pow'] at a
            rw [← sum_mul]
            refine le_trans (mul_le_mul_of_nonneg_right a (by positivity)) ?_
            simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun,
              Fintype.card_prod, I, Fintype.card_fin, Nat.cast_pow, pow_succ r d, mul_pow, M]
            apply le_of_eq
            ring
      -- Stack m copies. In each column, move the points chosen by its mask to the left.
      let B := univ.sup y
      have hy (j : α) : y j ≤ B := le_sup (f := y) (mem_univ j)
      let X (p : I × α) := 2*m * x p.2 + (if t p.2 p.1 then 0 else m) + p.1.val
      let Y (p : I × α) := (B+1) * p.1.val + y p.2
      have gap (b i j z w : ℕ) (h : i < j) (hz : z < b) : b*i+z < b*j+w := by
        have := Nat.mul_le_mul_left b (show i+1 ≤ j from h)
        rw [Nat.mul_add, mul_one] at this
        omega
      have cmp (i : I) (j : α) (a : ℕ) : 2*m*a ≤ X (i,j) ↔ a ≤ x j := by
        have hi := i.isLt
        have p := gap (2*m) (x j) a ((if t j i then 0 else m) + i.val) 0
        dsimp [X]
        rcases le_or_gt a (x j) with e | e
        · have := Nat.mul_le_mul_left (2*m) e
          omega
        · specialize p e (by grind)
          omega
      have xi : Function.Injective X := by
        rintro ⟨i,j⟩ ⟨i',j'⟩ e
        have : j = j' := hx (by
          have := cmp i j (x j')
          have := cmp i' j' (x j)
          grind [cmp])
        subst j'
        have hi := i.isLt
        have hi' := i'.isLt
        dsimp [X] at e
        congr 1
        apply Fin.ext
        split_ifs at e
        all_goals omega
      let e := (Equiv.curry I α Bool).symm
      refine ⟨I × α, inferInstance, inferInstance, X, Y, (E t).image e, xi, fun c H ↦
        mem_image.mpr ⟨fun i j ↦ c (i,j), mem_filter.mpr ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · refine Fintype.mem_piFinset.mpr fun i ↦ hc _ ?_
        intro a b l u hcount
        let v := (B+1) * i.val
        obtain ⟨⟨i',j⟩, ha, hb, hl, hu, hj⟩ :=
          H (2*m*a) (2*m*(b+1)-1) (v+l) (v+min u B) (hcount.trans (by
            apply card_le_card_of_injOn (fun z ↦ (i,z)) _ (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
            intro z hz
            replace hz := (mem_filter.mp hz).2
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            dsimp [Y, v]
            have := (cmp i z a).mpr hz.1
            have := (cmp i z (b+1)).not.mpr (by omega)
            have := hy z
            omega))
        dsimp [Y, v] at hl hu
        have eq : i' = i := by
          have := gap (B+1) i'.val i.val (y j) l
          have := gap (B+1) i.val i'.val (min u B) (y j)
          have := hy j
          apply Fin.ext
          omega
        subst i'
        have hp : 0 < 2*m*(b+1) := by positivity
        have := cmp i j a
        have := cmp i j (b+1)
        exact ⟨j, by omega, by omega, by omega, by omega, hj⟩
      · intro j ha he
        obtain ⟨⟨i,z⟩, hl, hu, -, -, hc'⟩ :=
          H (2*m*x j) (2*m*x j + m - 1) 0 (univ.sup Y) (ha.trans (by
            apply card_le_card_of_injOn (fun i ↦ (i,j)) _ (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
            intro i hi
            have := (mem_filter.mp hi).2
            refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, Nat.zero_le _, le_sup (mem_univ _)⟩
            all_goals simp [X, he, this]
            have := i.isLt
            omega))
        have : z = j := hx (by
          have := cmp i z (x j + 1)
          rw [Nat.mul_add, mul_one] at this
          have := cmp i z (x j)
          omega)
        subst z
        simp [X, he, hc'] at hu
        omega
      · rw [sum_image e.injective.injOn]
        simpa only [Fintype.prod_prod_type, e, Equiv.curry_symm_apply, Function.uncurry, W] using ht
  -- One hitting set of size at most half would outweigh the entire family.
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (4 : ℝ) hr
  obtain ⟨α, f, ne, x, y, C, hx, hc, bound⟩ := build d
  let p (i : α) : ℝ × ℝ := (x i, y i)
  have hp : Function.Injective p := fun i j e ↦ hx (Nat.cast_injective (R := ℝ)
    (congrArg Prod.fst e))
  obtain ⟨T, sub, size, hit⟩ := h (univ.image p)
  let c (i : α) := decide (p i ∉ T)
  have mem : c ∈ C := by
    apply hc
    intro a b l u hsize
    obtain ⟨z, hz, hz'⟩ := hit (a, l) (b, u) (hsize.trans (by
      refine card_le_card_of_injOn p ?_ hp.injOn
      intro i hi
      obtain ⟨ha, hb, hl, hu⟩ := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_image_of_mem p (mem_univ i), by
        simp [p, Prod.le_def, ha, hb, hl, hu]⟩))
    obtain ⟨i, -, rfl⟩ := mem_image.mp (sub hz)
    simp [Prod.le_def, p] at hz'
    exact ⟨i, hz'.1.1, hz'.2.1, hz'.1.2, hz'.2.2, by simp [c, hz]⟩
  let n := Fintype.card α
  let a := #{i | c i}
  have ha : n ≤ 2*a := by
    rw [card_image_of_injective _ hp, card_univ] at size
    have ht : #{i | ¬c i} ≤ #T := by
      refine card_le_card_of_injOn p ?_ hp.injOn
      intro i hi
      simpa [c] using (mem_filter.mp hi).2
    have e := card_filter_add_card_filter_not (s := univ) fun i ↦ c i = true
    rw [card_univ] at e
    omega
  have hle := (single_le_sum (f := fun g : α → Bool ↦ ∏ i, w (g i) ^ d)
    (fun _ _ ↦ prod_nonneg fun _ _ ↦ pow_nonneg (hw _) _) mem).trans bound
  rw [prod_pow, show (∏ i, w (c i)) = r ^ (3*a) by simp [w, prod_ite, a, pow_mul],
    ← pow_mul, mul_comm (3*a), pow_mul] at hle
  have hn : 0 < n := Fintype.card_pos
  have hpos : 0 < r^d := by linarith
  have hlt := pow_lt_pow_left₀ (show (2*r^d)^2 < (r^d)^3 by
    nlinarith [mul_pos (sub_pos.mpr hd) (pow_pos hpos 2)]) (by positivity) hn.ne'
  rw [← pow_mul, ← pow_mul, mul_comm 2 n, pow_mul] at hlt
  exact hlt.not_ge ((pow_le_pow_right₀ (by linarith : 1 ≤ r^d) (show 3*n ≤ 3*a*2 by omega)).trans
    (by
      rw [pow_mul (r^d) (3*a)]
      exact pow_le_pow_left₀ (by positivity) hle 2))

/--
The answer to `green_76` is yes if $1000$ is replaced by $C \log \log n$ [Gr24]. This follows
from [AES10, Theorem 2.2], which gives $\varepsilon$-nets of size
$O(\varepsilon^{-1} \log \log \varepsilon^{-1})$ for axis-parallel rectangles. These nets are
subsets of $A$. The hypothesis $n \ge 3$ ensures that $\log \log n > 0$.
-/
@[category research solved, AMS 5 52]
theorem green_76.variants.subset_log_log :
    ∃ C : ℝ, ∀ A : Finset (ℝ × ℝ), 3 ≤ #A → ∃ A' ⊆ A,
      #A' ≤ #A / 2 ∧ HitsRichRectangles ⌈C * Real.log (Real.log #A)⌉₊ A A' := by
  sorry

/-- `HitsRichRectangles` is preserved by raising the threshold $k$ and by enlarging $A'$. -/
@[category API, AMS 5 52]
theorem HitsRichRectangles.mono {k l : ℕ} {A A' B : Finset (ℝ × ℝ)}
    (h : HitsRichRectangles k A A') (hkl : k ≤ l) (hB : A' ⊆ B) :
    HitsRichRectangles l A B := by
  intro a b hab
  obtain ⟨p, hp, hpR⟩ := h a b (hkl.trans hab)
  exact ⟨p, hB hp, hpR⟩

/-- For $k \ge 1$, the set $A$ itself satisfies `HitsRichRectangles k A A`. -/
@[category API, AMS 5 52]
theorem hitsRichRectangles_self {k : ℕ} (hk : 0 < k) (A : Finset (ℝ × ℝ)) :
    HitsRichRectangles k A A := by
  intro a b hab
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (hk.trans_le hab)
  exact ⟨p, Finset.mem_filter.1 hp⟩

/--
If $|A| < k$, then every $A'$ satisfies `HitsRichRectangles k A A'`. So `green_76` only has
content for $n \ge 1000$.
-/
@[category API, AMS 5 52]
theorem hitsRichRectangles_of_card_lt {k : ℕ} {A : Finset (ℝ × ℝ)} (A' : Finset (ℝ × ℝ))
    (h : #A < k) : HitsRichRectangles k A A' := by
  intro a b hab
  have := hab.trans (Finset.card_filter_le A _)
  omega

/--
`HitsRichRectangles 0 A A'` never holds. So $k = 0$ is not a trivial witness for
`green_76.variants.exists_constant`.
-/
@[category test, AMS 5 52]
theorem not_hitsRichRectangles_zero (A A' : Finset (ℝ × ℝ)) :
    ¬ HitsRichRectangles 0 A A' := by
  intro h
  obtain ⟨p, -, hp⟩ := h (1, 1) (0, 0) (Nat.zero_le _)
  have := hp.1.trans hp.2
  norm_num [Prod.le_def] at this

end Green76
