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
public import FormalConjectures.ErdosProblems.«90»

/-!
# Erdős Problem 668

*References:*
- [erdosproblems.com/668](https://www.erdosproblems.com/668)
- [A385657](https://oeis.org/A385657)
- [AMP25] B. Alexeev, D. Mixon, and H. Parshall, *The Erdős unit distance problem for small point
  sets*. arXiv:2412.11914 (2025).
- [EHSVZ25] P. Engel, O. Hammond-Lee, Y. Su, D. Varga, and P. Zsámboki, *Diverse beam search to
  find densest-known planar unit distance graphs*. arXiv:2406.15317 (2025).
- [Er97f] Erdős, Paul, *Some unsolved problems*. Combinatorics, geometry and probability
  (Cambridge, 1993) (1997), 1-10.
-/

@[expose] public section

open Filter
open scoped EuclideanGeometry

namespace Erdos668

open Erdos90

/--
Is it true that the number of incongruent sets of $n$ points in $\mathbb{R}^2$ which maximise the
number of unit distances tends to infinity as $n\to\infty$?

The actual maximal number of unit distances is the subject of
[Erdős Problem 90](https://www.erdosproblems.com/90).

Two sets of points are congruent if an isometry of the plane maps one onto the other.
-/
@[category research open, question, AMS 52]
theorem erdos_668.parts.i :
    ∀ m : ℕ, ∀ᶠ n in atTop, ∃ A : Fin m → Finset ℝ²,
      (∀ i, (A i).card = n ∧ unitDistNum (A i) = maxUnitDistances n) ∧
      ∀ i j, i ≠ j → ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' A i = A j := by
  sorry

/--
Is it always $>1$ for $n>3$?

In fact this is $=1$ also for $n=4$, the unique example given by two equilateral triangles joined
by an edge.

Computational evidence of Engel, Hammond-Lee, Su, Varga, and Zsámboki [EHSVZ25] and Alexeev,
Mixon, and Parshall [AMP25] suggests that this count is $=1$ for various other $5\leq n\leq 21$
(although these calculations were checking only up to graph isomorphism, rather than
congruency).
-/
@[category research solved, question, AMS 52]
theorem erdos_668.parts.ii :
    ¬ ∀ n : ℕ, 3 < n → ∃ A B : Finset ℝ², A.card = n ∧ B.card = n ∧
      unitDistNum A = maxUnitDistances n ∧ unitDistNum B = maxUnitDistances n ∧
      ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' A = B := by
  sorry

/--
For $n=4$ there is, up to congruence, exactly one set of points in $\mathbb{R}^2$ which maximises
the number of unit distances: two unit equilateral triangles $abc$ and $bcd$ joined by the edge
$bc$, with $a\neq d$.
-/
@[category research solved, AMS 52]
theorem erdos_668.variants.four_points :
    ∃ a b c d : ℝ², dist a b = 1 ∧ dist a c = 1 ∧ dist b c = 1 ∧ dist b d = 1 ∧ dist c d = 1 ∧
      ({a, b, c, d} : Finset ℝ²).card = 4 ∧
      ∀ B : Finset ℝ², B.card = 4 →
        (unitDistNum B = maxUnitDistances 4 ↔ ∃ f : ℝ² ≃ᵢ ℝ², f '' {a, b, c, d} = B) := by
  classical
  -- Inserting a point adds one unordered pair for each of its unit neighbours.
  have addPoint (x : ℝ²) (S : Finset ℝ²) (hx : x ∉ S) :
      unitDistNum (insert x S) = (∑ y ∈ S, if dist x y = 1 then 1 else 0) + unitDistNum S := by
    have hout (y : ℝ²) : dist s(x, y).out.1 s(x, y).out.2 = dist x y := by
      rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(x, y)) with h | h
      · rw [h.1, h.2]
      · rw [h.1, h.2, dist_comm]
    rw [unitDistNum, Finset.sym2_insert, Finset.card_filter, Finset.sum_union]
    · rw [Finset.sum_image (g := fun b => s(x, b))
        (Sym2.mkEmbedding x).injective.injOn, Finset.sum_insert hx]
      simp only [hout, dist_self, zero_ne_one, ↓reduceIte, zero_add, unitDistNum,
        Finset.card_filter]
    · refine Finset.disjoint_left.mpr ?_
      intro p hp hS
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hp
      exact hx (Finset.mk_mem_sym2_iff.mp hS).1
  have count (x y z w : ℝ²) (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
      (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
      unitDistNum {x, y, z, w} =
        ((if dist x y = 1 then 1 else 0) + ((if dist x z = 1 then 1 else 0) +
        (if dist x w = 1 then 1 else 0))) + (((if dist y z = 1 then 1 else 0) +
        (if dist y w = 1 then 1 else 0)) + (if dist z w = 1 then 1 else 0)) := by
    rw [addPoint x _ (by simp [hxy, hxz, hxw]), addPoint y _ (by simp [hyz, hyw]),
      addPoint z _ (by simp [hzw])]
    have hw : unitDistNum {w} = 0 := by
      exact Nat.eq_zero_of_le_zero (by simpa using unitDistNum_le_choose_two ({w} : Finset ℝ²))
    rw [Finset.sum_insert (by simp [hyz, hyw]), Finset.sum_insert (by simp [hzw]),
      Finset.sum_insert (by simp [hzw])]
    simp only [Finset.sum_singleton, hw, add_zero]
  let a : ℝ² := !₂[1 / 2, Real.sqrt 3 / 2]
  let c : ℝ² := !₂[1, 0]
  let d : ℝ² := !₂[1 / 2, -(Real.sqrt 3 / 2)]
  have unit (x y : ℝ²) : dist x y = 1 ↔
      (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [Real.dist_eq]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have geom : dist a 0 = 1 ∧ dist a c = 1 ∧ dist (0 : ℝ²) c = 1 ∧ dist 0 d = 1 ∧
      dist c d = 1 ∧ dist a d ≠ 1 := by
    simp only [ne_eq, unit]
    norm_num [a, c, d]
    linarith only [hs]
  obtain ⟨hab, hac, hbc, hbd, hcd, had⟩ := geom
  have tips (v : ℝ²) (hv : dist v 0 = 1) (hc : dist v c = 1) : v = a ∨ v = d := by
    rw [unit] at hv hc
    simp [c] at hv hc
    have h₀ : v 0 = 1 / 2 := by nlinarith
    have h₁ : (v 1) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by rw [h₀] at hv; nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₁ with h | h
    · left; ext i; fin_cases i <;> simp [a, h₀, h]
    · right; ext i; fin_cases i <;> simp [d, h₀, h]
  have ne {x y : ℝ²} (h : dist x y = 1) : x ≠ y := by
    rintro rfl
    simp at h
  have had' : a ≠ d := by
    intro h
    have he := congrArg (fun v : ℝ² => v 1) h
    change Real.sqrt 3 / 2 = -(Real.sqrt 3 / 2) at he
    nlinarith
  have card : ({a, 0, c, d} : Finset ℝ²).card = 4 :=
    Finset.card_eq_four.mpr ⟨a, 0, c, d, ne hab, ne hac, had', ne hbc, ne hbd, ne hcd, rfl⟩
  refine ⟨a, 0, c, d, hab, hac, hbc, hbd, hcd, card, ?_⟩
  let shape (B : Finset ℝ²) := ∃ f : ℝ² ≃ᵢ ℝ², f '' {a, 0, c, d} = B
  have exactFive (f : ℝ² ≃ᵢ ℝ²) : unitDistNum {f a, f 0, f c, f d} = 5 := by
    rw [count _ _ _ _ (f.injective.ne (ne hab)) (f.injective.ne (ne hac))
      (f.injective.ne had') (f.injective.ne (ne hbc)) (f.injective.ne (ne hbd))
      (f.injective.ne (ne hcd))]
    simp only [f.dist_eq, hab, hac, hbc, hbd, hcd, had, ↓reduceIte]
  -- Translate and reflect the common edge onto the segment from 0 to c.
  have rigid (x y z w : ℝ²) (hxw : x ≠ w) (hxy : dist x y = 1) (hxz : dist x z = 1)
      (hyz : dist y z = 1) (hyw : dist y w = 1) (hzw : dist z w = 1) :
      shape {x, y, z, w} := by
    have hn : ‖z - y‖ = ‖c‖ := by
      rw [← dist_eq_norm, dist_comm, hyz, ← dist_zero_left, hbc]
    let R := (Submodule.span ℝ {z - y - c})ᗮ.reflection
    let g := (IsometryEquiv.addRight (-y)).trans R.toIsometryEquiv
    have gy : g y = 0 := by change R (y + -y) = 0; simp
    have gz : g z = c := by
      change R (z + -y) = c
      exact Submodule.reflection_sub hn
    have hx := tips (g x) (by rw [← gy, g.dist_eq, hxy]) (by rw [← gz, g.dist_eq, hxz])
    have hw := tips (g w) (by rw [← gy, g.dist_eq, dist_comm, hyw])
      (by rw [← gz, g.dist_eq, dist_comm, hzw])
    have hne := g.injective.ne hxw
    refine ⟨g.symm, ?_⟩
    have him : g '' ({x, y, z, w} : Set ℝ²) = {a, 0, c, d} := by
      simp only [Set.image_insert_eq, Set.image_singleton, gy, gz]
      ext v
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      grind
    rw [← him, Set.image_image]
    simp
  have classify (B : Finset ℝ²) (hB : B.card = 4) (h : 5 ≤ unitDistNum B) : shape B := by
    obtain ⟨x, y, z, w, xy, xz, xw, yz, yw, zw, rfl⟩ := Finset.card_eq_four.mp hB
    rw [count _ _ _ _ xy xz xw yz yw zw] at h
    -- Choose the two tips so that the only possibly missing edge joins them.
    have cases :
        (dist x y = 1 ∧ dist x z = 1 ∧ dist y z = 1 ∧ dist y w = 1 ∧ dist z w = 1) ∨
        (dist x y = 1 ∧ dist x w = 1 ∧ dist y w = 1 ∧ dist y z = 1 ∧ dist z w = 1) ∨
        (dist x z = 1 ∧ dist x w = 1 ∧ dist z w = 1 ∧ dist y z = 1 ∧ dist y w = 1) ∨
        (dist x y = 1 ∧ dist y z = 1 ∧ dist x z = 1 ∧ dist x w = 1 ∧ dist z w = 1) ∨
        (dist x y = 1 ∧ dist y w = 1 ∧ dist x w = 1 ∧ dist x z = 1 ∧ dist z w = 1) ∨
        (dist x z = 1 ∧ dist y z = 1 ∧ dist x y = 1 ∧ dist x w = 1 ∧ dist y w = 1) := by
      grind
    rcases cases with ⟨p, q, r, s, t⟩ | ⟨p, q, r, s, t⟩ | ⟨p, q, r, s, t⟩ |
      ⟨p, q, r, s, t⟩ | ⟨p, q, r, s, t⟩ | ⟨p, q, r, s, t⟩
    · exact rigid x y z w xw p q r s t
    · rw [Finset.pair_comm z w]
      exact rigid x y w z xz p q r s ((dist_comm _ _).trans t)
    · rw [Finset.insert_comm y z, Finset.pair_comm y w]
      exact rigid x z w y xy p q r ((dist_comm _ _).trans s) ((dist_comm _ _).trans t)
    · rw [Finset.insert_comm x y]
      exact rigid y x z w yw ((dist_comm _ _).trans p) q r s t
    · rw [Finset.insert_comm x y, Finset.pair_comm z w]
      exact rigid y x w z yz ((dist_comm _ _).trans p) q r s ((dist_comm _ _).trans t)
    · rw [Finset.insert_comm y z, Finset.insert_comm x z]
      exact rigid z x y w zw ((dist_comm _ _).trans p) ((dist_comm _ _).trans q) r s t
  have value (B : Finset ℝ²) (h : shape B) : unitDistNum B = 5 := by
    obtain ⟨f, hf⟩ := h
    have he : B = {f a, f 0, f c, f d} := by
      apply Finset.coe_injective
      rw [← hf]
      simp
    rw [he, exactFive]
  have attained : 5 ∈ unitDistanceCounts 4 :=
    ⟨{a, 0, c, d}, card, exactFive (IsometryEquiv.refl ℝ²)⟩
  have hm : maxUnitDistances 4 = 5 := by
    refine le_antisymm (csSup_le ⟨5, attained⟩ ?_)
      (le_csSup (unitDistanceCounts_BddAbove 4) attained)
    rintro _ ⟨B, hB, rfl⟩
    by_contra! h
    exact h.ne (value B (classify B hB h.le)).symm
  intro B hB
  rw [hm]
  exact ⟨fun h => classify B hB h.ge, value B⟩

/-- `Erdos668.erdos_668.variants.four_points` settles `Erdos668.erdos_668.parts.ii` at
$n = 4$. -/
@[category test, AMS 52]
theorem erdos_668.variants.four_points_implies_parts_ii :
    type_of% erdos_668.variants.four_points → type_of% erdos_668.parts.ii := by
  rintro ⟨a, b, c, d, -, -, -, -, -, -, h⟩
  intro H
  obtain ⟨A, B, hA, hB, hAm, hBm, hAB⟩ := H 4 (by norm_num)
  obtain ⟨f, hf⟩ := (h A hA).1 hAm
  obtain ⟨g, hg⟩ := (h B hB).1 hBm
  exact hAB ⟨f.symm.trans g, by rw [← hf, ← hg, Set.image_image]; simp⟩

end Erdos668
