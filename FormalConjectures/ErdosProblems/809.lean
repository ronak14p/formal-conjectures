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
# Erdős Problem 809

*References:*
- [erdosproblems.com/809](https://www.erdosproblems.com/809)
- [BEGS89] Burr, S. A., Erdős, P., Graham, R. L. and Sós, V. T., *Maximal antiramsey graphs and
  the strong chromatic number*. J. Graph Theory (1989), 263-282.
- [Er91] Erdős, P., *Problems and results in combinatorial analysis and combinatorial number
  theory*. Graph theory, combinatorics, and applications, Vol. 1 (Kalamazoo, MI, 1988) (1991),
  397-406.
- [BCM26] Bucić, M., Chen, K. and Ma, J., *On a maximal anti-Ramsey conjecture of Burr, Erdős,
  Graham, and Sós*. arXiv:2603.18952 (2026).
- [Sh26] Shahab, A., *The Burr–Erdős–Graham–Sós conjecture for the seven-cycle* (2026).
  [PDF](https://github.com/Asad-Shahab/erdos-809-lean/blob/main/paper/erdos809_manuscript.pdf)
-/

@[expose] public section

namespace Erdos809

open SimpleGraph Filter Asymptotics

/--
$\chi_S(n, e, H)$ is the least $r$ such that some graph with $n$ vertices and $e$ edges has an
edge colouring with $r$ colours in which every copy of $H$ has distinct edge colours.
-/
noncomputable def strongChromaticNum {α : Type*} (H : SimpleGraph α) (n e : ℕ) : ℕ :=
  sInf {r | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = e ∧
    ∃ c : G.EdgeLabeling (Fin r), ∀ f : H.Copy G, IsRainbow f.toHom c}

/--
Is it true that, for all $k \geq 3$,
$$\chi_S(n, \lfloor n^2/4 \rfloor + 1, C_{2k+1}) \sim \frac{n^2}{8}?$$

Bucić, Chen, and Ma [BCM26] proved this for all $k \geq 4$, and Shahab [Sh26] proved the case
$k = 3$.

The [checked statement bridge](https://github.com/Asad-Shahab/erdos-809-lean/blob/15f8839e2a21f64fc5558714506ebba465926eda/Erdos809/Verification/FormalConjecturesBridge.lean#L37-L40)
relates the registered result to the formulation below.
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-09-000006&version=1"]
theorem erdos_809 : ∀ k, 3 ≤ k →
    (fun n ↦ (strongChromaticNum (cycleGraph (2 * k + 1)) n (n ^ 2 / 4 + 1) : ℝ)) ~[atTop]
      fun n ↦ (n : ℝ) ^ 2 / 8 := by
  sorry

/--
Burr, Erdős, Graham, and Sós [BEGS89] proved that
$\chi_S(n, \lfloor n^2/4 \rfloor + 1, C_{2k+1}) \gg_k n^2$ for every $k \geq 3$.
-/
@[category research solved, AMS 5]
theorem erdos_809.variants.burr_erdos_graham_sos (k : ℕ) (hk : 3 ≤ k) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop,
      c * n ^ 2 ≤ strongChromaticNum (cycleGraph (2 * k + 1)) n (n ^ 2 / 4 + 1) := by
  classical
  exact open Finset in by
    refine ⟨1 / 10000000000, by norm_num, eventually_atTop.2 ⟨1000000 * (k + 1), ?_⟩⟩
    intro n hn
    have hex : n ^ 2 / 4 + 1 ≤ (⊤ : SimpleGraph (Fin n)).edgeSet.ncard := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
        Fintype.card_fin, Nat.choose_two_right, Nat.mul_sub, mul_one, ← sq]
      have : 4 * n ≤ n ^ 2 := by nlinarith
      omega
    obtain ⟨T, hT, -, ht⟩ := Set.exists_subset_ncard_eq hex
    let F := fromEdgeSet T
    rw [edgeSet_top] at hT
    have hf := (edgeSet_fromEdgeSet T).trans
      (sdiff_eq_left.mpr (Set.subset_compl_iff_disjoint_right.mp hT))
    let L := Fintype.equivFin F.edgeSet
    obtain ⟨G, he, c, hc⟩ := Nat.sInf_mem
      (s := {r | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = n ^ 2 / 4 + 1 ∧
        ∃ c : G.EdgeLabeling (Fin r), ∀ f : (cycleGraph (2 * k + 1)).Copy G, IsRainbow f.toHom c})
      ⟨_, F, (congrArg Set.ncard hf).trans ht, L.1, fun f ↦ L.injective.comp f.mapEdgeSet.injective⟩
    let N (A : Finset (Fin n)) (x : Fin n) := A.filter (G.Adj x)
    let E (A B : Finset (Fin n)) := ∑ x ∈ A, card (N B x)
    have sym (A B) : E A B = E B A := by
      simp only [E, N, card_filter]
      exact sum_comm.trans (sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [adj_comm])
    have er {A : Finset (Fin n)} {x} (h : x ∈ A) (B) :
        E (A.erase x) B + card (N B x) = E A B := sum_erase_add _ _ h
    have tot : E univ univ = 2 * (n ^ 2 / 4 + 1) := by
      rw [← he, ← coe_edgeFinset, Set.ncard_coe_finset, ← sum_degrees_eq_twice_card_edges]
      simp [E, N, ← neighborFinset_eq_filter]
    let P (A : Finset (Fin n)) := 200 * E A A + n * card A - 100 * card A ^ 2
    obtain ⟨S, -, hs⟩ := univ.exists_max_image P univ_nonempty
    have h0 := hs univ (mem_univ _)
    simp [P, tot, ← sq] at h0
    have big : 100 * card S ^ 2 + n ^ 2 < 200 * E S S + n * card S := by omega
    have hm : n ≤ 12 * card S := by
      have ub : E S S ≤ card S * card S := sum_le_card_nsmul _ _ _ fun _ _ ↦ card_filter_le _ _
      by_contra! h
      nlinarith only [ub, big, Nat.mul_le_mul_left n h.le, Nat.mul_le_mul_left (card S) h.le]
    have deg (x) (hx : x ∈ S) : 10 * card (N S x) ≥ 4 * card S := by
      have h := Nat.sub_le_iff_le_add.mp (hs (S.erase x) (mem_univ _))
      have h' := Nat.sub_add_cancel (by omega : 100 * card S ^ 2 ≤ 200 * E S S + n * card S)
      have e := er hx (S.erase x)
      rw [sym S, show N (S.erase x) x = N S x by simp [N, filter_erase, erase_eq_of_notMem]] at e
      nlinarith only [h, h', e, er hx S, card_erase_add_one hx, hm, hn, hk]
    have sub (A x) : N A x ⊆ A := filter_subset _ _
    obtain ⟨x, hx, mx⟩ := S.exists_max_image (card ∘ N S) (card_pos.mp (by omega))
    obtain ⟨y, hy, z, hz, hyz⟩ : ∃ y ∈ N S x, ∃ z ∈ N S x, G.Adj y z := by
      by_contra! h
      have a : E (N S x) S ≤ card (N S x) * card (S \ N S x) :=
        sum_le_card_nsmul _ _ _ fun y hy ↦ card_le_card fun z hz ↦ mem_sdiff.mpr
          ⟨sub _ _ hz, fun hz' ↦ h y hy z hz' (mem_filter.mp hz).2⟩
      have b : E (S \ N S x) S ≤ card (S \ N S x) * card (N S x) :=
        sum_le_card_nsmul _ _ _ fun y hy ↦ mx y (mem_sdiff.mp hy).1
      have t : E (S \ N S x) S + E (N S x) S = E S S := sum_sdiff (sub S x)
      have l : card S ≤ n := by simpa using card_le_univ S
      nlinarith only [a, b, t, big, Nat.mul_le_mul_left n l, card_sdiff_add_card_eq_card (sub S x),
        sq_nonneg (2 * (card (N S x) : ℤ) - card S)]
    obtain ⟨q, b, hqb, hbook⟩ : ∃ q b, G.Adj q b ∧ card S / 20 ≤ card (N S q ∩ N S b) := by
      by_contra! h
      have hC := card_union_le (N S x ∩ N S z) (N S y ∩ N S z)
      rw [← union_inter_distrib_right] at hC
      have := card_le_card (union_subset (union_subset (sub S x) (sub S y)) (sub S z))
      have := card_union_add_card_inter (N S x) (N S y)
      have := card_union_add_card_inter (N S x ∪ N S y) (N S z)
      have := And.intro (deg x hx) (And.intro (deg y (sub _ _ hy)) (deg z (sub _ _ hz)))
      have := h y z hyz
      have := And.intro (h x y (mem_filter.mp hy).2) (h x z (mem_filter.mp hz).2)
      omega
    obtain ⟨A, hA, ha⟩ := exists_subset_card_eq hbook
    let B := S \ (A ∪ {q, b})
    let d := n / 10000
    have hd : 2 * k + 10 ≤ d := by omega
    have bd (x) (hx : x ∈ A) : card S / 4 ≤ card (N B x) := by
      have := deg x (sub _ _ (mem_inter.mp (hA hx)).1)
      have := card_le_card_sdiff_add_card (s := N S x) (t := A ∪ {q, b})
      have := card_union_le A {q, b}
      have : card ({q, b} : Finset (Fin n)) ≤ 2 := by simpa using card_insert_le q {b}
      rw [show N B x = N S x \ (A ∪ {q, b}) by simp only [B, N, sdiff_eq_filter, filter_comm]]
      omega
    let R (Z : Finset (Fin n) × Finset (Fin n)) := E Z.1 Z.2 - d * (card Z.1 + card Z.2)
    obtain ⟨⟨W, U⟩, hw, hmax⟩ := (A.powerset ×ˢ B.powerset).exists_max_image R ⟨(A, B), by simp⟩
    simp only [R, mem_product, mem_powerset, Prod.forall] at hw hmax
    have pos : d * (card W + card U) < E W U := by
      have hb : card B ≤ card S := card_le_card sdiff_subset
      have h1 : card A * (card S / 4) ≤ E A B := by simpa [E] using sum_le_sum bd
      have h2 : d * (card A + card B) < E A B := by
        have l : card A + card B < 10 * (card S / 4) := by omega
        nlinarith only [h1, Nat.mul_lt_mul_of_pos_left l
          (show 0 < d by omega), Nat.mul_le_mul_right (card S / 4) (show 10 * d ≤ card A by omega)]
      exact Nat.sub_pos_iff_lt.mp ((Nat.sub_pos_of_lt h2).trans_le (hmax A B (by simp)))
    have wdeg (w) (h : w ∈ W) : d ≤ card (N U w) := by
      have h1 := hmax (W.erase w) U ⟨(erase_subset _ _).trans hw.1, hw.2⟩
      have := er h U
      rw [← card_erase_add_one h, add_right_comm, mul_add d _ 1, mul_one] at h1 pos
      omega
    have udeg (u) (h : u ∈ U) : d ≤ card (N W u) := by
      have h1 := hmax W (U.erase u) ⟨hw.1, (erase_subset _ _).trans hw.2⟩
      have h2 := er h W
      rw [sym _ W, sym U W] at h2
      rw [← card_erase_add_one h, ← add_assoc, mul_add d _ 1, mul_one] at h1 pos
      omega
    have ends (w) (h : w ∈ W) : G.Adj q w ∧ G.Adj b w := by
      have h' := mem_inter.mp (hA (hw.1 h))
      exact ⟨(mem_filter.mp h'.1).2, (mem_filter.mp h'.2).2⟩
    have sep (u) (h : u ∈ U) : u ∉ W ∧ u ≠ q ∧ u ≠ b := by
      have h' := (Finset.mem_sdiff.mp (hw.2 h)).2
      simp only [mem_union, mem_insert, mem_singleton, not_or] at h'
      exact ⟨fun hu ↦ h'.1 (hw.1 hu), h'.2⟩
    let r := strongChromaticNum (cycleGraph (2 * k + 1)) n (n ^ 2 / 4 + 1)
    change G.EdgeLabeling (Fin r) at c
    have fresh {A : Finset (Fin n)} {v} (hv : d ≤ card (N A v)) (l : List (Fin n))
        (hl : l.length < d) : ∃ x ∈ A, G.Adj v x ∧ x ∉ l := by
      simpa [N, and_assoc] using exists_mem_notMem_of_card_lt_card
        (l.toFinset_card_le.trans_lt (hl.trans_le hv))
    obtain ⟨v, hv⟩ : W.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ by simp [h, E] at pos
    let D := (N U v).sigma fun u ↦ (N W u).erase v
    have data {u w} (h : Sigma.mk (β := fun _ : Fin n ↦ Fin n) u w ∈ D) :
        u ∈ U ∧ G.Adj v u ∧ w ≠ v ∧ w ∈ W ∧ G.Adj u w := by
      simpa only [D, N, mem_sigma, mem_erase, mem_filter, and_assoc] using h
    let color : D → Fin r := fun e ↦ c.get e.val.1 e.val.2 (data e.prop).2.2.2.2
    have inj : Function.Injective color := by
      rintro ⟨⟨u, w⟩, he⟩ ⟨⟨u', w'⟩, he'⟩ heq
      obtain ⟨hu, hvu, hwv, hw, huw⟩ := data he
      obtain ⟨hu', hvu', hwv', hw', huw'⟩ := data he'
      have same {a} (ha : a ∈ W) (p : G.Walk a q) (hp : p.IsPath)
          (j : ℕ) (hl : p.length + 2 * j = 2 * k)
          (h1 : s(u, w) ∈ p.edges) (h2 : s(u', w') ∈ p.edges) : s(u, w) = s(u', w') := by
        induction j generalizing a with
        | succ j ih =>
          have := p.length_support
          obtain ⟨i, hi, ai, hi'⟩ := fresh (wdeg a ha) p.support (by omega)
          obtain ⟨z, hz, iz, hz'⟩ := fresh (udeg i hi) p.support (by omega)
          exact ih hz (.cons iz.symm (.cons ai.symm p))
            ((hp.cons hi').cons (by simp [hz', iz.ne.symm]))
            (show p.length + 1 + 1 + 2 * j = 2 * k by omega) (by simp [h1]) (by simp [h2])
        | zero =>
          have key {i j : Fin (2 * k + 1)} (h : (j - i).val = 1) :
              G.Adj (p.getVert i) (p.getVert j) := by
            rcases lt_or_ge j i with hij | hij
            · rw [Fin.coe_sub_iff_lt.mpr hij] at h
              simpa only [show i.val = p.length by omega, show j.val = 0 by omega,
                p.getVert_length, p.getVert_zero] using (ends a ha).1
            rw [Fin.sub_val_of_le hij] at h
            rw [show j.val = i.val + 1 by omega]
            exact p.adj_getVert_succ (by omega)
          let f : (cycleGraph (2 * k + 1)).Copy G :=
            ⟨⟨(p.getVert ·), fun hij ↦ (cycleGraph_adj'.mp hij).elim (key · |>.symm) key⟩,
              fun i j hij ↦ Fin.ext (hp.getVert_injOn (x₁ := i.val) (x₂ := j.val)
                (show i.val ≤ p.length by omega) (show j.val ≤ p.length by omega) hij)⟩
          have lift {a b} (h : G.Adj a b) (hm : s(a, b) ∈ p.edges) :
              ∃ e, f.mapEdgeSet e = ⟨s(a, b), h⟩ := by
            obtain ⟨i, hi, hi'⟩ := p.mk_mem_edges_iff_exists.mp hm
            refine ⟨⟨s(⟨i, by omega⟩, ⟨i + 1, by omega⟩), cycleGraph_adj'.mpr (.inr ?_)⟩,
              Subtype.ext hi'⟩
            exact (Fin.sub_val_of_le (show i ≤ i + 1 by omega)).trans (Nat.add_sub_cancel_left ..)
          obtain ⟨e, h⟩ := lift huw h1
          obtain ⟨e', h'⟩ := lift huw' h2
          have eq : e = e' := hc f (show c (f.mapEdgeSet e) = c (f.mapEdgeSet e') by rwa [h, h'])
          exact congrArg Subtype.val (h.symm.trans ((congrArg f.mapEdgeSet eq).trans h'))
      have su := And.intro (sep u hu) (sep u' hu')
      have h : s(u, w) = s(u', w') := by
        have ew' := ends w' hw'
        have := And.intro (ends w hw) (ends v hv)
        rcases eq_or_ne u u' with rfl | huu
        · rcases eq_or_ne w w' with rfl | he
          · rfl
          refine same hw (.cons huw.symm (.cons huw' (.cons ew'.2.symm (.cons hqb.symm .nil))))
            ?_ (k - 2) (show 4 + 2 * (k - 2) = 2 * k by omega) (by simp) (by simp)
          simp [Walk.cons_isPath_iff]
          grind
        rcases eq_or_ne w w' with rfl | hww
        · obtain ⟨z, hz, huz, hz'⟩ := fresh (udeg u' hu') [w, v] (show 2 < d by omega)
          have ez := ends z hz
          refine same hv (.cons hvu (.cons huw (.cons huw'.symm (.cons huz
            (.cons ez.2.symm (.cons hqb.symm .nil)))))) ?_ (k - 3)
            (show 6 + 2 * (k - 3) = 2 * k by omega) (by simp) (by simp)
          simp [Walk.cons_isPath_iff]
          grind
        refine same hw (.cons huw.symm (.cons hvu.symm (.cons hvu' (.cons huw'
          (.cons ew'.2.symm (.cons hqb.symm .nil)))))) ?_ (k - 3)
          (show 6 + 2 * (k - 3) = 2 * k by omega) (by simp) (by simp)
        simp [Walk.cons_isPath_iff]
        grind
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (su.1.1 hw').elim
    have hlow : (d - 1) ^ 2 ≤ r := by
      refine le_trans ?_ (show card D ≤ r by simpa using Fintype.card_le_of_injective color inj)
      simp only [sq, D, card_sigma]
      refine (Nat.mul_le_mul_right (d - 1) ((Nat.sub_le d 1).trans (wdeg v hv))).trans ?_
      exact card_nsmul_le_sum _ _ _ fun u hu ↦
        (Nat.sub_le_sub_right (udeg u (sub _ _ hu)) 1).trans pred_card_le_card_erase
    have hnum : n ^ 2 ≤ 10000000000 * r := by
      nlinarith only [Nat.pow_le_pow_left (show n ≤ 100000 * (d - 1) by omega) 2, hlow]
    change _ ≤ (r : ℝ)
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by norm_num : (0 : ℝ) < 10000000000), mul_comm]
    exact_mod_cast hnum

/--
Bucić, Chen, and Ma [BCM26] proved that
$\chi_S(n, \lfloor n^2/4 \rfloor + 1, C_{2k+1}) \sim n^2/8$ for every $k \geq 4$.

The [independently checked Lean bridge](https://github.com/Asad-Shahab/erdos-809-lean/blob/15f8839e2a21f64fc5558714506ebba465926eda/Erdos809/Verification/FormalConjecturesBridge.lean#L21-L24)
proves this variant in the catalogue's formulation.
-/
@[category research solved, AMS 5]
theorem erdos_809.variants.bucic_chen_ma (k : ℕ) (hk : 4 ≤ k) :
    (fun n ↦ (strongChromaticNum (cycleGraph (2 * k + 1)) n (n ^ 2 / 4 + 1) : ℝ)) ~[atTop]
      fun n ↦ (n : ℝ) ^ 2 / 8 := by
  sorry

/--
Shahab [Sh26] proved that $\chi_S(n, \lfloor n^2/4 \rfloor + 1, C_7) \sim n^2/8$.

The [independently checked Lean bridge](https://github.com/Asad-Shahab/erdos-809-lean/blob/15f8839e2a21f64fc5558714506ebba465926eda/Erdos809/Verification/FormalConjecturesBridge.lean#L26-L34)
proves this variant in the catalogue's formulation.
-/
@[category research solved, AMS 5]
theorem erdos_809.variants.seven_cycle :
    (fun n ↦ (strongChromaticNum (cycleGraph 7) n (n ^ 2 / 4 + 1) : ℝ)) ~[atTop]
      fun n ↦ (n : ℝ) ^ 2 / 8 := by
  sorry

/--
Erdős and Simonovits proved (as reported in [BEGS89]) that
$\chi_S(n, \lfloor n^2/4 \rfloor + 1, C_5) = \lfloor n/2 \rfloor + 3$ for all large $n$.
-/
@[category research solved, AMS 5]
theorem erdos_809.variants.five_cycle :
    ∀ᶠ n in atTop, strongChromaticNum (cycleGraph 5) n (n ^ 2 / 4 + 1) = n / 2 + 3 := by
  sorry

end Erdos809
