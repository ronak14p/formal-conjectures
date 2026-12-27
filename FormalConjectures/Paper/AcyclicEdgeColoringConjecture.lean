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
# The acyclic edge coloring conjecture

*References:*
* [Fi78] J. Fiamčík, *The acyclic chromatic class of a graph* (in Russian),
  Math. Slovaca 28 (1978), 139–145.
* [Bu79] M. I. Burnstein, *Every 4-valent graph has an acyclic 5-coloring* (in Russian),
  Soobšč. Akad. Nauk Gruzin. SSR 93 (1979), 21–24.
* [ASZ01] N. Alon, B. Sudakov, A. Zaks, *Acyclic edge colorings of graphs*,
  J. Graph Theory 37 (2001), 157–167. [doi:10.1002/jgt.1010](https://doi.org/10.1002/jgt.1010)
* Tao's optimization constant 55a:
  <https://teorth.github.io/optimizationproblems/constants/55a.html>,
  the asymptotic version $a'(G) \le C\Delta + o(\Delta)$, with known bounds.
-/

@[expose] public section

open SimpleGraph

namespace AcyclicEdgeColoringConjecture

/--
$G$ satisfies the acyclic edge coloring conjecture if it has an acyclic edge coloring with at most
`G.maxDegree + 2` colors.
-/
def AcyclicEdgeColoringConjectureFor {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  G.AcyclicEdgeColourable (G.maxDegree + 2)

/--
**The acyclic edge coloring conjecture (Fiamčík 1978 and Alon, Sudakov and Zaks 2001).**

Every finite simple graph $G$ with maximum degree $\Delta$ has an acyclic edge coloring with at most
$\Delta + 2$ colors, i.e. a proper edge coloring with no 2-colored cycle.

*Reference:* [ASZ01, Conjecture 1].
-/
@[category research open, AMS 5]
theorem acyclic_edge_coloring_conjecture :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      AcyclicEdgeColoringConjectureFor G := by
  sorry

/--
**The acyclic edge coloring conjecture holds for graphs with maximum degree at most 3.**

For maximum degree at most 2, the conjecture is trivial. For maximum degree 3, it follows from
[Bu79] applied to the line graph, as noted in [ASZ01].

*Reference:* [ASZ01, p. 159].
-/
@[category research solved, AMS 5]
theorem acyclic_edge_coloring_conjecture.variants.maxDegree_le_three :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ 3 →
        AcyclicEdgeColoringConjectureFor G := by
  intro V _ G _ hG
  classical
  let K := Fin (G.maxDegree + 2)
  let S (c : K → SimpleGraph V) (v : V) :=
    Finset.univ.filter fun i => ∃ w, (c i).Adj v w
  have mem {c : K → SimpleGraph V} {v : V} {i : K} :
      i ∈ S c v ↔ ∃ w, (c i).Adj v w := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  let good (H : SimpleGraph V) (c : K → SimpleGraph V) :=
    IsEdgeColouring H c ∧ IsAcyclicEdgeColouring c
  let paint (c : K → SimpleGraph V) (x y : V) (k i : K) :=
    if i = k then c i ⊔ edge x y else c i \ edge x y
  have add {H : SimpleGraph V} {c : K → SimpleGraph V} (hc : good H c)
      {x y : V} (hne : x ≠ y) {k : K} (hx : k ∉ S c x) (hy : k ∉ S c y)
      (safe : ∀ j u v, (c j).Adj x u → u ≠ y → k ∈ S c u →
        (c j).Adj y v → v ≠ x → k ∈ S c v → False) :
      good (H ⊔ edge x y) (paint c x y k) := by
    obtain ⟨⟨rfl, hd⟩, hp, ha⟩ := hc
    simp only [mem, not_exists] at hx hy
    have upd (i v w) : (paint c x y k i).Adj v w ↔
        (c i).Adj v w ∧ ¬(edge x y).Adj v w ∨ i = k ∧ (edge x y).Adj v w := by
      unfold paint
      grind [sdiff_adj]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · ext v w
      simp only [sup_adj, iSup_adj, upd]
      grind
    · simp only [SimpleGraph.disjoint_left, upd] at hd ⊢
      grind
    · simp only [IsProperEdgeColouring, upd, edge_adj] at hp ⊢
      grind
    · have ac (j : K) : ((c k ⊔ c j) \ edge x y ⊔ edge x y).IsAcyclic := by
        apply IsAcyclic.sup_edge_of_not_reachable _ ((ha k j).anti sdiff_le)
        intro hr
        have step {r s : V} (n : r ≠ s) (nk : ∀ w, ¬(c k).Adj r w)
            (reach : ((c k ⊔ c j) \ edge r s).Reachable r s) :
            ∃ u, (c j).Adj r u ∧ u ≠ s ∧ k ∈ S c u := by
          obtain ⟨p, h⟩ := reach.exists_isPath
          cases p with
          | nil => exact (n rfl).elim
          | @cons _ u _ hu p =>
            have e := hu.1.resolve_left (nk _)
            have un : u ≠ s := fun l => hu.2 ((edge_adj ..).mpr ⟨.inl ⟨rfl, l⟩, hu.ne⟩)
            refine ⟨u, e, un, ?_⟩
            cases p with
            | nil => exact (un rfl).elim
            | cons hw p =>
              exact mem.mpr ⟨_, hw.1.resolve_right fun l => ((Walk.cons_isPath_iff ..).mp h).2
                (List.mem_cons_of_mem _ ((p.mem_support_iff).mpr (.inl (hp j u _ _ e.symm l))))⟩
        obtain ⟨u, eu, nu, ku⟩ := step hne hx hr
        rw [edge_comm] at hr
        obtain ⟨v, ev, nv, kv⟩ := step hne.symm hy hr.symm
        exact safe j u v eu nu ku ev nv kv
      intro i j
      simp only [sdiff_sup_self] at ac
      unfold paint
      split_ifs
      · subst i j
        simpa using ac k
      · subst i
        exact (ac j).anti (by grind [le_iff_adj, sdiff_adj])
      · subst j
        exact (ac i).anti (by grind [le_iff_adj, sdiff_adj])
      · exact (ha i j).anti (sup_le_sup sdiff_le sdiff_le)
  obtain ⟨H, ⟨hHG, hc⟩, hmax⟩ := (Set.toFinite {H : SimpleGraph V |
      H ≤ G ∧ ∃ c, good H c}).exists_maximal
    ⟨⊥, bot_le, fun _ => ⊥, by simp [good, IsEdgeColouring, IsAcyclicEdgeColouring,
      IsProperEdgeColouring]⟩
  by_cases h : G ≤ H
  · obtain rfl := le_antisymm h hHG
    exact hc
  obtain ⟨x, y, hxy, hn⟩ := by
    simpa only [le_iff_adj, not_forall, Classical.not_imp] using h
  have block {c : K → SimpleGraph V} (h : good H c) (k : K) (hk : k ∈ (S c x ∪ S c y)ᶜ) :
      ∃ j, j ∈ S c x ∩ S c y ∧ ∃ u v, (c j).Adj x u ∧ k ∈ S c u ∧
        (c j).Adj y v ∧ k ∈ S c v := by
    obtain ⟨hx, hy⟩ := not_or.mp (mt Finset.mem_union.mpr (Finset.mem_compl.mp hk))
    by_contra he
    refine (H.lt_sup_edge x y hxy.ne hn).not_ge (hmax
      ⟨sup_le hHG ((edge_le_iff G).mpr (.inr hxy)), _, add h hxy.ne hx hy ?_⟩ le_sup_left)
    exact fun j u v eu _ ku ev _ kv => he ⟨j, Finset.mem_inter.mpr
      ⟨mem.mpr ⟨_, eu⟩, mem.mpr ⟨_, ev⟩⟩, u, v, eu, ku, ev, kv⟩
  obtain ⟨c, h, hmin⟩ := (Set.toFinite {c | good H c}).exists_minimalFor
    (fun c => S c x ∩ S c y) _ hc
  have sub {c} (h : good H c) {i : K} {v w : V} (e : (c i).Adj v w) : H.Adj v w :=
    h.1.1.symm ▸ iSup_adj.mpr ⟨i, e⟩
  have : Nonempty V := ⟨x⟩
  have bound {c} (h : good H c) (v : V) (t : Finset V) (ht : ∀ w, H.Adj v w → w ∈ t) :
      (S c v).card ≤ t.card := by
    choose! f hf using fun i (hi : i ∈ S c v) => mem.mp hi
    refine Finset.card_le_card_of_injOn f (fun i hi => ht _ (sub h (hf i hi))) ?_
    intro i hi j hj e
    exact of_not_not fun ne => SimpleGraph.disjoint_left.mp (h.1.2 i j ne)
      v (f j) (e ▸ hf i hi) (hf j hj)
  have small {v w : V} (vw : G.Adj v w) (nv : ¬H.Adj v w) :
      (S c v).card < G.maxDegree := by
    refine lt_of_le_of_lt (bound h v ((G.neighborFinset v).erase w) fun a ha =>
      Finset.mem_erase.mpr ⟨fun e => nv (e ▸ ha), (G.mem_neighborFinset ..).mpr (hHG ha)⟩) ?_
    exact (Finset.card_erase_lt_of_mem ((G.mem_neighborFinset ..).mpr vw)).trans_le
      ((G.card_neighborFinset_eq_degree _).trans_le (G.degree_le_maxDegree _))
  have sx := small hxy hn
  have sy := small hxy.symm (mt Adj.symm hn)
  have gap : (S c x ∩ S c y).card < (S c x ∪ S c y)ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := Finset.card_union_add_card_inter (S c x) (S c y)
    omega
  choose! f hf hb using block h
  obtain ⟨a, ha, b, hb', ab, eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to gap (f := f) (fun i hi => hf i hi)
  obtain ⟨u, v, eu, au, ev, av⟩ := hb a ha
  obtain ⟨u', v', eu', bu, ev', bv⟩ := hb b hb'
  rw [← eq] at eu' ev'
  rw [← h.2.1 _ _ _ _ eu eu'] at bu
  rw [← h.2.1 _ _ _ _ ev ev'] at bv
  obtain ⟨ax, ay⟩ := not_or.mp (mt Finset.mem_union.mpr (Finset.mem_compl.mp ha))
  obtain ⟨bx, by'⟩ := not_or.mp (mt Finset.mem_union.mpr (Finset.mem_compl.mp hb'))
  have recolor {C} (ok : good H C) {r s : V} (e : (C (f a)).Adj r s)
      (sr : (S C r).card < G.maxDegree) (ar : a ∉ S C r) (br : b ∉ S C r)
      (as' : a ∈ S C s) (bs : b ∈ S C s) :
      ∃ (t : K) (d : K → SimpleGraph V), good H d ∧ t ∉ S C r ∧ (d t).Adj r s ∧
        f a ∉ S d r ∧ f a ∉ S d s ∧ (∀ i ∈ S d r, i ≠ t → i ∈ S C r) ∧
        ∀ w, w ≠ r → w ≠ s → S d w = S C w ∧ ∀ i, (d i).Adj w = (C i).Adj w := by
    have ss := (bound ok s (G.neighborFinset s) fun _ l =>
      (G.mem_neighborFinset ..).mpr (hHG l)).trans
        ((G.card_neighborFinset_eq_degree _).trans_le (G.degree_le_maxDegree _))
    have js := mem.mpr ⟨_, e.symm⟩
    have jr := mem.mpr ⟨_, e⟩
    have gap' : (S C r ∪ S C s).card < (Finset.univ : Finset K).card := by
      have := Finset.card_union_add_card_inter (S C r) (S C s)
      have pos := Finset.card_pos.mpr ⟨f a, Finset.mem_inter.mpr ⟨jr, js⟩⟩
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card gap'
    obtain ⟨tr, ts⟩ := not_or.mp (mt Finset.mem_union.mpr ht)
    have nt : f a ≠ t := fun l => tr (l ▸ jr)
    have only : ((S C s).erase a |>.erase b).card ≤ 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ab.symm, bs⟩),
        Finset.card_erase_of_mem as']
      omega
    have keep {i} (hi : i ∈ S C r) (hi' : i ∈ S C s) :
        i ∈ ((S C s).erase a).erase b :=
      Finset.mem_erase.mpr ⟨fun l => br (l ▸ hi), Finset.mem_erase.mpr ⟨fun l => ar (l ▸ hi), hi'⟩⟩
    have col := add ok e.ne tr ts (by
      intro i u v l ne _ m _ _
      have ij := Finset.card_le_one_iff.mp only
        (keep (mem.mpr ⟨_, l⟩) (mem.mpr ⟨_, m⟩)) (keep jr js)
      exact ne (ok.2.1 _ _ _ _ (ij ▸ l) e))
    rw [sup_eq_left.mpr ((edge_le_iff H).mpr (.inr (sub ok e)))] at col
    refine ⟨t, _, col, tr, by simp [paint, edge_adj, e.ne], ?_, ?_, ?_, ?_⟩
    · simp only [mem, paint, ite_eq_right nt, sdiff_adj]
      exact fun ⟨_, l, n⟩ => n ((edge_adj ..).mpr ⟨.inl ⟨rfl, ok.2.1 _ _ _ _ l e⟩, l.ne⟩)
    · simp only [mem, paint, ite_eq_right nt, sdiff_adj]
      exact fun ⟨_, l, n⟩ => n ((edge_adj ..).mpr ⟨.inr ⟨rfl, ok.2.1 _ _ _ _ l e.symm⟩, l.ne⟩)
    · intro i hi it
      simp only [mem, paint, ite_eq_right it, sdiff_adj] at hi ⊢
      exact hi.imp fun _ h => h.1
    · intro w wr ws
      have same (i) : (paint C r s t i).Adj w = (C i).Adj w := by
        funext z
        simp [paint, apply_ite (fun g : SimpleGraph V => g.Adj w z), edge_adj, wr, ws]
      exact ⟨Finset.ext fun i => by rw [mem, mem, same], same⟩
  have yu : y ≠ u := fun l => hn (l.symm ▸ sub h eu)
  have xv : x ≠ v := fun l => hn (l.symm ▸ (sub h ev).symm)
  have uv : u ≠ v := fun l => hxy.ne (h.2.1 _ _ _ _ (l ▸ eu.symm) ev.symm)
  obtain ⟨t, d, hd, tx, dt, jx, ju, inc, rest⟩ := recolor h eu sx ax bx au bu
  obtain ⟨dy, dy'⟩ := rest y hxy.ne' yu
  have ty : t ∈ S c y := by
    by_contra nt
    apply jx
    refine (Finset.mem_inter.mp (hmin hd ?_ (hf a ha))).1
    simp only [dy, Finset.subset_iff, Finset.mem_inter]
    exact fun i ⟨ix, iy⟩ => ⟨inc _ ix (fun l => nt (l ▸ iy)), iy⟩
  have dv := (rest v xv.symm uv.symm).1
  have ed : (d (f a)).Adj y v := by rwa [dy']
  obtain ⟨r, p, hp, _, pr, jy, jv, inc', rest'⟩ :=
    recolor hd ed (dy.symm ▸ sy) (dy.symm ▸ ay) (dy.symm ▸ by') (dv.symm ▸ av) (dv.symm ▸ bv)
  obtain ⟨px, px'⟩ := rest' x hxy.ne xv
  obtain ⟨i, hi, w, z, iw, jw, iz, jz⟩ := block hp (f a) (by
    rw [Finset.mem_compl, Finset.mem_union, px]
    exact not_or.mpr ⟨jx, jy⟩)
  have ir : i ≠ r := fun l => jv (hp.2.1 _ _ _ _ (l ▸ iz) pr ▸ jz)
  have it : i ≠ t := by
    intro l
    rw [px', l] at iw
    rw [hd.2.1 _ _ _ _ iw dt, (rest' u yu.symm uv).1] at jw
    exact ju jw
  have one : ((S c y).erase t).card ≤ 1 := by
    rw [Finset.card_erase_of_mem ty]
    omega
  have iy := inc' _ (Finset.mem_inter.mp hi).2 ir
  rw [dy] at iy
  have ja := Finset.mem_inter.mp (hf a ha)
  have ji := Finset.card_le_one_iff.mp one
    (Finset.mem_erase.mpr ⟨fun l => tx (l ▸ ja.1), ja.2⟩) (Finset.mem_erase.mpr ⟨it, iy⟩)
  exact (jy (ji.symm ▸ (Finset.mem_inter.mp hi).2)).elim

end AcyclicEdgeColoringConjecture
