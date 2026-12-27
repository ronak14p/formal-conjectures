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
# Tuza's conjecture

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Tuza%27s_conjecture)
* [Tu90] Tuza, Zs. (1990). "A conjecture on triangles of graphs." *Graphs Combin.* 6,
  pp. 373--380.
* [Ha99] Haxell, P. E. (1999). "Packing and covering triangles in graphs." *Discrete Math.*
  195, pp. 251--254.
* [Wa26] Wang, S. (2026). "A Bound Below 2.8 for Tuza's Conjecture."
  [arXiv:2609.13831](https://arxiv.org/abs/2609.13831).
* [Ka26] Kandasamy, A. (2026). "Tuza's Conjecture for Graphs of Maximum Degree at Most 10."
  [arXiv:2610.15269](https://arxiv.org/abs/2610.15269).
-/

@[expose] public section

namespace TuzaConjecture

variable {V : Type*}

/-- `C` is a **triangle cover** of `G`: a set of edges of `G` meeting every triangle of `G`.
Removing the edges of `C` from `G` leaves a triangle-free graph. -/
def IsTriangleCover (G : SimpleGraph V) (C : Set (Sym2 V)) : Prop :=
  C ⊆ G.edgeSet ∧ ∀ t : Finset V, G.IsNClique 3 t → ∃ e ∈ C, ∀ x ∈ e, x ∈ t

/-- `T` is a **triangle packing** of `G`: a set of pairwise edge-disjoint triangles of `G`.
Two distinct triangles are edge-disjoint exactly when they share at most one vertex. -/
def IsTrianglePacking (G : SimpleGraph V) (T : Set (Finset V)) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧
    ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → ((t₁ : Set V) ∩ (t₂ : Set V)).ncard ≤ 1

/-- The **triangle covering number** `τ(G)`: the least number of edges meeting every triangle
of `G`. -/
noncomputable def triangleCoverNumber (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ C : Set (Sym2 V), IsTriangleCover G C ∧ C.ncard = n}

/-- The **triangle packing number** `ν(G)`: the greatest number of pairwise edge-disjoint
triangles of `G`. -/
noncomputable def trianglePackingNumber (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n}

/-- The empty set of edges covers all triangles of a triangle-free graph. -/
@[category API, AMS 5]
lemma isTriangleCover_empty (G : SimpleGraph V) (h : G.CliqueFree 3) :
    IsTriangleCover G (∅ : Set (Sym2 V)) := by
  refine ⟨Set.empty_subset _, fun t ht => ?_⟩
  exact absurd ht (h t)

/-- A triangle-free graph has triangle covering number zero. -/
@[category API, AMS 5]
lemma triangleCoverNumber_eq_zero (G : SimpleGraph V) (h : G.CliqueFree 3) :
    triangleCoverNumber G = 0 :=
  Nat.le_zero.mp (Nat.sInf_le ⟨∅, isTriangleCover_empty G h, Set.ncard_empty _⟩)

/--
Tuza's conjecture (1981): every finite graph $G$ satisfies $\tau(G) \le 2\nu(G)$,
where $\tau(G)$ is its triangle covering number and $\nu(G)$ is its triangle packing number.
The bound would be sharp, for example for $K_4$ and $K_5$.
-/
@[category research open, AMS 5]
theorem tuza_conjecture {V : Type} [Fintype V] (G : SimpleGraph V) :
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
  sorry

/--
Haxell (1999): every finite graph satisfies $\tau(G) \le (66/23)\nu(G)$.

*Reference:* [Ha99].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000175"]
theorem tuza_conjecture.variants.haxell {V : Type} [Fintype V] (G : SimpleGraph V) :
    (triangleCoverNumber G : ℝ) ≤ 66 / 23 * trianglePackingNumber G := by
  sorry

/--
Wang (2026): every finite simple graph satisfies $\tau(G) \le (165/59)\nu(G)$.

*Reference:* [Wa26].
-/
@[category research solved, AMS 5]
theorem tuza_conjecture.variants.wang {V : Type} [Fintype V] (G : SimpleGraph V) :
    (triangleCoverNumber G : ℝ) ≤ 165 / 59 * trianglePackingNumber G := by
  open Finset in
    classical
    let ed (t : Finset V) := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ t
    let U (P : Finset (Finset V)) := P.biUnion ed
    let tri (t : Finset V) := G.IsNClique 3 t
    let pk (P : Finset (Finset V)) := (↑P : Set (Finset V)).PairwiseDisjoint ed
    have me {u v : V} {t : Finset V} : s(u,v) ∈ ed t ↔ G.Adj u v ∧ u ∈ t ∧ v ∈ t := by
      simp [ed, Sym2.mem_iff, or_imp, forall_and]
    have edge {u v : V} {t : Finset V} (ht : tri t) (hu : u ∈ t) (hv : v ∈ t)
        (hne : u ≠ v) : s(u,v) ∈ ed t := me.mpr ⟨ht.1 hu hv hne, hu, hv⟩
    have en {t : Finset V} (ht : tri t) : (ed t).card = 3 := by
      obtain ⟨x, y, z, a, b, c, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
      have he : ed {x,y,z} = {s(x,y),s(x,z),s(y,z)} := by
        ext e
        induction e using Sym2.inductionOn with
        | _ u v =>
          simp only [me, mem_insert, mem_singleton, Sym2.eq_iff]
          grind [SimpleGraph.Adj.symm]
      simp [he,a.ne,b.ne,c.ne,a.ne.symm,c.ne.symm]
    have jp {P : Finset (Finset V)} (hp : pk P) {p q : Finset V} (h : p ∈ P) (k : q ∈ P)
        {e : Sym2 V} (x : e ∈ ed p) (y : e ∈ ed q) : p = q :=
      pairwiseDisjoint_iff.mp hp h k ⟨e, mem_inter.mpr ⟨x, y⟩⟩
    have cup {P : Finset (Finset V)} (hp : pk P) (hv : ∀ p ∈ P, tri p) :
        (U P).card = 3 * P.card := by
      rw [show U P = P.biUnion ed from rfl, card_biUnion hp, sum_const_nat (fun p h ↦ en (hv p h)),
        mul_comm]
    have lo {P : Finset (Finset V)} (hp : pk P) (hv : ∀ p ∈ P, tri p) :
        P.card ≤ trianglePackingNumber G := by
      refine le_csSup ⟨Nat.card (Finset V), ?_⟩ ⟨↑P, ⟨hv, ?_⟩, Set.ncard_coe_finset _⟩
      · exact fun _ ⟨s,_,e⟩ ↦ e ▸ Set.ncard_le_card s
      intro p a q b neq
      apply (Set.ncard_le_one (by toFinite_tac)).mpr
      rintro u ⟨i,j⟩ v ⟨k,l⟩
      by_contra n
      exact neq (jp hp a b (edge (hv p a) i k n) (edge (hv q b) j l n))
    have hi (C : Finset (Sym2 V)) (h : ∀ t, tri t → ¬Disjoint (ed t) C) :
        triangleCoverNumber G ≤ C.card := by
      apply le_trans _ (card_le_card (show C ∩ G.edgeFinset ⊆ C from inter_subset_left))
      refine Nat.sInf_le ⟨↑(C ∩ G.edgeFinset), ⟨?_, ?_⟩, Set.ncard_coe_finset _⟩
      · exact fun _ he ↦ SimpleGraph.mem_edgeFinset.mp (mem_inter.mp he).2
      intro t ht
      obtain ⟨e, he, hc⟩ := not_disjoint_iff.mp (h t ht)
      exact ⟨e, mem_inter.mpr ⟨hc, (mem_filter.mp he).1⟩, (mem_filter.mp he).2⟩
    have page {t : Finset V} {u v : V} (ht : tri t) (he : s(u,v) ∈ ed t) :
        ∃ x, x ≠ u ∧ x ≠ v ∧ t = {x,u,v} := by
      obtain ⟨adj,hu,hv⟩ := me.mp he
      obtain ⟨x,hx,n⟩ := exists_mem_notMem_of_card_lt_card
        (show ({u,v} : Finset V).card < t.card by simp [ht.2,adj.ne])
      simp only [mem_insert,mem_singleton,not_or] at n
      exact ⟨x,n.1,n.2,(eq_of_subset_of_card_le (by simp [insert_subset_iff,hx,hu,hv])
        (by simp [ht.2,n.1,n.2,adj.ne])).symm⟩
    have wing {t : Finset V} {u v x : V} (p : Finset V) (ep : p = {x,u,v})
        (hs : s(u,v) ∉ ed t) (hs' : G.Adj u v) (hit : ¬Disjoint (ed t) (ed p)) :
        x ∈ t ∧ (u ∈ t ∨ v ∈ t) := by
      obtain ⟨e, a, b⟩ := not_disjoint_iff.mp hit
      induction e using Sym2.inductionOn with
      | _ i j =>
        obtain ⟨a, it, jt⟩ := me.mp a
        obtain ⟨_, ip, jp'⟩ := me.mp b
        have n := a.ne
        rw [me] at hs
        clear * - n it jt ip jp' hs hs' ep
        grind (genLocal := 0)
    have mu {P : Finset (Finset V)} {e : Sym2 V} : e ∈ U P ↔ ∃ p ∈ P, e ∈ ed p := mem_biUnion
    have inc {P : Finset (Finset V)} {p : Finset V} (h : p ∈ P) : ed p ⊆ U P :=
      subset_biUnion_of_mem ed h
    have mono {P Q : Finset (Finset V)} (h : P ⊆ Q) : U P ⊆ U Q :=
      biUnion_subset_biUnion_of_subset_left ed h
    have join {P Q : Finset (Finset V)} (h : pk P) (k : pk Q) (d : Disjoint (U P) (U Q))
        (v : ∀ p ∈ P, tri p) : pk (P ∪ Q) ∧ (P ∪ Q).card = P.card + Q.card := by
      have c {p q : Finset V} (a : p ∈ P) (b : q ∈ Q) := d.mono (inc a) (inc b)
      refine ⟨?_, card_union_of_disjoint (disjoint_left.mpr fun p a b ↦ ?_)⟩
      · intro p a q b ne
        exact (mem_union.mp a).elim (fun i ↦ (mem_union.mp b).elim (fun j ↦ h i j ne) (c i))
          (fun i ↦ (mem_union.mp b).elim (fun j ↦ (c j i).symm) (fun j ↦ k i j ne))
      · have := en (v p a)
        rw [disjoint_self.mp (c a b)] at this
        contradiction
    let valid (L : Finset V → Prop) (P : Finset (Finset V)) := pk P ∧ ∀ p ∈ P, L p
    have add {L : Finset V → Prop} {P : Finset (Finset V)} {t : Finset V} (h : valid L P)
        (ht : tri t) (l : L t) (d : Disjoint (ed t) (U P)) :
        valid L (insert t P) ∧ (insert t P).card = P.card + 1 := by
      have j := join (P := {t}) (by simp [pk]) h.1 (by simpa [U] using d) (by simpa using ht)
      refine ⟨⟨by simpa using j.1, ?_⟩, by simpa [add_comm] using j.2⟩
      simpa [l] using h.2
    have emp (L : Finset V → Prop) : valid L ∅ := by simp [valid, pk]
    have best {α : Type} [Fintype α] (p : α → Prop) (f : α → ℕ) (h : ∃ x, p x) :
        ∃ x, p x ∧ ∀ y, p y → f y ≤ f x := by
      obtain ⟨x, hx⟩ := h
      simpa using (univ.filter p).exists_max_image f ⟨x, by simp [hx]⟩
    have maximal {L : Finset V → Prop} {P : Finset (Finset V)} (h : valid L P)
        (m : ∀ Q, valid L Q → Q.card ≤ P.card) {t : Finset V} (ht : tri t) (l : L t) :
        ¬Disjoint (ed t) (U P) := by
      intro d
      obtain ⟨v,c⟩ := add h ht l d
      exact (Nat.not_succ_le_self _) (c ▸ m _ v)
    have nepage {p q : Finset V} {e : Sym2 V} (hp : tri p) (k : ∀ a ∈ ed p, a ∈ ed q → a = e) :
        p ≠ q := by
      rintro rfl
      have s : ed p ⊆ {e} := fun a h ↦ mem_singleton.mpr (k a h h)
      have := card_le_card s
      rw [en hp, card_singleton] at this
      contradiction
    -- A spare page meets the two packings only on its spine.
    let spare (L : Finset V → Prop) (P Q : Finset (Finset V)) (e : Sym2 V) :=
      ∃ r, L r ∧ e ∈ ed r ∧ ∀ a ∈ ed r, a ∈ U P ∪ U Q → a = e
    have book [Nonempty V] {L : Finset V → Prop} (lt : ∀ t, L t → tri t)
        {P Q : Finset (Finset V)} (vp : valid L P) (vq : valid L Q)
        (maxp : ∀ K, valid L K → K.card ≤ P.card)
        (s : Finset V → Sym2 V) (hs : ∀ q ∈ Q, s q ∈ ed q ∧ s q ∈ U P ∧
          ∀ e ∈ ed q, e ∈ U P → e = s q) :
        ∃ (D H : Finset (Finset V)) (u v x y : Finset V → V),
          D ⊆ P ∧ D.card + Q.card = P.card ∧ H ⊆ Q ∧
          (∀ q ∈ H, ¬spare L P Q (s q)) ∧
          (∀ q ∈ H, u q ≠ v q ∧ x q ≠ u q ∧ x q ≠ v q ∧ y q ≠ u q ∧ y q ≠ v q ∧ x q ≠ y q) ∧
          ∀ t, tri t → (∀ K, valid L K → K.card = P.card → ¬Disjoint (ed t) (U K)) →
            Disjoint (ed t) (U D) → Disjoint (ed t) (Q.image s) →
            ∃ q ∈ H, s(x q,y q) ∈ ed t ∧ (u q ∈ t ∨ v q ∈ t) ∧
              ∀ e ∈ ed t, e ∉ U P ∪ U Q → e = s(x q,y q) := by
      choose! p pm pe using fun q h ↦ mu.mp (hs q h).2.1
      -- Maximality forces distinct second pages to pair with distinct first pages.
      let D := P \ Q.image p
      have dp : D ⊆ P := sdiff_subset
      have pc : D.card + (Q.image p).card = P.card :=
        card_sdiff_add_card_eq_card (image_subset_iff.mpr pm)
      have dj {q r : Finset V} (hq : q ∈ Q) (hr : r ∈ P) {e : Sym2 V}
          (eq : e ∈ ed q) (er : e ∈ ed r) : p q = r := by
        have he := (hs q hq).2.2 e eq (inc hr er)
        exact jp vp.1 (pm q hq) hr (pe q hq) (he ▸ er)
      have ds {q : Finset V} (hq : q ∈ Q) : Disjoint (ed q) (U D) := by
        refine disjoint_left.mpr fun e a b ↦ ?_
        obtain ⟨r, hr, er⟩ := mu.mp b
        exact (mem_sdiff.mp hr).2 (mem_image.mpr ⟨q,hq,dj hq (dp hr) a er⟩)
      have vd : valid L D := ⟨fun _ a _ b ↦ vp.1 (dp a) (dp b), fun r h ↦ vp.2 r (dp h)⟩
      have glue {K : Finset (Finset V)} (vk : valid L K) (d : ∀ k ∈ K, Disjoint (ed k) (U D)) :
          valid L (D ∪ K) ∧ (D ∪ K).card = D.card + K.card := by
        have di : Disjoint (U D) (U K) := (disjoint_biUnion_right _ _ _).mpr fun k h ↦ (d k h).symm
        have j := join vd.1 vk.1 di (fun r h ↦ lt r (vd.2 r h))
        exact ⟨⟨j.1, fun r h ↦ (mem_union.mp h).elim (vd.2 r) (vk.2 r)⟩, j.2⟩
      obtain ⟨vj,cj⟩ := glue vq fun _ h ↦ ds h
      have cl : (Q.image p).card = Q.card :=
        le_antisymm card_image_le (by simpa only [cj,← pc,Nat.add_le_add_iff_left] using maxp _ vj)
      have pi := card_image_iff.mp cl
      have desc (q : Finset V) (h : q ∈ Q) : ∃ u v x y : V, s q = s(u,v) ∧ G.Adj u v ∧
          p q = {x,u,v} ∧ q = {y,u,v} ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ x ≠ y := by
        obtain ⟨⟨u,v⟩,eu⟩ := Sym2.mk_surjective (s q)
        change s(u,v) = s q at eu
        obtain ⟨a,b⟩ := And.intro (pe q h) (hs q h).1
        have n := nepage (lt q (vq.2 q h)) fun e k l ↦ (hs q h).2.2 e k (inc (pm q h) l)
        rw [← eu] at a b
        obtain ⟨x,i,j,ep⟩ := page (lt _ (vp.2 _ (pm q h))) a
        obtain ⟨y,k,l,eq⟩ := page (lt _ (vq.2 _ h)) b
        exact ⟨u,v,x,y,eu.symm,(me.mp a).1,ep,eq,i,j,k,l,fun xy ↦ n (eq.trans (xy ▸ ep.symm))⟩
      choose! u v x y data using desc
      let H := Q.filter fun q ↦ ¬spare L P Q (s q)
      refine ⟨D,H,u,v,x,y,dp,cl ▸ pc,filter_subset _ _,fun _ h ↦ (mem_filter.mp h).2,
        fun q h ↦ ⟨(data q (mem_filter.mp h).1).2.1.ne,(data q (mem_filter.mp h).1).2.2.2.2⟩,?_⟩
      intro t ht mt td ts
      by_contra bad
      -- Avoiding the spine costs two edges to hit both pages. Only one book can need a spare.
      let hit (q : Finset V) := ¬Disjoint (ed t) (ed (p q)) ∧ ¬Disjoint (ed t) (ed q)
      let B (q : Finset V) := ed (p q) ∪ ed q
      have own {q : Finset V} (h : q ∈ Q) {e : Sym2 V} (b : e ∈ B q) :
          (∀ r ∈ P, e ∈ ed r → p q = r) ∧ (∀ r ∈ Q, e ∈ ed r → q = r) := by
        rcases mem_union.mp b with a|a
        · exact ⟨fun _ k l ↦ jp vp.1 (pm _ h) k a l, fun _ k l ↦ pi h k (dj k (pm _ h) l a).symm⟩
        · exact ⟨fun _ k l ↦ dj h k a l, fun _ k l ↦ jp vq.1 h k a l⟩
      have onlyq {q r : Finset V} (h : q ∈ Q) (k : r ∈ Q) {e : Sym2 V}
          (b : e ∈ B q) (c : e ∈ B r) : q = r := by
        rcases mem_union.mp c with a|a
        · exact pi h k ((own h b).1 _ (pm _ k) a)
        · exact (own h b).2 _ k a
      have out {q : Finset V} (h : q ∈ Q) := fun a ↦ disjoint_left.mp ts a (mem_image_of_mem s h)
      have two {q : Finset V} (h : q ∈ Q) (k : hit q) : 2 ≤ (ed t ∩ B q).card := by
        obtain ⟨e,a,b⟩ := not_disjoint_iff.mp k.1
        obtain ⟨f,c,d⟩ := not_disjoint_iff.mp k.2
        have ne : e ≠ f := by
          rintro rfl
          exact out h ((hs q h).2.2 e d (inc (pm _ h) b) ▸ a)
        exact one_lt_card.mpr ⟨e,mem_inter.mpr ⟨a, mem_union_left _ b⟩,
          f,mem_inter.mpr ⟨c, mem_union_right _ d⟩,ne⟩
      have uniq {q r : Finset V} (h : q ∈ Q) (k : r ∈ Q) (n : q ≠ r) (a : hit q) (b : hit r) :
          False := by
        have d : Disjoint (ed t ∩ B q) (ed t ∩ B r) := disjoint_left.mpr fun _ i j ↦
          n (onlyq h k (mem_inter.mp i).2 (mem_inter.mp j).2)
        have l : ((ed t ∩ B q) ∪ (ed t ∩ B r)).card ≤ (ed t).card :=
          card_le_card (union_subset inter_subset_left inter_subset_left)
        rw [card_union_of_disjoint d, en ht] at l
        exact absurd ((Nat.add_le_add (two h a) (two k b)).trans l) (by decide)
      -- Choose a page disjoint from t in every book unless an opposite edge covers t.
      have sel q (h : q ∈ Q) : ∃ r, L r ∧ Disjoint (ed t) (ed r) ∧
          ∀ e ∈ ed r, e ∈ B q ∨ (e ∉ U P ∪ U Q ∧ hit q) := by
        by_cases a : Disjoint (ed t) (ed (p q))
        · exact ⟨p q, vp.2 _ (pm _ h), a, fun _ i ↦ .inl (mem_union_left _ i)⟩
        by_cases b : Disjoint (ed t) (ed q)
        · exact ⟨q, vq.2 _ h, b, fun _ i ↦ .inl (mem_union_right _ i)⟩
        obtain ⟨eu, adj, ep, eq, i, j, k, l, n⟩ := data q h
        have st : s(u q,v q) ∉ ed t := eu ▸ out h
        obtain ⟨xt,uv⟩ := wing _ ep st adj a
        have xy := edge ht xt (wing _ eq st adj b).1 n
        have all : ∀ z ∈ t, z = x q ∨ z = y q ∨ z = u q ∨ z = v q := by
          obtain ⟨w,_,_,et⟩ := page ht xy
          clear * - et uv i j k l
          grind
        have sr : spare L P Q (s q) := by
          by_contra no
          apply bad
          refine ⟨q,mem_filter.mpr ⟨h,no⟩,xy,uv,?_⟩
          intro e he hn
          induction e using Sym2.inductionOn with
          | _ i' j' =>
            obtain ⟨a',it,jt⟩ := me.mp he
            have ip : ¬(i' ∈ p q ∧ j' ∈ p q) :=
              fun hh ↦ hn (mem_union_left _ (inc (pm _ h) (me.mpr ⟨a',hh⟩)))
            have iq : ¬(i' ∈ q ∧ j' ∈ q) := fun hh ↦ hn (mem_union_right _ (inc h (me.mpr ⟨a',hh⟩)))
            have ii := all i' it
            have jj := all j' jt
            rw [Sym2.eq_iff]
            clear * - ii jj ip iq ep eq
            grind
        obtain ⟨r, lr, er, ar⟩ := sr
        have nr : r ≠ p q := nepage (lt _ lr) fun e c d ↦ ar e c (mem_union_left _ (inc (pm _ h) d))
        have nq : r ≠ q := nepage (lt _ lr) fun e c d ↦ ar e c (mem_union_right _ (inc h d))
        refine ⟨r,lr,?_,?_⟩
        · obtain ⟨z,m,o,ez⟩ := page (lt _ lr) (show s(u q,v q) ∈ ed r from eu ▸ er)
          by_contra d
          have w := all z (wing r ez st adj d).1
          clear * - w m o nr nq ep eq ez
          grind
        · intro e he
          by_cases g : e ∈ U P ∪ U Q
          · exact .inl (mem_union_right _ ((ar e he g).symm ▸ (hs q h).1))
          exact .inr ⟨g,a,b⟩
      choose! g gl gd ge using sel
      have gi {q r : Finset V} (h : q ∈ Q) (k : r ∈ Q) {e : Sym2 V}
          (a : e ∈ ed (g q)) (b : e ∈ ed (g r)) : q = r := by
        have sub {w : Finset V} (hw : w ∈ Q) : B w ⊆ U P ∪ U Q :=
          union_subset_union (inc (pm _ hw)) (inc hw)
        rcases ge q h e a with c|c
        all_goals rcases ge r k e b with d|d
        · exact onlyq h k c d
        · exact (d.1 (sub h c)).elim
        · exact (c.1 (sub k d)).elim
        · exact Classical.byContradiction fun n ↦ uniq h k n c.2 d.2
      have vg : valid L (Q.image g) := by
        refine ⟨pairwiseDisjoint_iff.mpr ?_, by simpa only [forall_mem_image] using gl⟩
        intro r hr w hw
        obtain ⟨i, a, rfl⟩ := mem_image.mp hr
        obtain ⟨j, b, rfl⟩ := mem_image.mp hw
        rintro ⟨e, he⟩
        exact congrArg g (gi a b (mem_inter.mp he).1 (mem_inter.mp he).2)
      have cg : (Q.image g).card = Q.card := by
        apply card_image_iff.mpr
        intro q h r k a
        obtain ⟨e,he⟩ := card_pos.mp (show 0 < (ed (g q)).card by simp [en (lt _ (gl _ h))])
        exact gi h k he (a ▸ he)
      have gg : ∀ w ∈ Q.image g, Disjoint (ed w) (U D) := by
        rw [forall_mem_image]
        intro q h
        refine disjoint_left.mpr fun e a b ↦ ?_
        obtain ⟨r,hr,er⟩ := mu.mp b
        rcases ge q h e a with c|c
        · exact (mem_sdiff.mp hr).2 (mem_image.mpr ⟨q,h,(own h c).1 r (dp hr) er⟩)
        · exact c.1 (mem_union_left _ (mono dp b))
      obtain ⟨va,ca⟩ := glue vg gg
      apply mt _ va (by omega)
      simpa only [U,disjoint_biUnion_right,forall_mem_union,forall_mem_image]
        using And.intro ((disjoint_biUnion_right _ _ _).mp td) gd
    let Z : Finset (V → Bool) := univ
    let mc (f : V → Bool) : Sym2 V → Prop :=
      Sym2.lift ⟨fun u v ↦ f u = f v, fun _ _ ↦ propext eq_comm⟩
    have mc' (f : V → Bool) (u v : V) : mc f s(u,v) ↔ f u = f v := Iff.rfl
    have hitmc (f : V → Bool) {t : Finset V} (h : tri t) : ∃ e ∈ ed t, mc f e := by
      obtain ⟨x,y,z,a,b,c,rfl⟩ := SimpleGraph.is3Clique_iff.mp h
      by_cases i : f x = f y
      · exact ⟨_,me.mpr ⟨a,by simp,by simp⟩,(mc' _ _ _).mpr i⟩
      by_cases j : f x = f z
      · exact ⟨_,me.mpr ⟨b,by simp,by simp⟩,(mc' _ _ _).mpr j⟩
      refine ⟨_,me.mpr ⟨c,by simp,by simp⟩,(mc' _ _ _).mpr ?_⟩
      exact (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c) _ _ _ i j
    -- Flipping a single vertex halves every invariant family of colorings.
    let flip (v : V) (f : V → Bool) := Function.update f v (!f v)
    have half (x v : V) (hv : v ≠ x) (R : (V → Bool) → Prop)
        [DecidablePred R] (inv : ∀ f, R (flip v f) ↔ R f) :
        2 * (Z.filter fun f ↦ R f ∧ f x = f v).card = (Z.filter R).card := by
      let A := Z.filter R
      let b (f : V → Bool) := f x = f v
      have iff' f : b (flip v f) ↔ ¬b f := by
        simp [b,flip,hv.symm]
        exact (by decide : ∀ a b : Bool, a = !b ↔ a ≠ b) _ _
      have inv' f : flip v (flip v f) = f := by simp [flip]
      have e : (A.filter b).card = (A.filter fun f ↦ ¬b f).card := by
        apply card_bij' (fun f _ ↦ flip v f) (fun f _ ↦ flip v f)
        all_goals simp [A,Z,inv,iff',inv']
      have c := card_filter_add_card_filter_not (s := A) b
      rw [← e, ← two_mul] at c
      simpa only [A,filter_filter,b] using c
    have avg {α : Type} (S : Finset α) (R : (V → Bool) → α → Prop) (k : ℕ)
        [dr : ∀ f a, Decidable (R f a)]
        (hr : ∀ a ∈ S, 8 * (Z.filter fun f ↦ R f a).card ≤ k * Z.card) :
        ∑ f ∈ Z, 8 * (S.filter (R f)).card ≤ S.card * (k * Z.card) := by
      have sc (f : V → Bool) : (S.filter (R f)).card = ∑ a ∈ S, if R f a then 1 else 0 := by simp
      simp_rw [sc, mul_sum]
      rw [sum_comm]
      apply le_trans (sum_le_sum (g := fun _ ↦ k * Z.card) ?_)
      · simp
      intro a ha
      rw [← mul_sum, sum_boole]
      exact hr a ha
    have avgM (S : Finset (Sym2 V)) (hs : ↑S ⊆ G.edgeSet) :
        ∑ f ∈ Z, 8 * (S.filter (mc f)).card ≤ S.card * (4 * Z.card) := by
      refine avg S mc 4 ?_
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        have n := (G.mem_edgeSet.mp (hs he)).ne
        have c := half x y n.symm (fun _ ↦ True) (fun _ ↦ Iff.rfl)
        simp only [true_and, filter_true] at c
        simp only [mc']
        omega
    -- Charge the opposite edge when its ends agree but all four vertices do not.
    let charge (u v x y : Finset V → V) (f : V → Bool) (q : Finset V) :=
      f (x q) = f (y q) ∧ ¬(f (x q) = f (u q) ∧ f (x q) = f (v q))
    have avgX (H : Finset (Finset V)) (u v x y : Finset V → V)
        (h : ∀ q ∈ H, u q ≠ v q ∧ x q ≠ u q ∧ x q ≠ v q ∧ y q ≠ u q ∧ y q ≠ v q ∧ x q ≠ y q) :
        ∑ f ∈ Z, 8 * (H.filter (charge u v x y f)).card ≤ H.card * (3 * Z.card) := by
      refine avg H (charge u v x y) 3 ?_
      intro q hq
      obtain ⟨uv,xu,xv,yu,yv,xy⟩ := h q hq
      have a := half (x q) (y q) xy.symm (fun _ ↦ True) fun _ ↦ Iff.rfl
      simp only [true_and,filter_true] at a
      let A (f : V → Bool) := f (x q) = f (y q)
      let B (f : V → Bool) := f (x q) = f (u q)
      let C (f : V → Bool) := f (x q) = f (v q)
      have b := half (x q) (u q) xu.symm A (by simp [A,flip,xu,yu])
      have c := half (x q) (v q) xv.symm (fun f ↦ A f ∧ B f) (by simp [A,B,flip,xv,yv,uv])
      have d := card_filter_add_card_filter_not (s := Z.filter A) (fun f ↦ B f ∧ C f)
      simp only [filter_filter, ← and_assoc] at d
      dsimp only [A,B,C,charge] at b c d ⊢
      omega
    rcases isEmpty_or_nonempty V with i|i
    · have z := hi ∅ fun t h ↦ isEmptyElim (SimpleGraph.is3Clique_iff.mp h).choose
      rw [card_empty] at z
      rw [Nat.eq_zero_of_le_zero z, Nat.cast_zero]
      positivity
    let _ : Nonempty (Sym2 V) := ⟨s(Classical.choice i, Classical.choice i)⟩
    have interSize {P : Finset (Finset V)} (vp : pk P) (O : Finset (Sym2 V)) {n : ℕ}
        (c : ∀ p ∈ P, (ed p ∩ O).card = n) : (U P ∩ O).card = n * P.card := by
      unfold U
      rw [biUnion_inter,card_biUnion (vp.mono (fun _ ↦ inter_subset_left)),sum_const_nat c,mul_comm]
    have us {P : Finset (Finset V)} : ↑(U P) ⊆ G.edgeSet := by
      intro e h
      obtain ⟨p,_,a⟩ := mu.mp h
      exact SimpleGraph.mem_edgeFinset.mp (mem_filter.mp a).1
    -- The edges of P are old. A packs triangles with exactly one old edge.
    obtain ⟨P,vp,mp⟩ := best (valid tri) card ⟨∅,emp _⟩
    let O := U P
    have co : O.card = 3 * P.card := cup vp.1 vp.2
    have meet {t : Finset V} (h : tri t) : ¬Disjoint (ed t) O := maximal vp mp h h
    let one (t : Finset V) := tri t ∧ (ed t ∩ O).card = 1
    obtain ⟨A,va,ma⟩ := best (valid one) card ⟨∅,emp _⟩
    have at' t h := (va.2 t h).1
    have ca := cup va.1 at'
    choose! old eo using fun t h ↦ card_eq_one.mp (va.2 t h).2
    have so t (h : t ∈ A) : old t ∈ ed t ∧ old t ∈ O ∧ ∀ e ∈ ed t, e ∈ O → e = old t := by
      have eq := eo t h
      have z := mem_inter.mp (show old t ∈ ed t ∩ O by simp [eq])
      exact ⟨z.1,z.2,fun _ a b ↦ mem_singleton.mp (eq ▸ mem_inter.mpr ⟨a,b⟩)⟩
    have I₁ : triangleCoverNumber G + A.card ≤ 3 * P.card := by
      obtain ⟨D,H,u,v,x,y,dp,dc,hq,_,_,bk⟩ := book (fun _ h ↦ h) vp ⟨va.1,at'⟩ mp old so
      have h := hi (U D ∪ A.image old ∪ H.image fun q ↦ s(x q,y q)) (by
        intro t ht dis
        rw [disjoint_union_right, disjoint_union_right] at dis
        have block K (vk : valid tri K) (ck : K.card = P.card) :=
          maximal vk (fun r vr ↦ ck.symm ▸ mp r vr) ht ht
        obtain ⟨q,hq',e,_⟩ := bk t ht block dis.1.1 dis.1.2
        exact disjoint_left.mp dis.2 e (mem_image_of_mem _ hq'))
      have cd := cup (P := D) (fun _ a _ b ↦ vp.1 (dp a) (dp b)) (fun r a ↦ vp.2 r (dp a))
      have l := card_le_card hq
      clear * - h cd dc l
      grind only [card_union_le,card_image_le]
    let res (t : Finset V) := tri t ∧ Disjoint (ed t) (U A)
    let two (t : Finset V) := res t ∧ (ed t \ O).card = 1
    have tt t (h : two t) := h.1.1
    have classify {t : Finset V} (ht : res t) {e : Sym2 V} (he : e ∈ ed t) (ne : e ∉ O) :
        two t := by
      have hp := card_pos.mpr (show (ed t \ O).Nonempty from ⟨e,mem_sdiff.mpr ⟨he,ne⟩⟩)
      obtain ⟨f,a,b⟩ := not_disjoint_iff.mp (meet ht.1)
      have hq := card_pos.mpr (show (ed t ∩ O).Nonempty from ⟨f,mem_inter.mpr ⟨a,b⟩⟩)
      have hn : (ed t ∩ O).card ≠ 1 := fun c ↦ maximal va ma ht.1 ⟨ht.1,c⟩ ht.2
      have h := (card_sdiff_add_card_inter (ed t) O).trans (en ht.1)
      exact ⟨ht,by omega⟩
    choose! red er using (fun t (h : two t) ↦ card_eq_one.mp h.2)
    have rs {t : Finset V} (h : two t) :
        red t ∈ ed t ∧ red t ∉ O ∧ ∀ e ∈ ed t, e ∉ O → e = red t := by
      have eq := er t h
      have z := mem_sdiff.mp (show red t ∈ ed t \ O by simp [eq])
      exact ⟨z.1,z.2,fun _ a b ↦ mem_singleton.mp (eq ▸ mem_sdiff.mpr ⟨a,b⟩)⟩
    let blue (K : Finset (Finset V)) := U K ∩ O
    have cb {K : Finset (Finset V)} (vk : valid two K) : (blue K).card = 2 * K.card := by
      apply interSize vk.1
      intro p h
      have c := card_sdiff_add_card_inter (ed p) O
      rw [(vk.2 p h).2,en (tt p (vk.2 p h))] at c
      omega
    -- Maximize the number of type-two pages B, then the size of the extension M.
    obtain ⟨B₀,v₀,m₀⟩ := best (valid two) card ⟨∅,emp _⟩
    let extn (D : Finset (Finset V)) := valid res D ∧
      ∃ K, valid two K ∧ K.card = B₀.card ∧ Disjoint (U K) (U D)
    obtain ⟨M,⟨vm,B,vb,nb,bm⟩,mm⟩ := best extn card ⟨∅,emp _,B₀,v₀,rfl,by simp [U]⟩
    have mb K (h : valid two K) : K.card ≤ B.card := nb.symm ▸ m₀ K h
    have bm' := join vb.1 vm.1 bm (fun t h ↦ tt t (vb.2 t h))
    have cm := cup vm.1 fun t h ↦ (vm.2 t h).1
    have sub : A.card + B.card + M.card ≤ P.card := by
      have all t (h : t ∈ B ∪ M) : res t := (mem_union.mp h).elim (fun a ↦ (vb.2 t a).1) (vm.2 t)
      have di : Disjoint (U A) (U (B ∪ M)) :=
        (disjoint_biUnion_right _ _ _).mpr fun t h ↦ (all t h).2.symm
      obtain ⟨j,c⟩ := join va.1 bm'.1 di at'
      have l := mp (A ∪ (B ∪ M)) ⟨j,fun t h ↦ (mem_union.mp h).elim (at' t) (fun a ↦ (all t a).1)⟩
      simpa only [c,bm'.2,← add_assoc] using l
    let L (t : Finset V) := two t ∧ Disjoint (ed t) (U M)
    have lt t (h : L t) := tt t h.1
    have bl : valid L B := ⟨vb.1,fun t h ↦ ⟨vb.2 t h,bm.mono_left (inc h)⟩⟩
    have ml K (h : valid L K) := mb K ⟨h.1,fun _ a ↦ (h.2 _ a).1⟩
    have block {t : Finset V} (h : res t) (d : two t ∨ Disjoint (ed t) (U M))
        (K : Finset (Finset V)) (v : valid L K) (c : K.card = B.card) : ¬Disjoint (ed t) (U K) := by
      have vk : valid two K := ⟨v.1,fun r a ↦ (v.2 r a).1⟩
      rcases d with a|a
      · exact maximal vk (fun W w ↦ c.symm ▸ mb W w) h.1 a
      intro dis
      obtain ⟨vj,cj⟩ := add vm h.1 h a
      have dk : Disjoint (U K) (U M) := (disjoint_biUnion_left _ _ _).mpr fun r b ↦ (v.2 r b).2
      have md : Disjoint (U K) (U (insert t M)) := by
        rw [show U (insert t M) = ed t ∪ U M by simp [U],disjoint_union_right]
        exact ⟨dis.symm,dk⟩
      exact (Nat.not_succ_le_self _) (cj ▸ mm _ ⟨vj,K,vk,c.trans nb,md⟩)
    let S (t : Finset V) := L t ∧ Disjoint (ed t) (blue B)
    obtain ⟨Q,vq,mq⟩ := best (valid S) card ⟨∅,emp _⟩
    have ql : valid L Q := ⟨vq.1,fun _ a ↦ (vq.2 _ a).1⟩
    have qt : valid two Q := ⟨vq.1,fun _ a ↦ (ql.2 _ a).1⟩
    have onlyR {t : Finset V} {K : Finset (Finset V)} (h : two t) (d : Disjoint (ed t) (blue K))
        {e : Sym2 V} (a : e ∈ ed t) (b : e ∈ U K) : e = red t :=
      (rs h).2.2 e a (fun i ↦ disjoint_left.mp d a (mem_inter.mpr ⟨b,i⟩))
    have spine q (h : q ∈ Q) : red q ∈ ed q ∧ red q ∈ U B ∧ ∀ e ∈ ed q, e ∈ U B → e = red q := by
      have w := qt.2 q h
      obtain ⟨e,a,b⟩ := not_disjoint_iff.mp (maximal vb mb (tt _ w) w)
      have k := (vq.2 q h).2
      exact ⟨(rs w).1,onlyR w k a b ▸ b,fun _ ↦ onlyR w k⟩
    obtain ⟨D,H,u,v,x,y,dp,dc,hq,hno,hxy,bk⟩ := book lt bl ql ml red spine
    have vd : valid two D := ⟨fun _ a _ b ↦ vb.1 (dp a) (dp b),fun t h ↦ vb.2 t (dp h)⟩
    let opp (q : Finset V) := s(x q,y q)
    -- H records the books with no spare. Only those books need their opposite edge.
    have I₃ : triangleCoverNumber G + 2 * Q.card ≤ 3 * P.card + H.card := by
      have h := hi (U A ∪ U M ∪ U D ∪ Q.image red ∪ H.image opp) (by
        intro t ht dis
        simp only [disjoint_union_right] at dis
        obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := dis
        obtain ⟨q,k,r,_⟩ := bk t ht (block ⟨ht,a⟩ (.inr b)) c d
        exact disjoint_left.mp e r (mem_image_of_mem opp k))
      have cd := cup vd.1 fun t a ↦ tt t (vd.2 t a)
      clear * - h ca cm cd dc sub
      grind only [card_union_le,card_image_le]
    -- Cover the blue edges instead. A surviving page would be a spare, so omit H’s spines.
    have I₄ : triangleCoverNumber G + B.card + H.card ≤ 3 * P.card + 3 * Q.card := by
      let R := (Q \ H).image red
      have h := hi (U A ∪ U M ∪ blue B ∪ blue Q ∪ R) (by
        intro t ht dis
        simp only [disjoint_union_right] at dis
        obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := dis
        obtain ⟨j,ta,tb⟩ := not_disjoint_iff.mp (block ⟨ht,a⟩ (.inr b) B bl rfl)
        have w := classify ⟨ht,a⟩ ta (fun o ↦ disjoint_left.mp c ta (mem_inter.mpr ⟨tb,o⟩))
        obtain ⟨f,r,k⟩ := not_disjoint_iff.mp (maximal vq mq ht ⟨⟨w,b⟩,c⟩)
        obtain ⟨q,l,m⟩ := mu.mp k
        have z := (rs (qt.2 q l)).2.2 f m (fun o ↦ disjoint_left.mp d r (mem_inter.mpr ⟨k,o⟩))
        have nh : q ∉ H := by
          intro i
          apply hno q i
          refine ⟨t,⟨w,b⟩,z ▸ r,fun g s i ↦ ?_⟩
          rw [← z,onlyR w d r k]
          exact (mem_union.mp i).elim (onlyR w c s) (onlyR w d s)
        exact disjoint_left.mp e r (mem_image.mpr ⟨q,mem_sdiff.mpr ⟨l,nh⟩,z.symm⟩))
      have cr := card_sdiff_add_card_eq_card hq
      obtain ⟨b,q⟩ := And.intro (cb vb) (cb qt)
      clear * - h ca cm b q cr sub
      unfold R at h
      grind only [card_union_le,card_image_le]
    -- Keep W outright and average the remaining cover over all vertex two-colorings.
    let W := blue D
    let Y := (O \ U A) \ W
    let N := U B \ O
    have ny : ↑Y ⊆ G.edgeSet := fun _ a ↦ us (P := P) (mem_sdiff.mp (mem_sdiff.mp a).1).1
    have nn : ↑N ⊆ G.edgeSet := fun _ a ↦ us (P := B) (mem_sdiff.mp a).1
    have nq : Q.image red ⊆ N :=
      image_subset_iff.mpr fun q a ↦ mem_sdiff.mpr ⟨(spine q a).2.1,(rs (qt.2 q a)).2.1⟩
    have cy : Y.card + W.card + A.card ≤ 3 * P.card := by
      have w : W ⊆ O \ U A := by
        intro e he
        obtain ⟨a,b⟩ := mem_inter.mp he
        obtain ⟨t,j,k⟩ := mu.mp a
        exact mem_sdiff.mpr ⟨b,disjoint_left.mp (vd.2 t j).1.2 k⟩
      have l := interSize va.1 O fun p h ↦ (va.2 p h).2
      rw [inter_comm,one_mul] at l
      unfold Y
      rw [card_sdiff_add_card_eq_card w]
      have := card_sdiff_add_card_inter O (U A)
      omega
    have cover (f : V → Bool) :
        triangleCoverNumber G ≤ (U A).card + W.card + (Y.filter (mc f)).card +
          (N.filter (mc f)).card + (H.filter (charge u v x y f)).card := by
      let J := Y.filter (mc f)
      let K := N.filter (mc f)
      let R := H.filter (charge u v x y f)
      have h := hi (U A ∪ W ∪ J ∪ K ∪ R.image opp) (by
        intro t ht dis
        simp only [disjoint_union_right] at dis
        obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := dis
        have fresh {g : Sym2 V} (s : g ∈ ed t) (r : mc f g) : g ∉ O ∧ g ∉ N := by
          exact ⟨fun o ↦ disjoint_left.mp c s (mem_filter.mpr ⟨mem_sdiff.mpr
            ⟨mem_sdiff.mpr ⟨o,disjoint_left.mp a s⟩,disjoint_left.mp b s⟩,r⟩),
            fun n ↦ disjoint_left.mp d s (mem_filter.mpr ⟨n,r⟩)⟩
        obtain ⟨g,s,r⟩ := hitmc f ht
        obtain ⟨no,n⟩ := fresh s r
        have w := classify ⟨ht,a⟩ s no
        have dn : Disjoint (ed t) N := by
          refine disjoint_left.mpr fun j h k ↦ ?_
          have eq := ((rs w).2.2 g s no).trans ((rs w).2.2 j h (mem_sdiff.mp k).2).symm
          exact n (eq.symm ▸ k)
        have dd : Disjoint (ed t) (U D) := by
          refine disjoint_left.mpr fun j h k ↦ ?_
          have z : j ∉ O := fun o ↦ disjoint_left.mp b h (mem_inter.mpr ⟨k,o⟩)
          exact disjoint_left.mp dn h (mem_sdiff.mpr ⟨mono dp k,z⟩)
        obtain ⟨q,i,l,z,k⟩ := bk t ht (block ⟨ht,a⟩ (.inl w)) dd (dn.mono_right nq)
        have eq := k g s (by
          intro a'
          rcases mem_union.mp a' with a'|a'
          · exact n (mem_sdiff.mpr ⟨a',no⟩)
          obtain ⟨q',h',k'⟩ := mu.mp a'
          exact n (nq (mem_image.mpr ⟨q',h',((rs (qt.2 q' h')).2.2 g k' no).symm⟩)))
        have xy := (mc' f (x q) (y q)).mp (eq ▸ r)
        have ch : charge u v x y f q := by
          refine ⟨xy,fun h ↦ ?_⟩
          have m := (me.mp l).2.1
          have ne (w' : V) (hw : w' ∈ t) (nw : x q ≠ w')
              (ny' : y q ≠ w') (cw : f (x q) = f w') : False := by
            have j := edge ht m hw nw
            have o := (fresh j ((mc' _ _ _).mpr cw)).1
            have e' := ((rs w).2.2 _ j o).trans (((rs w).2.2 g s no).symm.trans eq)
            rw [Sym2.eq_iff] at e'
            exact e'.elim (fun h ↦ ny' h.2.symm) (fun h ↦ nw h.2.symm)
          obtain ⟨_,xu,xv,yu,yv,_⟩ := hxy q i
          exact z.elim (fun hz ↦ ne _ hz xu yu h.1) (fun hz ↦ ne _ hz xv yv h.2)
        exact disjoint_left.mp e l (mem_image_of_mem opp (mem_filter.mpr ⟨i,ch⟩)))
      change _ ≤ _ + _ + J.card + K.card + R.card
      clear * - h
      grind only [card_union_le,card_image_le]
    have I₂ : 8 * triangleCoverNumber G + 8 * Q.card ≤
        12 * P.card + 20 * A.card + 12 * B.card + 3 * H.card := by
      have a := sum_le_sum (s := Z) fun f _ ↦ Nat.mul_le_mul_left 8 (cover f)
      simp only [mul_add,sum_add_distrib,sum_const,smul_eq_mul] at a
      have d : 8 * triangleCoverNumber G ≤
          8 * (U A).card + 8 * W.card + 4 * Y.card + 4 * N.card + 3 * H.card := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < Z.card from card_pos.mpr univ_nonempty)
        linarith only [a,avgM Y ny,avgM N nn,avgX H u v x y hxy]
      have n := card_sdiff_add_card_inter (U B) O
      rw [cup vb.1 (fun t h ↦ tt t (vb.2 t h)), show (U B ∩ O).card = _ from cb vb] at n
      unfold N at d
      have c : W.card = 2 * D.card := cb vd
      omega
    obtain ⟨h,j⟩ := And.intro (card_le_card hq) (lo vp.1 vp.2)
    -- Weights 20, 1, 19, 12 leave a saving of 10 times the number of books with a spare.
    have k : 59 * triangleCoverNumber G ≤ 165 * trianglePackingNumber G := by omega
    have l : 59 * (triangleCoverNumber G : ℝ) ≤ 165 * trianglePackingNumber G := by
      exact_mod_cast k
    linarith only [l]

/--
Kandasamy (2026): every finite simple graph with maximum degree at most $10$ satisfies
$\tau(G) \le 2\nu(G)$.

*Reference:* [Ka26].
-/
@[category research solved, AMS 5]
theorem tuza_conjecture.variants.maxDegree_le_ten {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 10) :
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
  sorry

/--
**Tuza's conjecture for triangle-free graphs.**

A triangle-free graph needs no edges to cover its triangles, so the conjectured inequality
holds trivially.
-/
@[category test, AMS 5]
theorem tuza_conjecture.variants.triangle_free {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : G.CliqueFree 3) :
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
  rw [triangleCoverNumber_eq_zero G h]
  exact Nat.zero_le _

end TuzaConjecture
