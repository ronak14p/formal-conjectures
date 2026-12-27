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
# Erdős Problem 1015

*References:*
- [erdosproblems.com/1015](https://www.erdosproblems.com/1015)
- [BES75] Burr, S. A., Erdős, P. and Spencer, J. H., *Ramsey theorems for multiple copies of
  graphs*. Trans. Amer. Math. Soc. (1975), 87-99.
- [Er71] Erdős, P., *Some unsolved problems in graph theory and combinatorial analysis*.
  Combinatorial Mathematics and its Applications (Proc. Conf., Oxford, 1969) (1971), 97-109.
- [Mo66b] Moon, J. W., *Disjoint triangles in chromatic graphs*. Math. Mag. (1966), 259-261.
-/

@[expose] public section

open Filter

namespace Erdos1015

local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

/--
`CanLeave t n b` means that in any two-colouring of the edges of $K_n$ there are vertex disjoint
monochromatic copies of $K_t$ (not necessarily of the same colour) that cover all but at most $b$
vertices.

A two-colouring is given by a graph `G` on `Fin n`: the edges of `G` are red and the edges of
`Gᶜ` are blue.
-/
def CanLeave (t n b : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ∃ P : Finset (Finset (Fin n)),
    (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
    (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
    n - (P.biUnion id).card ≤ b

/--
$f(t, n)$ is the minimal $b$ such that, in any two-colouring of the edges of $K_n$, the vertices
can be covered by vertex disjoint monochromatic copies of $K_t$ with at most $b$ vertices
remaining.
-/
noncomputable def f (t n : ℕ) : ℕ :=
  sInf {b | CanLeave t n b}

/--
The value of $f(t, n)$ for large $n$: $R(t,t-1)-1+x$, where $0\leq x<t$ and
$n\equiv R(t,t-1)-1+x\pmod{t}$.
-/
noncomputable def erdos_1015.answer (t n : ℕ) : ℕ :=
  R(t, t - 1) - 1 + (n - (R(t, t - 1) - 1)) % t

/--
Let $f(t)$ be minimal such that, in any two-colouring of the edges of $K_n$, the vertices can be
partitioned into vertex disjoint monochromatic copies of $K_t$ (not necessarily the same colour)
with at most $f(t)$ vertices remaining. Estimate $f(t)$.

A question of Moon [Mo66b]. The answer depends on $n$, and Erdős presumably intended $n$ to be
sufficiently large depending on $t$. Burr, Erdős, and Spencer [BES75] proved that, for $t\geq 3$
and $n$ sufficiently large depending on $t$, the answer is $R(t,t-1)-1+x$, where $0\leq x<t$ is
such that $n\equiv R(t,t-1)-1+x\pmod{t}$.

The number of remaining vertices is always congruent to $n$ modulo $t$. For $t=3$ the value is
at most $4$, which is the result of Moon [Mo66b].
-/
@[category research solved, question value, AMS 5]
theorem erdos_1015 :
    ∀ t ≥ 3, ∀ᶠ n in atTop, f t n = erdos_1015.answer t n := by
  open SimpleGraph Finset in
  classical
  intro t ht
  have B {n} (G : SimpleGraph (Fin n)) (a b : ℕ) (U : Finset (Fin n))
      (h : G.CliqueFreeOn U a) (k : Gᶜ.CliqueFreeOn U b) : #U < (a+b).choose a := by
    induction a generalizing b U with | zero => cases h (empty_subset _) (by simp) | succ a i =>
    induction b generalizing U with | zero => cases k (empty_subset _) (by simp) | succ b j =>
    obtain rfl | ⟨x, hx⟩ := U.eq_empty_or_nonempty
    · simpa using Nat.choose_pos (show a + 1 ≤ a + 1 + (b + 1) by omega)
    let V := U.erase x
    have p := i (b+1) (V.filter (G.Adj x))
      ((h.of_succ _ hx).subset _ (by grind [mem_neighborSet])) (k.subset _ (by grind))
    have q := j (V.filter fun y ↦ ¬G.Adj x y) (h.subset _ (by grind))
      ((k.of_succ _ hx).subset _ (by grind [mem_neighborSet, compl_adj]))
    have := card_filter_add_card_filter_not (s := V) (G.Adj x)
    grind [card_erase_of_mem, Nat.choose_succ_succ']
  let r := R(t, t - 1) - 1
  let s := (t+t).choose t
  let m := s*t+1
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop ((m+m).choose m)] with n hn hm
  let Q := {i | ∀ G : SimpleGraph (Fin i), completeGraph (Fin t) ⊑ G ∨
    completeGraph (Fin (t-1)) ⊑ Gᶜ}
  have E : R(t, t - 1) ∈ Q := Nat.sInf_mem (s := Q) ⟨(t+(t-1)).choose t, fun G ↦ by
    simp only [← not_cliqueFree_iff_top_isContained, or_iff_not_imp_left, not_not]
    exact fun h k ↦ by simpa using B G _ _ univ h.cliqueFreeOn k.cliqueFreeOn⟩
  let M := fun (G : SimpleGraph (Fin n)) K ↦ G.IsNClique t K ∨ Gᶜ.IsNClique t K
  have D (G) (P : Finset (Finset (Fin n))) (d : (P : Set (Finset (Fin n))).PairwiseDisjoint id)
      (h : ∀ K ∈ P, M G K) : n - #(P.biUnion id) ≡ erdos_1015.answer t n [MOD t] := by
    have dv : t ∣ #(P.biUnion id) := (card_biUnion d).symm ▸
      dvd_sum fun K k ↦ dvd_of_eq ((h K k).elim (·.2.symm) (·.2.symm))
    refine (dv.modEq_zero_nat.sub_left (by simpa using card_le_univ (P.biUnion id))
      (Nat.zero_le _)).trans ?_
    change n - 0 ≡ r + (n-r)%t [MOD t]
    rw [Nat.sub_zero, Nat.ModEq, Nat.add_mod_mod, Nat.add_sub_of_le hn]
  have A : CanLeave t n (erdos_1015.answer t n) := fun F ↦ by
    obtain ⟨G, e, C, c⟩ : ∃ G : SimpleGraph (Fin n), (G = F ∨ G = Fᶜ) ∧ ∃ C, G.IsNClique m C := by
      by_contra! h
      exact hm.not_gt (by
        simpa using B F m m univ (fun K _ ↦ h F (.inl rfl) K) (fun K _ ↦ h Fᶜ (.inr rfl) K))
    have pack (V C : Finset (Fin n)) (h : C ⊆ V) (g : G.IsClique C)
        (z : #(V \ C) ≤ r ∨ min s #(V \ C) * t < #C) :
        ∃ P : Finset (Finset (Fin n)), (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        (∀ K ∈ P, M G K) ∧ P.biUnion id ⊆ V ∧ #V - #(P.biUnion id) < r+t := by
      induction V using Finset.strongInductionOn generalizing C with | _ V i =>
      by_cases done : #V < r+t
      · exact ⟨∅, by simp, by simp, by simp, by simpa⟩
      set U := V \ C
      have uv : U ⊆ V := sdiff_subset
      have split : #U + #C = #V := card_sdiff_add_card_eq_card h
      obtain ⟨K, a, b, w⟩ : ∃ K ⊆ V, M G K ∧
          (#U ≤ r ∨ K ⊆ U ∨ #U < s ∧ ¬Disjoint U K) := by
        by_cases u : #U ≤ r
        · obtain ⟨K, l, j⟩ := exists_subset_card_eq (show t ≤ #C by omega)
          exact ⟨K, l.trans h, .inl ⟨g.subset l, j⟩, .inl u⟩
        by_contra! f
        have p : G.CliqueFreeOn U t := fun K l j ↦ (f K ((coe_subset.mp l).trans uv) (.inl j)).2.1 l
        have y : #U < s := B G _ _ U p fun K l j ↦ (f K ((coe_subset.mp l).trans uv) (.inr j)).2.1 l
        have l : #U*t < #C := (min_eq_right y.le) ▸ z.resolve_left u
        have out {K} (k : K ⊆ V) (b : M G K) := disjoint_left.mp ((f K k b).2.2 y)
        have ht' : t-1+1 = t := by omega
        let N := fun x ↦ C.filter (G.Adj x)
        have q (x) (hx : x ∈ U) : #(N x) ≤ t := by
          by_contra! d
          obtain ⟨S, k, j⟩ := exists_subset_card_eq (show t-1 ≤ #(N x) by omega)
          have a : G.IsNClique (t-1) S := ⟨g.subset (k.trans (filter_subset _ _)), j⟩
          exact out (insert_subset (uv hx) ((k.trans (filter_subset _ _)).trans h))
            (.inl (ht' ▸ a.insert fun v hv ↦ (mem_filter.mp (k hv)).2)) hx (mem_insert_self ..)
        obtain ⟨x, hx, nx⟩ := not_subset.mp (mt card_le_card
          ((card_biUnion_le_card_mul U N t q).trans_lt l).not_ge)
        have j : Gᶜ.CliqueFreeOn U (t-1) := fun S k d ↦ by
          obtain ⟨v, hv⟩ := card_pos.mp (d.2.symm ▸ (show 0 < t-1 by omega))
          have ca : ∀ v ∈ S, Gᶜ.Adj x v := fun v hv ↦
            ⟨ne_of_mem_of_not_mem hx (mem_sdiff.mp (k hv)).2, fun e ↦
              nx (mem_biUnion.mpr ⟨v, k hv, mem_filter.mpr ⟨hx, e.symm⟩⟩)⟩
          exact out (insert_subset (h hx) ((coe_subset.mp k).trans uv))
            (.inr (ht' ▸ d.insert ca)) (k hv) (mem_insert_of_mem hv)
        let e := (Fin.castLEEmb (show R(t, t - 1) ≤ #U by omega)).trans U.equivFin.symm.toEmbedding
        let o := Embedding.comap e (G.induce U)
        have eq : (G.induce U)ᶜ = Gᶜ.induce U := by
          ext
          simp only [induce_adj, compl_adj, ne_eq, Subtype.ext_iff]
        simp only [← cliqueFree_induce_iff, ← eq] at p j
        exact (E _).elim (fun v ↦ v.not_cliqueFree (p.comap o.isContained))
          fun v ↦ v.not_cliqueFree (j.comap (Embedding.complEquiv o).isContained)
      have kt := b.elim (·.card_eq) (·.card_eq)
      obtain ⟨P, d, p, l, j⟩ := i (V \ K) (sdiff_ssubset a (card_pos.mp (by omega)))
        (C \ K) (sdiff_subset_sdiff h le_rfl) (g.subset sdiff_subset) (by
          rw [show (V \ K) \ (C \ K) = U \ K from ext fun x ↦ by grind only [Finset.mem_sdiff]]
          have le : #(U \ K) ≤ #U := card_le_card sdiff_subset
          rcases z with z | z
          · exact .inl (le.trans z)
          rcases w with u | u | ⟨v, u⟩
          · exact .inl (le.trans u)
          · rw [sdiff_eq_self_of_disjoint (disjoint_sdiff.mono_right u)]
            exact .inr ((Nat.mul_le_mul_right t (min_le_min_left s le)).trans_lt z)
          have d := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp u)
          have := card_sdiff_add_card_inter U K
          have := Nat.mul_le_mul_right t (show min s #(U \ K) + 1 ≤ min s #U by omega)
          rw [add_mul, one_mul] at this
          have := le_card_sdiff K C
          omega)
      have u : Disjoint K (P.biUnion id) := disjoint_sdiff.mono_right l
      refine ⟨insert K P, ?_, (forall_mem_insert ..).mpr ⟨b, p⟩,
        by simp [a, l.trans sdiff_subset], ?_⟩
      · simpa only [coe_insert] using d.insert (i := K)
          (fun x hx _ ↦ (disjoint_biUnion_right ..).mp u x hx)
      simpa only [biUnion_insert, id_eq, card_union_of_disjoint u, ← Nat.sub_sub,
        ← card_sdiff_of_subset a] using j
    obtain ⟨P, d, p, _, l⟩ := pack univ C (subset_univ _) c.1
      (.inr (c.2.symm ▸ Nat.lt_succ_of_le (Nat.mul_le_mul_right t (min_le_left _ _))))
    refine ⟨P, d, by grind [compl_compl], (D G P d p).le_of_lt_add ?_⟩
    simpa [erdos_1015.answer, r, add_assoc] using
      l.trans_le (Nat.add_le_add_right (Nat.le_add_right r ((n-r)%t)) t)
  refine le_antisymm (Nat.sInf_le (s := {b | CanLeave t n b}) A) ?_
  have bad : r ∉ Q := fun h ↦ (h ⊥).elim (fun l ↦ l.not_cliqueFree (cliqueFree_bot (by omega)))
    fun l ↦ l.not_cliqueFree (cliqueFree_of_card_lt (by
      have : R(t, t - 1) ≤ r := Nat.sInf_le (s := Q) h
      simpa using (show r < t-1 by omega)))
  simp only [Q, Set.mem_ofPred, ← not_cliqueFree_iff_top_isContained, not_forall, not_or,
    not_not] at bad
  obtain ⟨H, a, b⟩ := bad
  let e := Fin.castLEEmb hn
  let U := univ.map e
  let G := H.map e ⊔ fromRel fun x y ↦ x ∉ U ∧ y ∉ U
  obtain ⟨P, d, p, l⟩ := (Nat.sInf_mem (s := {b | CanLeave t n b}) ⟨_, A⟩) G
  have sub : P.biUnion id ⊆ Uᶜ := by
    simp only [subset_iff, mem_biUnion, id_eq, mem_compl]
    rintro x ⟨K, k, hx⟩ h
    rcases p K k with ⟨u, v⟩ | ⟨u, v⟩
    · refine ((isNClique_map_iff (by omega)).mp
        (show (H.map e).IsNClique t K from ⟨?_, v⟩)).elim fun S y ↦ a S y.1
      simp only [isClique_iff, Set.Pairwise, mem_coe, G, sup_adj, map_adj, fromRel_adj,
        U, Finset.mem_map, mem_univ] at u h ⊢
      grind
    · have w : #(K \ U) ≤ 1 := card_le_one_iff.mpr (by
        simp only [isClique_iff, Set.Pairwise, mem_coe, G, compl_adj, sup_adj, fromRel_adj] at u
        grind)
      have := card_sdiff_add_card_inter K U
      refine ((isNClique_map_iff (by omega)).mp (show (Hᶜ.map e).IsNClique #(K ∩ U)
        (K ∩ U) from ⟨?_, rfl⟩)).elim fun S y ↦ b.mono (by omega) S y.1
      simp only [isClique_iff, Set.Pairwise, mem_coe, Finset.mem_inter, U, Finset.mem_map,
        G, compl_adj, sup_adj, map_adj] at u ⊢
      grind
  have le : #(P.biUnion id) ≤ n-r := by simpa [card_compl, U, r] using card_le_card sub
  exact le_trans ((D G P d p).symm.le_of_lt_add ((Nat.add_lt_add_left
    (Nat.mod_lt (n-r) (show 0 < t by omega)) r).trans_le (by omega))) l

/--
Is it true that $f(t)\ll t$?

No: $f(t, n)\geq R(t,t-1)-1$ for all large $n$, and $R(t,t-1)$ grows exponentially in $t$.
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000057"]
theorem erdos_1015.variants.linear :
    ¬ ∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (f t n : ℝ) ≤ C * t := by
  sorry

/--
Is it true that $f(t)^{1/t}\to 1$?

No: $f(t, n)\geq R(t,t-1)-1$ for all large $n$, and $R(t,t-1)\geq 2^{(t-1)/2}$.
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000057"]
theorem erdos_1015.variants.root :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ t : ℕ in atTop, ∀ᶠ n in atTop,
      (f t n : ℝ) ^ (1 / (t : ℝ)) ≤ 1 + ε := by
  sorry

/--
Erdős [Er71] noted that $f(t)\ll 4^t$, by comparing to the Ramsey number $R(t)$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000057"]
theorem erdos_1015.variants.upper :
    ∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (f t n : ℝ) ≤ C * 4 ^ t := by
  sorry

end Erdos1015
