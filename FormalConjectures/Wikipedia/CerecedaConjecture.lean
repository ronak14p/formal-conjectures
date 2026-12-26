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
# Cereceda's conjecture

Two proper colourings of a graph are joined by a *recolouring step* if they differ at exactly one
vertex. Cereceda's conjecture says that for a $d$-degenerate graph on $n$ vertices, any two
proper $(d+2)$-colourings are joined by $O(n^2)$ recolouring steps, through proper colourings.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Cereceda%27s_conjecture)
- [Ce07] Cereceda, L., *Mixing graph colourings*. PhD thesis, London School of Economics (2007).
- [BH19] Bousquet, N. and Heinrich, M., *A polynomial version of Cereceda's conjecture*.
  [arXiv:1903.05619](https://arxiv.org/abs/1903.05619) (2019).
- [BB19] Bousquet, N. and Bartier, V., *Linear transformations between colorings in chordal
  graphs*. 27th Annual European Symposium on Algorithms (ESA 2019), LIPIcs 144 (2019),
  24:1-24:15.
-/

@[expose] public section

open SimpleGraph

namespace CerecedaConjecture

variable {V : Type*}

/-- `α` is a proper colouring of `G`. -/
def IsProper (G : SimpleGraph V) {ℓ : ℕ} (α : V → Fin ℓ) : Prop :=
  ∀ u v, G.Adj u v → α u ≠ α v

/-- The proper colourings `α` and `β` of `G` are joined by at most `m` recolouring steps: there
is a sequence of `m + 1` proper colourings from `α` to `β` in which consecutive colourings differ
at no more than one vertex. -/
def ReachableIn (G : SimpleGraph V) {ℓ : ℕ} (α β : V → Fin ℓ) (m : ℕ) : Prop :=
  ∃ f : Fin (m + 1) → V → Fin ℓ, f 0 = α ∧ f (Fin.last m) = β ∧ (∀ i, IsProper G (f i)) ∧
    ∀ i : Fin m, ∀ u v, f i.castSucc u ≠ f i.succ u → f i.castSucc v ≠ f i.succ v → u = v

/-- Sanity check: a proper colouring reaches itself in zero steps. -/
@[category test, AMS 5]
theorem reachableIn_refl (G : SimpleGraph V) {ℓ : ℕ} (α : V → Fin ℓ) (hα : IsProper G α) :
    ReachableIn G α α 0 :=
  ⟨fun _ ↦ α, rfl, rfl, fun _ ↦ hα, fun i ↦ i.elim0⟩

/--
**Cereceda's conjecture.** For every $d$ there is a constant $C$ such that, for every
$d$-degenerate graph $G$ on $n$ vertices, any two proper $(d+2)$-colourings of $G$ are joined by
at most $C n^2$ recolouring steps.
-/
@[category research open, AMS 5]
theorem cereceda_conjecture :
    ∀ d : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsDegenerate d →
      ∀ α β : Fin n → Fin (d + 2), IsProper G α → IsProper G β →
        ReachableIn G α β (C * n ^ 2) := by
  sorry

/--
Any two proper $(d+2)$-colourings of a $d$-degenerate graph are joined by some sequence of
recolouring steps.
-/
@[category research solved, AMS 5]
theorem cereceda_conjecture.variants.connected :
    ∀ (d n : ℕ) (G : SimpleGraph (Fin n)), G.IsDegenerate d →
      ∀ α β : Fin n → Fin (d + 2), IsProper G α → IsProper G β →
        ∃ m, ReachableIn G α β m := by
  classical
  intro d n G hG α β hα hβ
  by_cases he : α = β
  · subst β
    exact ⟨0, reachableIn_refl G α hα⟩
  obtain ⟨j, _⟩ := Function.ne_iff.mp he
  let Valid (s : Finset (Fin n)) (f : Fin n → Fin (d + 2)) :=
    ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → f u ≠ f v
  -- Transfer any property preserved by a single recolouring on s.
  have transfer (s : Finset (Fin n)) (P : (Fin n → Fin (d + 2)) → Prop)
      (step : ∀ f g i, Valid s f → Valid s g → (∀ u ∈ s, u ≠ i → f u = g u) → P f → P g)
      (start : P α) : P β := by
    induction s using Finset.strongInductionOn generalizing P with
    | _ s ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨x, hx, hdeg⟩ := hG s hs
        let Q (f : Fin n → Fin (d + 2)) :=
          ∃ a, Valid s (Function.update f x a) ∧ P (Function.update f x a)
        have init : Q α := by
          refine ⟨α x, ?_⟩
          rw [Function.update_eq_self]
          exact ⟨fun u _ v _ ↦ hα u v, start⟩
        suffices Q β by
          obtain ⟨a, ha, hp⟩ := this
          exact step _ _ x ha (fun u _ v _ ↦ hβ u v)
            (fun u _ hu ↦ Function.update_of_ne hu _ _) hp
        refine ih _ (Finset.erase_ssubset hx) Q ?_ init
        rintro f g i hf hg hfg ⟨a, ha, hp⟩
        -- Avoid the old neighbour colours and the one possible new colour.
        have hcard : (insert (g i) ((G.neighborsWithin s x).image f)).card <
            (Finset.univ : Finset (Fin (d + 2))).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact (Finset.card_insert_le _ _).trans_lt
            (Nat.lt_succ_of_le (Nat.succ_le_succ (Finset.card_image_le.trans hdeg)))
        obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        have free (v) (hv : v ∈ s) (hadj : G.Adj x v) : b ≠ f v ∧ b ≠ g v := by
          have hbf : b ≠ f v := fun e ↦ hb (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hadj⟩, e.symm⟩))
          refine ⟨hbf, ?_⟩
          by_cases hvi : v = i
          · subst v
            exact fun e ↦ hb (Finset.mem_insert.mpr (.inl e))
          rw [← hfg v (Finset.mem_erase.mpr ⟨hadj.ne.symm, hv⟩) hvi]
          exact hbf
        have lift (k) (hk : Valid (s.erase x) k)
            (h : ∀ v ∈ s, G.Adj x v → b ≠ k v) : Valid s (Function.update k x b) := by
          intro u hu v hv huv
          by_cases hux : u = x
          · subst u
            simpa [huv.ne.symm] using h v hv huv
          by_cases hvx : v = x
          · subst v
            simpa [hux] using (h u hu huv.symm).symm
          simpa [hux, hvx] using hk u (by simp [hux, hu]) v (by simp [hvx, hv]) huv
        have hf' := lift f hf fun v hv h ↦ (free v hv h).1
        have hg' := lift g hg fun v hv h ↦ (free v hv h).2
        refine ⟨b, hg', step _ _ i hf' hg' ?_ (step _ _ x ha hf' ?_ hp)⟩
        · intro u hu hui
          by_cases hux : u = x
          · simp [hux]
          simpa [hux] using hfg u (Finset.mem_erase.mpr ⟨hux, hu⟩) hui
        · intro u _ hux
          simp [hux]
      · exact step α β j (fun u _ v _ ↦ hα u v) (fun u _ v _ ↦ hβ u v)
          (fun u hu ↦ (hs ⟨u, hu⟩).elim) start
  refine transfer Finset.univ (fun f ↦ ∃ m, ReachableIn G α f m) ?_
    ⟨0, reachableIn_refl G α hα⟩
  rintro f g i _ hg hfg ⟨m, p, h₀, hm, hv, hs⟩
  refine ⟨m + 1, Fin.snoc p g, ?_, Fin.snoc_last .., ?_, ?_⟩
  · simpa using h₀
  · intro k
    cases k using Fin.lastCases with
    | last => simpa using show IsProper G g from fun u v ↦ hg u (by simp) v (by simp)
    | cast k => simpa using hv k
  · intro k
    cases k using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_castSucc, hm, Fin.succ_last, Fin.snoc_last]
      intro u v hu hv'
      exact (by_contra fun h ↦ hu (hfg u (by simp) h) : u = i).trans
        (by_contra fun h ↦ hv' (hfg v (by simp) h) : v = i).symm
    | cast k => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hs k

/--
Bousquet and Heinrich [BH19] proved a polynomial bound: $O(n^{d+1})$ recolouring steps suffice.
-/
@[category research solved, AMS 5]
theorem cereceda_conjecture.variants.polynomial :
    ∀ d : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsDegenerate d →
      ∀ α β : Fin n → Fin (d + 2), IsProper G α → IsProper G β →
        ReachableIn G α β (C * n ^ (d + 1)) := by
  sorry

/--
Bousquet and Heinrich [BH19, Theorem 1] proved that $O(n^2)$ recolouring steps suffice when the
number $\ell$ of colours is at least $(3d+3)/2$. The constant is uniform: it depends on neither
$d$ nor $\ell$.
-/
@[category research solved, AMS 5]
theorem cereceda_conjecture.variants.many_colours :
    ∃ C : ℕ, ∀ d ℓ : ℕ, 3 * d + 3 ≤ 2 * ℓ → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsDegenerate d → ∀ α β : Fin n → Fin ℓ, IsProper G α → IsProper G β →
        ReachableIn G α β (C * n ^ 2) := by
  sorry

/--
In the introduction of [BB19], Bousquet and Bartier suggest that $O(n)$ recolouring steps may
suffice whenever the number $\ell$ of colours is at least $d + 3$. Here the constant may depend on
$d$ and $\ell$. This is the suggestion from their introduction, not one of their numbered
questions.
-/
@[category research open, question, AMS 5]
theorem cereceda_conjecture.variants.linear :
    ∀ d ℓ : ℕ, d + 3 ≤ ℓ → ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsDegenerate d → ∀ α β : Fin n → Fin ℓ, IsProper G α → IsProper G β →
        ReachableIn G α β (C * n) := by
  sorry

end CerecedaConjecture
