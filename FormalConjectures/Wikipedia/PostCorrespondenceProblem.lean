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
# Post correspondence problem for a fixed number of word pairs

Given two lists $(u_0, \dots, u_{n-1})$ and $(v_0, \dots, v_{n-1})$ of finite words over an
alphabet of cardinality $\ge 2$, the **Post correspondence problem** asks if some nonempty index
sequence $(i_1, \dots, i_m)$ satisfies $u_{i_1} \cdots u_{i_m} = v_{i_1} \cdots v_{i_m}$.
Any finite alphabet of size $\ge 2$ embeds into `{false, true}^*` via an injective monoid
morphism without changing the pair count $n$, so formalising over `List Bool` is equivalent to the
general multi-letter formulation.

Emil Post (1946) proved that the unrestricted problem is undecidable. Fixing the number $n$ of
word pairs, Ehrenfeucht, Karhumäki, and Rozenberg (1982) proved decidability for $n \le 2$, while
Turlough Neary (2015) proved undecidability for every $n \ge 5$. Decidability for $n = 3$ and for
$n = 4$ remains open.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Post_correspondence_problem)
- E. L. Post, *A variant of a recursively unsolvable problem*, Bull. Amer. Math. Soc. **52**
  (1946), 264–268.
- A. Ehrenfeucht, J. Karhumäki, and G. Rozenberg, *The (generalized) Post correspondence problem
  with lists consisting of two words is decidable*, Theoret. Comput. Sci. **21** (1982), 119–144.
- T. Neary, *Undecidability in binary tag systems and the Post correspondence problem for five
  pairs of words*, in *STACS 2015*, LIPIcs **30** (2015), 649–661.
-/

@[expose] public section

namespace PostCorrespondenceProblem

/-- A binary word-pair list `pairs` admits a correspondence match if some nonempty sequence of
valid tile indices produces equal top and bottom concatenations. -/
def HasPCPSolution (pairs : List (List Bool × List Bool)) : Prop :=
  ∃ idx : List ℕ, idx ≠ [] ∧ (∀ i ∈ idx, i < pairs.length) ∧
    (idx.flatMap fun i => (pairs.getD i ([], [])).1) =
      (idx.flatMap fun i => (pairs.getD i ([], [])).2)

/-- Instance predicate for the Post correspondence problem restricted to lists of `n` word
pairs. -/
def HasFixedSizePCPSolution (n : ℕ) (pairs : List (List Bool × List Bool)) : Prop :=
  pairs.length = n ∧ HasPCPSolution pairs

/-- The empty tile list ($n = 0$) admits no nonempty valid index sequence. -/
@[category test, AMS 3 68]
theorem not_hasPCPSolution_nil : ¬ HasPCPSolution [] := by
  rintro ⟨idx, hne, hlt, -⟩
  cases idx with
  | nil => exact hne rfl
  | cons i _ => exact Nat.not_lt_zero i (hlt i List.mem_cons_self)

/-- The $2$-pair instance `[([true], [true, false]), ([false, true], [true])]` is solved by the
index sequence `[0, 1]`. -/
@[category test, AMS 3 68]
theorem hasFixedSizePCPSolution_two_example :
    HasFixedSizePCPSolution 2 [([true], [true, false]), ([false, true], [true])] :=
  ⟨rfl, [0, 1], by simp, by decide, by decide⟩

/-- The $1$-pair instance `[([true], [false])]` has no solution because the initial bits of the
two concatenations disagree. -/
@[category test, AMS 3 68]
theorem not_hasFixedSizePCPSolution_one_mismatch :
    ¬ HasFixedSizePCPSolution 1 [([true], [false])] := by
  rintro ⟨_, idx, hne, hlt, heq⟩
  cases idx with
  | nil => exact hne rfl
  | cons i _ =>
    have hi : i = 0 := Nat.lt_one_iff.mp (hlt i List.mem_cons_self)
    subst hi
    simp at heq

/-- For a $1$-element tile list `[p]`, a match exists if and only if `p.1 = p.2`. -/
@[category API, AMS 3 68]
theorem hasPCPSolution_singleton_iff (p : List Bool × List Bool) :
    HasPCPSolution [p] ↔ p.1 = p.2 := by
  refine ⟨?_, fun h => ⟨[0], by simp, by simp, by simp [h]⟩⟩
  rintro ⟨idx, hne, hlt, heq⟩
  have hzero : ∀ i ∈ idx, i = 0 := fun i hi => Nat.lt_one_iff.mp (hlt i hi)
  have hflat_len : ∀ (f : List Bool × List Bool → List Bool) (l : List ℕ),
      (∀ i ∈ l, i = 0) →
      (l.flatMap fun i => f ([p].getD i ([], []))).length = l.length * (f p).length := by
    intro f l hl
    induction l with
    | nil => simp
    | cons i rest ih =>
      have hi : i = 0 := hl i List.mem_cons_self
      have hrest : ∀ j ∈ rest, j = 0 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      rw [List.flatMap_cons, hi, List.getD_cons_zero, List.length_append, List.length_cons,
        ih hrest]
      ring
  have hlen₁ := hflat_len Prod.fst idx hzero
  have hlen₂ := hflat_len Prod.snd idx hzero
  have hlen_pos : 0 < idx.length := List.length_pos_of_ne_nil hne
  have hlen_eq : p.1.length = p.2.length := by
    have hmul : idx.length * p.1.length = idx.length * p.2.length := by
      rw [← hlen₁, heq, hlen₂]
    exact Nat.eq_of_mul_eq_mul_left hlen_pos hmul
  cases idx with
  | nil => exact (hne rfl).elim
  | cons i rest =>
    have hi : i = 0 := hzero i List.mem_cons_self
    subst hi
    simp only [List.flatMap_cons, List.getD_cons_zero] at heq
    exact (List.append_inj heq hlen_eq).1

/-- The $1$-pair Post correspondence problem is algorithmically decidable. -/
@[category textbook, AMS 3 68]
theorem pcp_one_decidable : ComputablePred (HasFixedSizePCPSolution 1) := by
  have hp0 : Primrec fun pairs : List (List Bool × List Bool) => pairs.getD 0 ([], []) :=
    (Primrec.list_getD ([], [])).comp Primrec.id (Primrec.const 0)
  have hprim : PrimrecPred fun pairs : List (List Bool × List Bool) =>
      pairs.length = 1 ∧ (pairs.getD 0 ([], [])).1 = (pairs.getD 0 ([], [])).2 :=
    (Primrec.eq.comp Primrec.list_length (Primrec.const 1)).and
      (Primrec.eq.comp (Primrec.fst.comp hp0) (Primrec.snd.comp hp0))
  refine hprim.computablePred.of_eq fun pairs => ?_
  constructor
  · rintro ⟨hlen, heq⟩
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hlen
    exact ⟨rfl, (hasPCPSolution_singleton_iff p).mpr heq⟩
  · rintro ⟨hlen, hsol⟩
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hlen
    exact ⟨rfl, (hasPCPSolution_singleton_iff p).mp hsol⟩

/-- **Post's theorem (1946).** The general Post correspondence problem is undecidable. -/
@[category research solved, AMS 3 68]
theorem pcp_undecidable : ¬ ComputablePred HasPCPSolution := by
  exact open Turing StateTransition in by
    intro hp
    have reduce {G Q : Type} [Inhabited G] [Fintype G] [Inhabited Q]
        (M : TM0.Machine G Q) {S : Finset Q} (hs : TM0.Supports M ↑S) (a b c : G) :
        ComputablePred fun n : ℕ ↦ (TM0.eval M (a :: b :: List.replicate n c)).Dom := by
      classical
      let C := G ⊕ Bool
      let A := C ⊕ Option (↥S × G)
      let sym (x : C) : A := .inl x
      let t (x : G) := sym (.inl x)
      let q (i : ↥S) (x : G) : A := .inr (some (i,x))
      let z := sym (.inr true)
      let d := sym (.inr false)
      let cp : C → List C
        | .inl x => [.inl x]
        | .inr true => [.inl default, .inr true]
        | .inr false => [.inr false, .inl default]
      let U (l : List C) := l.map sym
      let V (l : List C) := l.flatMap cp
      let e : A := .inr none
      let o := t default
      let j : ↥S := ⟨default, hs.1⟩
      let next (i : ↥S) (x : G) := (M i x).pmap
        (fun p h ↦ ((⟨p.1, hs.2 h i.2⟩ : ↥S), p.2)) (fun _ h ↦ h)
      let out (l : G) (i : ↥S) (x r : G) : List A :=
        match next i x with
        | none => [e]
        | some (k, .write y) => [t l, q k y, t r]
        | some (k, .move .left) => [q k l, t x, t r]
        | some (k, .move .right) => [t l, t x, q k r]
      let f := Fintype.equivFin A
      let v (x : A) := true :: (List.replicate (f x).val true ++ [false])
      let E (w : List A) := w.flatMap fun x ↦ false :: v x
      let B (w : List A) := w.flatMap fun x ↦ v x ++ [false]
      have shift (w : List A) (s : List Bool) : E w ++ false :: s = false :: (B w ++ s) := by
        induction w with
        | nil => rfl
        | cons x w ih =>
          change (false :: (v x ++ E w)) ++ _ = false :: (((v x ++ [false]) ++ B w) ++ s)
          rw [List.cons_append, List.append_assoc, ih, List.append_assoc, List.append_assoc]
          rfl
      let T := List Bool × List Bool
      let tile (u w : List A) : T := (E u, B w)
      let X := C ⊕ (G × ↥S × G × G) ⊕ A ⊕ (A × A × A) ⊕ Option (A × A)
      let g : X → T
        | .inl x => tile [sym x] (U (cp x))
        | .inr (.inl (l,i,x,r)) => tile [t l, q i x, t r] (out l i x r)
        | .inr (.inr (.inl x)) => tile [e,x] [e]
        | .inr (.inr (.inr (.inl (x,y,u)))) => tile [e,x,y,u] [e]
        | .inr (.inr (.inr (.inr (some (x,y))))) => tile [e,x,y] [e]
        | .inr (.inr (.inr (.inr none))) => (E [e] ++ [false,true], [true])
      obtain ⟨xs, -, hx⟩ := Finite.exists_univ_list X
      let initW (n : ℕ) := [d, o, q j a, t b] ++ List.replicate n (t c) ++ [z]
      let start (w : List A) : T := ([true], true :: false :: B w)
      let pairs (n : ℕ) := start (initW n) :: xs.map g
      have hc : Primrec pairs := by
        have hB : Primrec fun n ↦ B (List.replicate n (t c)) := by
          refine (Primrec.nat_rec₁ ([] : List Bool)
            (f := fun _ y ↦ (v (t c) ++ [false]) ++ y)
            (Primrec.list_append.comp (.const _) .snd)).of_eq ?_
          intro n
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [List.replicate_succ]
            exact congrArg ((v (t c) ++ [false]) ++ ·) ih
        refine (Primrec.list_cons.comp (Primrec.pair (.const [true])
          (Primrec.list_append.comp (.const (true :: false :: B [d,o,q j a,t b]))
            (Primrec.list_append.comp hB (.const (B [z]))))) (.const (xs.map g))).of_eq ?_
        intro n
        unfold pairs start initW B
        rw [List.flatMap_append, List.flatMap_append, List.append_assoc]
        rfl
      obtain ⟨D,H⟩ := hp
      have hd : ComputablePred fun n ↦ HasPCPSolution (pairs n) :=
        ⟨fun n ↦ D (pairs n), H.comp hc.to_comp⟩
      apply hd.of_eq
      intro n
      let L := pairs n
      let F (i : ℕ) := L.getD i ([], [])
      let R (k : ℕ) (u w : List Bool) := ∃ l : List ℕ, l.length = k ∧
        (∀ i ∈ l, i < L.length) ∧ (l.flatMap fun i ↦ (F i).1) = u ∧
        (l.flatMap fun i ↦ (F i).2) = w
      let P (k : ℕ) (w : List A) := ∃ s, R k (false :: (B w ++ s)) s
      let W (w : List A) := ∃ k, P k w
      have add {k u w} {d : T} (h : d ∈ L) (hr : R k u w) :
          R (k+1) (d.1 ++ u) (d.2 ++ w) := by
        obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
        obtain ⟨l, rfl, hl, rfl, rfl⟩ := hr
        have hi' : F i = d := (List.getD_eq_getElem L _ hi).trans he
        refine ⟨i::l, rfl, List.forall_mem_cons.mpr ⟨hi, hl⟩, ?_, ?_⟩
        all_goals rw [List.flatMap_cons, hi']
      have useG (x : X) : g x ∈ L :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, hx x, rfl⟩)
      have ba (a b) : B (a ++ b) = B a ++ B b := List.flatMap_append
      have back {u w y} (h : tile u y ∈ L) (hw : W (w ++ y)) : W (u ++ w) := by
        obtain ⟨k,s,hr⟩ := hw
        rw [ba,List.append_assoc] at hr
        refine ⟨k+1,B y ++ s,?_⟩
        rw [ba,List.append_assoc,← shift]
        exact add h hr
      have first {k u w} (hr : R k u w) (hk : k ≠ 0) :
          ∃ m d s r, k = m+1 ∧ d ∈ L ∧ R m s r ∧ d.1 ++ s = u ∧ d.2 ++ r = w := by
        obtain ⟨l, rfl, hl, rfl, rfl⟩ := hr
        rcases l with _ | ⟨i,l⟩
        · exact (hk rfl).elim
        · obtain ⟨hi, hl⟩ := List.forall_mem_cons.mp hl
          have he : F i = L[i] := List.getD_eq_getElem L _ hi
          exact ⟨_, F i, _, _, rfl, he.symm ▸ List.getElem_mem hi, ⟨l,rfl,hl,rfl,rfl⟩, rfl, rfl⟩
      have init : HasPCPSolution L ↔ W (initW n) := by
        constructor
        · rintro ⟨l, hl, hv, he⟩
          have hr : R l.length (l.flatMap fun i ↦ (F i).2) (l.flatMap fun i ↦ (F i).2) :=
            ⟨l, rfl, hv, he, rfl⟩
          obtain ⟨m,d,s,r,-,hm,ht,h₁,h₂⟩ := first hr (List.length_pos_of_ne_nil hl).ne'
          have eq := h₁.trans h₂.symm
          rcases List.mem_cons.mp hm with rfl | hg
          · have he : s = false :: (B (initW n) ++ r) := (List.cons.inj eq).2
            exact ⟨m,r,he ▸ ht⟩
          obtain ⟨x,-,rfl⟩ := List.mem_map.mp hg
          have hne : (g x).1.head? = some false ∧ (g x).2.head? = some true := by
            rcases x with (x | (_ | _)) | ⟨l,i,u,r⟩ | x | ⟨x,y,w⟩ | (_ | ⟨a,b⟩)
            all_goals try exact ⟨rfl,rfl⟩
            change _ ∧ (B (out l i u r)).head? = _
            unfold out
            rcases next i u with _ | ⟨k,(_ | _) | _⟩
            all_goals exact ⟨rfl,rfl⟩
          have ha := congrArg List.head? eq
          simp [List.head?_append, hne.1, hne.2] at ha
        · rintro ⟨k,s,hr⟩
          obtain ⟨l,hl,hv,he,hf⟩ := add (d := start (initW n)) List.mem_cons_self hr
          exact ⟨l, List.ne_nil_of_length_pos (hl.symm ▸ Nat.succ_pos _), hv, he.trans hf.symm⟩
      refine init.trans ?_
      have vinj (x y : A) (s r : List Bool) : v x ++ s = v y ++ r ↔ x = y ∧ s = r := by
        have aux (i j : ℕ) : List.replicate i true ++ false :: s =
            List.replicate j true ++ false :: r ↔ i = j ∧ s = r := by
          induction i generalizing j with
          | zero => cases j
                    all_goals simp [List.replicate_succ]
          | succ i ih =>
            cases j
            all_goals simp [List.replicate_succ, ih]
        simp only [v, List.cons_append, List.append_assoc, List.nil_append,
          List.cons.injEq, true_and, aux, Fin.val_inj, f.injective.eq_iff]
      have bc (x w s) : B (x::w) ++ s = v x ++ false :: (B w ++ s) := by
        change ((v x ++ [false]) ++ B w) ++ s = _
        rw [List.append_assoc, List.append_assoc]
        rfl
      have scan {k x w} (h : P k (x::w)) (hne : x ≠ e) :
          ∃ m, k = m+1 ∧ ((∃ a, x = sym a ∧ P m (w ++ U (cp a))) ∨
          ∃ l, x = t l ∧ ∃ i y r s u, R m s u ∧ v (q i y) ++ false :: (v (t r) ++ s) =
            B w ++ (B (out l i y r) ++ u)) := by
        obtain ⟨s,hr⟩ := h
        have hk : k ≠ 0 := by
          obtain ⟨l,rfl,-,he,-⟩ := hr
          exact fun h ↦ by simp [List.length_eq_zero_iff.mp h] at he
        obtain ⟨m,d,p,r,rfl,hm,ht,h₁,h₂⟩ := first hr hk
        refine ⟨m,rfl,?_⟩
        subst s
        rw [bc] at h₁
        rcases List.mem_cons.mp hm with rfl | hg
        · cases h₁
        obtain ⟨i,-,rfl⟩ := List.mem_map.mp hg
        have done {y} (he : p = false :: (B w ++ (B y ++ r))) : P m (w ++ y) := by
          refine ⟨r, ?_⟩
          rw [ba, List.append_assoc, ← he]
          exact ht
        rcases i with l | ⟨l,i,y,u⟩ | j | ⟨j,a,b⟩ | (_ | ⟨j,a⟩)
        all_goals simp only [g, tile, E, List.flatMap_cons, List.flatMap_nil, List.cons_append,
          List.append_assoc, List.nil_append] at h₁
        all_goals have h := (vinj _ _ _ _).mp (List.cons.inj h₁).2
        · exact .inl ⟨l,h.1.symm,done h.2⟩
        · exact .inr ⟨l,h.1.symm,i,y,u,p,r,ht,(List.cons.inj h.2).2⟩
        all_goals exact (hne h.1.symm).elim
      have ua (l r) : U (l ++ r) = U l ++ U r := List.map_append
      have va (l r) : V (l ++ r) = V l ++ V r := List.flatMap_append
      have rot (l : List C) (w : List A) : W (w ++ U (V l)) → W (U l ++ w) := by
        induction l generalizing w with
        | nil => simp [U,V]
        | cons x l ih =>
          intro h
          apply back (u := [sym x]) (y := U (cp x)) (w := U l ++ w) (useG (.inl x))
          rw [List.append_assoc]
          apply ih
          rw [List.append_assoc, ← ua]
          exact h
      have nq (i x y) : q i x ≠ sym y := by
        unfold q sym
        intro h
        cases h
      have spin (l : List C) (y : C) (w : List A) (k)
          (h : P k (U l ++ sym y :: w)) :
          ∃ m, m ≤ k ∧ P m (sym y :: (w ++ U (V l))) := by
        induction l generalizing w k with
        | nil => exact ⟨k,le_rfl,by simpa [U,V] using h⟩
        | cons x l ih =>
          obtain ⟨m,rfl,hm⟩ := scan (x := sym x) (w := U l ++ sym y :: w) h (by simp [sym,e])
          rcases hm with ⟨b,he,hc⟩ | ⟨b,_,i,a,r,s,u,-,he⟩
          · obtain rfl : x = b := Sum.inl.inj he
            rw [List.append_assoc] at hc
            obtain ⟨j,hj,ht⟩ := ih (w ++ U (cp x)) m hc
            rw [List.append_assoc, ← ua] at ht
            exact ⟨j,Nat.le.step hj,ht⟩
          have bad (d : C) w (h : v (q i a) ++ false :: (v (t r) ++ s) =
              B (sym d :: w) ++ (B (out b i a r) ++ u)) : False := by
            rw [bc] at h
            exact nq _ _ _ ((vinj _ _ _ _).mp h).1
          cases l with
          | nil => exact (bad y w he).elim
          | cons d l => exact (bad d (U l ++ sym y :: w) he).elim
      have run (l i x r w k) (h : P k (t l :: q i x :: t r :: w)) :
          ∃ m, m < k ∧ P m (w ++ out l i x r) := by
        obtain ⟨m,rfl,hm⟩ := scan h (by simp [t,sym,e])
        rcases hm with ⟨b,_,hc⟩ | ⟨b,he,j,a,y,s,u,ht,he'⟩
        · have hne : q i x ≠ e := fun h ↦ Option.some_ne_none _ (Sum.inr.inj h)
          obtain ⟨_,_,hh⟩ := scan (x := q i x) (w := t r :: (w ++ U (cp b))) hc hne
          rcases hh with ⟨_,h,-⟩ | ⟨_,h,-⟩
          all_goals exact (nq _ _ _ h).elim
        obtain rfl : l = b := Sum.inl.inj (Sum.inl.inj he)
        rw [bc, bc, vinj] at he'
        obtain ⟨h₁,h₂⟩ := he'
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Sum.inr.inj h₁))
        obtain ⟨h₃,h₄⟩ := (vinj _ _ _ _).mp (List.cons.inj h₂).2
        obtain rfl : y = r := Sum.inl.inj (Sum.inl.inj h₃)
        refine ⟨m,Nat.lt_succ_self _,u,?_⟩
        rw [ba, List.append_assoc, ← h₄]
        exact ht
      have fin : W [e] := by
        have h := add (k := 0) (u := []) (w := [])
          (useG (.inr (.inr (.inr (.inr none))))) ⟨[],rfl,by simp,rfl,rfl⟩
        change R 1 ((E [e] ++ [false,true]) ++ []) [true] at h
        rw [List.append_nil, shift] at h
        exact ⟨1,[true],h⟩
      have clean (l : List C) (hl : (V l).length ≤ l.length + 2) : W (e :: U l) := by
        have cnt (w : List C) : (V (V w)).length + w.length = (V w).length * 2 ∧
            w.length ≤ (V w).length := by
          induction w with
          | nil => exact ⟨rfl,le_rfl⟩
          | cons x w ih =>
            change (V (cp x ++ V w)).length + _ = (cp x ++ V w).length * 2 ∧
              _ ≤ (cp x ++ V w).length
            rw [va, List.length_append, List.length_append, List.length_cons]
            have hx : (V (cp x)).length + 1 = (cp x).length * 2 ∧ 1 ≤ (cp x).length := by
              rcases x with _ | (_ | _)
              all_goals exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
            omega
        induction l using WellFounded.induction (measure List.length).wf with
        | h l ih =>
          rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨u,w⟩⟩⟩
          · exact fin
          · exact back (w := []) (u := [e,sym x]) (y := [e])
              (useG (.inr (.inr (.inl _)))) fin
          · exact back (w := []) (u := [e,sym x,sym y]) (y := [e])
              (useG (.inr (.inr (.inr (.inr (some (_, _))))))) fin
          apply back (w := U w) (u := [e,sym x,sym y,sym u]) (y := [e])
            (useG (.inr (.inr (.inr (.inl (_,_,_))))))
          apply rot w [e]
          have hw := cnt w
          have len (a) : 1 ≤ (cp a).length := by simpa [V] using (cnt [a]).2
          have hlen := And.intro (len x) (And.intro (len y) (len u))
          change (cp x ++ (cp y ++ (cp u ++ V w))).length ≤ _ at hl
          simp only [List.length_append,List.length_cons] at hl
          apply ih (V w)
          · change (V w).length < (x::y::u::w).length
            simp only [List.length_cons]
            omega
          · omega
      let data (l : List G) : List C := l.map Sum.inl
      let left (l : List G) : List C := .inr false :: data l.reverse
      let right (r : List G) : List C := data r ++ [.inr true]
      have vd (l) : V (data l) = data l := by
        induction l with
        | nil => rfl
        | cons x l ih => exact congrArg (List.cons (.inl x)) ih
      have vl (l) : V (left l) = left (l ++ [default]) := by
        change .inr false :: .inl default :: V (data l.reverse) = _
        rw [vd]
        unfold left
        rw [List.reverse_append]
        rfl
      have vr (l) : V (right l) = right (l ++ [default]) := by
        simp only [right,va,vd]
        unfold data
        rw [List.map_append,List.append_assoc]
        rfl
      let cfg (i : ↥S) (x : G) (l r : List G) : TM0.Cfg G Q :=
        ⟨i, x, ListBlank.mk l, ListBlank.mk r⟩
      let word (i : ↥S) (x : G) (l r : List G) := U (left l) ++ q i x :: U (right r)
      let rep (c : TM0.Cfg G Q) (w : List A) :=
        ∃ i x l r ls rs, c = cfg i x (l::ls) (r::rs) ∧ w = word i x (l::ls) (r::rs)
      have pad (l : List G) : ListBlank.mk l = ListBlank.mk (l ++ [default]) :=
        Quotient.sound' (show BlankRel _ _ from .inl ⟨1,rfl⟩)
      have padded (i x l r) : rep (cfg i x l r) (word i x (l ++ [default]) (r ++ [default])) := by
        unfold cfg
        rw [pad l,pad r]
        obtain ⟨a,u,h⟩ := List.exists_cons_of_ne_nil (show l ++ [default] ≠ [] by simp)
        obtain ⟨b,v,g⟩ := List.exists_cons_of_ne_nil (show r ++ [default] ≠ [] by simp)
        rw [h,g]
        exact ⟨i,x,a,b,u,v,rfl,rfl⟩
      have ml (a s) : U (left (a::s)) = U (left s) ++ [t a] := by
        unfold left data
        rw [List.reverse_cons,List.map_append,← List.cons_append,ua]
        rfl
      have mr (a s) : U (right (a::s)) = t a :: U (right s) := rfl
      have wl (i x l r ls rs) : word i x (l::ls) (r::rs) =
          U (left ls) ++ t l :: q i x :: t r :: U (right rs) := by
        unfold word
        rw [ml,mr,List.append_assoc,List.singleton_append]
      have round (i x l r ls rs) :
          let w := word i x (l::ls) (r::rs)
          let y := U (V (left ls)) ++ out l i x r ++ U (V (right rs))
          (W y → W w) ∧ ∀ k, P k w → ∃ m, m < k ∧ P m y := by
        dsimp only
        rw [wl, List.append_assoc]
        constructor
        · intro h
          apply rot
          rw [List.cons_append,List.cons_append,List.cons_append]
          apply back (u := [t l,q i x,t r]) (y := out l i x r)
            (w := U (right rs) ++ U (V (left ls))) (useG (.inr (.inl (l,i,x,r))))
          rw [List.append_assoc]
          exact rot _ _ (by rwa [List.append_assoc])
        intro k h
        obtain ⟨m,hm,ht⟩ := spin (left ls) (.inl l) (q i x :: t r :: U (right rs)) k h
        obtain ⟨p,hp,hu⟩ := run l i x r (U (right rs) ++ U (V (left ls))) m ht
        have hv (w) : U (V (left ls)) ++ w =
            sym (.inr false) :: (o :: (U (data ls.reverse) ++ w)) := by
          change U (.inr false :: .inl default :: V (data ls.reverse)) ++ w = _
          rw [vd]
          rfl
        rw [List.append_assoc,hv] at hu
        obtain ⟨m',hm',hf⟩ := spin (right rs) (.inr false) _ p hu
        refine ⟨m',lt_of_le_of_lt hm' (lt_of_lt_of_le hp hm),?_⟩
        rwa [hv, ← List.append_assoc]
      have step {c w} (hr : rep c w) :
          (TM0.step M c = none ∧ W w) ∨
          ∃ b y, TM0.step M c = some b ∧ rep b y ∧ (W y → W w) ∧
            ∀ k, P k w → ∃ m, m < k ∧ P m y := by
        obtain ⟨i,x,l,r,ls,rs,rfl,rfl⟩ := hr
        have h := round i x l r ls rs
        dsimp only [out] at h
        unfold TM0.step cfg
        dsimp only
        cases hn : next i x with
        | none =>
          rw [hn] at h
          rw [show M i x = none from Option.pmap_eq_none_iff.mp hn]
          refine .inl ⟨rfl,h.1 ?_⟩
          rw [List.append_assoc]
          apply rot
          rw [List.cons_append,List.nil_append,List.cons_append,← ua]
          apply clean
          rw [va,vr,vl,vr,vl,vl]
          simp [left,right,data]
          omega
        | some p =>
          obtain ⟨⟨k,s⟩,hk,hm,rfl⟩ := Option.pmap_eq_some_iff.mp hn
          let k' : ↥S := ⟨k,hs.2 hm i.2⟩
          rw [hn] at h
          rw [hm]
          refine .inr ⟨_,_,rfl,?_,h⟩
          rw [vl,vr]
          rcases s with (_ | _) | a
          · have h' := padded k' l ls (x::r::rs)
            unfold word at h'
            rw [List.cons_append,List.cons_append,mr,mr] at h'
            rwa [List.append_assoc]
          · have h' := padded k' r (x::l::ls) rs
            simp only [word,List.cons_append,ml,List.append_assoc] at h'
            rwa [List.append_assoc]
          · have h' := padded k' a (l::ls) (r::rs)
            unfold word at h'
            rw [List.cons_append,List.cons_append,ml,mr,List.append_assoc] at h'
            rwa [List.append_assoc]
      have hinit : rep (TM0.init (a :: b :: List.replicate n c)) (initW n) := by
        refine ⟨j,a,default,b,[],List.replicate n c,?_,?_⟩
        · exact congrArg (fun u ↦ TM0.Cfg.mk j.1 ⟨a,u,ListBlank.mk (b::List.replicate n c)⟩)
            (pad [])
        · rw [wl]
          unfold initW right U data
          rw [List.map_replicate,List.map_append,List.map_replicate]
          rfl
      constructor
      · rintro ⟨k,hk⟩
        suffices ∀ (b : TM0.Cfg G Q) w, rep b w → P k w →
            (StateTransition.eval (TM0.step M) b).Dom from this _ _ hinit hk
        clear hk
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro b w h hw
          rcases step h with ⟨he,-⟩ | ⟨c,u,he,hr,-,hs⟩
          · exact Part.dom_iff_mem.mpr ⟨b,mem_eval.mpr ⟨.refl,he⟩⟩
          obtain ⟨m,hm,hu⟩ := hs k hw
          rw [reaches_eval (show Reaches (TM0.step M) b c from .single he)]
          exact ih m hm c u hr hu
      · intro h
        change (StateTransition.eval (TM0.step M)
          (TM0.init (a :: b :: List.replicate n c))).Dom at h
        obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp h
        refine evalInduction (C := fun c ↦ ∀ w, rep c w → W w) hy ?_ _ hinit
        intro b _ ih w hw
        rcases step hw with ⟨-,h⟩ | ⟨c,u,he,hr,h,-⟩
        · exact h
        exact h (ih c he u hr)
    exact open PartrecToTM2 Nat.Partrec.Code in by
      let d (n : ℕ) := Nat.findGreatest (fun k ↦ 2 ^ k = n) n
      have hd : Primrec d := Primrec.nat_findGreatest .id
        (Primrec.eq.comp ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (.const 2) .snd) .fst)
      have h := eval_part.comp ((Primrec.ofNat _).comp hd).to_comp (Computable.const 0)
      obtain ⟨p, hp'⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr h)
      let : Inhabited Λ' := ⟨trNormal p Cont'.halt⟩
      let : Fintype K' := ⟨{.main, .rev, .aux, .stack}, by
        intro k
        cases k
        all_goals decide⟩
      have hs := TM1to0.tr_supports _ (TM2to1.tr_supports _ (tr_supports p Cont'.halt))
      let w (x : Γ') := Function.update (fun _ : K' ↦ (none : Option Γ')) K'.main (some x)
      obtain ⟨D,H⟩ := reduce _ hs (true, w .cons) (false, w .bit1) (false, w .bit0)
      apply ComputablePred.halting_problem 0
      have hD : ComputablePred fun x : Nat.Partrec.Code ↦
          (TM0.eval (TM1to0.tr (TM2to1.tr tr)) ((true, w .cons) :: (false, w .bit1) ::
            List.replicate (Encodable.encode x) (false, w .bit0))).Dom :=
        ⟨fun x ↦ D (Encodable.encode x), H.comp Primrec.encode.to_comp⟩
      apply hD.of_eq
      intro x
      let n := Encodable.encode x
      have hd' : d (2 ^ n) = n := (Nat.pow_right_inj (by decide : 1 < 2)).mp
        (Nat.findGreatest_spec (P := fun k ↦ 2 ^ k = 2 ^ n) Nat.lt_two_pow_self.le rfl)
      have ht (i : ℕ) : trNat (2 ^ i) = List.replicate i Γ'.bit0 ++ [Γ'.bit1] := by
        have aux : ∃ z : PosNum, (z : ℕ) = 2 ^ i ∧
            trPosNum z = List.replicate i Γ'.bit0 ++ [Γ'.bit1] := by
          induction i with
          | zero => exact ⟨1, rfl, rfl⟩
          | succ i ih =>
            obtain ⟨z, hz, he⟩ := ih
            exact ⟨z.bit0, by rw [PosNum.cast_bit0, hz, pow_succ, mul_two],
              by rw [trPosNum, he, List.replicate_succ, List.cons_append]⟩
        obtain ⟨z, hz, he⟩ := aux
        rw [trNat, ← hz, ← Num.ofNat'_eq, PosNum.of_to_nat']
        exact he
      have ti : TM2to1.trInit (Γ := fun _ ↦ Γ') K'.main (trList [2 ^ n]) =
          (true, w .cons) :: (false, w .bit1) :: List.replicate n (false, w .bit0) := by
        simp only [trList, ht, TM2to1.trInit, List.reverse_append, List.reverse_replicate,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        change (true, w .cons) :: (false, w .bit1) ::
          (List.replicate n Γ'.bit0).map (fun x ↦ (false, w x)) = _
        rw [List.map_replicate]
      rw [TM1to0.tr_eval]
      refine Iff.trans ?_ ((TM2to1.tr_eval_dom tr K'.main (trList [2 ^ n])).trans ?_)
      · rw [ti]
        rfl
      have ei : TM2.init (Γ := fun _ ↦ Γ') K'.main (trList [2 ^ n]) = init p [2 ^ n] := by
        unfold TM2.init init
        congr 1
        funext k
        cases k
        all_goals rfl
      change (StateTransition.eval (TM2.step tr) (TM2.init K'.main (trList [2 ^ n]))).Dom ↔ _
      rw [ei, PartrecToTM2.tr_eval]
      have ep : p.eval [2 ^ n] = _ := hp' ⟨[2 ^ n], rfl⟩
      rw [ep]
      change (Nat.Partrec.Code.eval (Denumerable.ofNat _ (d (2 ^ n))) 0).Dom ↔ _
      rw [hd', show Denumerable.ofNat _ n = x from Denumerable.ofNat_encode x]

/-- **Ehrenfeucht–Karhumäki–Rozenberg theorem (1982).** The Post correspondence problem for $2$
pairs of words is decidable. -/
@[category research solved, AMS 3 68]
theorem pcp_two_decidable : ComputablePred (HasFixedSizePCPSolution 2) := by
  sorry

/-- **Neary's theorem (2015).** For every $n \ge 5$, the Post correspondence problem for $n$ pairs
of words is undecidable. -/
@[category research solved, AMS 3 68]
theorem pcp_ge_five_undecidable (n : ℕ) (hn : 5 ≤ n) :
    ¬ ComputablePred (HasFixedSizePCPSolution n) := by
  sorry

/-- Is the Post correspondence problem for $3$ pairs of words decidable? -/
@[category research open, question, AMS 3 68]
theorem pcp_three_decidable : ComputablePred (HasFixedSizePCPSolution 3) := by
  sorry

/-- Is the Post correspondence problem for $4$ pairs of words decidable? -/
@[category research open, question, AMS 3 68]
theorem pcp_four_decidable : ComputablePred (HasFixedSizePCPSolution 4) := by
  sorry

end PostCorrespondenceProblem
