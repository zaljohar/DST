import DST.Hierarchy

/-!
# Axioms of infinity

* DST is consistent with the ZF axiom of Infinity together with the non-existence of a least
  inductive set.
* The statement that there is a Dedekind infinite set, read through `E`, is independent.
-/

open FirstOrder FirstOrder.Language

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace DST

/-! ### Dedekind infinity for a binary relation -/

section Defs
variable {X : Type} (E : X → X → Prop)

/-- `u` has exactly the `E`-members `a`, `b`. -/
def IsPr (u a b : X) : Prop := ∀ z, E z u ↔ z = a ∨ z = b

/-- `p` codes the ordered pair `(a, b)` in Kuratowski's way, through `E`. -/
def Codes (p a b : X) : Prop :=
  (∃ u, E u p ∧ IsPr E u a a) ∧ (∃ u, E u p ∧ IsPr E u a b) ∧
    ∀ u, E u p → IsPr E u a a ∨ IsPr E u a b

/-- Some `E`-member of `f` codes `(x, y)`. -/
def App (f x y : X) : Prop := ∃ p, E p f ∧ Codes E p x y

/-- `f` codes an injection of the `E`-members of `a` onto a proper part of them. -/
def InfE : Prop := ∃ a f,
  (∀ p, E p f → ∃ x y, Codes E p x y) ∧
  (∀ x y, App E f x y → E x a ∧ E y a) ∧
  (∀ x, E x a → ∃ y, App E f x y) ∧
  (∀ x y y', App E f x y → App E f x y' → y = y') ∧
  (∀ x x' y, App E f x y → App E f x' y → x = x') ∧
  ∃ o, E o a ∧ ∀ x, ¬ App E f x o
end Defs

/-! ### Sentences expressing these statements -/

/-- `R` is expressed by one formula of the language of set theory in all structures. -/
def FS {α : Type} (R : ∀ X : Type, (X → X → Prop) → (α → X) → Prop) : Prop :=
  ∃ φ : Lset.Formula α, ∀ (X : Type) (m : X → X → Prop) (v : α → X), Sat m φ v ↔ R X m v

namespace FS
variable {α : Type} {R S : ∀ X : Type, (X → X → Prop) → (α → X) → Prop}
theorem not (h : FS R) : FS fun X m v => ¬ R X m v := by
  obtain ⟨φ, h⟩ := h
  exact ⟨∼φ, fun X m v => by letI := strOf m; exact Formula.realize_not.trans (not_congr (h X m v))⟩
theorem and (h : FS R) (h' : FS S) : FS fun X m v => R X m v ∧ S X m v := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, h'⟩ := h'
  exact ⟨φ ⊓ ψ, fun X m v => by
    letI := strOf m; exact Formula.realize_inf.trans (and_congr (h X m v) (h' X m v))⟩
theorem or (h : FS R) (h' : FS S) : FS fun X m v => R X m v ∨ S X m v := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, h'⟩ := h'
  exact ⟨φ ⊔ ψ, fun X m v => by
    letI := strOf m; exact Formula.realize_sup.trans (or_congr (h X m v) (h' X m v))⟩
theorem imp (h : FS R) (h' : FS S) : FS fun X m v => R X m v → S X m v := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, h'⟩ := h'
  exact ⟨φ.imp ψ, fun X m v => by
    letI := strOf m; exact Formula.realize_imp.trans (imp_congr (h X m v) (h' X m v))⟩
theorem iff (h : FS R) (h' : FS S) : FS fun X m v => R X m v ↔ S X m v := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, h'⟩ := h'
  exact ⟨φ.iff ψ, fun X m v => by
    letI := strOf m; exact Formula.realize_iff.trans (iff_congr (h X m v) (h' X m v))⟩
theorem ex {Q : ∀ X : Type, (X → X → Prop) → (α → X) → X → Prop}
    (h : FS (α := Option α) fun X m w => Q X m (fun a => w (some a)) (w none)) :
    FS fun X m v => ∃ x, Q X m v x := by
  obtain ⟨φ, h⟩ := h
  refine ⟨Formula.iExs Unit (Formula.relabel (fun o => o.elim (.inr ()) .inl) φ),
    fun X m v => ?_⟩
  letI := strOf m
  refine Formula.realize_iExs.trans ?_
  have : ∀ i : Unit → X, (Sum.elim v i ∘ fun o : Option α => o.elim (.inr ()) .inl) =
      fun o => o.elim (i ()) v := by
    intro i; funext o; cases o <;> rfl
  simp only [Formula.realize_relabel, this]
  exact ⟨fun ⟨i, hi⟩ => ⟨i (), (h X m _).1 hi⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, (h X m _).2 hx⟩⟩
theorem all {Q : ∀ X : Type, (X → X → Prop) → (α → X) → X → Prop}
    (h : FS (α := Option α) fun X m w => Q X m (fun a => w (some a)) (w none)) :
    FS fun X m v => ∀ x, Q X m v x := by
  obtain ⟨φ, h⟩ := (h.not.ex (Q := fun X m v x => ¬ Q X m v x)).not
  exact ⟨φ, fun X m v => (h X m v).trans not_exists_not⟩
theorem mem (a b : α) : FS fun X m v => m (v a) (v b) :=
  ⟨memF a b, fun X m v => realize_memF m a b v⟩
theorem eq (a b : α) : FS fun X m v => v a = v b :=
  ⟨Term.equal (Term.var a) (Term.var b), fun X m v => by letI := strOf m; simp [Sat]⟩
end FS

theorem FU.or {α : Type} {R S : ∀ (M : Type) [Lh.Structure M], (α → M) → Prop}
    (h : FU R) (h' : FU S) : FU fun M _ v => R M v ∨ S M v := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, h'⟩ := h'
  exact ⟨φ ⊔ ψ, fun M _ v => Formula.realize_sup.trans (or_congr (h M v) (h' M v))⟩

/-- Proves `FS R` by following the shape of `R`. -/
macro "fs" : tactic => `(tactic| repeat' first
  | exact FS.mem _ _ | exact FS.eq _ _
  | apply FS.not | apply FS.and | apply FS.or | apply FS.iff | apply FS.imp
  | apply FS.ex | apply FS.all)
/-- Proves `FU R` by following the shape of `R`. -/
macro "fu" : tactic => `(tactic| repeat' first
  | exact FU.e _ _ | exact FU.eq _ _
  | apply FU.not | apply FU.and | apply FU.or | apply FU.iff | apply FU.imp
  | apply FU.ex | apply FU.all)

theorem fs_InfE : FS (α := Empty) fun X m _ => InfE m := by
  simp only [InfE, App, Codes, IsPr]
  fs
theorem fu_InfE : FU (α := Empty) fun M _ _ => InfE (E0 (M := M)) := by
  simp only [InfE, App, Codes, IsPr]
  fu

/-- `Inf_E` as a sentence: Dedekind infinity with `∈` replaced by `E`. -/
theorem exists_infE_sentence : ∃ σ : Lset.Sentence, ∀ (X : Type) (m : X → X → Prop),
    (letI := strOf m; X ⊨ σ) ↔ InfE (Dis m) := by
  obtain ⟨φ, h⟩ := fs_InfE
  refine ⟨disguise φ, fun X m => ?_⟩
  exact (realize_disguise m φ default default).trans (h X (Dis m) default)

theorem exists_inductive_sentence : ∃ σ : Lset.Sentence, ∀ (X : Type) (m : X → X → Prop),
    (letI := strOf m; X ⊨ σ) ↔ ∃ w, Inductive m w := by
  have : FS (α := Empty) fun X m _ => ∃ w, Inductive m w := by
    simp only [Inductive, IsSucc]
    fs
  obtain ⟨φ, h⟩ := this
  exact ⟨φ, fun X m => h X m default⟩

theorem exists_least_sentence : ∃ σ : Lset.Sentence, ∀ (X : Type) (m : X → X → Prop),
    (letI := strOf m; X ⊨ σ) ↔
      ∃ w, Inductive m w ∧ ∀ w', Inductive m w' → ∀ z, m z w → m z w' := by
  have : FS (α := Empty) fun X m _ =>
      ∃ w, Inductive m w ∧ ∀ w', Inductive m w' → ∀ z, m z w → m z w' := by
    simp only [Inductive, IsSucc]
    fs
  obtain ⟨φ, h⟩ := this
  exact ⟨φ, fun X m => h X m default⟩

/-! ### Finite factors have no Dedekind infinite set, factors with labels in `ℕ` have one -/

theorem not_infE_finite {X : Type} [Finite X] (E : X → X → Prop) : ¬ InfE E := by
  rintro ⟨a, f, -, h2, h3, h4, h5, o, ho, ho'⟩
  choose g hg using h3
  let F : {x // E x a} → {x // E x a} := fun x => ⟨g x.1 x.2, (h2 _ _ (hg x.1 x.2)).2⟩
  have hF : Function.Injective F := by
    intro x y hxy
    have h : g x.1 x.2 = g y.1 y.2 := congrArg Subtype.val hxy
    exact Subtype.ext (h5 _ _ _ (hg x.1 x.2) (h ▸ hg y.1 y.2))
  obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.1 hF ⟨o, ho⟩
  have h : g x.1 x.2 = o := congrArg Subtype.val hx
  exact ho' x.1 (h ▸ hg x.1 x.2)

theorem isPr_unique {X : Type} {E : X → X → Prop} {u a b c d : X} (h : IsPr E u a b)
    (h' : IsPr E u c d) : (a = c ∨ a = d) ∧ (b = c ∨ b = d) ∧ (c = a ∨ c = b) ∧ (d = a ∨ d = b) :=
  ⟨(h' a).1 ((h a).2 (.inl rfl)), (h' b).1 ((h b).2 (.inr rfl)),
    (h c).1 ((h' c).2 (.inl rfl)), (h d).1 ((h' d).2 (.inr rfl))⟩

/-- A code determines the coded pair. -/
theorem codes_unique {X : Type} {E : X → X → Prop} {p a b c d : X} (h : Codes E p a b)
    (h' : Codes E p c d) : a = c ∧ b = d := by
  obtain ⟨⟨u, hu, hu'⟩, ⟨w, hw, hw'⟩, h3⟩ := h
  obtain ⟨⟨r, hr, hr'⟩, ⟨s, hs, hs'⟩, h3'⟩ := h'
  have hac : a = c := by
    rcases h3' u hu with h | h
    · have := isPr_unique hu' h; tauto
    · have := isPr_unique hu' h; have := this.2.2.1; tauto
  subst hac
  refine ⟨rfl, ?_⟩
  rcases h3' w hw with h | h
  · have h1 := isPr_unique hw' h
    have hba : b = a := by tauto
    subst hba
    rcases h3 s hs with h | h <;> · have := isPr_unique h hs'; tauto
  · have h1 := isPr_unique hw' h
    rcases h1.2.1 with h2 | h2
    · subst h2
      have := h1.2.2.2; tauto
    · exact h2

theorem infE_nat (n : ℕ) (hn : 4 ≤ n) : InfE (E0 (M := HL Set.univ n)) := by
  have ex : ∀ i < n, ∀ S : Set (HL Set.univ n), (∀ y ∈ S, HL.lev y < i) → ∀ k,
      ∃ x, HL.lev x = i ∧ HL.ext x = S ∧ HL.lab x = k := fun i hi S hS k =>
    let ⟨x, hx, _⟩ := HL.exists_unique i hi S hS k trivial; ⟨x, hx⟩
  choose e he1 he2 he3 using fun k => ex 0 (by omega) ∅ (by simp) k
  have einj : ∀ {k l}, e k = e l → k = l := fun {k l} h => by rw [← he3 k, ← he3 l, h]
  obtain ⟨a, -, ha, -⟩ := ex 1 (by omega) (Set.range e) (by rintro _ ⟨k, rfl⟩; rw [he1]; omega) 0
  obtain ⟨f, -, hf, -⟩ := ex 3 (by omega)
    {p | HL.lev p < 3 ∧ ∃ k, Codes E0 p (e k) (e (k + 1))} (fun y hy => hy.1) 0
  have hpair : ∀ k l, ∃ u, HL.lev u = 1 ∧ IsPr E0 u (e k) (e l) := by
    intro k l
    obtain ⟨u, h1, h2, -⟩ := ex 1 (by omega) {e k, e l}
      (by rintro _ (rfl | rfl) <;> rw [he1] <;> omega) 0
    exact ⟨u, h1, fun z => by rw [hl_e, h2]; rfl⟩
  have happ : ∀ x y, App E0 f x y ↔ ∃ k, x = e k ∧ y = e (k + 1) := by
    intro x y
    constructor
    · rintro ⟨p, hp, hc⟩
      rw [hl_e, hf] at hp
      obtain ⟨-, k, hk⟩ := hp
      obtain ⟨h1, h2⟩ := codes_unique hc hk
      exact ⟨k, h1, h2⟩
    · rintro ⟨k, rfl, rfl⟩
      obtain ⟨u, hu, hu'⟩ := hpair k k
      obtain ⟨w, hw, hw'⟩ := hpair k (k + 1)
      obtain ⟨p, h1, h2, -⟩ := ex 2 (by omega) {u, w}
        (by rintro _ (rfl | rfl) <;> omega) 0
      have hc : Codes E0 p (e k) (e (k + 1)) := by
        refine ⟨⟨u, ?_, hu'⟩, ⟨w, ?_, hw'⟩, fun z hz => ?_⟩
        · rw [hl_e, h2]; exact .inl rfl
        · rw [hl_e, h2]; exact .inr rfl
        · rw [hl_e, h2] at hz
          rcases hz with rfl | rfl
          · exact .inl hu'
          · exact .inr hw'
      refine ⟨p, ?_, hc⟩
      rw [hl_e, hf]
      exact ⟨by omega, k, hc⟩
  have hmem : ∀ x, E0 x a ↔ ∃ k, e k = x := fun x => by rw [hl_e, ha]; rfl
  refine ⟨a, f, fun p hp => ?_, fun x y h => ?_, fun x hx => ?_, fun x y y' h h' => ?_,
    fun x x' y h h' => ?_, e 0, (hmem _).2 ⟨0, rfl⟩, fun x h => ?_⟩
  · rw [hl_e, hf] at hp
    obtain ⟨-, k, hk⟩ := hp
    exact ⟨_, _, hk⟩
  · obtain ⟨k, rfl, rfl⟩ := (happ _ _).1 h
    exact ⟨(hmem _).2 ⟨k, rfl⟩, (hmem _).2 ⟨k + 1, rfl⟩⟩
  · obtain ⟨k, rfl⟩ := (hmem _).1 hx
    exact ⟨e (k + 1), (happ _ _).2 ⟨k, rfl, rfl⟩⟩
  · obtain ⟨k, rfl, rfl⟩ := (happ _ _).1 h
    obtain ⟨l, h1, rfl⟩ := (happ _ _).1 h'
    rw [einj h1]
  · obtain ⟨k, rfl, rfl⟩ := (happ _ _).1 h
    obtain ⟨l, rfl, h1⟩ := (happ _ _).1 h'
    have := einj h1
    rw [show k = l by omega]
  · obtain ⟨k, -, h1⟩ := (happ _ _).1 h
    have := einj h1
    omega

/-! ### Consistency statements -/

theorem satisfiable_of_model {X : Type} [Nonempty X] (m : X → X → Prop) (T : Lset.Theory)
    (h : letI := strOf m; X ⊨ T) : T.IsSatisfiable := by
  letI := strOf m
  haveI : X ⊨ T := h
  exact Theory.Model.isSatisfiable X

/-- The model for a family of label sets, together with its `E`-theory. -/
theorem exists_model (K : ℕ → Set ℕ) (hK : ∀ n, ∀ k ≤ n, k ∈ K n) :
    ∃ (X : Type) (m : X → X → Prop), Nonempty X ∧ (letI := strOf m; X ⊨ DST) ∧
      (∃ w, Inductive m w) ∧
      (¬ ∃ w, Inductive m w ∧ ∀ w', Inductive m w' → ∀ z, m z w → m z w') ∧
      ((∃ N, ∀ n ≥ N, InfE (E0 (M := HL (K n) (n + 1)))) → InfE (Dis m)) ∧
      ((∃ N, ∀ n ≥ N, ¬ InfE (E0 (M := HL (K n) (n + 1)))) → ¬ InfE (Dis m)) := by
  obtain ⟨X, inst, hX, H, tr⟩ := exists_hier K hK
  obtain ⟨m, h1, h2, h3, h4⟩ := H.models
  refine ⟨X, m, let ⟨x, _⟩ := H.deep 0; ⟨x⟩, h1, h3, h4, ?_, ?_⟩
  · rintro ⟨N, hN⟩
    rw [h2]
    exact tr (fun M _ _ => InfE (E0 (M := M))) fu_InfE ⟨N, fun n hn _ => hN n hn⟩ Empty.elim
  · rintro ⟨N, hN⟩
    rw [h2]
    exact tr (fun M _ _ => ¬ InfE (E0 (M := M))) fu_InfE.not ⟨N, fun n hn _ => hN n hn⟩ Empty.elim

/-- DST is consistent with the ZF axiom of Infinity plus "there is no least inductive set". -/
theorem infinity_without_omega : ∃ inf least : Lset.Sentence,
    (∀ (X : Type) (m : X → X → Prop), (letI := strOf m; X ⊨ inf) ↔ ∃ w, Inductive m w) ∧
    (∀ (X : Type) (m : X → X → Prop), (letI := strOf m; X ⊨ least) ↔
      ∃ w, Inductive m w ∧ ∀ w', Inductive m w' → ∀ z, m z w → m z w') ∧
    (DST ∪ {inf, ∼least}).IsSatisfiable := by
  obtain ⟨inf, h1⟩ := exists_inductive_sentence
  obtain ⟨least, h2⟩ := exists_least_sentence
  refine ⟨inf, least, h1, h2, ?_⟩
  obtain ⟨X, m, hne, h3, h4, h5, -⟩ := exists_model (fun n => {k | k ≤ n}) fun n k hk => hk
  refine satisfiable_of_model m _ ?_
  letI := strOf m
  refine (Theory.model_iff _).2 ?_
  rintro φ (h | rfl | rfl)
  · exact h3.realize_of_mem φ h
  · exact (h1 X m).2 h4
  · exact (Formula.realize_not).2 fun h => h5 ((h2 X m).1 h)

/-- **Independence.** The existence of a Dedekind infinite set in the sense of `E` is neither
provable nor refutable in DST. -/
theorem infE_independent : ∃ σ : Lset.Sentence,
    (∀ (X : Type) (m : X → X → Prop), (letI := strOf m; X ⊨ σ) ↔ InfE (Dis m)) ∧
    (DST ∪ {σ}).IsSatisfiable ∧ (DST ∪ {∼σ}).IsSatisfiable := by
  obtain ⟨σ, hσ⟩ := exists_infE_sentence
  refine ⟨σ, hσ, ?_, ?_⟩
  · obtain ⟨X, m, hne, h3, -, -, h4, -⟩ := exists_model (fun _ => Set.univ) fun n k hk => trivial
    refine satisfiable_of_model m _ ?_
    letI := strOf m
    refine (Theory.model_iff _).2 ?_
    rintro φ (h | rfl)
    · exact h3.realize_of_mem φ h
    · exact (hσ X m).2 (h4 ⟨3, fun n hn => infE_nat _ (by omega)⟩)
  · obtain ⟨X, m, hne, h3, -, -, -, h4⟩ :=
      exists_model (fun n => {k | k ≤ n}) fun n k hk => hk
    refine satisfiable_of_model m _ ?_
    letI := strOf m
    refine (Theory.model_iff _).2 ?_
    rintro φ (h | rfl)
    · exact h3.realize_of_mem φ h
    · refine (Formula.realize_not).2 fun h => h4 ⟨0, fun n _ => ?_⟩ ((hσ X m).1 h)
      haveI : Finite ({k | k ≤ n} : Set ℕ) := (Set.finite_le_nat n).to_subtype
      haveI := HL.finite (K := {k | k ≤ n}) (n + 1)
      exact not_infE_finite _

end DST
