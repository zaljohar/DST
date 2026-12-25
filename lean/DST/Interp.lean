import DST.Infinity
import DST.Types

/-!
# The interpretation of type theory in the language of `E`

Everything is defined from a binary relation `E` on `X` and three parameters: `w` (whose
`E`-members are the numbers), `o` (zero) and `f` (coding the successor function).
Type `0` consists of the `E`-members of `w`. Objects of type `j+1` lie in `W (n-1-j)`, and
have only objects of type `j` as `E`-members, closed under the equality of type `j`.
-/

open FirstOrder FirstOrder.Language

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace DST

section Defs
variable {X : Type} (E : X → X → Prop)

/-- `W 0` is everything, `W (i+1)` consists of the `E`-members of elements of `W i`. -/
def W : ℕ → X → Prop
  | 0, _ => True
  | i + 1, y => ∃ z, W i z ∧ E y z

/-- Equality of type `j`. -/
def Eqv : ℕ → X → X → Prop
  | 0, x, y => x = y
  | _ + 1, x, y => ∀ z, E z x ↔ E z y

/-- Objects of type `j`, in the interpretation of depth `n`. -/
def Ty (w : X) (n : ℕ) : ℕ → X → Prop
  | 0, x => E x w
  | j + 1, x => W E (n - 1 - j) x ∧ (∀ y, E y x → Ty w n j y) ∧
      ∀ y y', Ty w n j y → Ty w n j y' → Eqv E j y y' → E y x → E y' x

/-- The translation of typed formulas. -/
def SatR {C : ℕ → Type} (w o f : X) (n : ℕ) (c : ∀ i, C i → X) : TF C → (∀ _ : ℕ, ℕ → X) → Prop
  | .mem i x y, v => E (Tm.val (T := fun _ => X) c v x) (Tm.val (T := fun _ => X) c v y)
  | .eq i x y, v => Eqv E i (Tm.val (T := fun _ => X) c v x) (Tm.val (T := fun _ => X) c v y)
  | .zero x, v => Tm.val (T := fun _ => X) c v x = o
  | .succ x y, v => App E f (Tm.val (T := fun _ => X) c v x) (Tm.val (T := fun _ => X) c v y)
  | .fls, _ => False
  | .imp φ ψ, v => SatR w o f n c φ v → SatR w o f n c ψ v
  | .all i φ, v => ∀ x, Ty E w n i x → SatR w o f n c φ (push (T := fun _ => X) i x v)

/-- `f` codes a function on the `E`-members of `w` making them Peano numbers with zero `o`,
and the parameters lie deep enough for `n` types. -/
def GoodP (n : ℕ) (w o f : X) : Prop :=
  (∀ x, E x w → W E n x) ∧ (W E (n - 3) w ∧ W E (n - 3) f) ∧
  (∀ p, E p f → ∃ x y, Codes E p x y) ∧
  (∀ x y, App E f x y → E x w ∧ E y w) ∧
  (∀ x, E x w → ∃ y, App E f x y) ∧
  (∀ x y y', App E f x y → App E f x y' → y = y') ∧
  (∀ x x' y, App E f x y → App E f x' y → x = x') ∧
  (E o w ∧ ∀ x, ¬ App E f x o) ∧
  ∀ s, E o s → (∀ x y, E x s → App E f x y → E y s) → ∀ x, E x w → E x s

/-- The translation of "`σ` holds", where free variables are read existentially: for some good
parameters, and some object `d i` of each type `i ≤ n` as the value of the variables of that
type, `σ` holds. For sentences `σ` the choice of `d` is irrelevant. -/
def Tau (n : ℕ) (σ : TF fun _ => Empty) : Prop :=
  ∃ w o f, GoodP E n w o f ∧ ∃ d : Fin (n + 1) → X, (∀ i, Ty E w n i.1 (d i)) ∧
    SatR E w o f n (fun _ e => e.elim) σ fun i _ => d ⟨min i n, by omega⟩

/-- Dedekind infinity with witnesses in `W k`. -/
def InfAt (k : ℕ) : Prop := ∃ a f, (W E k a ∧ W E k f) ∧
  (∀ p, E p f → ∃ x y, Codes E p x y) ∧
  (∀ x y, App E f x y → E x a ∧ E y a) ∧
  (∀ x, E x a → ∃ y, App E f x y) ∧
  (∀ x y y', App E f x y → App E f x y' → y = y') ∧
  (∀ x x' y, App E f x y → App E f x' y → x = x') ∧
  ∃ o, E o a ∧ ∀ x, ¬ App E f x o

theorem infAt_zero : InfAt E 0 ↔ InfE E := by simp only [InfAt, InfE, W, true_and, and_self]
end Defs

/-! ### These notions are first-order -/

namespace FS
theorem sub {α β : Type} {R : ∀ X : Type, (X → X → Prop) → (α → X) → Prop} (h : FS R)
    (g : α → β) : FS fun X m v => R X m fun a => v (g a) := by
  obtain ⟨φ, h⟩ := h
  refine ⟨Formula.relabel g φ, fun X m v => ?_⟩
  letI := strOf m
  exact Formula.realize_relabel.trans (h X m _)

theorem exN {α : Type} {k : ℕ} {Q : ∀ X : Type, (X → X → Prop) → (α → X) → (Fin k → X) → Prop}
    (h : FS (α := α ⊕ Fin k) fun X m w => Q X m (fun a => w (.inl a)) fun i => w (.inr i)) :
    FS fun X m v => ∃ d, Q X m v d := by
  obtain ⟨φ, h⟩ := h
  refine ⟨Formula.iExs (Fin k) φ, fun X m v => ?_⟩
  letI := strOf m
  exact Formula.realize_iExs.trans (exists_congr fun d => h X m _)

theorem fls {α : Type} : FS (α := α) fun _ _ _ => False :=
  ⟨⊥, fun X m v => by letI := strOf m; simp [Sat]⟩
theorem tru {α : Type} : FS (α := α) fun _ _ _ => True :=
  ⟨⊤, fun X m v => by letI := strOf m; simp [Sat]⟩

theorem finAll {α : Type} : ∀ {k : ℕ} {R : Fin k → ∀ X : Type, (X → X → Prop) → (α → X) → Prop},
    (∀ i, FS (R i)) → FS fun X m v => ∀ i, R i X m v
  | 0, _, _ => by
    obtain ⟨φ, h⟩ := tru (α := α)
    exact ⟨φ, fun X m v => (h X m v).trans (by simp)⟩
  | k + 1, _, h => by
    obtain ⟨φ, h'⟩ := (h 0).and (finAll fun i => h i.succ)
    exact ⟨φ, fun X m v => by
      refine (h' X m v).trans ?_
      simp only [Fin.forall_fin_succ]⟩

theorem w : ∀ (i : ℕ) {α : Type} (a : α), FS fun X m v => W m i (v a)
  | 0, _, _ => tru
  | i + 1, _, a => FS.ex (Q := fun X m v z => W m i z ∧ m (v a) z)
      ((FS.w i none).and (FS.mem _ _))

theorem eqv (j : ℕ) {α : Type} (a b : α) : FS fun X m v => Eqv m j (v a) (v b) := by
  cases j with
  | zero => exact FS.eq _ _
  | succ j => simp only [Eqv]; fs

theorem ty (n : ℕ) : ∀ (j : ℕ) {α : Type} (a b : α), FS fun X m v => Ty m (v b) n j (v a)
  | 0, _, _, _ => FS.mem _ _
  | j + 1, _, a, b => by
    simp only [Ty]
    refine (FS.w _ _).and (FS.and ?_ ?_)
    · exact FS.all ((FS.mem _ _).imp (FS.ty n j none (some b)))
    · exact FS.all (FS.all ((FS.ty n j (some none) (some (some b))).imp
        ((FS.ty n j none (some (some b))).imp ((FS.eqv j _ _).imp
          ((FS.mem _ _).imp (FS.mem _ _))))))

theorem app {α : Type} (a b c : α) : FS fun X m v => App m (v a) (v b) (v c) := by
  simp only [App, Codes, IsPr]
  fs

theorem codes {α : Type} (a b c : α) : FS fun X m v => Codes m (v a) (v b) (v c) := by
  simp only [Codes, IsPr]
  fs
end FS

/-- Proves `FS R`, treating the notions above as atoms. -/
macro "fs'" : tactic => `(tactic| repeat' first
  | exact FS.mem _ _ | exact FS.eq _ _ | exact FS.app _ _ _ | exact FS.codes _ _ _
  | exact FS.w _ _
  | apply FS.not | apply FS.and | apply FS.or | apply FS.iff | apply FS.imp
  | apply FS.ex | apply FS.all)

/-- Variables of the translation: typed variables, constants, and the parameters `w, o, f`. -/
abbrev TV (C : ℕ → Type) := (ℕ × ℕ) ⊕ ((Σ i, C i) ⊕ Fin 3)

/-- The relation expressed by the translation of `φ`, as a relation of all its variables. -/
def SatV {C : ℕ → Type} (n : ℕ) (φ : TF C) (X : Type) (E : X → X → Prop) (v : TV C → X) : Prop :=
  SatR E (v (.inr (.inr 0))) (v (.inr (.inr 1))) (v (.inr (.inr 2))) n
    (fun i a => v (.inr (.inl ⟨i, a⟩))) φ fun i k => v (.inl (i, k))

/-- The variable for a term. -/
def tv {C : ℕ → Type} {i : ℕ} : Tm C i → TV C
  | .inl k => .inl (i, k)
  | .inr a => .inr (.inl ⟨i, a⟩)

theorem tv_val {C : ℕ → Type} {X : Type} (v : TV C → X) {i : ℕ} (t : Tm C i) :
    Tm.val (T := fun _ => X) (fun i a => v (.inr (.inl ⟨i, a⟩))) (fun i k => v (.inl (i, k))) t =
      v (tv t) := by cases t <;> rfl

theorem fs_SatV {C : ℕ → Type} (n : ℕ) : ∀ φ : TF C, FS (SatV n φ)
  | .mem i x y => by
    change FS fun X E v => SatV n (.mem i x y) X E v
    simp only [SatV, SatR, tv_val]; exact FS.mem _ _
  | .eq i x y => by
    change FS fun X E v => SatV n (.eq i x y) X E v
    simp only [SatV, SatR, tv_val]; exact FS.eqv i _ _
  | .zero x => by
    change FS fun X E v => SatV n (.zero x) X E v
    simp only [SatV, SatR, tv_val]; exact FS.eq _ _
  | .succ x y => by
    change FS fun X E v => SatV n (.succ x y) X E v
    simp only [SatV, SatR, tv_val]; exact FS.app _ _ _
  | .fls => FS.fls
  | .imp φ ψ => (fs_SatV n φ).imp (fs_SatV n ψ)
  | .all i φ => by
    let g : TV C → Option (TV C) := fun s => match s with
      | .inl (j, 0) => if i = j then none else some (.inl (j, 0))
      | .inl (j, k + 1) => some (.inl (j, k))
      | .inr s => some (.inr s)
    have h := FS.all (Q := fun X m v x => Ty m (v (.inr (.inr 0))) n i x →
      SatV n φ X m fun a => (g a).elim x v)
      ((FS.ty n i (α := Option (TV C)) none (some (.inr (.inr 0)))).imp (by
        obtain ⟨ψ, hψ⟩ := (fs_SatV n φ).sub g
        refine ⟨ψ, fun X m v => (hψ X m v).trans (iff_of_eq (congrArg _ ?_))⟩
        funext a
        cases g a <;> simp))
    obtain ⟨ψ, hψ⟩ := h
    refine ⟨ψ, fun X m v => (hψ X m v).trans ?_⟩
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    simp only [SatV]
    refine iff_of_eq (congrArg _ ?_)
    funext j k
    cases k with
    | zero => by_cases h : i = j <;> simp [g, push, h]
    | succ k => rfl

theorem fs_good (n : ℕ) {α : Type} (a b c : α) :
    FS fun X m v => GoodP m n (v a) (v b) (v c) := by
  simp only [GoodP]
  fs'

theorem fs_tau (n : ℕ) (σ : TF fun _ => Empty) : FS (α := Empty) fun X m _ => Tau m n σ := by
  simp only [Tau]
  refine FS.ex (FS.ex (FS.ex ((fs_good n _ _ _).and (FS.exN (FS.and ?_ ?_)))))
  · exact FS.finAll fun i => FS.ty n _ _ _
  · let g : TV (fun _ => Empty) → Option (Option (Option Empty)) ⊕ Fin (n + 1) := fun s =>
      match s with
      | .inl (i, _) => .inr ⟨min i n, by omega⟩
      | .inr (.inl ⟨_, e⟩) => e.elim
      | .inr (.inr 0) => .inl (some (some none))
      | .inr (.inr 1) => .inl (some none)
      | .inr (.inr 2) => .inl none
    obtain ⟨ψ, hψ⟩ := (fs_SatV n σ).sub g
    refine ⟨ψ, fun X m v => (hψ X m v).trans (iff_of_eq ?_)⟩
    simp only [SatV]
    congr 1
    funext i e; exact e.elim

theorem fs_infAt (k : ℕ) : FS (α := Empty) fun X m _ => InfAt m k := by
  simp only [InfAt]
  fs'

/-- A statement about `E` as a sentence of the language of set theory. -/
theorem exists_sentence {R : ∀ X : Type, (X → X → Prop) → Prop}
    (h : FS (α := Empty) fun X m _ => R X m) : ∃ σ : Lset.Sentence,
    ∀ (X : Type) (m : X → X → Prop), (letI := strOf m; X ⊨ σ) ↔ R X (Dis m) := by
  obtain ⟨φ, h⟩ := h
  refine ⟨disguise φ, fun X m => ?_⟩
  exact (realize_disguise m φ default default).trans (h X (Dis m) default)

/-! ### Correspondence with a typed structure -/

/-- `ρ i x t` says that `x` represents the object `t` of type `i` of the typed structure `M`. -/
structure Corr {X : Type} (E : X → X → Prop) (w o f : X) (n : ℕ) (M : TStr)
    (ρ : ∀ i, X → M.T i → Prop) : Prop where
  dom : ∀ i ≤ n, ∀ x, Ty E w n i x ↔ ∃ t, ρ i x t
  tot : ∀ i ≤ n, ∀ t, ∃ x, ρ i x t
  eq : ∀ i ≤ n, ∀ x x' t t', ρ i x t → ρ i x' t' → (t = t' ↔ Eqv E i x x')
  mem : ∀ i, i + 1 ≤ n → ∀ x y t a, ρ i x t → ρ (i + 1) y a → (M.mem t a ↔ E x y)
  zero : ∀ x t, ρ 0 x t → (M.zero t ↔ x = o)
  succ : ∀ x y t u, ρ 0 x t → ρ 0 y u → (M.succ t u ↔ App E f x y)

namespace Corr
variable {X : Type} {E : X → X → Prop} {w o f : X} {n : ℕ} {M : TStr}
  {ρ : ∀ i, X → M.T i → Prop}

theorem sat (R : Corr E w o f n M ρ) {C : ℕ → Type} (c : ∀ i, C i → X) (c' : ∀ i, C i → M.T i)
    (hc : ∀ i ≤ n, ∀ a, ρ i (c i a) (c' i a)) :
    ∀ (φ : TF C), φ.Bd n → ∀ (v : ∀ _ : ℕ, ℕ → X) (u : M.Val),
      (∀ i ≤ n, ∀ k, ρ i (v i k) (u i k)) → (SatR E w o f n c φ v ↔ M.Sat c' φ u) := by
  have tm : ∀ (v : ∀ _ : ℕ, ℕ → X) (u : M.Val), (∀ i ≤ n, ∀ k, ρ i (v i k) (u i k)) →
      ∀ i ≤ n, ∀ t : Tm C i, ρ i (Tm.val (T := fun _ => X) c v t) (Tm.val c' u t) := by
    intro v u h i hi t
    cases t with
    | inl k => exact h i hi k
    | inr a => exact hc i hi a
  intro φ
  induction φ with
  | mem i x y => exact fun b v u h => (R.mem i b _ _ _ _ (tm v u h i (Nat.le_of_succ_le b) x)
      (tm v u h _ b y)).symm
  | eq i x y => exact fun b v u h => (R.eq i b _ _ _ _ (tm v u h i b x) (tm v u h i b y)).symm
  | zero x => exact fun b v u h => (R.zero _ _ (tm v u h 0 (Nat.zero_le _) x)).symm
  | succ x y => exact fun b v u h => (R.succ _ _ _ _ (tm v u h 0 (Nat.zero_le _) x)
      (tm v u h 0 (Nat.zero_le _) y)).symm
  | fls => exact fun b v u h => Iff.rfl
  | imp φ ψ ih1 ih2 => exact fun b v u h => imp_congr (ih1 b.1 v u h) (ih2 b.2 v u h)
  | all i φ ih =>
    intro b v u h
    have hp : ∀ x t, ρ i x t → ∀ j ≤ n, ∀ k,
        ρ j (push (T := fun _ => X) i x v j k) (push i t u j k) := by
      intro x t hx j hj k
      cases k with
      | zero =>
        by_cases e : i = j
        · subst e; simpa using hx
        · simpa [push, e] using h j hj 0
      | succ k => exact h j hj k
    constructor
    · intro h1 t
      obtain ⟨x, hx⟩ := R.tot i b.1 t
      exact (ih b.2 _ _ (hp x t hx)).1 (h1 x ((R.dom i b.1 x).2 ⟨t, hx⟩))
    · intro h1 x hx
      obtain ⟨t, ht⟩ := (R.dom i b.1 x).1 hx
      exact (ih b.2 _ _ (hp x t ht)).2 (h1 t)

/-- Truth of `σ` in `M`, free variables read existentially. -/
theorem _root_.DST.Corr.tau (R : Corr E w o f n M ρ) (hne : ∀ i, Nonempty (M.T i))
    (σ : TF fun _ => Empty) (hσ : σ.Bd n) :
    (∃ d : Fin (n + 1) → X, (∀ i, Ty E w n i.1 (d i)) ∧
      SatR E w o f n (fun _ e => e.elim) σ fun i _ => d ⟨min i n, by omega⟩) ↔
    ∃ d : ∀ i, M.T i, M.Sat (fun _ e => e.elim) σ fun i _ => d i := by
  classical
  constructor
  · rintro ⟨d, h1, h2⟩
    have : ∀ i, ∃ t : M.T i, i ≤ n → ρ i (d ⟨min i n, by omega⟩) t := by
      intro i
      by_cases hi : i ≤ n
      · have h3 := h1 ⟨min i n, by omega⟩
        have e : min i n = i := min_eq_left hi
        obtain ⟨t, ht⟩ := (R.dom i hi (d ⟨min i n, by omega⟩)).1 (by
          have h4 : (⟨min i n, by omega⟩ : Fin (n + 1)).1 = i := e
          rw [h4] at h3; exact h3)
        exact ⟨t, fun _ => ht⟩
      · exact ⟨(hne i).some, fun h => absurd h hi⟩
    choose u hu using this
    exact ⟨u, (R.sat _ _ (fun _ _ e => e.elim) σ hσ _ _ fun i hi _ => hu i hi).1 h2⟩
  · rintro ⟨u, h⟩
    have : ∀ i : Fin (n + 1), ∃ x, ρ i.1 x (u i.1) := fun i => R.tot _ (by omega) _
    choose d hd using this
    refine ⟨d, fun i => (R.dom _ (by omega) _).2 ⟨_, hd i⟩, ?_⟩
    refine (R.sat _ _ (fun _ _ e => e.elim) σ hσ _ _ fun i hi _ => ?_).2 h
    have e : (⟨min i n, by omega⟩ : Fin (n + 1)) = ⟨i, by omega⟩ := Fin.ext (min_eq_left hi)
    rw [e]; exact hd ⟨i, by omega⟩
end Corr

end DST
