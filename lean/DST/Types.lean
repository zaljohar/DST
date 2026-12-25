import Mathlib.Tactic

/-!
# Finite type theory over a base type

`TF C` is the syntax of typed formulas with constants from `C`; variables are de Bruijn
indices, one stack for all types. Structures have arbitrary (Henkin) higher types.
`IsTST n` is simple type theory with types `0,…,n`; `IsPT n` adds that type `0` is a model of
the second-order Peano axioms for zero and successor. `IsPT 3` is fourth-order arithmetic in
the signature `0, S`; addition and multiplication are shown to be definable in `Arith.lean`.
-/

set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace DST

/-- Terms of type `i`: variables and constants. -/
abbrev Tm (C : ℕ → Type) (i : ℕ) := ℕ ⊕ C i

/-- Typed formulas. -/
inductive TF (C : ℕ → Type) : Type
  | mem (i : ℕ) (x : Tm C i) (y : Tm C (i + 1)) : TF C
  | eq (i : ℕ) (x y : Tm C i) : TF C
  | zero (x : Tm C 0) : TF C
  | succ (x y : Tm C 0) : TF C
  | fls : TF C
  | imp (φ ψ : TF C) : TF C
  | all (i : ℕ) (φ : TF C) : TF C

/-- All types occurring in `φ` are at most `n`. -/
def TF.Bd {C : ℕ → Type} (n : ℕ) : TF C → Prop
  | .mem i _ _ => i + 1 ≤ n
  | .eq i _ _ => i ≤ n
  | .zero _ => True
  | .succ _ _ => True
  | .fls => True
  | .imp φ ψ => φ.Bd n ∧ ψ.Bd n
  | .all i φ => i ≤ n ∧ φ.Bd n

theorem TF.Bd.mono {C : ℕ → Type} {n k : ℕ} (h : n ≤ k) : ∀ {φ : TF C}, φ.Bd n → φ.Bd k
  | .mem _ _ _, h' => le_trans h' h
  | .eq _ _ _, h' => le_trans h' h
  | .zero _, _ => trivial
  | .succ _ _, _ => trivial
  | .fls, _ => trivial
  | .imp _ _, h' => ⟨h'.1.mono h, h'.2.mono h⟩
  | .all _ _, h' => ⟨le_trans h'.1 h, h'.2.mono h⟩

/-- A typed structure. -/
structure TStr where
  T : ℕ → Type
  mem : ∀ {i}, T i → T (i + 1) → Prop
  zero : T 0 → Prop
  succ : T 0 → T 0 → Prop

/-- Push a value of type `i` on the stack of variables. -/
def push {T : ℕ → Type} (i : ℕ) (x : T i) (v : ∀ j, ℕ → T j) : ∀ j, ℕ → T j
  | j, 0 => if h : i = j then h ▸ x else v j 0
  | j, k + 1 => v j k

@[simp] theorem push_zero {T : ℕ → Type} (i : ℕ) (x : T i) (v : ∀ j, ℕ → T j) :
    push i x v i 0 = x := by simp [push]
@[simp] theorem push_succ {T : ℕ → Type} (i j k : ℕ) (x : T i) (v : ∀ j, ℕ → T j) :
    push i x v j (k + 1) = v j k := rfl

/-- Value of a term. -/
def Tm.val {C T : ℕ → Type} (c : ∀ i, C i → T i) (v : ∀ i, ℕ → T i) {i : ℕ} : Tm C i → T i
  | .inl k => v i k
  | .inr a => c i a

namespace TStr
variable (M : TStr)

/-- Valuations. -/
abbrev Val := ∀ i, ℕ → M.T i

/-- Satisfaction. -/
def Sat {C : ℕ → Type} (c : ∀ i, C i → M.T i) : TF C → M.Val → Prop
  | .mem i x y, v => M.mem (Tm.val c v x) (Tm.val c v y)
  | .eq i x y, v => Tm.val c v x = Tm.val c v y
  | .zero x, v => M.zero (Tm.val c v x)
  | .succ x y, v => M.succ (Tm.val c v x) (Tm.val c v y)
  | .fls, _ => False
  | .imp φ ψ, v => Sat c φ v → Sat c ψ v
  | .all i φ, v => ∀ x : M.T i, Sat c φ (push i x v)

/-- Truth of a formula with parameters from the structure. -/
abbrev SatP (φ : TF M.T) (v : M.Val) : Prop := M.Sat (fun _ x => x) φ v

/-- Simple type theory with types `0,…,n`: extensionality and full comprehension. -/
structure IsTST (n : ℕ) : Prop where
  ne : ∀ i, Nonempty (M.T i)
  ext : ∀ i, i + 1 ≤ n → ∀ a b : M.T (i + 1), (∀ x, M.mem x a ↔ M.mem x b) → a = b
  comp : ∀ i, i + 1 ≤ n → ∀ φ : TF M.T, φ.Bd n → ∀ v,
    ∃ a : M.T (i + 1), ∀ x, M.mem x a ↔ M.SatP φ (push i x v)

/-- `IsTST n` together with the Peano axioms for type `0`. -/
structure IsPT (n : ℕ) : Prop extends M.IsTST n where
  zero_ex : ∃ z, ∀ x, M.zero x ↔ x = z
  succ_ex : ∀ x, ∃ y, ∀ z, M.succ x z ↔ z = y
  succ_inj : ∀ x x' y, M.succ x y → M.succ x' y → x = x'
  succ_ne : ∀ x y, M.zero y → ¬ M.succ x y
  ind : ∀ a : M.T 1, (∀ x, M.zero x → M.mem x a) →
    (∀ x y, M.mem x a → M.succ x y → M.mem y a) → ∀ x, M.mem x a

variable {M}

/-- `f` is a variable or a parameter. -/
def Tt {i : ℕ} (f : M.Val → M.T i) : Prop :=
  ∃ t : Tm M.T i, ∀ v, f v = Tm.val (fun _ x => x) v t

theorem Tt.var (i k : ℕ) : Tt (M := M) fun v => v i k := ⟨.inl k, fun _ => rfl⟩
theorem Tt.const {i : ℕ} (x : M.T i) : Tt (M := M) fun _ => x := ⟨.inr x, fun _ => rfl⟩

/-- `R` is definable with parameters by a formula with types at most `n`. -/
def TD (n : ℕ) (R : M.Val → Prop) : Prop := ∃ φ : TF M.T, φ.Bd n ∧ ∀ v, M.SatP φ v ↔ R v

namespace TD
variable {n : ℕ} {R S : M.Val → Prop}
theorem congr (h : TD n R) (h' : ∀ v, R v ↔ S v) : TD n S :=
  let ⟨φ, b, h⟩ := h; ⟨φ, b, fun v => (h v).trans (h' v)⟩
theorem imp (h : TD n R) (h' : TD n S) : TD n fun v => R v → S v :=
  let ⟨φ, b, h⟩ := h; let ⟨ψ, b', h'⟩ := h'
  ⟨.imp φ ψ, ⟨b, b'⟩, fun v => imp_congr (h v) (h' v)⟩
theorem fls : TD (M := M) n fun _ => False := ⟨.fls, trivial, fun _ => Iff.rfl⟩
theorem not (h : TD n R) : TD n fun v => ¬ R v := h.imp fls
theorem and (h : TD n R) (h' : TD n S) : TD n fun v => R v ∧ S v :=
  (h.imp h'.not).not.congr fun v => by tauto
theorem or (h : TD n R) (h' : TD n S) : TD n fun v => R v ∨ S v :=
  (h.not.imp h').congr fun v => by tauto
theorem iff (h : TD n R) (h' : TD n S) : TD n fun v => R v ↔ S v :=
  ((h.imp h').and (h'.imp h)).congr fun v => by tauto
theorem prop (p : Prop) : TD (M := M) n fun _ => p := by
  by_cases h : p
  · exact fls.not.congr fun _ => by simp [h]
  · exact fls.congr fun _ => by simp [h]
theorem all {i : ℕ} (hi : i ≤ n) {Q : M.Val → M.T i → Prop}
    (h : TD n fun w => Q (fun j k => w j (k + 1)) (w i 0)) : TD n fun v => ∀ x, Q v x := by
  obtain ⟨φ, b, h⟩ := h
  refine ⟨.all i φ, ⟨hi, b⟩, fun v => forall_congr' fun x => (h _).trans ?_⟩
  simp only [push_succ, push_zero]
theorem ex {i : ℕ} (hi : i ≤ n) {Q : M.Val → M.T i → Prop}
    (h : TD n fun w => Q (fun j k => w j (k + 1)) (w i 0)) : TD n fun v => ∃ x, Q v x :=
  ((h.not.all hi (Q := fun v x => ¬ Q v x)).not).congr fun v => not_forall_not
theorem mem {i : ℕ} (hi : i + 1 ≤ n) {f : M.Val → M.T i} {g : M.Val → M.T (i + 1)}
    (hf : Tt f) (hg : Tt g) : TD n fun v => M.mem (f v) (g v) :=
  let ⟨a, ha⟩ := hf; let ⟨b, hb⟩ := hg
  ⟨.mem i a b, hi, fun v => by
    change M.mem _ _ ↔ M.mem _ _
    rw [ha, hb]⟩
theorem eq {i : ℕ} (hi : i ≤ n) {f g : M.Val → M.T i} (hf : Tt f) (hg : Tt g) :
    TD n fun v => f v = g v :=
  let ⟨a, ha⟩ := hf; let ⟨b, hb⟩ := hg
  ⟨.eq i a b, hi, fun v => by
    change _ = _ ↔ _ = _
    rw [ha, hb]⟩
theorem zero {f : M.Val → M.T 0} (hf : Tt f) : TD n fun v => M.zero (f v) :=
  let ⟨a, ha⟩ := hf
  ⟨.zero a, trivial, fun v => by
    change M.zero _ ↔ M.zero _
    rw [ha]⟩
theorem succ {f g : M.Val → M.T 0} (hf : Tt f) (hg : Tt g) :
    TD n fun v => M.succ (f v) (g v) :=
  let ⟨a, ha⟩ := hf; let ⟨b, hb⟩ := hg
  ⟨.succ a b, trivial, fun v => by
    change M.succ _ _ ↔ M.succ _ _
    rw [ha, hb]⟩
theorem finEx {G : Type} [Finite G] {R : G → M.Val → Prop} (h : ∀ g, TD n (R g)) :
    TD n fun v => ∃ g, R g v := by
  classical
  haveI := Fintype.ofFinite G
  have : ∀ s : Finset G, TD n fun v => ∃ g ∈ s, R g v := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fls.congr fun v => by simp
    | insert a s _ ih => exact ((h a).or ih).congr fun v => by simp
  exact (this Finset.univ).congr fun v => by simp
end TD

/-- `R x y` is definable, for relations between types `i` and `j`. -/
def D2 (n : ℕ) {i j : ℕ} (R : M.T i → M.T j → Prop) : Prop :=
  ∀ f g, Tt f → Tt g → TD (M := M) n fun v => R (f v) (g v)
/-- `R x` is definable. -/
def D1 (n : ℕ) {i : ℕ} (R : M.T i → Prop) : Prop :=
  ∀ f, Tt f → TD (M := M) n fun v => R (f v)

/-- Shifting a term under a quantifier. -/
theorem Tt.sh {i : ℕ} {f : M.Val → M.T i} (h : Tt f) :
    Tt (M := M) fun w => f fun j k => w j (k + 1) := by
  obtain ⟨t | x, h⟩ := h
  · exact ⟨.inl (t + 1), fun v => h _⟩
  · exact ⟨.inr x, fun v => h _⟩

/-- Shift a term by one variable. -/
def _root_.DST.Tm.lift {C : ℕ → Type} {i : ℕ} : Tm C i → Tm C i
  | .inl k => .inl (k + 1)
  | .inr a => .inr a

/-- Lift a substitution under a quantifier over type `i`. -/
def _root_.DST.liftS {C : ℕ → Type} (i : ℕ) (σ : ∀ j, ℕ → Tm C j) : ∀ j, ℕ → Tm C j
  | j, 0 => if i = j then .inl 0 else (σ j 0).lift
  | j, k + 1 => (σ j k).lift

def _root_.DST.Tm.sub {C : ℕ → Type} (σ : ∀ j, ℕ → Tm C j) {i : ℕ} : Tm C i → Tm C i
  | .inl k => σ i k
  | .inr a => .inr a

def _root_.DST.TF.sub {C : ℕ → Type} : TF C → (∀ j, ℕ → Tm C j) → TF C
  | .mem i x y, σ => .mem i (x.sub σ) (y.sub σ)
  | .eq i x y, σ => .eq i (x.sub σ) (y.sub σ)
  | .zero x, σ => .zero (x.sub σ)
  | .succ x y, σ => .succ (x.sub σ) (y.sub σ)
  | .fls, _ => .fls
  | .imp φ ψ, σ => .imp (φ.sub σ) (ψ.sub σ)
  | .all i φ, σ => .all i (φ.sub (liftS i σ))

theorem _root_.DST.TF.Bd.sub {C : ℕ → Type} {n : ℕ} : ∀ {φ : TF C} {σ}, φ.Bd n → (φ.sub σ).Bd n
  | .mem _ _ _, _, h => h
  | .eq _ _ _, _, h => h
  | .zero _, _, _ => trivial
  | .succ _ _, _, _ => trivial
  | .fls, _, _ => trivial
  | .imp _ _, _, h => ⟨h.1.sub, h.2.sub⟩
  | .all _ _, _, h => ⟨h.1, h.2.sub⟩

theorem val_sub (σ : ∀ j, ℕ → Tm M.T j) (v : M.Val) {i : ℕ} (t : Tm M.T i) :
    Tm.val (fun _ x => x) v (t.sub σ) =
      Tm.val (fun _ x => x) (fun j k => Tm.val (fun _ x => x) v (σ j k)) t := by
  cases t <;> rfl

theorem val_lift (i : ℕ) (x : M.T i) (v : M.Val) {j : ℕ} (t : Tm M.T j) :
    Tm.val (fun _ x => x) (push i x v) t.lift = Tm.val (fun _ x => x) v t := by
  cases t <;> rfl

theorem sat_sub : ∀ (φ : TF M.T) (σ : ∀ j, ℕ → Tm M.T j) (v : M.Val),
    M.SatP (φ.sub σ) v ↔ M.SatP φ fun j k => Tm.val (fun _ x => x) v (σ j k)
  | .mem i x y, σ, v => by simp only [SatP, TF.sub, Sat, val_sub]
  | .eq i x y, σ, v => by simp only [SatP, TF.sub, Sat, val_sub]
  | .zero x, σ, v => by simp only [SatP, TF.sub, Sat, val_sub]
  | .succ x y, σ, v => by simp only [SatP, TF.sub, Sat, val_sub]
  | .fls, _, _ => Iff.rfl
  | .imp φ ψ, σ, v => imp_congr (sat_sub φ σ v) (sat_sub ψ σ v)
  | .all i φ, σ, v => forall_congr' fun x => (sat_sub φ _ _).trans <| iff_of_eq <| by
      congr 1
      funext j k
      cases k with
      | zero =>
        by_cases h : i = j
        · subst h; simp [liftS, Tm.val]
        · simp [liftS, h, push, val_lift]
      | succ k => exact val_lift i x v _

/-- Substitution of terms for variables. -/
theorem TD.sub {n : ℕ} {R : M.Val → Prop} (h : TD n R) (θ : M.Val → M.Val)
    (hθ : ∀ j k, Tt fun v => θ v j k) : TD n fun v => R (θ v) := by
  obtain ⟨φ, b, h⟩ := h
  choose σ hσ using hθ
  refine ⟨φ.sub σ, b.sub, fun v => (sat_sub φ σ v).trans ((h _).trans (iff_of_eq ?_))⟩
  congr 1
  funext j k
  exact (hσ j k v).symm

/-- A definable function of the variables. -/
def TG (n : ℕ) {i : ℕ} (f : M.Val → M.T i) : Prop :=
  i ≤ n ∧ TD n fun w => f (fun j k => w j (k + 1)) = w i 0

theorem Tt.tg {n i : ℕ} (hi : i ≤ n) {f : M.Val → M.T i} (h : Tt f) : TG n f :=
  ⟨hi, TD.eq hi h.sh (Tt.var _ _)⟩

theorem TG.sh {n i : ℕ} {f : M.Val → M.T i} (h : TG n f) :
    TG (M := M) n fun w => f fun j k => w j (k + 1) := by
  refine ⟨h.1, ?_⟩
  have := h.2.sub (fun w j k => match k with
    | 0 => w j 0
    | k + 1 => w j (k + 2)) (fun j k => by cases k <;> exact Tt.var _ _)
  exact this

/-- `R x` and `R x y` are definable, given definability at variables. -/
theorem D1.tg {n i : ℕ} {R : M.T i → Prop} (hR : D1 n R) {f : M.Val → M.T i} (hf : TG n f) :
    TD n fun v => R (f v) :=
  (TD.ex hf.1 (Q := fun v y => f v = y ∧ R y) (hf.2.and (hR _ (Tt.var _ _)))).congr
    fun v => by simp

theorem D2.tg {n i j : ℕ} {R : M.T i → M.T j → Prop} (hR : D2 n R) {f : M.Val → M.T i}
    {g : M.Val → M.T j} (hf : TG n f) (hg : TG n g) : TD n fun v => R (f v) (g v) :=
  (TD.ex hf.1 (Q := fun v y => f v = y ∧ ∃ z, g v = z ∧ R y z) (hf.2.and
    (TD.ex hg.1 (Q := fun v z => g (fun j k => v j (k + 1)) = z ∧ R (v i 0) z)
      (hg.sh.2.and (hR _ _ (Tt.var _ _) (Tt.var _ _)))))).congr fun v => by simp

/-- A definable unary function. -/
def DF (n : ℕ) {i j : ℕ} (g : M.T i → M.T j) : Prop := D2 n fun x y => g x = y

theorem DF.tg {n i j : ℕ} (hj : j ≤ n) {g : M.T i → M.T j} (hg : DF n g) {f : M.Val → M.T i}
    (hf : TG n f) : TG n fun v => g (f v) :=
  ⟨hj, D2.tg (R := fun x y => g x = y) hg hf.sh ((Tt.var j 0).tg hj)⟩

theorem Tt.sh2 {i : ℕ} {f : M.Val → M.T i} (h : Tt f) :
    Tt (M := M) fun w => f fun j k => w j (k + 1 + 1) := (h.sh).sh
theorem Tt.sh3 {i : ℕ} {f : M.Val → M.T i} (h : Tt f) :
    Tt (M := M) fun w => f fun j k => w j (k + 1 + 1 + 1) := (h.sh2).sh
theorem Tt.sh4 {i : ℕ} {f : M.Val → M.T i} (h : Tt f) :
    Tt (M := M) fun w => f fun j k => w j (k + 1 + 1 + 1 + 1) := (h.sh3).sh
theorem Tt.sh5 {i : ℕ} {f : M.Val → M.T i} (h : Tt f) :
    Tt (M := M) fun w => f fun j k => w j (k + 1 + 1 + 1 + 1 + 1) := (h.sh4).sh
theorem Tt.sh6 {i : ℕ} {f : M.Val → M.T i} (h : Tt f) :
    Tt (M := M) fun w => f fun j k => w j (k + 1 + 1 + 1 + 1 + 1 + 1) := (h.sh5).sh
theorem Tt.sh7 {i : ℕ} {f : M.Val → M.T i} (h : Tt f) :
    Tt (M := M) fun w => f fun j k => w j (k + 1 + 1 + 1 + 1 + 1 + 1 + 1) := (h.sh6).sh

/-- Proves `Tt` goals. -/
macro "tt" : tactic => `(tactic| first
  | assumption | exact Tt.var _ _ | exact Tt.const _
  | (apply Tt.sh; assumption) | (apply Tt.sh2; assumption) | (apply Tt.sh3; assumption)
  | (apply Tt.sh4; assumption) | (apply Tt.sh5; assumption) | (apply Tt.sh6; assumption)
  | (apply Tt.sh7; assumption))

namespace IsTST
variable {n : ℕ} (H : M.IsTST n)
include H

theorem val : Nonempty M.Val := ⟨fun i _ => (H.ne i).some⟩

/-- Comprehension for definable properties. -/
theorem sep {i : ℕ} (hi : i + 1 ≤ n) {R : M.T i → Prop} (hR : D1 n R) :
    ∃ a : M.T (i + 1), ∀ x, M.mem x a ↔ R x := by
  obtain ⟨v⟩ := H.val
  obtain ⟨φ, b, h⟩ := hR _ (Tt.var i 0)
  obtain ⟨a, ha⟩ := H.comp i hi φ b v
  exact ⟨a, fun x => (ha x).trans ((h _).trans (by simp))⟩
end IsTST

/-- Proves definability by following the shape of the relation. -/
macro "td" : tactic => `(tactic| repeat' first
  | assumption
  | tt
  | apply TD.mem | apply TD.zero | apply TD.succ | apply TD.eq
  | apply TD.not | apply TD.and | apply TD.or | apply TD.iff | apply TD.imp
  | apply TD.ex | apply TD.all | omega)

end TStr
end DST
