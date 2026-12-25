import DST.Types

/-!
# Arithmetic in finite type theory

In a model of `IsPT n` with `n ≥ 2`, functions defined by iteration of a definable function
that increases its argument are definable. In particular addition and multiplication are.
-/

set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace DST.TStr
variable {M : TStr}

/-- `a = {x, y}`. -/
def IsUp {i : ℕ} (a : M.T (i + 1)) (x y : M.T i) : Prop := ∀ u, M.mem u a ↔ u = x ∨ u = y

/-- Some element of `Q` is `{x, y}`. -/
def InQ {i : ℕ} (x y : M.T i) (Q : M.T (i + 2)) : Prop := ∃ a, IsUp a x y ∧ M.mem a Q

namespace IsPT
variable {n : ℕ} (H : M.IsPT n)

/-- Zero. -/
noncomputable def z : M.T 0 := H.zero_ex.choose
/-- Successor. -/
noncomputable def s (x : M.T 0) : M.T 0 := (H.succ_ex x).choose

theorem zero_iff (x : M.T 0) : M.zero x ↔ x = H.z := H.zero_ex.choose_spec x
theorem succ_iff (x y : M.T 0) : M.succ x y ↔ y = H.s x := (H.succ_ex x).choose_spec y
theorem s_inj {x y : M.T 0} (h : H.s x = H.s y) : x = y :=
  H.succ_inj x y _ ((H.succ_iff _ _).2 rfl) ((H.succ_iff _ _).2 h)
theorem s_ne (x : M.T 0) : H.s x ≠ H.z := fun h =>
  H.succ_ne x _ ((H.zero_iff _).2 rfl) ((H.succ_iff _ _).2 h.symm)

theorem df_s : DF n H.s := fun f g hf hg =>
  (TD.succ hf hg).congr fun v => (H.succ_iff _ _).trans eq_comm

theorem induct (hn : 1 ≤ n) {R : M.T 0 → Prop} (hR : D1 n R) (h0 : R H.z)
    (hs : ∀ x, R x → R (H.s x)) (x : M.T 0) : R x := by
  obtain ⟨a, ha⟩ := H.sep (i := 0) hn hR
  refine (ha x).1 (H.ind a (fun y hy => ?_) (fun y w hy hw => ?_) x)
  · rw [(H.zero_iff y).1 hy]; exact (ha _).2 h0
  · rw [(H.succ_iff y w).1 hw]; exact (ha _).2 (hs _ ((ha _).1 hy))

/-! ### Order -/

variable (M) in
/-- The order on numbers. -/
def le (x y : M.T 0) : Prop :=
  ∀ a : M.T 1, M.mem x a → (∀ u w, M.mem u a → M.succ u w → M.mem w a) → M.mem y a

theorem d_le (hn : 1 ≤ n) : D2 n (le M) := by
  intro f g hf hg
  unfold le
  td

theorem le_refl (x : M.T 0) : le M x x := fun _ h _ => h
theorem le_trans {x y w : M.T 0} (h : le M x y) (h' : le M y w) : le M x w :=
  fun a h1 h2 => h' a (h a h1 h2) h2
include H in
theorem le_s (x : M.T 0) : le M x (H.s x) := fun a h1 h2 => h2 _ _ h1 ((H.succ_iff _ _).2 rfl)

include H in
/-- Induction along the order. -/
theorem le_ind (hn : 1 ≤ n) {R : M.T 0 → Prop} (hR : D1 n R) {x y : M.T 0} (h : le M x y)
    (h0 : R x) (hs : ∀ u, R u → R (H.s u)) : R y := by
  obtain ⟨a, ha⟩ := H.sep (i := 0) hn hR
  refine (ha y).1 (h a ((ha x).2 h0) fun u w hu hw => ?_)
  rw [(H.succ_iff u w).1 hw]; exact (ha _).2 (hs _ ((ha _).1 hu))

theorem z_le (hn : 1 ≤ n) (x : M.T 0) : le M H.z x :=
  H.induct hn (R := fun x => le M H.z x) (fun f hf => d_le hn _ _ (Tt.const _) hf)
    (le_refl _) (fun x h => le_trans h (H.le_s x)) x

theorem le_cases (hn : 1 ≤ n) {x y : M.T 0} (h : le M x y) : x = y ∨ le M (H.s x) y := by
  refine H.le_ind hn (R := fun y => x = y ∨ le M (H.s x) y) (fun f hf => ?_) h (.inl rfl) ?_
  · exact (TD.eq (by omega) (Tt.const _) hf).or (d_le hn _ _ (Tt.const _) hf)
  · rintro u (rfl | h)
    · exact .inr (le_refl _)
    · exact .inr (le_trans h (H.le_s u))

theorem s_le (hn : 1 ≤ n) {x y : M.T 0} (h : le M x y) : le M (H.s x) (H.s y) := by
  refine H.le_ind hn (R := fun y => le M (H.s x) (H.s y)) (fun f hf => ?_) h (le_refl _)
    (fun u h => le_trans h (H.le_s _))
  exact (d_le hn).tg ((Tt.const _).tg (by omega)) (H.df_s.tg (by omega) (hf.tg (by omega)))

theorem of_s_le (hn : 1 ≤ n) {x y : M.T 0} (h : le M (H.s x) (H.s y)) : le M x y := by
  have := H.le_ind hn (R := fun w => ∃ y', H.s y' = w ∧ le M x y') (fun f hf => ?_) h
    ⟨x, rfl, le_refl _⟩ (fun u ⟨y', h1, h2⟩ => ⟨u, rfl, h1 ▸ le_trans h2 (H.le_s _)⟩)
  · obtain ⟨y', h1, h2⟩ := this
    exact H.s_inj h1 ▸ h2
  · exact TD.ex (by omega) (Q := fun v y' => H.s y' = f v ∧ le M x y')
      ((H.df_s _ _ (Tt.var _ _) hf.sh).and (d_le hn _ _ (Tt.const _) (Tt.var _ _)))

theorem not_s_le (hn : 1 ≤ n) (x : M.T 0) : ¬ le M (H.s x) x := by
  refine H.induct hn (R := fun x => ¬ le M (H.s x) x) (fun f hf => ?_) ?_
    (fun x h h' => h (H.of_s_le hn h')) x
  · exact ((d_le hn).tg (H.df_s.tg (by omega) (hf.tg (by omega))) (hf.tg (by omega))).not
  · intro h
    exact H.le_ind hn (R := fun u => u ≠ H.z) (fun f hf => (TD.eq (by omega) hf (Tt.const _)).not)
      h (H.s_ne _) (fun u _ => H.s_ne u) rfl

include H in
theorem le_antisymm (hn : 1 ≤ n) {x y : M.T 0} (h : le M x y) (h' : le M y x) : x = y := by
  rcases H.le_cases hn h with h1 | h1
  · exact h1
  · exact absurd (le_trans h1 h') (H.not_s_le hn x)

/-! ### Iteration -/

section Iter
variable (g : M.T 0 → M.T 0 → M.T 0) (c : M.T 0 → M.T 0)

/-- `Q` contains `{0, c p}` and with `{x, y}`, `x ≤ y`, also `{x + 1, g p y}`. -/
def Cl (p : M.T 0) (Q : M.T 2) : Prop :=
  InQ H.z (c p) Q ∧ ∀ x y, le M x y → InQ x y Q → InQ (H.s x) (g p y) Q

/-- The graph of the iteration. -/
def It (p x y : M.T 0) : Prop := le M x y ∧ ∀ Q, H.Cl g c p Q → InQ x y Q

/-- A definable ternary relation on numbers. -/
def D3 (n : ℕ) (R : M.T 0 → M.T 0 → M.T 0 → Prop) : Prop :=
  ∀ f f' f'', Tt f → Tt f' → Tt f'' → TD (M := M) n fun v => R (f v) (f' v) (f'' v)

theorem d_InQ (hn : 2 ≤ n) {f g : M.Val → M.T 0} {q : M.Val → M.T 2} (hf : Tt f) (hg : Tt g)
    (hq : Tt q) : TD n fun v => InQ (f v) (g v) (q v) := by
  unfold InQ IsUp
  td

variable {g c}
theorem d_It (hn : 2 ≤ n) (hg : D3 n fun p y w => g p y = w) (hc : DF n c) :
    D3 n (H.It g c) := by
  intro f f' f'' hf hf' hf''
  have h1 : (fun v => H.It g c (f v) (f' v) (f'' v)) = fun v =>
      le M (f' v) (f'' v) ∧ ∀ Q, ((∃ o, H.z = o ∧ ∃ e, c (f v) = e ∧ InQ o e Q) ∧
        ∀ x y, le M x y → InQ x y Q → ∃ x', H.s x = x' ∧ ∃ y', g (f v) y = y' ∧ InQ x' y' Q) →
          InQ (f' v) (f'' v) Q := by
    funext v; simp only [It, Cl, exists_eq_left']
  rw [h1]
  repeat' first
    | assumption
    | tt
    | apply d_InQ hn | apply d_le (by omega) | apply H.df_s | apply hc | apply hg | apply TD.eq
    | apply TD.and | apply TD.imp | apply TD.ex | apply TD.all | omega

variable (hn : 2 ≤ n) (hg : D3 n fun p y w => g p y = w) (hc : DF n c)
  (hlt : ∀ p x, le M (H.s x) (g p x))
include hn

theorem it_zero (p : M.T 0) : H.It g c p H.z (c p) := ⟨H.z_le (by omega) _, fun _ h => h.1⟩

include hlt in
theorem it_succ {p x y : M.T 0} (h : H.It g c p x y) : H.It g c p (H.s x) (g p y) :=
  ⟨le_trans (H.s_le (by omega) h.1) (hlt p y), fun Q hQ => hQ.2 x y h.1 (h.2 Q hQ)⟩

include H in
theorem up_inj {a : M.T 1} {x y x' y' : M.T 0} (h : IsUp a x y) (h' : IsUp a x' y')
    (l : le M x y) (l' : le M x' y') : x = x' ∧ y = y' := by
  have hn1 : 1 ≤ n := by omega
  have e1 : x = x' ∨ x = y' := (h' x).1 ((h x).2 (.inl rfl))
  have e2 : y = x' ∨ y = y' := (h' y).1 ((h y).2 (.inr rfl))
  have e3 : x' = x ∨ x' = y := (h x').1 ((h' x').2 (.inl rfl))
  have e4 : y' = x ∨ y' = y := (h y').1 ((h' y').2 (.inr rfl))
  rcases e1 with e1 | e1
  · subst e1
    refine ⟨rfl, ?_⟩
    rcases e2 with e2 | e2
    · subst e2; rcases e4 with e4 | e4 <;> exact e4.symm
    · exact e2
  · subst e1
    have hx : x = x' := by
      rcases e3 with e3 | e3
      · exact e3.symm
      · subst e3; exact H.le_antisymm hn1 l l'
    subst hx
    exact ⟨rfl, by rcases e2 with e2 | e2 <;> exact e2⟩

set_option linter.unusedSectionVars false
include hg hc hlt

/-- The collection of pairs of the graph except one pair. -/
theorem exists_minus (p x₀ y₀ : M.T 0) : ∃ Q : M.T 2, ∀ x y, le M x y →
    (InQ x y Q ↔ H.It g c p x y ∧ ¬ (x = x₀ ∧ y = y₀)) := by
  obtain ⟨Q, hQ⟩ := H.sep (i := 1) (by omega)
    (R := fun a => ∃ x y, IsUp a x y ∧ H.It g c p x y ∧ ¬ (x = x₀ ∧ y = y₀)) (by
      intro f hf
      unfold IsUp
      repeat' first
        | assumption
        | tt
        | apply H.d_It hn hg hc
        | apply TD.mem | apply TD.eq
        | apply TD.not | apply TD.and | apply TD.or | apply TD.iff
        | apply TD.ex | apply TD.all | omega)
  refine ⟨Q, fun x y l => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨a, ha, haQ⟩
    obtain ⟨x', y', h1, h2, h3⟩ := (hQ a).1 haQ
    obtain ⟨rfl, rfl⟩ := H.up_inj hn ha h1 l h2.1
    exact ⟨h2, h3⟩
  · obtain ⟨a, ha⟩ := H.sep (i := 0) (by omega) (R := fun u => u = x ∨ u = y) (fun f hf => by td)
    exact ⟨a, ha, (hQ a).2 ⟨x, y, ha, h⟩⟩

theorem it_zero_inv {p y : M.T 0} (h : H.It g c p H.z y) : y = c p := by
  by_contra hne
  obtain ⟨Q, hQ⟩ := H.exists_minus hn hg hc hlt p H.z y
  have h0 := H.it_zero (g := g) (c := c) hn p
  refine ((hQ _ _ h.1).1 (h.2 Q ⟨(hQ _ _ h0.1).2 ⟨h0, fun e => hne e.2.symm⟩, ?_⟩)).2 ⟨rfl, rfl⟩
  intro u w l hu
  have h1 := H.it_succ hn hlt ((hQ _ _ l).1 hu).1
  exact (hQ _ _ h1.1).2 ⟨h1, fun e => H.s_ne _ e.1⟩

theorem it_succ_inv {p x y : M.T 0} (h : H.It g c p (H.s x) y) :
    ∃ y', H.It g c p x y' ∧ y = g p y' := by
  by_contra hne
  obtain ⟨Q, hQ⟩ := H.exists_minus hn hg hc hlt p (H.s x) y
  have h0 := H.it_zero (g := g) (c := c) hn p
  refine ((hQ _ _ h.1).1 (h.2 Q ⟨(hQ _ _ h0.1).2 ⟨h0, fun e => H.s_ne _ e.1.symm⟩, ?_⟩)).2
    ⟨rfl, rfl⟩
  intro u w l hu
  have h2 := ((hQ _ _ l).1 hu).1
  have h1 := H.it_succ hn hlt h2
  refine (hQ _ _ h1.1).2 ⟨h1, fun e => hne ⟨w, ?_, e.2.symm⟩⟩
  rw [← H.s_inj e.1]; exact h2

/-- **Definition by iteration.** -/
theorem exists_iter : ∃ F : M.T 0 → M.T 0 → M.T 0, (D3 n fun p x y => F p x = y) ∧
    (∀ p, F p H.z = c p) ∧ ∀ p x, F p (H.s x) = g p (F p x) := by
  have key : ∀ p x, ∃ y, ∀ y', H.It g c p x y' ↔ y' = y := by
    intro p
    refine H.induct (by omega) (R := fun x => ∃ y, ∀ y', H.It g c p x y' ↔ y' = y) ?_ ?_ ?_
    · intro f hf
      repeat' first
        | assumption
        | tt
        | apply H.d_It hn hg hc
        | apply TD.eq | apply TD.iff | apply TD.ex | apply TD.all | omega
    · exact ⟨c p, fun y' => ⟨H.it_zero_inv hn hg hc hlt, fun e => e ▸ H.it_zero hn p⟩⟩
    · rintro x ⟨y, hy⟩
      refine ⟨g p y, fun y' => ⟨fun h => ?_, fun e => e ▸ H.it_succ hn hlt ((hy y).2 rfl)⟩⟩
      obtain ⟨w, h1, h2⟩ := H.it_succ_inv hn hg hc hlt h
      rw [h2, (hy w).1 h1]
  choose F hF using key
  refine ⟨F, fun f f' f'' h h' h'' => (H.d_It hn hg hc f f' f'' h h' h'').congr
    fun v => (hF _ _ _).trans eq_comm, fun p => ?_, fun p x => ?_⟩
  · exact ((hF _ _ _).1 (H.it_zero hn p)).symm
  · exact ((hF _ _ _).1 (H.it_succ hn hlt ((hF p x _).2 rfl))).symm
end Iter

/-- **Addition and multiplication are definable** in type theory with Peano numbers and at
least two further types, and satisfy their recursion equations. -/
theorem exists_add_mul (hn : 2 ≤ n) : ∃ add mul : M.T 0 → M.T 0 → M.T 0,
    (D3 n fun x y w => add x y = w) ∧ (D3 n fun x y w => mul x y = w) ∧
    (∀ x, add x H.z = x) ∧ (∀ x y, add x (H.s y) = H.s (add x y)) ∧
    (∀ x, mul x H.z = H.z) ∧ (∀ x y, mul x (H.s y) = add (mul x y) x) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨add, ha, ha0, has⟩ := H.exists_iter (g := fun _ y => H.s y) (c := fun p => p) hn
    (fun f f' f'' _ h' h'' => H.df_s _ _ h' h'') (fun f g hf hg => TD.eq (by omega) hf hg)
    (fun p x => le_refl _)
  have le_add : ∀ x y, le M x (add x y) := by
    intro x
    refine H.induct hn1 (R := fun y => le M x (add x y)) (fun f hf => ?_) (by rw [ha0]; exact le_refl _)
      (fun y h => by rw [has]; exact le_trans h (H.le_s _))
    exact (TD.ex (by omega) (Q := fun v w => add x (f v) = w ∧ le M x w)
      ((ha _ _ _ (Tt.const _) hf.sh (Tt.var _ _)).and (d_le hn1 _ _ (Tt.const _) (Tt.var _ _)))).congr
      fun v => by simp
  obtain ⟨mu, hm, hm0, hms⟩ := H.exists_iter (g := fun p y => add y (H.s p)) (c := fun _ => H.z) hn
    (fun f f' f'' h h' h'' => (TD.ex (by omega) (Q := fun v w => H.s (f v) = w ∧ add (f' v) w = f'' v)
      ((H.df_s _ _ h.sh (Tt.var _ _)).and (ha _ _ _ h'.sh (Tt.var _ _) h''.sh))).congr
        fun v => by simp)
    (fun f g hf hg => TD.eq (by omega) (Tt.const _) hg)
    (fun p x => by
      rw [has]; exact H.s_le hn1 (le_add x p))
  have hcase : ∀ x, x = H.z ∨ ∃ p, H.s p = x := by
    refine H.induct hn1 (fun f hf => ?_) (.inl rfl) (fun x _ => .inr ⟨x, rfl⟩)
    exact (TD.eq (by omega) hf (Tt.const _)).or
      (TD.ex (by omega) (Q := fun v p => H.s p = f v) (H.df_s _ _ (Tt.var _ _) hf.sh))
  have hex : ∀ x y, ∃ w, ∀ w', ((x = H.z ∧ w' = H.z) ∨ ∃ p, H.s p = x ∧ mu p y = w') ↔ w' = w := by
    intro x y
    rcases hcase x with rfl | ⟨p, rfl⟩
    · exact ⟨H.z, fun w' => ⟨fun h => by
        rcases h with h | ⟨p, h, -⟩
        · exact h.2
        · exact absurd h (H.s_ne p), fun h => .inl ⟨rfl, h⟩⟩⟩
    · refine ⟨mu p y, fun w' => ⟨fun h => ?_, fun h => .inr ⟨p, rfl, h.symm⟩⟩⟩
      rcases h with h | ⟨q, h, h'⟩
      · exact absurd h.1 (H.s_ne p)
      · rw [← h', H.s_inj h]
  choose mul hmul using hex
  refine ⟨add, mul, ha, ?_, ha0, has, fun x => ?_, fun x y => ?_⟩
  · intro f f' f'' h h' h''
    refine TD.congr ?_ fun v => (hmul (f v) (f' v) (f'' v)).trans eq_comm
    repeat' first
      | assumption
      | tt
      | apply hm | apply H.df_s
      | apply TD.eq | apply TD.and | apply TD.or | apply TD.ex | omega
  · refine ((hmul x H.z H.z).1 ?_).symm
    rcases hcase x with h | ⟨p, h⟩
    · exact .inl ⟨h, rfl⟩
    · exact .inr ⟨p, h, hm0 p⟩
  · refine ((hmul x (H.s y) _).1 ?_).symm
    rcases (hmul x y (mul x y)).2 rfl with ⟨h, h'⟩ | ⟨p, h, h'⟩
    · exact .inl ⟨h, by rw [h', h, ha0]⟩
    · exact .inr ⟨p, h, by rw [hms, h', h]⟩

include H in
/-- Doubling, and its shift by one: two definable injections with disjoint ranges. -/
theorem exists_split (hn : 2 ≤ n) : ∃ q₀ q₁ : M.T 0 → M.T 0, DF n q₀ ∧ DF n q₁ ∧
    Function.Injective q₀ ∧ Function.Injective q₁ ∧ ∀ x y, q₀ x ≠ q₁ y := by
  have hn1 : 1 ≤ n := by omega
  have hss : DF n fun x => H.s (H.s x) := fun f g hf hg =>
    (TD.ex (by omega) (Q := fun v w => H.s (f v) = w ∧ H.s w = g v)
      ((H.df_s _ _ hf.sh (Tt.var _ _)).and (H.df_s _ _ (Tt.var _ _) hg.sh))).congr fun v => by simp
  obtain ⟨F, hF, h0, hs⟩ := H.exists_iter (g := fun _ y => H.s (H.s y)) (c := fun _ => H.z) hn
    (fun f f' f'' _ h' h'' => hss _ _ h' h'') (fun f g hf hg => TD.eq (by omega) (Tt.const _) hg)
    (fun p x => H.le_s _)
  let q : M.T 0 → M.T 0 := F H.z
  have hq : DF n q := fun f g hf hg => hF _ _ _ (Tt.const _) hf hg
  have q0 : q H.z = H.z := h0 _
  have qs : ∀ x, q (H.s x) = H.s (H.s (q x)) := hs _
  have hcase : ∀ x, x = H.z ∨ ∃ p, H.s p = x := by
    refine H.induct hn1 (fun f hf => ?_) (.inl rfl) (fun x _ => .inr ⟨x, rfl⟩)
    exact (TD.eq (by omega) hf (Tt.const _)).or
      (TD.ex (by omega) (Q := fun v p => H.s p = f v) (H.df_s _ _ (Tt.var _ _) hf.sh))
  have hinj : ∀ x y, q x = q y → x = y := by
    refine H.induct hn1 (R := fun x => ∀ y, q x = q y → x = y) (fun f hf => ?_) ?_ ?_
    · refine (TD.all (by omega) (Q := fun v y => (∃ w, q (f v) = w ∧ q y = w) → f v = y) ?_).congr
        fun v => by simp [eq_comm]
      repeat' first
        | assumption
        | tt
        | apply hq
        | apply TD.eq | apply TD.and | apply TD.imp | apply TD.ex | omega
    · intro y h
      rcases hcase y with rfl | ⟨p, rfl⟩
      · rfl
      · rw [q0, qs] at h; exact absurd h.symm (H.s_ne _)
    · intro x ih y h
      rcases hcase y with rfl | ⟨p, rfl⟩
      · rw [q0, qs] at h; exact absurd h (H.s_ne _)
      · rw [qs, qs] at h
        rw [ih p (H.s_inj (H.s_inj h))]
  have hdis : ∀ x y, q x ≠ H.s (q y) := by
    refine H.induct hn1 (R := fun x => ∀ y, q x ≠ H.s (q y)) (fun f hf => ?_) ?_ ?_
    · refine (TD.all (by omega) (Q := fun v y => ¬ ∃ w, q (f v) = w ∧ ∃ u, q y = u ∧ H.s u = w)
        ?_).congr fun v => by simp [eq_comm]
      repeat' first
        | assumption
        | tt
        | apply hq | apply H.df_s
        | apply TD.not | apply TD.and | apply TD.ex | omega
    · intro y h; rw [q0] at h; exact H.s_ne _ h.symm
    · intro x ih y h
      rcases hcase y with rfl | ⟨p, rfl⟩
      · rw [q0, qs] at h; exact H.s_ne _ (H.s_inj h)
      · rw [qs, qs] at h; exact ih p (H.s_inj (H.s_inj h))
  refine ⟨q, fun x => H.s (q x), hq, fun f g hf hg => ?_, fun x y h => hinj x y h,
    fun x y h => hinj x y (H.s_inj h), hdis⟩
  exact (TD.ex (by omega) (Q := fun v w => q (f v) = w ∧ H.s w = g v)
    ((hq _ _ hf.sh (Tt.var _ _)).and (H.df_s _ _ (Tt.var _ _) hg.sh))).congr fun v => by simp

end IsPT
end DST.TStr
