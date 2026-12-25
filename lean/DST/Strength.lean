import DST.Upper

/-!
# The strength of DST with axioms of infinity

Main results, for sentences `σ` of type theory and their translations `Tau n σ`:

* `type_theory`: every model of DST interprets simple type theory with types `0,…,n`, type `0`
  consisting of the elements of `V n`;
* `arithmetic`: for `n ≥ 3`, `σ` is consistent with type theory over the Peano numbers with
  types `0,…,n` iff its translation is consistent with DST. For `n = 3` this is fourth-order
  arithmetic, and the translation includes `Inf_E`;
* `all_types`: the same for all finite types and `Inf_E` witnessed in every `V k`.
-/

open FirstOrder FirstOrder.Language

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace DST
open TStr

/-! ### Ultraproducts of typed structures -/

theorem Tt.term {N : TStr} {C : ℕ → Type} (c : ∀ i, C i → N.T i) {i : ℕ} (t : Tm C i) :
    Tt (M := N) fun u => Tm.val c u t := by
  cases t with
  | inl k => exact Tt.var _ _
  | inr a => exact Tt.const _

section UP
variable (M : ℕ → TStr)

/-- The ultrafilter. -/
noncomputable abbrev Uf : Filter ℕ := ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)

/-- The ultraproduct. -/
noncomputable def UP : TStr where
  T := fun i => Uf.Product fun k => (M k).T i
  mem := fun a b => ∃ f g, a = Quotient.mk _ f ∧ b = Quotient.mk _ g ∧
    ∀ᶠ k in Uf, (M k).mem (f k) (g k)
  zero := fun a => ∃ f, a = Quotient.mk _ f ∧ ∀ᶠ k in Uf, (M k).zero (f k)
  succ := fun a b => ∃ f g, a = Quotient.mk _ f ∧ b = Quotient.mk _ g ∧
    ∀ᶠ k in Uf, (M k).succ (f k) (g k)

variable {M}
/-- The class of a sequence. -/
noncomputable def cl {i : ℕ} (f : ∀ k, (M k).T i) : (UP M).T i := Quotient.mk _ f

theorem cl_eq {i : ℕ} (f g : ∀ k, (M k).T i) :
    cl f = cl g ↔ ∀ᶠ k in Uf, f k = g k := Quotient.eq
theorem cl_surj {i : ℕ} (a : (UP M).T i) : ∃ f, cl f = a := Quotient.exists_rep a

theorem up_mem {i : ℕ} (f : ∀ k, (M k).T i) (g : ∀ k, (M k).T (i + 1)) :
    (UP M).mem (cl f) (cl g) ↔ ∀ᶠ k in Uf, (M k).mem (f k) (g k) := by
  constructor
  · rintro ⟨f', g', h1, h2, h⟩
    filter_upwards [(cl_eq _ _).1 h1, (cl_eq _ _).1 h2, h] with k h1 h2 h
    rw [h1, h2]; exact h
  · exact fun h => ⟨f, g, rfl, rfl, h⟩
theorem up_zero (f : ∀ k, (M k).T 0) : (UP M).zero (cl f) ↔ ∀ᶠ k in Uf, (M k).zero (f k) := by
  constructor
  · rintro ⟨f', h1, h⟩
    filter_upwards [(cl_eq _ _).1 h1, h] with k h1 h
    rw [h1]; exact h
  · exact fun h => ⟨f, rfl, h⟩
theorem up_succ (f g : ∀ k, (M k).T 0) :
    (UP M).succ (cl f) (cl g) ↔ ∀ᶠ k in Uf, (M k).succ (f k) (g k) := by
  constructor
  · rintro ⟨f', g', h1, h2, h⟩
    filter_upwards [(cl_eq _ _).1 h1, (cl_eq _ _).1 h2, h] with k h1 h2 h
    rw [h1, h2]; exact h
  · exact fun h => ⟨f, g, rfl, rfl, h⟩

theorem ev_not {p : ℕ → Prop} : (∀ᶠ k in Uf, ¬ p k) ↔ ¬ ∀ᶠ k in Uf, p k :=
  Ultrafilter.eventually_not
theorem ev_imp {p q : ℕ → Prop} : (∀ᶠ k in Uf, p k → q k) ↔ ((∀ᶠ k in Uf, p k) → ∀ᶠ k in Uf, q k) :=
  Ultrafilter.eventually_imp

theorem los (hne : ∀ k i, Nonempty ((M k).T i)) {C : ℕ → Type} (c : ∀ i, C i → ∀ k, (M k).T i) :
    ∀ (φ : TF C) (v : ∀ i, ℕ → ∀ k, (M k).T i),
      (UP M).Sat (fun i a => cl (c i a)) φ (fun i j => cl (v i j)) ↔
        ∀ᶠ k in Uf, (M k).Sat (fun i a => c i a k) φ fun i j => v i j k := by
  have tm : ∀ (v : ∀ i, ℕ → ∀ k, (M k).T i) {i : ℕ} (t : Tm C i),
      Tm.val (T := (UP M).T) (fun i a => cl (c i a)) (fun i j => cl (v i j)) t =
        cl fun k => Tm.val (fun i a => c i a k) (fun i j => v i j k) t := by
    intro v i t; cases t <;> rfl
  intro φ
  induction φ with
  | mem i x y => intro v; simp only [TStr.Sat]; rw [tm, tm]; exact up_mem _ _
  | eq i x y => intro v; simp only [TStr.Sat]; rw [tm, tm]; exact cl_eq _ _
  | zero x => intro v; simp only [TStr.Sat]; rw [tm]; exact up_zero _
  | succ x y => intro v; simp only [TStr.Sat]; rw [tm, tm]; exact up_succ _ _
  | fls => intro v; simp only [TStr.Sat]; simpa using (Filter.NeBot.ne inferInstance : Uf ≠ ⊥)
  | imp φ ψ ih1 ih2 => intro v; simp only [TStr.Sat]; rw [ih1, ih2]; exact ev_imp.symm
  | all i φ ih =>
    intro v
    have hp : ∀ x : ∀ k, (M k).T i, (push i (cl x) fun i j => cl (v i j) : (UP M).Val) =
        fun j l => cl fun k => push i (x k) (fun i j => v i j k) j l := by
      intro x
      funext j l
      cases l with
      | zero =>
        by_cases h : i = j
        · subst h; simp
        · simp [push, h]
      | succ l => rfl
    have step : ∀ x : ∀ k, (M k).T i,
        (UP M).Sat (fun i a => cl (c i a)) φ (push i (cl x) fun i j => cl (v i j)) ↔
          ∀ᶠ k in Uf, (M k).Sat (fun i a => c i a k) φ (push i (x k) fun i j => v i j k) := by
      intro x
      rw [hp]
      exact ih fun j l k => push i (x k) (fun i j => v i j k) j l
    simp only [TStr.Sat]
    constructor
    · intro h
      by_contra hc
      have : ∀ k, ∃ x : (M k).T i, (¬ ∀ x, (M k).Sat (fun i a => c i a k) φ
          (push i x fun i j => v i j k)) → ¬ (M k).Sat (fun i a => c i a k) φ
          (push i x fun i j => v i j k) := by
        intro k
        by_cases h : ∀ x, (M k).Sat (fun i a => c i a k) φ (push i x fun i j => v i j k)
        · exact ⟨(hne k i).some, fun h' => absurd h h'⟩
        · obtain ⟨x, hx⟩ := not_forall.1 h
          exact ⟨x, fun _ => hx⟩
      choose x hx using this
      refine ev_not.1 ?_ ((step x).1 (h (cl x)))
      filter_upwards [ev_not.2 hc] with k hk
      exact hx k hk
    · intro h a
      obtain ⟨x, rfl⟩ := cl_surj a
      refine (step x).2 ?_
      filter_upwards [h] with k hk
      exact hk (x k)

theorem up_pt (hne : ∀ k i, Nonempty ((M k).T i)) (n : ℕ) (h : ∀ᶠ k in Uf, (M k).IsPT n) :
    (UP M).IsPT n := by
  classical
  have pick : ∀ {i : ℕ} (p : ∀ k, (M k).T i → Prop), (∀ᶠ k in Uf, ∃ x, p k x) →
      ∃ f : ∀ k, (M k).T i, ∀ᶠ k in Uf, p k (f k) := by
    intro i p hp
    refine ⟨fun k => if h : ∃ x, p k x then h.choose else (hne k i).some, ?_⟩
    filter_upwards [hp] with k hk
    simp only [hk, dif_pos]
    exact hk.choose_spec
  refine ⟨⟨fun i => ⟨cl fun k => (hne k i).some⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi a b hab
    obtain ⟨f, rfl⟩ := cl_surj a
    obtain ⟨g, rfl⟩ := cl_surj b
    rw [cl_eq]
    by_contra hc
    obtain ⟨x, hx⟩ := pick (fun k x => ¬ ((M k).mem x (f k) ↔ (M k).mem x (g k))) (by
      filter_upwards [h, ev_not.2 hc] with k hk hne
      by_contra hc
      exact hne (hk.ext i hi _ _ fun x => by_contra fun h => hc ⟨x, h⟩))
    have h1 := hab (cl x)
    rw [up_mem, up_mem] at h1
    refine ev_not.1 hx ?_
    by_cases h2 : ∀ᶠ k in Uf, (M k).mem (x k) (f k)
    · filter_upwards [h2, h1.1 h2] with k h2 h3 using ⟨fun _ => h3, fun _ => h2⟩
    · filter_upwards [ev_not.2 h2, ev_not.2 fun h => h2 (h1.2 h)] with k h2 h3
      exact ⟨fun h => absurd h h2, fun h => absurd h h3⟩
  · intro i hi φ hφ v
    let c : ∀ i, (UP M).T i → ∀ k, (M k).T i := fun i a => (cl_surj a).choose
    have hc : ∀ i a, cl (c i a) = a := fun i a => (cl_surj a).choose_spec
    -- replace parameters by new constants
    obtain ⟨g, hg⟩ := pick (i := i + 1) (fun k a => ∀ x : (M k).T i, (M k).mem x a ↔
        (M k).Sat (fun i a => c i a k) φ (push i x fun i j => c i (v i j) k)) (by
      filter_upwards [h] with k hk
      have dS : ∀ (φ : TF (UP M).T), φ.Bd n → TD (M := M k) n fun u =>
          (M k).Sat (fun i a => c i a k) φ u := by
        intro φ
        induction φ with
        | mem i x y => exact fun hb => TD.mem hb (Tt.term _ x) (Tt.term _ y)
        | eq i x y => exact fun hb => TD.eq hb (Tt.term _ x) (Tt.term _ y)
        | zero x => exact fun hb => TD.zero (Tt.term _ x)
        | succ x y => exact fun hb => TD.succ (Tt.term _ x) (Tt.term _ y)
        | fls => exact fun _ => TD.fls
        | imp φ ψ ih1 ih2 => exact fun hb => (ih1 hb.1).imp (ih2 hb.2)
        | all i φ ih =>
          exact fun hb => TD.all hb.1 ((ih hb.2).sub
            (fun w => push i (w i 0) fun j k => w j (k + 1))
            (Tt.pushed (Tt.var i 0) fun j k => Tt.var j (k + 1)))
      obtain ⟨ψ, hb, hψ⟩ := dS φ hφ
      obtain ⟨a, ha⟩ := hk.comp i hi ψ hb fun i j => c i (v i j) k
      exact ⟨a, fun x => (ha x).trans (hψ _)⟩)
    refine ⟨cl g, fun a => ?_⟩
    obtain ⟨x, rfl⟩ := cl_surj a
    rw [up_mem]
    have hv : (push i (cl x) v : (UP M).Val) =
        fun j l => cl fun k => push i (x k) (fun i j => c i (v i j) k) j l := by
      funext j l
      cases l with
      | zero =>
        by_cases h : i = j
        · subst h; simp
        · simp only [push, h, dif_neg, not_false_eq_true]; exact (hc _ _).symm
      | succ l => exact (hc _ _).symm
    have hcc : (fun (i : ℕ) (a : (UP M).T i) => a) = fun i a => cl (c i a) := by
      funext i a; exact (hc i a).symm
    have hl := los hne c φ fun j l k => push i (x k) (fun i j => c i (v i j) k) j l
    unfold SatP
    rw [hv, hcc, hl]
    constructor
    · intro h; filter_upwards [h, hg] with k h1 h2 using (h2 _).1 h1
    · intro h; filter_upwards [h, hg] with k h1 h2 using (h2 _).2 h1
  · obtain ⟨z, hz⟩ := pick (fun k z => ∀ x, (M k).zero x ↔ x = z) (h.mono fun k hk => hk.zero_ex)
    refine ⟨cl z, fun a => ?_⟩
    obtain ⟨x, rfl⟩ := cl_surj a
    rw [up_zero, cl_eq]
    exact Filter.eventually_congr (hz.mono fun k hk => hk _)
  · intro a
    obtain ⟨x, rfl⟩ := cl_surj a
    obtain ⟨y, hy⟩ := pick (fun k y => ∀ z, (M k).succ (x k) z ↔ z = y)
      (h.mono fun k hk => hk.succ_ex (x k))
    refine ⟨cl y, fun b => ?_⟩
    obtain ⟨z, rfl⟩ := cl_surj b
    rw [up_succ, cl_eq]
    exact Filter.eventually_congr (hy.mono fun k hk => hk _)
  · intro a a' b h1 h2
    obtain ⟨x, rfl⟩ := cl_surj a
    obtain ⟨x', rfl⟩ := cl_surj a'
    obtain ⟨y, rfl⟩ := cl_surj b
    rw [up_succ] at h1 h2
    rw [cl_eq]
    filter_upwards [h, h1, h2] with k hk h1 h2 using hk.succ_inj _ _ _ h1 h2
  · intro a b h1 h2
    obtain ⟨x, rfl⟩ := cl_surj a
    obtain ⟨y, rfl⟩ := cl_surj b
    rw [up_succ] at h2
    rw [up_zero] at h1
    have : ∀ᶠ k in Uf, False := by
      filter_upwards [h, h1, h2] with k hk h1 h2 using hk.succ_ne _ _ h1 h2
    exact this.exists.choose_spec
  · intro a h0 hs b
    obtain ⟨f, rfl⟩ := cl_surj a
    obtain ⟨y, rfl⟩ := cl_surj b
    rw [up_mem]
    have e0 : ∀ᶠ k in Uf, ∀ x, (M k).zero x → (M k).mem x (f k) := by
      by_contra hc
      obtain ⟨x, hx⟩ := pick (fun k x => ¬ ((M k).zero x → (M k).mem x (f k))) (by
        filter_upwards [ev_not.2 hc] with k hk using not_forall.1 hk)
      refine ev_not.1 hx (ev_imp.2 fun h => ?_)
      exact (up_mem _ _).1 (h0 _ ((up_zero _).2 h))
    have e1 : ∀ᶠ k in Uf, ∀ x y, (M k).mem x (f k) → (M k).succ x y → (M k).mem y (f k) := by
      by_contra hc
      obtain ⟨x, hx⟩ := pick (fun k x => ∃ y, ¬ ((M k).mem x (f k) → (M k).succ x y →
          (M k).mem y (f k))) (by
        filter_upwards [ev_not.2 hc] with k hk
        obtain ⟨x, hx⟩ := not_forall.1 hk
        exact ⟨x, not_forall.1 hx⟩)
      obtain ⟨y, hy⟩ := pick _ hx
      refine ev_not.1 hy (ev_imp.2 fun h => ev_imp.2 fun h' => ?_)
      exact (up_mem _ _).1 (hs _ _ ((up_mem _ _).2 h) ((up_succ _ _).2 h'))
    filter_upwards [h, e0, e1] with k hk h0 h1 using hk.ind _ h0 h1 _
end UP

/-! ### Type theory in DST -/

/-- `W n` is the set `V n` of the paper, for every sequence `V 0 = V`, `V (i+1) = {y | y E V i}`. -/
theorem w_iff_vseq {X : Type} {m : X → X → Prop} {V : ℕ → X} (hV : IsVSeq m V) :
    ∀ i y, W (Dis m) i y ↔ m y (V i) := by
  intro i
  induction i with
  | zero => exact fun y => ⟨fun _ => hV.zero y, fun _ => trivial⟩
  | succ i ih =>
    intro y
    constructor
    · rintro ⟨z, hz, hy⟩; exact hV.dis_mem hy ((ih z).1 hz)
    · intro hy; exact ⟨V i, (ih _).2 (hV.basic i).2.1, (hV.succ i y).1 hy⟩

/-- **Interpretation of simple type theory** (no axiom of infinity). In every model of DST and
for every `n ≥ 1`, with `V 0 = V` and `V (i+1) = {y | y E V i}`: some `w` has exactly the elements
of `V n` as its `E`-members; the interpretation with type `0` = the elements of `V n` satisfies
extensionality and full comprehension for types `0,…,n`; and satisfaction in it is given by the
formulas `SatR` in `E` and `=`. -/
theorem type_theory {X : Type} (m : X → X → Prop) (h : letI := strOf m; X ⊨ DST) (V : ℕ → X)
    (hV : IsVSeq m V) (n : ℕ) (hn : 1 ≤ n) :
    ∃ w, (∀ x, Dis m x w ↔ m x (V n)) ∧ ∀ o f, (NStr (Dis m) w o f n).IsTST n ∧
      Corr (Dis m) w o f n (NStr (Dis m) w o f n) fun i => (Lay (Dis m) w n i).2 := by
  have hR := rp_of_models h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨w, -, hw⟩ := hR k {x | W (Dis m) (k + 1) x}
    ((FS.w (k + 1) (none : Option Empty)).fdef Empty.elim) fun y hy => hy
  refine ⟨w, fun x => (hw x).trans (w_iff_vseq hV _ x), fun o f => ⟨?_, nstr_corr w o f _⟩⟩
  exact nstr_tst w o f _ hR (fun x hx => (hw x).1 hx)
    ⟨V (k + 1), (hw _).2 ((w_iff_vseq hV _ _).2 (hV.basic _).2.1)⟩

/-! ### The theorems on strength -/

/-- `M` satisfies `σ` for some values, one for each type, of the free variables. -/
def TStr.Holds (M : TStr) (σ : TF fun _ => Empty) : Prop :=
  ∃ d : ∀ i, M.T i, M.Sat (fun _ e => e.elim) σ fun i _ => d i

/-- The translation of `σ` as a sentence in the language of DST. -/
noncomputable def tauS (n : ℕ) (σ : TF fun _ => Empty) : Lset.Sentence :=
  (exists_sentence (fs_tau n σ)).choose

theorem tauS_iff (n : ℕ) (σ : TF fun _ => Empty) (X : Type) (m : X → X → Prop) :
    (letI := strOf m; X ⊨ tauS n σ) ↔ Tau (Dis m) n σ :=
  (exists_sentence (fs_tau n σ)).choose_spec X m

/-- `Inf_E` with witnesses in `V k`, as a sentence. -/
noncomputable def infS (k : ℕ) : Lset.Sentence := (exists_sentence (fs_infAt k)).choose

theorem infS_iff (k : ℕ) (X : Type) (m : X → X → Prop) :
    (letI := strOf m; X ⊨ infS k) ↔ InfAt (Dis m) k :=
  (exists_sentence (fs_infAt k)).choose_spec X m

/-- A satisfiable theory has a model given by a membership relation. -/
theorem model_of_sat {T : Lset.Theory} (h : T.IsSatisfiable) :
    ∃ (X : Type) (m : X → X → Prop), Nonempty X ∧ (letI := strOf m; X ⊨ T) := by
  obtain ⟨N⟩ := h
  let m : N → N → Prop := fun y x => Structure.RelMap (L := Lset) MemRel.mem ![y, x]
  have : strOf m = N.struc := by
    refine FirstOrder.Language.Structure.ext ?_ ?_
    · funext n f; exact Empty.elim f
    · funext n R v
      cases R with
      | mem =>
        refine congrArg (Structure.RelMap (L := Lset) (M := N) MemRel.mem) ?_
        funext i; fin_cases i <;> rfl
  refine ⟨N, m, N.nonempty', ?_⟩
  rw [this]; exact N.is_model

theorem tau_infAt {X : Type} {E : X → X → Prop} (hR : Rp E) {n : ℕ} (hn : 3 ≤ n)
    {σ : TF fun _ => Empty} (h : Tau E n σ) : InfAt E (n - 3) := by
  obtain ⟨w, o, f, hG, -⟩ := h
  refine (exists_good_params hR (n - 3)).2 ⟨w, o, f, ?_⟩
  rwa [show n - 3 + 3 = n by omega]

/-- The translation contains the axiom of infinity: `DST + Tau n σ` proves `Inf_E` with
witnesses in `V (n-3)`. -/
theorem tauS_infinity {n : ℕ} (hn : 3 ≤ n) (σ : TF fun _ => Empty) (X : Type) (m : X → X → Prop)
    (h : letI := strOf m; X ⊨ DST) (hσ : letI := strOf m; X ⊨ tauS n σ) :
    letI := strOf m; X ⊨ infS (n - 3) :=
  (infS_iff _ X m).2 (tau_infAt (rp_of_models h) hn ((tauS_iff n σ X m).1 hσ))

/-- **Strength of DST with infinity.** Let `n ≥ 3`. A sentence `σ` of type theory with types at
most `n` is consistent with the Peano axioms, extensionality and full comprehension for the types
`0,…,n` if and only if its translation is consistent with DST. -/
theorem arithmetic {n : ℕ} (hn : 3 ≤ n) (σ : TF fun _ => Empty) (hσ : σ.Bd n) :
    (∃ M : TStr, M.IsPT n ∧ M.Holds σ) ↔ (DST ∪ {tauS n σ}).IsSatisfiable := by
  constructor
  · rintro ⟨M, H, hM⟩
    obtain ⟨X, m, hne, hm, h⟩ := exists_dst_model H hn
    refine satisfiable_of_model m _ ?_
    letI := strOf m
    exact Theory.model_union_iff.2 ⟨hm, Theory.model_singleton_iff.2
      ((tauS_iff n σ X m).2 (h σ n hn le_rfl hσ hM))⟩
  · intro h
    obtain ⟨X, m, hne, hX⟩ := model_of_sat h
    letI := strOf m
    obtain ⟨h1, h2⟩ := Theory.model_union_iff.1 hX
    exact tau_sound n (rp_of_models h1) (by omega) σ hσ
      ((tauS_iff n σ X m).1 (Theory.model_singleton_iff.1 h2))

/-- `Z₄`: the Peano axioms for `0, S` with three further types and full comprehension. By
`IsPT.exists_add_mul`, addition and multiplication are definable. -/
abbrev IsZ4 (M : TStr) : Prop := M.IsPT 3

/-- `Inf_E` is `infS 0`. -/
theorem infS_zero (X : Type) (m : X → X → Prop) :
    (letI := strOf m; X ⊨ infS 0) ↔ InfE (Dis m) := (infS_iff 0 X m).trans (infAt_zero _)

/-- **`DST + Inf_E` and `Z₄`.** (1) A sentence is consistent with `Z₄` iff its translation is
consistent with `DST + Inf_E`. (2) A sentence is a theorem of `Z₄` iff `DST + Inf_E` proves that
the translation of its negation fails. (3) Every model of `DST + Inf_E` contains an
interpreted model of `Z₄`. -/
theorem z4 (σ : TF fun _ => Empty) (hσ : σ.Bd 3) :
    ((∃ M, IsZ4 M ∧ M.Holds σ) ↔ (DST ∪ {infS 0} ∪ {tauS 3 σ}).IsSatisfiable) ∧
    ((∀ M, IsZ4 M → ∀ d : ∀ i, M.T i, M.Sat (fun _ e => e.elim) σ fun i _ => d i) ↔
      (DST ∪ {infS 0}) ⊨ᵇ ∼(tauS 3 (.imp σ .fls))) ∧
    ∀ (X : Type) (m : X → X → Prop), (letI := strOf m; X ⊨ DST ∪ {infS 0}) →
      ∃ w o f, IsZ4 (NStr (Dis m) w o f 3) ∧
        Corr (Dis m) w o f 3 (NStr (Dis m) w o f 3) fun i => (Lay (Dis m) w 3 i).2 := by
  have key : ∀ σ : TF fun _ => Empty, σ.Bd 3 →
      ((∃ M, IsZ4 M ∧ M.Holds σ) ↔ (DST ∪ {infS 0} ∪ {tauS 3 σ}).IsSatisfiable) := by
    intro σ hσ
    refine (arithmetic le_rfl σ hσ).trans ⟨fun h => ?_, fun h => h.mono ?_⟩
    · obtain ⟨X, m, hne, hX⟩ := model_of_sat h
      refine satisfiable_of_model m _ ?_
      letI := strOf m
      obtain ⟨h1, h2⟩ := Theory.model_union_iff.1 hX
      exact Theory.model_union_iff.2 ⟨Theory.model_union_iff.2 ⟨h1, Theory.model_singleton_iff.2
        (tauS_infinity le_rfl σ X m h1 (Theory.model_singleton_iff.1 h2))⟩, h2⟩
    · rintro x (h | h)
      · exact .inl (.inl h)
      · exact .inr h
  refine ⟨key σ hσ, ?_, ?_⟩
  · rw [Theory.models_iff_not_satisfiable]
    have e : (DST ∪ {infS 0} ∪ {∼∼(tauS 3 (.imp σ .fls))} : Lset.Theory).IsSatisfiable ↔
        (DST ∪ {infS 0} ∪ {tauS 3 (.imp σ .fls)}).IsSatisfiable := by
      constructor <;> intro h <;> obtain ⟨X, m, hne, hX⟩ := model_of_sat h <;>
        refine satisfiable_of_model m _ ?_ <;> letI := strOf m <;>
        simpa [Theory.model_union_iff, Theory.model_singleton_iff, Sentence.realize_not] using hX
    have e2 := (key (.imp σ .fls) ⟨hσ, trivial⟩).symm
    refine Iff.trans ?_ (not_congr (e.trans e2)).symm
    constructor
    · rintro h ⟨M, hM, d, hd⟩
      exact hd (h M hM d)
    · intro h M hM d
      by_contra hc
      exact h ⟨M, hM, d, hc⟩
  · intro X m hX
    letI := strOf m
    obtain ⟨h1, h2⟩ := Theory.model_union_iff.1 hX
    have hR := rp_of_models h1
    obtain ⟨w, o, f, hG⟩ := (exists_good_params hR 0).1
      ((infS_iff 0 X m).1 (Theory.model_singleton_iff.1 h2))
    exact ⟨w, o, f, nstr_pt w o f 3 hR (by omega) hG, nstr_corr w o f 3⟩

theorem TF.exists_bd {C : ℕ → Type} : ∀ φ : TF C, ∃ n, φ.Bd n
  | .mem i _ _ => ⟨i + 1, le_rfl⟩
  | .eq i _ _ => ⟨i, le_rfl⟩
  | .zero _ => ⟨0, trivial⟩
  | .succ _ _ => ⟨0, trivial⟩
  | .fls => ⟨0, trivial⟩
  | .imp φ ψ => by
    obtain ⟨a, ha⟩ := φ.exists_bd
    obtain ⟨b, hb⟩ := ψ.exists_bd
    exact ⟨max a b, ha.mono (le_max_left _ _), hb.mono (le_max_right _ _)⟩
  | .all i φ => by
    obtain ⟨a, ha⟩ := φ.exists_bd
    exact ⟨max i a, le_max_left _ _, ha.mono (le_max_right _ _)⟩

/-- Compactness for typed structures. -/
theorem typed_compactness (σ : TF fun _ => Empty)
    (h : ∀ n, ∃ M : TStr, M.IsPT n ∧ M.Holds σ) : ∃ M : TStr, (∀ n, M.IsPT n) ∧ M.Holds σ := by
  choose M hM d hd using h
  have hne : ∀ k i, Nonempty ((M k).T i) := fun k i => (hM k).ne i
  have mono : ∀ {n k}, n ≤ k → (M k).IsPT n := by
    intro n k hk
    have H := hM k
    exact ⟨⟨H.ne, fun i hi => H.ext i (by omega), fun i hi φ hφ => H.comp i (by omega) φ (hφ.mono hk)⟩,
      H.zero_ex, H.succ_ex, H.succ_inj, H.succ_ne, H.ind⟩
  have ev : ∀ n, ∀ᶠ k in Uf, n ≤ k := fun n =>
    (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le) (Filter.eventually_ge_atTop n)
  refine ⟨UP M, fun n => up_pt hne n ((ev n).mono fun k hk => mono hk),
    fun i => cl fun k => d k i, ?_⟩
  have := (los (M := M) hne (C := fun _ => Empty) (fun _ e => e.elim) σ fun i _ k => d k i).2
    (Filter.Eventually.of_forall fun k => by
      convert hd k using 1)
  convert this using 1

/-- **All finite types.** `σ` is consistent with type theory with infinity (all finite types, the
numbers being Peano numbers) iff all its translations `tauS k σ` together are consistent
with DST. Each of them implies that `Inf_E` has witnesses in `V (k-3)`. -/
theorem all_types (σ : TF fun _ => Empty) :
    (∃ M : TStr, (∀ n, M.IsPT n) ∧ M.Holds σ) ↔
      (DST ∪ {τ | ∃ k, 3 ≤ k ∧ σ.Bd k ∧ τ = tauS k σ}).IsSatisfiable := by
  classical
  constructor
  · rintro ⟨M, H, hM⟩
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro T₀ hT₀
    have : ∃ n, ∀ τ ∈ T₀, τ ∈ DST ∨ ∃ k ≤ n, 3 ≤ k ∧ σ.Bd k ∧ τ = tauS k σ := by
      clear hM
      induction T₀ using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a s ha ih =>
        obtain ⟨n, hn⟩ := ih fun x hx => hT₀ (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx))
        have mono : ∀ N, n ≤ N → ∀ τ ∈ s, τ ∈ DST ∨ ∃ k ≤ N, 3 ≤ k ∧ σ.Bd k ∧ τ = tauS k σ :=
          fun N hN τ hτ => (hn τ hτ).imp id fun ⟨k, h1, h2⟩ => ⟨k, h1.trans hN, h2⟩
        rcases hT₀ (Finset.mem_coe.2 (Finset.mem_insert_self a s)) with h | ⟨k, h⟩
        · refine ⟨n, fun τ hτ => ?_⟩
          rcases Finset.mem_insert.1 hτ with rfl | hτ
          · exact .inl h
          · exact hn τ hτ
        · refine ⟨max n k, fun τ hτ => ?_⟩
          rcases Finset.mem_insert.1 hτ with rfl | hτ
          · exact .inr ⟨k, le_max_right _ _, h⟩
          · exact mono _ (le_max_left _ _) τ hτ
    obtain ⟨n, hn⟩ := this
    obtain ⟨X, m, hne, hm, h⟩ := exists_dst_model (H (max n 3)) (le_max_right _ _)
    refine satisfiable_of_model m _ ?_
    letI := strOf m
    refine (Theory.model_iff _).2 fun τ hτ => ?_
    rcases hn τ hτ with h' | ⟨k, h1, h2, h3, rfl⟩
    · exact Theory.realize_sentence_of_mem DST h'
    · exact (tauS_iff k σ X m).2 (h σ k h2 (h1.trans (le_max_left _ _)) h3 hM)
  · intro h
    obtain ⟨X, m, hne, hX⟩ := model_of_sat h
    letI := strOf m
    obtain ⟨h1, h2⟩ := Theory.model_union_iff.1 hX
    obtain ⟨b, hb⟩ := σ.exists_bd
    refine typed_compactness σ fun n => ?_
    let k := max n (max b 3)
    have hbk : σ.Bd k := hb.mono ((le_max_left _ _).trans (le_max_right _ _))
    have h3 : 3 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
    have := (Theory.model_iff _).1 h2 (tauS k σ) ⟨k, h3, hbk, rfl⟩
    obtain ⟨M, H, hM⟩ := tau_sound k (rp_of_models h1) (by omega) σ hbk ((tauS_iff k σ X m).1 this)
    have hk : n ≤ k := le_max_left _ _
    exact ⟨M, ⟨⟨H.ne, fun i hi => H.ext i (by omega),
      fun i hi φ hφ => H.comp i (by omega) φ (hφ.mono hk)⟩,
      H.zero_ex, H.succ_ex, H.succ_inj, H.succ_ne, H.ind⟩, hM⟩

/-- **`DST + Inf_E^∞` and type theory with infinity.** (1) Any model of DST in which `Inf_E` has
witnesses in every `V k` interprets, for each `n`, a model of the types `0,…,n` over the Peano
numbers, and yields a model of all finite types. (2) Conversely, from any model of all finite types
we get a model of `DST + Inf_E^∞`. -/
theorem inf_all_types :
    (∀ (X : Type) (m : X → X → Prop), (letI := strOf m; X ⊨ DST ∪ Set.range infS) →
      (∀ n, 3 ≤ n → ∃ w o f, (NStr (Dis m) w o f n).IsPT n) ∧ ∃ M : TStr, ∀ n, M.IsPT n) ∧
    ∀ M : TStr, (∀ n, M.IsPT n) → (DST ∪ Set.range infS).IsSatisfiable := by
  let tr : TF fun _ => Empty := .imp .fls .fls
  constructor
  · intro X m hX
    letI := strOf m
    obtain ⟨h1, h2⟩ := Theory.model_union_iff.1 hX
    have hR := rp_of_models h1
    have key : ∀ n, 3 ≤ n → ∃ w o f, (NStr (Dis m) w o f n).IsPT n := by
      intro n hn
      obtain ⟨w, o, f, hG⟩ := (exists_good_params hR (n - 3)).1
        ((infS_iff _ X m).1 ((Theory.model_iff _).1 h2 _ ⟨_, rfl⟩))
      rw [show n - 3 + 3 = n by omega] at hG
      exact ⟨w, o, f, nstr_pt w o f n hR (by omega) hG⟩
    refine ⟨key, ?_⟩
    obtain ⟨M, h, -⟩ := typed_compactness tr fun n => by
      obtain ⟨w, o, f, H⟩ := key (max n 3) (le_max_right _ _)
      have hk : n ≤ max n 3 := le_max_left _ _
      exact ⟨_, ⟨⟨H.ne, fun i hi => H.ext i (by omega),
        fun i hi φ hφ => H.comp i (by omega) φ (hφ.mono hk)⟩,
        H.zero_ex, H.succ_ex, H.succ_inj, H.succ_ne, H.ind⟩, fun i => (H.ne i).some, fun h => h⟩
    exact ⟨M, h⟩
  · intro M H
    obtain ⟨X, m, hne, hX⟩ := model_of_sat
      ((all_types tr).1 ⟨M, H, fun i => ((H 0).ne i).some, fun h => h⟩)
    refine satisfiable_of_model m _ ?_
    letI := strOf m
    obtain ⟨h1, h2⟩ := Theory.model_union_iff.1 hX
    refine Theory.model_union_iff.2 ⟨h1, (Theory.model_iff _).2 ?_⟩
    rintro _ ⟨k, rfl⟩
    have := (Theory.model_iff _).1 h2 (tauS (k + 3) tr) ⟨k + 3, by omega, ⟨trivial, trivial⟩, rfl⟩
    exact tauS_infinity (n := k + 3) (by omega) tr X m h1 this

/-! ### The hypotheses are not vacuous -/

/-- The full types over `ℕ`. -/
def FT : ℕ → Type
  | 0 => ℕ
  | i + 1 => Set (FT i)

/-- The full type structure over the natural numbers. -/
def Full : TStr where
  T := FT
  mem := fun {i} (x : FT i) (a : Set (FT i)) => x ∈ a
  zero := fun x : ℕ => x = 0
  succ := fun x y : ℕ => y = x + 1

theorem full_pt (n : ℕ) : Full.IsPT n where
  ne := fun i => match i with
    | 0 => ⟨(0 : ℕ)⟩
    | i + 1 => ⟨(∅ : Set (FT i))⟩
  ext := fun i _ (a b : Set (FT i)) h => Set.ext h
  comp := fun i _ φ _ v => ⟨{x : FT i | Full.SatP φ (push i x v)}, fun _ => Iff.rfl⟩
  zero_ex := ⟨(0 : ℕ), fun _ => Iff.rfl⟩
  succ_ex := fun x => ⟨Nat.succ x, fun _ => Iff.rfl⟩
  succ_inj := fun x x' y h h' => Nat.succ.inj (Eq.trans (Eq.symm h) h')
  succ_ne := fun x y h h' => Nat.succ_ne_zero x (Eq.trans (Eq.symm h') h)
  ind := fun a h0 hs x => by
    have : ∀ k : ℕ, Full.mem (i := 0) k a := fun k => by
      induction k with
      | zero => exact h0 _ rfl
      | succ k ih => exact hs _ _ ih rfl
    exact this x

/-- `DST + Inf_E^∞` is consistent. -/
theorem inf_all_consistent : (DST ∪ Set.range infS).IsSatisfiable :=
  inf_all_types.2 Full full_pt

end DST
