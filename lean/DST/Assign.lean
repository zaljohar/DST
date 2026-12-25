import Mathlib.Tactic
import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Relation

/-! # The assignment lemma -/

set_option linter.style.haveILetI false

namespace DST
open Set

/-- A bijection from a countable infinite type onto an infinite set of naturals, with a
prescribed value at `u ∈ J₀` and values larger than `m` off `J₀`. -/
theorem fibre_bijection {J : Type*} [Countable J] (F : Set ℕ) (hF : F.Infinite)
    (J₀ : Set J) (hJ : J₀.Infinite) (m : J → ℕ) (u : J) (hu : u ∈ J₀) (h : ℕ) (hh : h ∈ F) :
    ∃ σ : J → ℕ, Function.Injective σ ∧ range σ = F ∧ σ u = h ∧ ∀ B, B ∉ J₀ → m B < σ B := by
  classical
  obtain ⟨c, hc⟩ := exists_injective_nat J
  have hF' : (F \ {h}).Infinite := hF.sdiff (finite_singleton h)
  let ν := Nat.nth (· ∈ F \ {h})
  have hν : StrictMono ν := Nat.nth_strictMono hF'
  have hνF : ∀ k, ν k ∈ F \ {h} := fun k => Nat.nth_mem_of_infinite hF' k
  let g : J → ℕ := fun B => ν (2 * Nat.pair (c B) (m B) + 1)
  have hg : Function.Injective g := by
    intro a b hab
    have h1 := hν.injective hab
    have h2 : Nat.pair (c a) (m a) = Nat.pair (c b) (m b) := by omega
    exact hc (Nat.pair_eq_pair.1 h2).1
  have hgm : ∀ B, m B < g B := by
    intro B
    have h1 : 2 * Nat.pair (c B) (m B) + 1 ≤ g B := hν.id_le _
    have h2 := Nat.right_le_pair (c B) (m B)
    omega
  let R : Set ℕ := F \ g '' J₀ᶜ
  have hR : R.Infinite := by
    refine infinite_of_injective_forall_mem (f := fun k => ν (2 * k)) ?_ ?_
    · intro a b hab
      have := hν.injective hab
      omega
    · intro k
      refine ⟨(hνF _).1, ?_⟩
      rintro ⟨B, -, hB⟩
      have := hν.injective hB
      omega
  have hhR : h ∈ R := ⟨hh, by rintro ⟨B, -, hB⟩; exact (hνF _).2 hB⟩
  haveI := hR.to_subtype
  haveI := hJ.to_subtype
  obtain ⟨e₀⟩ : Nonempty (J₀ ≃ R) := nonempty_equiv_of_countable
  let e : J₀ ≃ R := e₀.trans (Equiv.swap (e₀ ⟨u, hu⟩) ⟨h, hhR⟩)
  refine ⟨fun B => if hB : B ∈ J₀ then (e ⟨B, hB⟩ : ℕ) else g B, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a ∈ J₀ <;> by_cases hb : b ∈ J₀ <;> simp only [ha, hb, dif_pos, dif_neg,
      not_false_eq_true] at hab
    · simpa using e.injective (Subtype.ext hab)
    · exact absurd ⟨b, hb, hab.symm⟩ (e ⟨a, ha⟩).2.2
    · exact absurd ⟨a, ha, hab⟩ (e ⟨b, hb⟩).2.2
    · exact hg hab
  · ext n
    constructor
    · rintro ⟨B, rfl⟩
      by_cases hB : B ∈ J₀
      · simpa only [hB, dif_pos] using (e ⟨B, hB⟩).2.1
      · simpa only [hB, dif_neg, not_false_eq_true] using (hνF _).1
    · intro hn
      by_cases hg' : n ∈ g '' J₀ᶜ
      · obtain ⟨B, hB, rfl⟩ := hg'
        have hB : B ∉ J₀ := hB
        exact ⟨B, by simp [hB]⟩
      · refine ⟨(e.symm ⟨n, hn, hg'⟩ : J₀), ?_⟩
        simp
  · simp [hu, e]
  · intro B hB
    simpa only [hB, dif_neg, not_false_eq_true] using hgm B

/-- **Assignment lemma.** `A` is the lower-level coordinate, `I` the internal subsets of the
component `C`. -/
theorem assignment {C ι : Type*} [Countable C] [Nonempty C] (A : C → ι)
    (hA : ∀ a, (A ⁻¹' {a}).Infinite) (I : Set (Set C)) (hI : I.Countable)
    (huniv : univ ∈ I) (hpair : ∀ h c : C, {h, c} ∈ I) :
    ∃ β : C → Set C, (∀ c, β c ∈ I ∧ (β c).Nonempty) ∧
      (∀ a, ∀ B ∈ I, B.Nonempty → ∃ c, A c = a ∧ β c = B) ∧
      (∀ c d, A c = A d → β c = β d → c = d) ∧
      (∀ c d, Relation.TransGen (fun x y => y ∈ β x) c d) := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat C
  obtain ⟨h⟩ := ‹Nonempty C›
  let J := {B : Set C // B ∈ I ∧ B.Nonempty}
  haveI : Countable J :=
    (hI.mono (fun B (hB : B ∈ I ∧ B.Nonempty) => hB.1) :
      {B : Set C | B ∈ I ∧ B.Nonempty}.Countable).to_subtype
  let u : J := ⟨univ, huniv, ⟨h, trivial⟩⟩
  let J₀ : Set J := {B | h ∈ B.1}
  haveI : Infinite C := by
    have := (hA (A h)).to_subtype
    exact Infinite.of_injective (Subtype.val : (A ⁻¹' {A h}) → C) Subtype.val_injective
  haveI : Infinite {c : C // c ≠ h} := (Set.finite_singleton h).infinite_compl.to_subtype
  have hJ₀ : J₀.Infinite := by
    refine infinite_of_injective_forall_mem
      (f := fun c : {c : C // c ≠ h} => (⟨{h, c.1}, hpair _ _, ⟨h, by simp⟩⟩ : J)) ?_ ?_
    · intro a b hab
      have h1 : ({h, a.1} : Set C) = {h, b.1} := congrArg Subtype.val hab
      have h2 : a.1 ∈ ({h, b.1} : Set C) := h1 ▸ (by simp)
      rcases h2 with h2 | h2
      · exact absurd h2 a.2
      · exact Subtype.ext h2
    · intro c; exact mem_insert _ _
  let b : J → C := fun B => B.2.2.choose
  have hb : ∀ B : J, b B ∈ B.1 := fun B => B.2.2.choose_spec
  have hfib : ∀ a, ∃ σ : J → ℕ, Function.Injective σ ∧ range σ = e '' (A ⁻¹' {a}) ∧
      (a = A h → σ u = e h) ∧ ∀ B, B ∉ J₀ → e (b B) < σ B := by
    intro a
    have hinf : (e '' (A ⁻¹' {a})).Infinite := (hA a).image he.injOn
    by_cases ha : a = A h
    · obtain ⟨σ, h1, h2, h3, h4⟩ := fibre_bijection _ hinf J₀ hJ₀ (fun B => e (b B)) u
        (mem_univ h) (e h) ⟨h, ha.symm, rfl⟩
      exact ⟨σ, h1, h2, fun _ => h3, h4⟩
    · obtain ⟨n, hn⟩ := hinf.nonempty
      obtain ⟨σ, h1, h2, h3, h4⟩ := fibre_bijection _ hinf J₀ hJ₀ (fun B => e (b B)) u
        (mem_univ h) n hn
      exact ⟨σ, h1, h2, fun h => absurd h ha, h4⟩
  choose σ hσi hσr hσu hσm using hfib
  have hex : ∀ c, ∃ B : J, σ (A c) B = e c := by
    intro c
    have : e c ∈ range (σ (A c)) := by rw [hσr]; exact ⟨c, rfl, rfl⟩
    exact this
  choose β hβ using hex
  have hβh : β h = u := hσi (A h) ((hβ h).trans (hσu _ rfl).symm)
  have step : ∀ c, Relation.TransGen (fun x y => y ∈ (β x).1) h c := by
    intro c
    refine .single ?_
    rw [hβh]; trivial
  have reach : ∀ n c, e c = n → Relation.ReflTransGen (fun x y => y ∈ (β x).1) c h := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hc
      by_cases hc' : β c ∈ J₀
      · exact .single hc'
      · have h1 := hσm (A c) (β c) hc'
        rw [hβ, hc] at h1
        exact .head (hb (β c)) (ih _ h1 _ rfl)
  refine ⟨fun c => (β c).1, fun c => (β c).2, ?_, ?_, ?_⟩
  · intro a B hB hne
    have : σ a ⟨B, hB, hne⟩ ∈ e '' (A ⁻¹' {a}) := hσr a ▸ mem_range_self _
    obtain ⟨c, hc, hce⟩ := this
    have hc : A c = a := hc
    subst hc
    refine ⟨c, rfl, ?_⟩
    have : β c = ⟨B, hB, hne⟩ := hσi (A c) ((hβ c).trans hce)
    exact congrArg Subtype.val this
  · intro c d hA' hB'
    have h1 : β c = β d := Subtype.ext hB'
    exact he (by rw [← hβ c, ← hβ d, h1, hA'])
  · intro c d
    exact Relation.TransGen.trans_right (reach _ c rfl) (step d)

end DST
