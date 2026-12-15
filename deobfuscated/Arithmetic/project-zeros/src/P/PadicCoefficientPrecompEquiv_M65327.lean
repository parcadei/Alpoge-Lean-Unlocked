module

public import P.RationalBoxApproximation_M51188
import P.CharacteristicFamilyPostcomp_M47067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

open Classical

def o₁ (sc : RationalUltrascale) : ℝ := prime_power_residue_family_condition.neg_mul_error_bound sc 5

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def root_window_weight (h η : ℝ) (P : σ → RootEnumerationCertificate) : σ → ℕ → ℝ → ℝ≥0 := fun α => (P α).concatenate_intervals h η

def scale_root_certificates (θ : ℝ≥0) (P : σ → RootEnumerationCertificate) : σ → RootEnumerationCertificate := fun α j k => P α j k - θ

def scale_root_certificates_1 (θ : ℝ≥0) (P : σ → RootEnumerationCertificate) : σ → RootEnumerationCertificate := fun α j k => min (P α j k) θ

def scale_root_certificates_2 (c : ℝ≥0) (P : σ → RootEnumerationCertificate) : σ → RootEnumerationCertificate := fun α j k => c * P α j k

def polynomial_system_at_point (P : σ → RootEnumerationCertificate) (α : σ) : Prop := ∀ j k, P α j k = 0

def adjusted_moduli (P : σ → RootEnumerationCertificate) (q q₂ : σ → ℕ) : σ → ℕ := fun α => if polynomial_system_at_point P α then q₂ α else q α

def second_box_projection (P : σ → RootEnumerationCertificate) {q q₂ : σ → ℕ} (V : Box (adjusted_moduli P q q₂) × Box q) : Box q := fun α =>
  if polynomial_system_at_point P α then V.2 α else ((V.1 α).val : ZMod (q α))

namespace FiniteResidueFamilies_1

theorem padic_coefficient_precomp_equiv {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (e : A ≃ B) {f : B → C}
    (hf : padic_coefficient_condition f) : padic_coefficient_condition fun a => f (e a) := by
  intro c
  rw [Nat.card_congr (e.subtypeEquiv (p := fun a => f (e a) = c) (q := fun b => f b = c) fun _ => Iff.rfl),
    Fintype.card_congr e]
  exact hf c

theorem padic_condition_comp_bijective {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {f : A → B} {h : B → C}
    (hh : Function.Bijective h) (hf : padic_coefficient_condition f) : padic_coefficient_condition fun a => h (f a) := by
  intro c
  obtain ⟨b, rfl⟩ := hh.2 c
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun a => hh.1.eq_iff), ← Fintype.card_of_bijective hh]
  exact hf b

def residue_pair_projection_1 (P : σ → RootEnumerationCertificate) (q q₂ : σ → ℕ) (α : σ) : ZMod (adjusted_moduli P q q₂ α) × ZMod (q α) → ZMod (q α) :=
  fun norm_bound_operator_action => if polynomial_system_at_point P α then norm_bound_operator_action.2 else ((norm_bound_operator_action.1.val : ℕ) : ZMod (q α))

theorem padic_condition_residue_map (P : σ → RootEnumerationCertificate) (q q₂ : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q₂ α)]
    [∀ α, NeZero (adjusted_moduli P q q₂ α)] (α : σ) : padic_coefficient_condition (residue_pair_projection_1 P q q₂ α) := by
  by_cases h : polynomial_system_at_point P α
  · have e : residue_pair_projection_1 P q q₂ α = Prod.snd := by
      funext norm_bound_operator_action
      simp only [residue_pair_projection_1, if_pos h]
    rw [e]
    exact FiniteIndexData.snd_projection_condition
  · have hq : adjusted_moduli P q q₂ α = q α := if_neg h
    have e : residue_pair_projection_1 P q q₂ α = fun norm_bound_operator_action => ((norm_bound_operator_action.1.val : ℕ) : ZMod (q α)) := by
      funext norm_bound_operator_action
      simp only [residue_pair_projection_1, if_neg h]
    have hb : Function.Bijective fun a : ZMod (adjusted_moduli P q q₂ α) => ((a.val : ℕ) : ZMod (q α)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun a b hab => ?_, by simp only [ZMod.card, hq]⟩
      apply ZMod.val_injective
      have := congrArg ZMod.val hab
      simp only at this
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ((ZMod.val_lt a).trans_eq hq),
        Nat.mod_eq_of_lt ((ZMod.val_lt b).trans_eq hq)] at this
    rw [e]
    exact padic_condition_comp_bijective (f := Prod.fst) hb FiniteIndexData.fst_satisfies_prime_condition

end FiniteResidueFamilies_1

theorem padic_condition_reduction (P : σ → RootEnumerationCertificate) {q q₂ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q₂ α)]
    [∀ α, NeZero (adjusted_moduli P q q₂ α)] : padic_coefficient_condition (second_box_projection (q := q) (q₂ := q₂) P) :=
  FiniteResidueFamilies_1.padic_coefficient_precomp_equiv
    (Equiv.arrowProdEquivProdArrow σ (fun α => ZMod (adjusted_moduli P q q₂ α)) fun α => ZMod (q α)).symm
    (padic_coefficient_pi (f := fun α => FiniteResidueFamilies_1.residue_pair_projection_1 P q q₂ α) fun α => FiniteResidueFamilies_1.padic_condition_residue_map P q q₂ α)

def siegel_box_family {w : com_125.FlatUltrafilterModel} (P : σ → RootEnumerationCertificate) {q : σ → ℕ} (q₂ : σ → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (adjusted_moduli P q q₂ α)] (y : Inv_100 w (Box q)) :
    Inv_100 w (Box (adjusted_moduli P q q₂)) :=
  push (exi_108 (second_box_projection P) (padic_condition_reduction P) y)

def box_of_sum_equiv {σ' σ'' : Type} (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ}
    (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b)))) : Box q :=
  fun α =>
    match d.symm α with
    | Sum.inl a => ((V.1 a).val : ZMod (q α))
    | Sum.inr b => ((V.2 b).val : ZMod (q α))

theorem padic_condition_box_sum {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ'']
    (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)] : padic_coefficient_condition (box_of_sum_equiv d (q := q)) := by
  have hi : Function.Injective (box_of_sum_equiv d (q := q)) := by
    intro V V' h
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · have := congrFun h (d (Sum.inl a))
      simp only [box_of_sum_equiv, Equiv.symm_apply_apply, ZMod.natCast_zmod_val] at this
      exact this
    · have := congrFun h (d (Sum.inr b))
      simp only [box_of_sum_equiv, Equiv.symm_apply_apply, ZMod.natCast_zmod_val] at this
      exact this
  have hs : Function.Surjective (box_of_sum_equiv d (q := q)) := by
    intro Z
    refine ⟨(fun a => Z (d (Sum.inl a)), fun b => Z (d (Sum.inr b))), funext fun α => ?_⟩
    obtain ⟨s, rfl⟩ := d.surjective α
    cases s with
    | inl a => simp only [box_of_sum_equiv, Equiv.symm_apply_apply, ZMod.natCast_zmod_val]
    | inr b => simp only [box_of_sum_equiv, Equiv.symm_apply_apply, ZMod.natCast_zmod_val]
  exact FiniteIndexData.uniform_fibers_of_equiv (Equiv.ofBijective _ ⟨hi, hs⟩)

def reindexed_siegel_family {w : com_125.FlatUltrafilterModel} {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ'']
    (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : Inv_100 w (Box q)) :
    Inv_100 w (Box fun a : σ' => q (d (Sum.inl a))) :=
  push (exi_108 (box_of_sum_equiv d) (padic_condition_box_sum d) y)

def box_slices (N : ℕ) {q : σ → ℕ} (X : Box fun p : Fin N × σ => q p.2) : Fin N → Box q :=
  fun i α => X (i, α)

theorem box_slices_padic_condition (N : ℕ) {q : σ → ℕ} [∀ α, NeZero (q α)] : padic_coefficient_condition (box_slices N (q := q)) := by
  have hi : Function.Injective (box_slices N (q := q)) := fun X X' h => funext fun p => congrFun (congrFun h p.1) p.2
  have hs : Function.Surjective (box_slices N (q := q)) := fun Y => ⟨fun p => Y p.1 p.2, rfl⟩
  exact FiniteIndexData.uniform_fibers_of_equiv (Equiv.ofBijective _ ⟨hi, hs⟩)

def reindex_siegel_family {w : com_125.FlatUltrafilterModel} (N : ℕ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : Inv_100 w (Box q)) :
    Inv_100 w (Box fun p : Fin N × σ => q p.2) :=
  exi_108 (box_slices N) (box_slices_padic_condition N) (Inv_100.wei_100 fun _ : Fin N => y)

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
