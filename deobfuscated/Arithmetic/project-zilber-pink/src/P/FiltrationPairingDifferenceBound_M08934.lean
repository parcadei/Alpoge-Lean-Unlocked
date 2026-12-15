module
public import P.StepPairingEqIntegral_M95519
public import P.ValLeVal_M50206
public import P.ValuationDifferenceMulLowerBound_M37551

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.PlaceMeasure_8
open Ari_102 MetricCone Had_100
open Set

theorem filtration_pairing_difference_bound {𝔏 : Type} [CompleteValuedLattice 𝔏] (u : Mri_100 𝔏) {lo hi : ℝ} (h_loc_12016 : lo ≤ hi)
    (hlo : u.step lo = ⊤) (hhi : ∀ a, hi < a → u.step a = ⊥) {A B : 𝔏} (hAB : A ≤ B) :
    lo * (val B - val A) ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top B) u - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top A) u ∧
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top B) u - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top A) u ≤ hi * (val B - val A) := by
  have hs0 : (u.represents_ultralimit_scalar_action (-lo)).step 0 = ⊤ := by rw [Mri_100.shift_step]; simpa using hlo
  have h_loc_20222 : ∀ a, hi - lo < a → (u.represents_ultralimit_scalar_action (-lo)).step a = ⊥ := fun a ha => by
    rw [Mri_100.shift_step]; exact hhi _ (by linarith)
  obtain ⟨h1, h2⟩ := com_125.Field.valuation_difference_mul_lower_bound (u.represents_ultralimit_scalar_action (-lo)) le_rfl (by linarith) hs0 h_loc_20222 hAB
  rw [Mri_100.pairing_translate_right, Mri_100.pairing_translate_right, Mri_100.residual_total_eq_val, Mri_100.residual_total_eq_val] at h1 h2
  exact ⟨by nlinarith, by nlinarith⟩

end com_125.Field.PlaceMeasure_8
