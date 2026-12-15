module

public import P.ValuationSumLeBilinearForm_M61075
public import P.FiniteFiberMatrixBound_M43185
public import P.IntegrableAndPairingEqIntegral_M76341
public import P.IntegrableStepSubIndicator_M81303
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.TendstoBilinearForm_M31527

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone weighted_atlas_transform MeasureTheory

variable {A : DenseRationalPlaceSystem} (P : Nat.Primes)

theorem valuation_neighborhood_le_bilinear (c : FixedPairDecomposition A.M) {y : A.M.F} {R : ℕ} (hy : is_bounded_integral_filtration y R) (q : ℕ) {p : prime_field_alg_closure P × prime_field_alg_closure P}
    (hp : p ≠ 0) :
    c.matrix_action_weight (projective_point_matrix OnePoint.infty) y R - c.coefficient_bound_of_algebraic_independence + ∑ v : ZMod P, valuation_neighborhood_condition P c v q ≤ matrix_family_bilinear_form (residue_pair_value_2 P c p) (A.map_105 P y) := by
  have hg : (projective_point_matrix (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero
  have hF : Integrable fun a => (c.step a).matrix_action_weight (projective_point_matrix OnePoint.infty) y R - if a < 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0 :=
    PolynomialIntegrals.integrable_step_sub_indicator_2 c (fun 𝔟 => 𝔟.matrix_action_weight (projective_point_matrix OnePoint.infty) y R)
      (by rw [PolynomialIntegrals.const_model_transform_eq hg hy, MeasureDifferentiation.bilinear_bot_left])
      (by rw [PolynomialIntegrals.const_model_transform_eq hg hy, Mri_100.pairing_top_eq])
  have hD : Integrable fun a => (c.step a).coefficient_bound_of_algebraic_independence := PolynomialIntegrals_3.integrable_step_coefficient c
  have hO : ∀ v : ZMod P, Integrable fun a => valuation_pow_degree_le_of_total_degree_le P (c.step a) v q := fun v => integrable_step_valuation P c v q
  obtain ⟨hG, hip⟩ := PolynomialIntegrals.integrable_and_pairing_eq_integral (residue_pair_value_2 P c p) (A.map_105 P y)
  have hm : (A.map_105 P y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average := (Ari_102.PrimeLocalAnalysis.residue_map_preserves_invariants P y).1
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a, ((c.step a).matrix_action_weight (projective_point_matrix OnePoint.infty) y R - if a < 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) -
      (c.step a).coefficient_bound_of_algebraic_independence + ∑ v : ZMod P, valuation_pow_degree_le_of_total_degree_le P (c.step a) v q ≤
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((residue_pair_value_2 P c p).step a)) (A.map_105 P y) - if a < 0 then (A.map_105 P y).mul_volume_ball_le_lintegral_of_circle_average else 0 := by
    intro a
    have h := valuation_sum_le_bilinear_form P (c.deg a) hy q hp
    rw [restrict_step_eq_step_restrict P c hp a, hm]
    split_ifs <;> linarith
  have hsum : ∫ a, ∑ v : ZMod P, valuation_pow_degree_le_of_total_degree_le P (c.step a) v q = ∑ v : ZMod P, valuation_neighborhood_condition P c v q :=
    integral_finset_sum _ fun v _ => hO v
  calc c.matrix_action_weight (projective_point_matrix OnePoint.infty) y R - c.coefficient_bound_of_algebraic_independence + ∑ v : ZMod P, valuation_neighborhood_condition P c v q
      = ∫ a, (((c.step a).matrix_action_weight (projective_point_matrix OnePoint.infty) y R - if a < 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) -
          (c.step a).coefficient_bound_of_algebraic_independence + ∑ v : ZMod P, valuation_pow_degree_le_of_total_degree_le P (c.step a) v q) := by
        have e1 := integral_add (hF.sub hD) (integrable_finset_sum Finset.univ fun v _ => hO v)
        have e2 := integral_sub hF hD
        simp only [Pi.sub_apply] at e1
        have spe_100 : c.matrix_action_weight (projective_point_matrix OnePoint.infty) y R =
            ∫ a, ((c.step a).matrix_action_weight (projective_point_matrix OnePoint.infty) y R - if a < 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) := rfl
        have finite_prime_condition_of_max_valuation_diff : c.coefficient_bound_of_algebraic_independence = ∫ a, (c.step a).coefficient_bound_of_algebraic_independence := rfl
        rw [e1, e2, hsum, spe_100, finite_prime_condition_of_max_valuation_diff]
    _ ≤ ∫ a, (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((residue_pair_value_2 P c p).step a)) (A.map_105 P y) - if a < 0 then (A.map_105 P y).mul_volume_ball_le_lintegral_of_circle_average else 0) :=
        integral_mono ((hF.sub hD).add (integrable_finset_sum _ fun v _ => hO v)) hG exists_ad_nilpotent_eigenvector_of_row_pairings
    _ = matrix_family_bilinear_form (residue_pair_value_2 P c p) (A.map_105 P y) := hip.symm

theorem valuation_neighborhood_add_bound (c : FixedPairDecomposition A.M) (u : ℤ) {x : A.M.F} {R : ℕ} (hx : is_bounded_integral_filtration x R) {q : ℕ} (hq : 2 * R ≤ q) :
    c.matrix_action_weight (gal_200 u) x R ≤ matrix_family_bilinear_form (residue_pair_value_2 P c (kronecker_mul_vec_apply_1 P (u : ZMod P), 1)) (A.map_105 P x) + valuation_neighborhood_condition P c (u : ZMod P) q := by
  have hg : (gal_200 u).det ≠ 0 := by simp [gal_200, Matrix.det_fin_two]
  have hp : ((kronecker_mul_vec_apply_1 P (u : ZMod P), 1) : prime_field_alg_closure P × prime_field_alg_closure P) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Prod.snd h)
  have hF : Integrable fun a => (c.step a).matrix_action_weight (gal_200 u) x R - if a < 0 then x.mul_volume_ball_le_lintegral_of_circle_average else 0 :=
    PolynomialIntegrals.integrable_step_sub_indicator_2 c (fun 𝔟 => 𝔟.matrix_action_weight (gal_200 u) x R)
      (by rw [PolynomialIntegrals.const_model_transform_eq hg hx, MeasureDifferentiation.bilinear_bot_left])
      (by rw [PolynomialIntegrals.const_model_transform_eq hg hx, Mri_100.pairing_top_eq])
  have hO : Integrable fun a => valuation_pow_degree_le_of_total_degree_le P (c.step a) (u : ZMod P) q := integrable_step_valuation P c _ q
  obtain ⟨hG, hip⟩ := PolynomialIntegrals.integrable_and_pairing_eq_integral (residue_pair_value_2 P c (kronecker_mul_vec_apply_1 P (u : ZMod P), 1)) (A.map_105 P x)
  have hm : (A.map_105 P x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := (Ari_102.PrimeLocalAnalysis.residue_map_preserves_invariants P x).1
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a, ((c.step a).matrix_action_weight (gal_200 u) x R - if a < 0 then x.mul_volume_ball_le_lintegral_of_circle_average else 0) ≤
      (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((residue_pair_value_2 P c (kronecker_mul_vec_apply_1 P (u : ZMod P), 1)).step a)) (A.map_105 P x) -
        if a < 0 then (A.map_105 P x).mul_volume_ball_le_lintegral_of_circle_average else 0) + valuation_pow_degree_le_of_total_degree_le P (c.step a) (u : ZMod P) q := by
    intro a
    have h := finite_fiber_matrix_bound P (c.deg a) u hx hq
    rw [restrict_step_eq_step_restrict P c hp a, hm]
    split_ifs <;> linarith
  calc c.matrix_action_weight (gal_200 u) x R
      = ∫ a, ((c.step a).matrix_action_weight (gal_200 u) x R - if a < 0 then x.mul_volume_ball_le_lintegral_of_circle_average else 0) := rfl
    _ ≤ ∫ a, ((matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((residue_pair_value_2 P c (kronecker_mul_vec_apply_1 P (u : ZMod P), 1)).step a)) (A.map_105 P x) -
          if a < 0 then (A.map_105 P x).mul_volume_ball_le_lintegral_of_circle_average else 0) + valuation_pow_degree_le_of_total_degree_le P (c.step a) (u : ZMod P) q) :=
        integral_mono hF (hG.add hO) exists_ad_nilpotent_eigenvector_of_row_pairings
    _ = matrix_family_bilinear_form (residue_pair_value_2 P c (kronecker_mul_vec_apply_1 P (u : ZMod P), 1)) (A.map_105 P x) + valuation_neighborhood_condition P c (u : ZMod P) q := by
        rw [integral_add hG hO, ← hip]; rfl

end com_125
