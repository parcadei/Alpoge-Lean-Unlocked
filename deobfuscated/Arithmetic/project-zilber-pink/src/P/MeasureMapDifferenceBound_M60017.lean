module

public import P.ValuationPowDegreeLeOfTotalDegreeLe_M47837
public import P.ReQuadraticFormPos_M67200
public import P.EstimateAddLimitLeTranslate_M74262
public import P.IntegrableAndPairingEqIntegral_M76341
public import P.OnePointFactorNeZero_M86677
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089
public import P.TendstoBilinearForm_M31527
public import P.RatioMultiplierMono_M87874

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone weighted_atlas_transform

theorem measure_map_difference_bound {R : Type} [CommRing R] {M : Fin_101.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    Fin_101.eta_100 (A ⊓ B.exi_108 t) = Fin_101.eta_100 A - Fin_101.eta_100 (A.map t) + Fin_101.eta_100 (A.map t ⊓ B) := by
  have h1 := Fin_101.weight_eq_map_add_inf_ker t (A ⊓ B.exi_108 t)
  have h2 := Fin_101.weight_eq_map_add_inf_ker t A
  rw [int_102.Sub.map_inf_comap] at h1
  have h3 : A ⊓ B.exi_108 t ⊓ int_102.Sub.exi_108 t ⊥ = A ⊓ int_102.Sub.exi_108 t ⊥ := by
    rw [inf_assoc, inf_eq_right.2 (int_102.Sub.monotone_setoid_comap t bot_le)]
  rw [h3] at h1
  linarith

theorem exceptional_fiber_indicator_bound {K : Type} [Field K] {M : Fin_101.{0} K} (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) (p : K × K) :
    (PolynomialMeasures.pair_decomposition_of_measure 𝔟 h).exi_113 p = Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exi_113 p) := by
  apply Mri_100.ext
  funext a
  simp only [FixedPairDecomposition.exi_113, IsCompleteFiltration.step_eq_1, Mri_100.single_step_apply, PolynomialMeasures.pair_decomposition_of_measure]
  split_ifs <;> simp [SaturatedSiegelFamilyData.const_fiber]

theorem ideal_filtration_pairing {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle)
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) :
    𝔟.matrix_action_weight g z R ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exi_113 (-g 0 1, g 0 0))) z := by
  have hb := (matrix_action_weight_le hg (PolynomialMeasures.pair_decomposition_of_measure 𝔟 h) z R hz).2
  rw [exceptional_fiber_indicator_bound, matrix_family_pairing_comm] at hb
  have hc : (PolynomialMeasures.pair_decomposition_of_measure 𝔟 h).matrix_action_weight g z R = 𝔟.matrix_action_weight g z R := by
    unfold FixedPairDecomposition.matrix_action_weight
    have hae : (fun a : ℝ => ((PolynomialMeasures.pair_decomposition_of_measure 𝔟 h).step a).matrix_action_weight g z R - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0)
        =ᵐ[MeasureTheory.volume] (Set.Ioc (0 : ℝ) 1).indicator fun _ => 𝔟.matrix_action_weight g z R := by
      have h0 : ∀ᵐ a : ℝ ∂MeasureTheory.volume, a ≠ 0 :=
        MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton 0)
      filter_upwards [h0] with a ha
      simp only [PolynomialMeasures.pair_decomposition_of_measure, Set.indicator, Set.mem_Ioc]
      rcases lt_or_gt_of_ne ha with ha | ha
      · simp only [ha.le, ha, if_true, not_lt.2 ha.le, false_and, if_false]
        rw [PolynomialIntegrals.const_model_transform_eq hg hz, Mri_100.pairing_top_eq]; ring
      · by_cases h1 : a ≤ 1
        · simp [not_le.2 ha, not_lt.2 ha.le, h1, ha]
        · simp only [not_le.2 ha, not_lt.2 ha.le, h1, if_false, and_false, sub_zero]
          rw [PolynomialIntegrals.const_model_transform_eq hg hz, MeasureDifferentiation.bilinear_bot_left]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator_const _ measurableSet_Ioc]
    simp
  linarith [hc ▸ hb]

def integer_coefficient_matrix_2 (u : ℤ) (q e : ℕ) : Matrix (Fin q) (Fin e) ℤ := trunc ℤ q e * symmetric_power_matrix !![(1 : ℤ), u; 0, 1] e

theorem induced_shear_eq_trunc_mul_symm_power {K : Type} [Field K] (c : K) (q e : ℕ) :
    induced_rectangular_matrix !![1, -c; 0, 1] q e = trunc K q e * symmetric_power_matrix !![1, c; 0, 1] e := by
  unfold induced_rectangular_matrix
  congr 1
  apply Matrix.inv_eq_right_inv
  rw [← symmetric_power_matrix_mul]
  have : (!![1, c; 0, 1] * !![1, -c; 0, 1] : Matrix (Fin 2) (Fin 2) K) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [this, symmetric_power_matrix_one]

theorem coefficient_matrix_eq_trunc_mul_sym_power {K : Type} [Field K] (u : ℤ) (q e : ℕ) :
    cast_int_matrix K (integer_coefficient_matrix_2 u q e) = trunc K q e * symmetric_power_matrix !![1, (u : K); 0, 1] e := by
  unfold integer_coefficient_matrix_2 cast_int_matrix
  rw [show (Int.cast : ℤ → K) = ⇑(Int.castRingHom K) from rfl, Matrix.map_mul, map_symmetric_power_matrix]
  congr 1
  · ext i j; simp [trunc]
  · congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem row_update_matrix_eq_rat_cast (u : ℤ) (q e : ℕ) : induced_rectangular_matrix (gal_200 u) q e = cast_int_matrix ℚ (integer_coefficient_matrix_2 u q e) := by
  rw [coefficient_matrix_eq_trunc_mul_sym_power, gal_200, induced_shear_eq_trunc_mul_symm_power]

theorem row_update_matrix_eq_residue_cast (P : Nat.Primes) (u : ℤ) (q e : ℕ) :
    induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P (u : ZMod P))) q e = cast_int_matrix (prime_field_alg_closure P) (integer_coefficient_matrix_2 u q e) := by
  have hk : kronecker_mul_vec_apply_1 P (u : ZMod P) = (u : prime_field_alg_closure P) := by
    unfold kronecker_mul_vec_apply_1
    rw [ZMod.natCast_val, ZMod.cast_intCast (dvd_refl _)]
  rw [coefficient_matrix_eq_trunc_mul_sym_power, ← hk, exists_complex_point_of_maximal_ideal, projective_point_matrix, OnePoint.elim_some, induced_shear_eq_trunc_mul_symm_power]

theorem complex_point_matrix_coordinates (P : Nat.Primes) (v : ZMod P) : matrix_coordinate_pair (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) = (kronecker_mul_vec_apply_1 P v, 1) := by
  simp [matrix_coordinate_pair, exists_complex_point_of_maximal_ideal, projective_point_matrix]

theorem map_le_glued_residue {K : Type} [Field K] {M : Fin_101.{0} K} (𝔟 : SaturatedSiegelFamilyData M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (q e : ℕ) : (𝔟.b e).map (induced_rectangular_matrix g q e) ≤ 𝔟.exists_glued_residue_data g q := by
  have hF : IsUnit (symmetric_power_matrix g e).det := isUnit_iff_ne_zero.2 (det_symmetric_power_ne_zero hg e)
  have h1 : (symmetric_power_matrix g e)⁻¹ * symmetric_power_matrix g e = 1 := Matrix.nonsing_inv_mul _ hF
  have h2 : symmetric_power_matrix g e * (symmetric_power_matrix g e)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hF
  unfold induced_rectangular_matrix
  rw [← int_102.Sub.ring_map_comp_compatible, int_102.Sub.map_eq_comap_of_inverse_2 h1 h2]
  exact le_iSup (fun e => ((𝔟.b e).exi_108 (symmetric_power_matrix g e)).map (trunc K q e)) e

end com_125
