import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.ExistsBoundedLocalIdealExpansion_M19127
import P.RepresentsUltralimitScalarAction_M69696
import P.DistNormalizeLeOfZero_M88122
import P.ExistsUniformWeightPowerBound_M00188
import P.NormKroneckerEqMul_M07387
import P.FiltrationSumProjection_M65838
import P.IndependentSumMatrixEstimate_M99878
import P.AlgebraicIndependentOfAdjoinEqTop_M59505
import P.MatrixFamilyPairingComm_M10674

open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open w_arith.E.RationalUltrascale (weighted_monomial_index cont_diff_at_complex_linear_apply)
open w_arith.E (augmented_index_sum uniform_polynomial_criterion permute_configuration)
open Ari_102 MetricCone

private theorem convolution_valuation_eq {L : Type*} [CompleteValuedLattice L] (u v : Mri_100 L) : u.exists_maximal_ideal_of_valuation ⊞₂ v.exists_maximal_ideal_of_valuation = (u ⊞₂ v).exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm,
    Mri_100.shift_shift_1, Mri_100.filtration_sum_projection, neg_add_rev]

private theorem quadratic_error_le {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1) (com_109 : 0 ≤ k)
    (δ0 : 0 ≤ δ) (polynomial_span_condition_holds : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have galois_compatibility_of_surjective_hom : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs com_109
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have wei_121 : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg com_109 e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have pullback_vector_eq : k * e ≤ k := mul_le_of_le_one_right com_109 e1
  have intertwine_transformed_operator : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have h_le_4695 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem core_hypotheses_hold : core_hypotheses_1 := by
  intro A C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp blo_104 hδ hdist hb hX hY
  show (k : ℝ) * A.projective_residue_value q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation + (k : ℝ) ^ 2 / 2 + δ * (2 * isi_100 x.exists_maximal_ideal_of_valuation + k))
  have hX' : -A.prime_local_weight_1 q Λ (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) ≤ X := hX
  have hY' : A.prime_local_weight_1 q Λ x ≤ Y := hY
  have h_le_5361 : Real.log q * dist p Λ ≤ J * (isi_100 x.exists_maximal_ideal_of_valuation + δ) := hdist
  have hb' : Real.log q * (A.exi_101 q).b x Λ + J * isi_100 x.exists_maximal_ideal_of_valuation ^ 2 - δ * J * isi_100 x.exists_maximal_ideal_of_valuation ≤ Real.log q * (A.exi_101 q).b x p := by
    rw [← pairing_self_eq_norm_sq]; exact hb
  have hI : A.type_a_weight_parity_condition ((k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) := (MaskedCoefficientBounds.type_a_weight_parity_condition.algebraic_independent_of_adjoin_eq_top hT).smul _
  have hIR : weighted_atlas_transform.is_bounded_integral_filtration ((k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) R :=
    ((number_field_zeta_condition.PrimeDistributions_1.subspace_filtration_bound T).smul k).mono (by simpa using hk)
  have hind : A.prime_local_weight_1 q p ((k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) = -((k : ℝ) * A.projective_residue_value q p T) := by
    rw [hB.ind q p T (k : ℝ≥0) hp, NNReal.coe_natCast]
  have height_bound_scaled_monomial : A.prime_local_weight_1 q p (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) ≤
      A.prime_local_weight_1 q p x + A.prime_local_weight_1 q p ((k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) + C * R * Real.log (2 * R) :=
    hB.box q p x ((k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) R hp hR hx hI hxR hIR
  have hlip : |A.prime_local_weight_1 q p (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) - A.prime_local_weight_1 q Λ (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T)| ≤
      Real.log q * (isi_100 (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation * dist p Λ) :=
    (hB.exists_eval_growth_lipschitz q p Λ hp hΛ).2.1 _
  have h_loc_19254 := (abs_le.1 hlip).1
  have hxp : A.prime_local_weight_1 q p x = A.prime_local_weight_1 q Λ x + Real.log q * ((A.exi_101 q).b x Λ - (A.exi_101 q).b x p) := by
    unfold MaskedCoefficientBounds.prime_local_weight_1; ring
  have e1 : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation ≤ 1 := by
    have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
    have exists_computable_growth_exponent := (number_field_zeta_condition.PrimeDistributions_1.subspace_filtration_bound (M := A.M) T).exists_computable_growth_exponent.exists_uniform_weight_power_bound (Nat.cast_nonneg _) hm.le
    exact (Mri_100.size_le_of_bounded_filtration hm _).trans (by simpa using exists_computable_growth_exponent)
  have hV : (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation = x.exists_maximal_ideal_of_valuation ⊞₂ (k : ℝ≥0) • (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation := by
    rw [← convolution_valuation_eq, Mri_100.filtration_value_smul]
  have polynomial_span_condition_holds : isi_100 (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation ^ 2 =
      isi_100 x.exists_maximal_ideal_of_valuation ^ 2 + (k : ℝ) ^ 2 * isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation ^ 2 + 2 * ((k : ℝ) * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation) := by
    rw [hV, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm x.exists_maximal_ideal_of_valuation, NNReal.coe_natCast, mul_pow]
  have hcs : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation ≤ isi_100 x.exists_maximal_ideal_of_valuation * isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation :=
    (le_abs_self _).trans ((abs_bilinear_form_le_1 _ _).trans_eq (mul_comm _ _))
  set a := isi_100 x.exists_maximal_ideal_of_valuation
  set v := isi_100 (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation
  set e := isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation
  set s := matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation
  have a0 : 0 ≤ a := matrix_norm_nonneg _
  have v0 : 0 ≤ v := matrix_norm_nonneg _
  have e0 : 0 ≤ e := matrix_norm_nonneg _
  have com_109 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := quadratic_error_le a0 v0 e0 e1 com_109 hδ polynomial_span_condition_holds (by rw [mul_comm]; exact hcs)
  have h_loc_14705 := mul_le_mul_of_nonneg_left key blo_104
  have h_loc_17015 := mul_le_mul_of_nonneg_left h_le_5361 v0
  have h_le_8727 : A.prime_local_weight_1 q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have h_loc_13353 : -A.prime_local_weight_1 q p (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) ≤ X + v * (J * (a + δ)) := by linarith
  have h_loc_7879 : (k : ℝ) * A.projective_residue_value q p T ≤
      A.prime_local_weight_1 q p x - A.prime_local_weight_1 q p (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) + C * R * Real.log (2 * R) := by linarith
  linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
