import P.ModelLiftingPrinciples_M89658
import P.AbsBSubLe_M65945
import P.DistNormalizeLeOfZero_M88122
import P.MatrixFamilyPairingComm_M10674

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100

theorem finite_family_principle : core_condition_24 := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu mab_100 close coordinate_sum_and_unit_bound
  have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
  have tendsto_inv_pow_at_top_zero : 0 ≤ r := hr ▸ matrix_norm_nonneg _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.exi_101 q).b (t • x) n = t * (A.exi_101 q).b x n := fun t x n => by
    rw [← (A.exi_101 q).bound_smul t 0, Mri_100.scalar_action_zero]
  have exists_eval_growth_lipschitz : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.exi_101 q).b x ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) - (A.exi_101 q).b x' ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y))| ≤ e * (m * r) := fun x x' e he => by
    have := ((A.exi_101 q).filtration_projection_properties x x').2.2.2.2 _ ProjectiveKobayashiChain.o ((A.exi_101 q).filtration_projection_properties ((m : ℝ≥0) • y) x).2.1 (A.exi_101 q).map_origin_eq_zero
    rw [(A.exi_101 q).base_value_eq_zero, (A.exi_101 q).base_value_eq_zero, sub_zero, sub_zero, (A.exi_101 q).dist_basepoint_eq_filtration_value, Mri_100.filtration_value_smul, gauss_valuation_smul, hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((Mri_100.dist_normalize_le_of_zero hm _ _).trans he) (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤ (A.exi_101 q).b (u i) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) := fun i => by
    have norm : isi_100 (g i • y).exists_maximal_ideal_of_valuation = r := by
      rw [← hr, ← (A.exi_101 q).dist_basepoint_eq_filtration_value, ← (A.exi_101 q).dist_basepoint_eq_filtration_value, show (A.exi_101 q).exists_fixed_tripotent_of_idempotent (g i • y) = g i • (A.exi_101 q).exists_fixed_tripotent_of_idempotent y from
        (A.action_equivariant_and_weight_invariant q (g i) y y ProjectiveKobayashiChain.o).1, ← _root_.dist_smul (g i) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent y), (A.density_smul q (g i) ProjectiveKobayashiChain.o).2]
    have own := ((A.exi_101 q).pairing_le_and_dist_sq_le (g i • y) ((m : ℝ≥0) • g i • y)).1
    have exists_full_root_presentation := (abs_le.1 (E.BlockNormalForm.abs_b_sub_le (A.exi_101 q) (g i • y) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y))
      ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • g i • y)))).1
    rw [Mri_100.filtration_value_smul, matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, norm, NNReal.coe_natCast] at own
    rw [norm] at exists_full_root_presentation
    have low : m * (r ^ 2 - δ * r) ≤ (A.exi_101 q).b (g i • y) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (mab_100 i) tendsto_inv_pow_at_top_zero]
    have := (abs_le.1 (exists_eval_growth_lipschitz _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have filtration_pair_component := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at filtration_pair_component
  have fibre := (abs_le.1 (exists_eval_growth_lipschitz _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.exi_101 q).b h ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) - ∑ i, (A.exi_101 q).b (u i) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left coordinate_sum_and_unit_bound (∑ i, c i).coe_nonneg]
  simp only [MaskedCoefficientBounds.prime_local_weight_1, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
