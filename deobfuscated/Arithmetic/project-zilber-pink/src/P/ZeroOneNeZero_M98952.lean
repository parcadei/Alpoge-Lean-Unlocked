module
public import P.IntegralBlockFormInjective_M89237
public import P.Core_M77016
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.BoundedParameterSetOfLoc_M68071

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (eventual_residue_model_of_local)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition
open _root_.Ari_102 _root_.Ari_102.number_field_zeta_condition
open MetricCone

theorem affine_pair_value_of_ne_zero {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (hM : M.paired_integrals_eq_diagonal = 1) {k : ℕ} (D : weighted_atlas_transform.Data_1 M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = weighted_atlas_transform.projective_point_matrix (N v)) {s : K × K} (hs : s ≠ 0) :
    affine_pair_value hM N D.z s = (D.h hM).exi_113 s :=
  affine_pair_value_eq hM D N (fun v => ⟨1, by rw [hg v, one_smul]⟩) hs

def vertex_matrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
theorem integral_block_eq_cast_vertex (K : Type) [Field K] (v : Fin 3) : weighted_atlas_transform.projective_point_matrix (integral_block_form K v) = cast_int_matrix K (vertex_matrix v) := by
  ext a b
  fin_cases v <;> fin_cases a <;> fin_cases b <;> simp [vertex_matrix, integral_block_form, weighted_atlas_transform.projective_point_matrix, cast_int_matrix]
theorem det_vertex_matrix (v : Fin 3) : (vertex_matrix v).det = 1 := by
  fin_cases v <;> simp [vertex_matrix, Matrix.det_fin_two]
theorem vertex_size_le_one (v : Fin 3) : valued_linear_size (vertex_matrix v) ≤ 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  fin_cases v <;> fin_cases a <;> fin_cases b <;> simp [vertex_matrix]
theorem zero_one_ne_zero (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := by
  simp [Prod.ext_iff]

variable {A : DenseRationalPlaceSystem} {Γ : Type} {Z : characteristic_locus → Γ} {I : Finset prime_measure_index} {l : ℝ≥0} {ρ : ℕ}
theorem residue_scaled_pair_sum (P : Nat.Primes) (h : Loc Z) : A.map_105 P (scaled_pair_sum A.toNormalizedMeasureAction l Z) = scaled_pair_sum (A.res P) l Z := by
  rw [scaled_pair_sum, scaled_pair_sum, A.map_to_residue_field_smul_2, A.residue_map_eval P (PrimeLocalAnalysis.eventual_residue_model_of_local h)]
theorem residue_map_twisted_power_sum (P : Nat.Primes) (y : A.M.F) : A.map_105 P (exists_nonzero_twisted_power_sum ρ y) = exists_nonzero_twisted_power_sum ρ (A.map_105 P y) := by
  rw [exists_nonzero_twisted_power_sum, exists_nonzero_twisted_power_sum, A.map_prime_weight_bound, A.residue_map_modular_transition]

private theorem modular_transition_smul {c : ℝ≥0} (hc : c ≠ 0) (y : A.M.F) :
    (c • y).modular_transition 1 0 one_pos = c • y.modular_transition (1 / c) 0 (by positivity) := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  refine Mri_100.ext (funext fun a => ?_)
  have e : a / c / (1 / c) = a := by field_simp
  rw [Mri_100.rounded_filtration_step, Mri_100.smul_step_bounds hc, Mri_100.smul_step_bounds hc, Mri_100.rounded_filtration_step]
  simp only [zero_add, sub_zero, div_one, one_mul, e]
  ring_nf

private theorem prime_weight_mul {c : ℝ≥0} (hc : c ≠ 0) (B : ℝ≥0) (y : A.M.F) : (c • y).prime_weight_bound_of_uniform_estimate (c * B) = c • y.prime_weight_bound_of_uniform_estimate B := by
  have hc' : (0 : ℝ) < c := by positivity
  refine Mri_100.ext (funext fun a => ?_)
  rw [Mri_100.truncated_filtration_step, Mri_100.smul_step_bounds hc, Mri_100.smul_step_bounds hc, Mri_100.truncated_filtration_step, NNReal.coe_mul]
  simp only [div_le_iff₀ hc', neg_mul, mul_comm (B : ℝ)]

theorem scaled_pair_sum_estimate_1 {d : SubspaceDegree A} {C : ℝ} (hA : d.UniformBoxBounds C) (hl : l ≠ 0) (h : DependsOn Z (I : Set prime_measure_index)) :
    A.type_a_weight_parity_condition (exists_nonzero_twisted_power_sum ρ (scaled_pair_sum A.toNormalizedMeasureAction l Z)) ∧
    d.D (exists_nonzero_twisted_power_sum ρ (scaled_pair_sum A.toNormalizedMeasureAction l Z)) ≤ C * (MetricCone.isi_100 (scaled_pair_sum A.toNormalizedMeasureAction l Z) + 1) ∧
    ∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel A.F I) Unit ((exists_nonzero_twisted_power_sum ρ (scaled_pair_sum A.toNormalizedMeasureAction l Z)).step a) := by
  have on : (configuration_space.F (Setoid.ker Z)).FiniteLeftContinuousFiltration I := configuration_space.filtration_of_evaluation_condition (PrimeLocalAnalysis.depends_on_iff_kernel_condition.1 h)
  have hl' : (0 : ℝ) < 1 / (l : ℝ) := by positivity
  obtain ⟨fin, hD⟩ := hA.differential_height_data_of_coordinates_2 _ (1 / l) 0 hl' (ρ / l) ⟨I, on⟩
  have e : exists_nonzero_twisted_power_sum ρ (scaled_pair_sum A.toNormalizedMeasureAction l Z) =
      l • ((A.F (configuration_space.F (Setoid.ker Z))).modular_transition (1 / l) 0 hl').prime_weight_bound_of_uniform_estimate (ρ / l) := by
    rw [exists_nonzero_twisted_power_sum, scaled_pair_sum, modular_transition_smul hl, ← prime_weight_mul hl, mul_div_cancel₀ _ hl]
  rw [e]
  refine ⟨fin.smul l, ?_, fun a => ?_⟩
  · have sc := d.density_shift_smul l 0 (((A.F (configuration_space.F (Setoid.ker Z))).modular_transition (1 / l) 0 hl').prime_weight_bound_of_uniform_estimate (ρ / l))
    rw [Mri_100.scalar_action_zero] at sc
    rw [sc, scaled_pair_sum, MetricCone.gauss_valuation_smul]
    have hlo_200 : (0 : ℝ) < l := by positivity
    calc (l : ℝ) * d.D _ ≤ l * (C * (MetricCone.isi_100 (A.F (configuration_space.F (Setoid.ker Z))) + 1 / l)) :=
          mul_le_mul_of_nonneg_left hD hlo_200.le
      _ = C * (l * MetricCone.isi_100 (A.F (configuration_space.F (Setoid.ker Z))) + 1) := by field_simp
  · rw [Mri_100.smul_step_bounds hl, Mri_100.truncated_filtration_step]
    split_ifs
    · exact .top _
    · exact .gen ⟨_, _, ⟨I, on⟩, on, rfl⟩
    · exact .bot _

theorem twisted_pair_sum_parity {d : SubspaceDegree A} {C : ℝ} (hA : d.UniformBoxBounds C) (h : Loc Z) : A.type_a_weight_parity_condition (exists_nonzero_twisted_power_sum ρ (scaled_pair_sum A.toNormalizedMeasureAction l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [scaled_pair_sum, MetricCone.zero_smul']
    exact (DenseRationalPlaceSystem.type_a_weight_parity_condition.exists_bounded_local_ideal_expansion.modular_transition 0 one_pos).prime_weight_bound_of_uniform_estimate ρ
  · obtain ⟨I, hI⟩ := h
    exact (scaled_pair_sum_estimate_1 hA hl hI).1

theorem affine_pair_norm_le {d : SubspaceDegree A} {C : ℝ} (hA : d.UniformBoxBounds C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.type_a_weight_parity_condition (y v))
    (hρ : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) ρ) (P : Nat.Primes) : MetricCone.isi_100 (affine_pair_value A.mass (integral_block_form ℚ) y (0, 1)) ≤
      MetricCone.isi_100 (perfect_field_interpolant (K := AlgebraicClosure (ZMod P)) P (integral_block_form _) (fun v => A.map_105 P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, hz, hR⟩ := exists_projective_data integral_block_form_injective hρ
  let E : DenseRationalPlaceSystem.IntegralUnimodularTuple A 3 :=
    { D with exists_factorial_unit_threshold_of_std := vertex_matrix, cast v := (hg v).trans (integral_block_eq_cast_vertex ℚ v), one := det_vertex_matrix, fin v := hz ▸ hf v, H := 1,
             bound := vertex_size_le_one }
  obtain ⟨D', hg', hz', hR'⟩ := exists_projective_data (K := AlgebraicClosure (ZMod P)) integral_block_form_injective
    fun v => A.bounded_filtration_map_residue P (hρ v)
  have red : E.IsValuationRingSpecialization P D' :=
    ⟨fun v => (hg' v).trans (integral_block_eq_cast_vertex _ v),
      fun v => by rw [hz']; exact congrArg _ (congrFun hz v).symm, hR'.trans hR.symm⟩
  obtain ⟨eventually_common_zero_condition, h_loc_16384, -, law⟩ := hA.goodReduction E
  have e := (law P D' red).1 (0, 1) (weighted_atlas_transform.field_range_le_of_ratios_generate ((0 : AlgebraicClosure (ZMod P)) : OnePoint _))
    (zero_one_ne_zero ℚ) (weighted_atlas_transform.one_point_factor_ne_zero _)
  rw [affine_pair_value_eq_1 (A.res P).mass P integral_block_form_injective (fun v => ⟨ρ, A.bounded_filtration_map_residue P (hρ v)⟩), ← hz',
    affine_pair_value_of_ne_zero _ D' hg' (weighted_atlas_transform.one_point_factor_ne_zero _), ← hz, affine_pair_value_of_ne_zero _ D hg (zero_one_ne_zero ℚ)]
  exact (pow_le_pow_iff_left₀ (MetricCone.matrix_norm_nonneg _) (MetricCone.matrix_norm_nonneg _) two_ne_zero).1
    (by rw [e]; linarith [h_loc_16384 P])

end Ari_102.CompatibleLevelOperators.Ari_102.number_field_zeta_condition
