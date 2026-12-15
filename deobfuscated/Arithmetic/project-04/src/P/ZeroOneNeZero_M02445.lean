module

public import P.IntegralBlockFormInjective_M84051
public import P.Core_M77016
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.BoundedParameterSetOfLoc_M68071

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone

theorem affine_pair_value_of_ne_zero {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (hM : M.paired_integrals_eq_diagonal = 1) {k : ℕ} (D : weighted_atlas_transform.Data_1 M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = weighted_atlas_transform.projective_point_matrix (N v)) {s : K × K} (hs : s ≠ 0) :
    affine_pair_value hM N D.z s = (D.h hM).exi_113 s :=
  affine_pair_value_eq hM D N (fun v => ⟨1, by rw [hg, one_smul]⟩) hs

def vertex_matrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
theorem integral_block_eq_cast_vertex (K : Type) [Field K] (v : Fin 3) : weighted_atlas_transform.projective_point_matrix (integral_block_form K v) = cast_int_matrix K (vertex_matrix v) := by
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [integral_block_form, weighted_atlas_transform.projective_point_matrix, vertex_matrix, cast_int_matrix]
theorem det_vertex_matrix (v : Fin 3) : (vertex_matrix v).det = 1 := by
  fin_cases v <;> simp [vertex_matrix]
theorem vertex_size_le_one (v : Fin 3) : valued_linear_size (vertex_matrix v) ≤ 1 := by
  refine Finset.sup_le fun p _ => ?_
  obtain ⟨i, j⟩ := p
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [vertex_matrix]
theorem zero_one_ne_zero (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

variable {A : DenseRationalPlaceSystem} {Γ : Type} {Z : characteristic_locus → Γ} {I : Finset prime_measure_index} {l : ℝ≥0} {ρ : ℕ}
theorem residue_scaled_pair_sum (P : Nat.Primes) (h : Loc Z) : A.map_105 P (scaled_pair_sum A.toNormalizedMeasureAction l Z) = scaled_pair_sum (A.res P) l Z := by
  rw [scaled_pair_sum, DenseRationalPlaceSystem.map_to_residue_field_smul_2, DenseRationalPlaceSystem.residue_map_eval P (PrimeLocalAnalysis.eventual_residue_model_of_local h), scaled_pair_sum]
theorem residue_map_twisted_power_sum (P : Nat.Primes) (y : A.M.F) : A.map_105 P (exists_nonzero_twisted_power_sum ρ y) = exists_nonzero_twisted_power_sum ρ (A.map_105 P y) := by
  rw [exists_nonzero_twisted_power_sum, exists_nonzero_twisted_power_sum, DenseRationalPlaceSystem.map_prime_weight_bound, DenseRationalPlaceSystem.residue_map_modular_transition]

theorem scaled_pair_sum_estimate_1 {d : SubspaceDegree A} {C : ℝ} (hA : d.UniformBoxBounds C) (hl : l ≠ 0) (h : DependsOn Z (I : Set prime_measure_index)) :
    A.type_a_weight_parity_condition (exists_nonzero_twisted_power_sum ρ (scaled_pair_sum A.toNormalizedMeasureAction l Z)) ∧
    d.D (exists_nonzero_twisted_power_sum ρ (scaled_pair_sum A.toNormalizedMeasureAction l Z)) ≤ C * (MetricCone.isi_100 (scaled_pair_sum A.toNormalizedMeasureAction l Z) + 1) ∧
    ∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel A.F I) Unit ((exists_nonzero_twisted_power_sum ρ (scaled_pair_sum A.toNormalizedMeasureAction l Z)).step a) := by
  have on := configuration_space.filtration_of_evaluation_condition (PrimeLocalAnalysis.depends_on_iff_kernel_condition.1 h)
  have finset_condition_4 := on.eval_weighted_homogeneous_scale (ξ := l) (by positivity)
  rw [scaled_pair_sum, ← A.scale l _ hl ⟨I, on⟩]
  obtain ⟨h₁, h₂⟩ := hA.differential_height_data_of_coordinates_2 _ 1 0 one_pos ρ ⟨I, finset_condition_4⟩
  refine ⟨h₁, h₂, fun a => ?_⟩
  rw [exists_nonzero_twisted_power_sum, Mri_100.truncated_filtration_step]
  split_ifs
  exacts [int_102.GeneratedSublattice.top _, .gen ⟨_, _, ⟨I, finset_condition_4⟩, finset_condition_4, rfl⟩, .bot _]

theorem twisted_pair_sum_parity {d : SubspaceDegree A} {C : ℝ} (hA : d.UniformBoxBounds C) (h : Loc Z) : A.type_a_weight_parity_condition (exists_nonzero_twisted_power_sum ρ (scaled_pair_sum A.toNormalizedMeasureAction l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [scaled_pair_sum, MetricCone.nnreal_zero_smul]
    exact (DenseRationalPlaceSystem.type_a_weight_parity_condition.exists_bounded_local_ideal_expansion.modular_transition 0 one_pos).prime_weight_bound_of_uniform_estimate ρ
  · exact (scaled_pair_sum_estimate_1 hA hl h.choose_spec).1

theorem affine_pair_norm_le {d : SubspaceDegree A} {C : ℝ} (hA : d.UniformBoxBounds C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.type_a_weight_parity_condition (y v))
    (hρ : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) ρ) (P : Nat.Primes) : MetricCone.isi_100 (affine_pair_value A.mass (integral_block_form ℚ) y (0, 1)) ≤
      MetricCone.isi_100 (perfect_field_interpolant (K := AlgebraicClosure (ZMod P)) P (integral_block_form _) (fun v => A.map_105 P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, rfl, hR⟩ := exists_projective_data (M := A.M) integral_block_form_injective (ρ := fun _ => ρ) hρ
  obtain ⟨D', hg', hz', hR'⟩ := exists_projective_data (M := (A.res P).M) integral_block_form_injective (ρ := fun _ => ρ)
    fun v => DenseRationalPlaceSystem.bounded_filtration_map_residue P (hρ v)
  let E : DenseRationalPlaceSystem.IntegralUnimodularTuple A 3 := ⟨D, vertex_matrix, fun v => (hg v).trans (integral_block_eq_cast_vertex ℚ v), det_vertex_matrix, hf, 1, vertex_size_le_one⟩
  obtain ⟨eventually_common_zero_condition, h0, -, hP⟩ := hA.goodReduction E
  have field_tower_derivation_property_of_uniformity := (hP P D' ⟨fun v => (hg' v).trans (integral_block_eq_cast_vertex _ v), congrFun hz', hR'.trans hR.symm⟩).1
    (0, 1) (0, 1) (zero_one_ne_zero ℚ) (zero_one_ne_zero _)
  rw [← affine_pair_value_of_ne_zero _ D' hg' (zero_one_ne_zero _), ← affine_pair_value_of_ne_zero _ D hg (zero_one_ne_zero ℚ), hz'] at field_tower_derivation_property_of_uniformity
  rw [affine_pair_value_eq_1 (A.res P).mass P integral_block_form_injective fun v => ⟨ρ, DenseRationalPlaceSystem.bounded_filtration_map_residue P (hρ v)⟩]
  exact le_of_sq_le_sq (field_tower_derivation_property_of_uniformity.ge.trans' (by linarith [h0 P])) (matrix_norm_nonneg _)

end Ari_102.number_field_zeta_condition
