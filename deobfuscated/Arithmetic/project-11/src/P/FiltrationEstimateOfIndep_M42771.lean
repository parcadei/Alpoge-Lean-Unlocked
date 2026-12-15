module

public import P.NormKroneckerEqMul_M05776
public import P.MeasureConditionOfPerfectResidue_M97127
public import P.Cone_M52225
import P.ChartHeightEq_M22167
import P.PairingEqZeroOfPrimeSupport_M10397

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureEstimates_3
open MetricCone Had_100 EquivariantVectorCovectorFamily PrimeMeasureBounds_5

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N} {d : EquivariantSubobjectMap a b} {X Y : EquivariantVectorCovectorFamily a}
  {X' : EquivariantVectorCovectorFamily b} (Φ : EquivariantFiltrationFamily Y 0) {B : FundamentalIntervalMeasure X'} {γ : galois_weight_type (p := p)}

theorem adjoint_decomposition {Y' : EquivariantVectorCovectorFamily b} (hY : d.PrescribedLocalFactors Y Y') :
    d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint = d.adjoint_sub_eq_smul_imaginary_unit Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.h 0 := by
  have h := transport_weighted_condition_and_pairings d.toMeasurePreservingSubmoduleMap hY.the_104 (EquivariantFiltrationFamily.equivariant_expansion_condition.reindexed_bilinear_orthogonality Φ Φ.local_derivation_defect_le).1
  rw [hY.2, EquivariantFiltrationFamily.block_diagonal_adjoint, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, map_sum_of_pairing_le, adjoint_map_nnreal_smul]
  rw [adjoint_map_nnreal_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, h.2.2]
theorem projected_signature_eq {Y' : EquivariantVectorCovectorFamily b} (hY : d.PrescribedLocalFactors Y Y') :
    d.adjoint_sub_eq_smul_imaginary_unit Φ.sig = d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.V' := by
  obtain ⟨h₁, h₂⟩ := preserves_distinguished_pair hY
  have adj_100 : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit Y.V) (d.adjoint_sub_eq_smul_imaginary_unit Y.V') := h₁.symm ▸ h₂.symm ▸ Y'.compatible_vector_covector_pair
  have h := transport_weighted_condition_and_pairings d.toMeasurePreservingSubmoduleMap adj_100 Φ.lifting_coefficient_criterion.1
  rw [← h₂, EquivariantFiltrationFamily.sig, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, map_sum_of_pairing_le, adjoint_map_nnreal_smul]
  rw [adjoint_map_nnreal_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, h.2.2]

variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (hN : N.paired_integrals_eq_diagonal = 1)
include hN in
theorem projected_tensor_condition_succ (hX : d.PrescribedLocalFactors X X') (hK : Φ.equivariant_expansion_condition X 0) (B : FundamentalIntervalMeasure X') (i : ℕ) :
    tensor_subspace_condition B (i + 1) (d.adjoint_sub_eq_smul_imaginary_unit Φ.b) := fun δ => by
  have nonproportional_of_distinct_unit_residues := fun t => (B.exists_residue_specialization hN subsequence_embedding).the_104 hN ((d.adjoint_sub_eq_smul_imaginary_unit Φ.b).step t) (fun v φ hφ wed_100 => by
    have adj_100 := chart_condition_reindex_compatible X' hφ wed_100
    change Mri_100.filtration_pair_compatible_1 (X'.F (rescale_invariant_form subsequence_embedding v)) (X'.H (chart_condition_reindex subsequence_embedding φ)) _
    rw [hX.F (rescale_invariant_form_ne_zero subsequence_embedding (ne_zero_of_chart_ne_zero wed_100)), hX.H (hφ.chart_condition_reindex subsequence_embedding)] at adj_100 ⊢
    exact (transport_weighted_condition_and_pairings d.toMeasurePreservingSubmoduleMap adj_100 ((hK.reindexed_bilinear_orthogonality Φ).2 v φ hφ wed_100).1).1 t) δ (e p i) (indexed_coordinate_functional p i)
    (coordinate_functional_condition i) (by simp)
  simp only [B.frame_reindex_eq, residue_mul_basis_eq_sum, specialization_apply, subsequence_embedding_eq_succ] at nonproportional_of_distinct_unit_residues
  exact ⟨fun t => by rw [Mri_100.filtration_pair_compatible_1, (nonproportional_of_distinct_unit_residues t).1, (nonproportional_of_distinct_unit_residues t).2, add_zero],
    PrimeIntegration_1.pairing_eq_zero_of_prime_support_1 (fun t => (nonproportional_of_distinct_unit_residues t).1) (eventual_residue_invariants _ (exponent_ne_zero_1 _))⟩

include hM in
theorem diagonal_norm_sq_eq {P : N.F} (h0 : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.b) P = 0) (h₁ : isi_100 P ^ 2 ≤ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) P)
    (h₂ : isi_100 P ^ 2 = (p + 1) ^ 2 * isi_100 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    isi_100 Φ.block_diagonal_adjoint ^ 2 = Y.S ^ 2 / 2 ∧ d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀ = d.adjoint_sub_eq_smul_imaginary_unit Φ.b ⊞₂ P ∧ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (d.adjoint_sub_eq_smul_imaginary_unit Φ.b) = matrix_family_bilinear_form Φ.H₀ Φ.b := by
  have hH : isi_100 (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) ^ 2 = (p + 1) ^ 2 * isi_100 (Y.f 0) ^ 2 / 2 + Y.S ^ 2 := by
    rw [EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, norm_map_1, Φ.initial_norm_sq_eq, derivation_lift_identity hM]
  have hw : isi_100 (d.adjoint_sub_eq_smul_imaginary_unit Φ.b ⊞₂ P) ^ 2 = isi_100 Φ.b ^ 2 + isi_100 P ^ 2 := by
    rw [norm_add_sq_1, h0, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, norm_map_1, mul_zero, add_zero]
  have hb : matrix_family_bilinear_form Φ.H₀ Φ.b = isi_100 Φ.b ^ 2 := pairing_base_of_ne_zero Φ (exponent_ne_zero_1 0)
  have h₃ : matrix_family_bilinear_form Φ.H₀ Φ.b ≤ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (d.adjoint_sub_eq_smul_imaginary_unit Φ.b) := bilinear_form_le_map _ _ _
  have h₄ := pairing_box_add_of_opposite (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (d.adjoint_sub_eq_smul_imaginary_unit Φ.b) P
  have h₅ := Φ.block_adjoint_estimate
  have h₆ := Φ.half_square_le_norm_sq hM
  have eq : d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀ = d.adjoint_sub_eq_smul_imaginary_unit Φ.b ⊞₂ P := eq_of_sq_le_of_pairing_le (by linarith) (by linarith)
  rw [← eq] at hw
  rw [← eq, pairing_self_eq_norm_sq] at h₄
  exact ⟨by linarith, eq, by linarith⟩

omit [IsAlgClosed K] in
theorem filtration_estimate_of_indep {u : N.F} (h₁ : tensor_subspace_condition B 1 u) :
    u ⊞₂ (B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil).f 1 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.frame_vanishing_and_independence γ).V' =
      u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.frame_vanishing_and_independence γ).h 0 ⊞₂ B.norm_kronecker_eq_mul γ.root_enumeration_certificate_at_scale_1 γ.galois_weight_kernel 1 := by
  set t := ((p : ℝ≥0) + 1) / 2
  have hl := (tensor_condition_of_ne B γ zero_ne_one).smul t
  have o := (compatible_pair_at (B.frame_vanishing_and_independence γ) 1).symm
  have h_loc_7324 := compatible_pair_at (B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil) 1
  have polynomial_degree_bound_1 := o.weighted_matrix_condition_smul_1 (local_height_of_transformation_law (B.local_sections_of_radial_contraction γ.bounded_sum_nat_ceil γ) 1 1).symm t
  have the_104 : ∀ {v}, tensor_subspace_condition B 1 v → _ := fun h => o.weighted_matrix_condition_smul_1 (h γ).1.symm t
  rw [← fundamental_interval_action, V', smul_metric_cone_box, ← (o.smul t).independent_sum_assoc ((o.smul t).weighted_matrix_condition_add_2 (the_104 h₁) polynomial_degree_bound_1) (the_104 hl),
    ← (o.smul t).independent_sum_assoc (the_104 (h₁.box hl)) polynomial_degree_bound_1, binary_sum_comm _ (t • (B.frame_vanishing_and_independence γ).h 0),
    ← h_loc_7324.independent_sum_assoc (hl _).1 (h₁ _).1, binary_sum_comm (t • (B.frame_vanishing_and_independence γ).h 0)]

include hM hN in
theorem frame_integrality_bound (hX : d.PrescribedLocalFactors X X') (hK : Φ.equivariant_expansion_condition X 0) (hγ : d.PrescribedLocalFactors Y (B.frame_vanishing_and_independence γ))
    (h₁ : isi_100 ((B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil).f 1) ^ 2 ≤ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) ((B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil).f 1))
    (h₂ : isi_100 ((B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil).f 1) ^ 2 = (p + 1) ^ 2 * isi_100 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    isi_100 Φ.block_diagonal_adjoint ^ 2 = Y.S ^ 2 / 2 ∧ d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀ = d.adjoint_sub_eq_smul_imaginary_unit Φ.b ⊞₂ (B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil).f 1 ∧
      matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (d.adjoint_sub_eq_smul_imaginary_unit Φ.b) = matrix_family_bilinear_form Φ.H₀ Φ.b ∧ d.adjoint_sub_eq_smul_imaginary_unit Φ.sig = d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint ⊞₂ B.norm_kronecker_eq_mul γ.root_enumeration_certificate_at_scale_1 γ.galois_weight_kernel 1 ∧
      ∀ δ i, 1 ≤ i → (B.frame_vanishing_and_independence δ).local_height_condition_on_valuation_subring i (d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint) ∧ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint) ((B.frame_vanishing_and_independence δ).f i) = 0 := by
  have hb := projected_tensor_condition_succ Φ hN hX hK B
  obtain ⟨e₁, e₂, e₃⟩ := diagonal_norm_sq_eq Φ hM (hb 0 γ.bounded_sum_nat_ceil).2 h₁ h₂
  have e₄ := adjoint_decomposition Φ hγ
  refine ⟨e₁, e₂, e₃, by rw [projected_signature_eq Φ hγ, e₂, e₄, filtration_estimate_of_indep (hb 0)], fun δ i hi => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact e₄ ▸ (hb i).box ((tensor_condition_of_ne B γ (Nat.succ_ne_zero i).symm).smul _) δ

end Ari_102.PrimeLocalAnalysis.PrimeMeasureEstimates_3
