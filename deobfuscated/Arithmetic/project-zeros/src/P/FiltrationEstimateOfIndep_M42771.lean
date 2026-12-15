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
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N} {d : EquivariantSubobjectMap a b}
  {X Y : EquivariantVectorCovectorFamily a} {X' : EquivariantVectorCovectorFamily b} (Φ : EquivariantFiltrationFamily Y 0) {B : FundamentalIntervalMeasure X'} {γ : galois_weight_type (p := p)}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem adjoint_combination {x x' z : M.F} (h : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit x'))
    (hz : Mri_100.weighted_witt_matrix_condition x x' z) (t : ℝ≥0) : d.adjoint_sub_eq_smul_imaginary_unit (z ⊞₂ t • x) = d.adjoint_sub_eq_smul_imaginary_unit z ⊞₂ t • d.adjoint_sub_eq_smul_imaginary_unit x := by
  have k := (transport_weighted_condition_and_pairings d.toMeasurePreservingSubmoduleMap h hz).2.1
  simp only [EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit] at k ⊢
  rw [map_sum_of_pairing_le _ (le_of_eq (by rw [adjoint_map_nnreal_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, k])), adjoint_map_nnreal_smul]
theorem adjoint_decomposition {Y' : EquivariantVectorCovectorFamily b} (hY : d.PrescribedLocalFactors Y Y') :
    d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint = d.adjoint_sub_eq_smul_imaginary_unit Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.h 0 := by
  rw [EquivariantFiltrationFamily.block_diagonal_adjoint, adjoint_combination hY.the_104.symm
    (local_height_base Φ (local_height_of_nonpositive_defect (Φ.local_derivation_defect_le 0 (by norm_num)))).symm, hY.2]
theorem projected_signature_eq {Y' : EquivariantVectorCovectorFamily b} (hY : d.PrescribedLocalFactors Y Y') :
    d.adjoint_sub_eq_smul_imaginary_unit Φ.sig = d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.V' := by
  have hV := preserves_distinguished_pair hY
  rw [EquivariantFiltrationFamily.sig, adjoint_combination (hV.1 ▸ hV.2 ▸ Y'.compatible_vector_covector_pair.symm) Φ.lifting_coefficient_criterion.1.symm, hV.2]
variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (hN : N.paired_integrals_eq_diagonal = 1)
include hN in
theorem projected_tensor_condition_succ (hX : d.PrescribedLocalFactors X X') (hK : Φ.equivariant_expansion_condition X 0) (B : FundamentalIntervalMeasure X') (i : ℕ) :
    tensor_subspace_condition B (i + 1) (d.adjoint_sub_eq_smul_imaginary_unit Φ.b) := by
  intro δ
  have step := fun t => (B.exists_residue_specialization hN subsequence_embedding).the_104 hN ((d.adjoint_sub_eq_smul_imaginary_unit Φ.b).step t) (fun v φ hφ wed_100 => by
    have hv' : rescale_invariant_form subsequence_embedding v ≠ 0 := fun h => wed_100 (by rw [← reindex_chart_apply subsequence_embedding, h, map_zero])
    have adj_100 := X'.compatible_pair_of_eval_ne_zero (hφ.chart_condition_reindex subsequence_embedding) (d := rescale_invariant_form subsequence_embedding v) (by rwa [reindex_chart_apply])
    change Mri_100.filtration_pair_compatible_1 (X'.F (rescale_invariant_form subsequence_embedding v)) (X'.H (chart_condition_reindex subsequence_embedding φ)) _
    rw [hX.F hv', hX.H (hφ.chart_condition_reindex subsequence_embedding)] at adj_100 ⊢
    exact (transport_weighted_condition_and_pairings d.toMeasurePreservingSubmoduleMap adj_100 ((hK.reindexed_bilinear_orthogonality Φ).2 v φ hφ wed_100).1).1 t) δ (e p i) (indexed_coordinate_functional p i)
    (coordinate_functional_condition i) (by simp)
  have hf := PrimeIntegration_1.pairing_eq_zero_of_prime_support_1 (fun t => (step t).1) (eventual_residue_invariants _ (exponent_ne_zero_1 i))
  have hh := PrimeIntegration_1.pairing_eq_zero_of_prime_support_1 (fun t => (step t).2) (projection_weight_eq_sum _ (coordinate_functional_condition i))
  rw [B.frame_reindex_eq, ← EquivariantVectorCovectorFamily.f, residue_mul_basis_eq_sum] at hf
  rw [B.frame_reindex_eq, ← EquivariantVectorCovectorFamily.h, specialization_apply] at hh
  exact ⟨(compatible_pair_at _ (subsequence_embedding i)).weighted_condition_of_is_compl (by rw [hf, hh, add_zero]), hf⟩
include hM in
theorem diagonal_norm_sq_eq {P : N.F} (h0 : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.b) P = 0) (h₁ : isi_100 P ^ 2 ≤ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) P)
    (h₂ : isi_100 P ^ 2 = (p + 1) ^ 2 * isi_100 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    isi_100 Φ.block_diagonal_adjoint ^ 2 = Y.S ^ 2 / 2 ∧ d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀ = d.adjoint_sub_eq_smul_imaginary_unit Φ.b ⊞₂ P ∧
      matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (d.adjoint_sub_eq_smul_imaginary_unit Φ.b) = matrix_family_bilinear_form Φ.H₀ Φ.b := by
  have exi_145 : ∀ z, isi_100 (d.adjoint_sub_eq_smul_imaginary_unit z) = isi_100 z := norm_map_1 _
  have hQ : isi_100 (d.adjoint_sub_eq_smul_imaginary_unit Φ.b ⊞₂ P) ^ 2 = isi_100 Φ.b ^ 2 + isi_100 P ^ 2 := by rw [norm_add_sq_1, h0, exi_145]; ring
  have hx : isi_100 (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) ^ 2 = Y.exists_aeval_compatible_specialization := by rw [exi_145, Φ.initial_norm_sq_eq]
  have lb : _ ≤ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (d.adjoint_sub_eq_smul_imaginary_unit Φ.b) := bilinear_form_le_map _ _ _; have := pairing_base_of_ne_zero Φ (exponent_ne_zero_1 0)
  have := derivation_lift_identity hM Y; have := Φ.block_adjoint_estimate; have := Φ.half_square_le_norm_sq hM
  have eq := add_of_eventual_residue_model (w := d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) ((pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)
    two_ne_zero).1 (by linarith)) (by linarith)
  have up := pairing_box_add_of_opposite (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (d.adjoint_sub_eq_smul_imaginary_unit Φ.b) P
  have n := congrArg (fun z => isi_100 z ^ 2) eq
  rw [← eq, pairing_self_eq_norm_sq] at up
  exact ⟨by linarith, eq, by linarith⟩
omit [IsAlgClosed K] in
theorem filtration_estimate_of_indep {u : N.F} (h₁ : tensor_subspace_condition B 1 u) :
    u ⊞₂ (B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil).f 1 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.frame_vanishing_and_independence γ).V' =
      u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.frame_vanishing_and_independence γ).h 0 ⊞₂ B.norm_kronecker_eq_mul γ.root_enumeration_certificate_at_scale_1 γ.galois_weight_kernel 1 := by
  rw [← fundamental_interval_action B γ 1, V', smul_metric_cone_box]
  generalize ((p : ℝ≥0) + 1) / 2 = t
  have o := compatible_pair_at (B.frame_vanishing_and_independence γ) 1
  have o' := o.symm.smul t
  have k := fun {x} (hx : (B.frame_vanishing_and_independence γ).local_height_condition_on_valuation_subring 1 x) => o.symm.weighted_matrix_condition_smul_1 hx.symm t
  have c := local_height_of_transformation_law (B.local_sections_of_radial_contraction γ.bounded_sum_nat_ceil γ) 1 1
  have l := o.weighted_matrix_condition_smul_2 (local_height_of_theta_transformation (B.local_sections_of_radial_contraction γ γ) 1 0) t
  rw [← o'.independent_sum_assoc (k (o.weighted_matrix_condition_add_2 (h₁ γ).1 c)) (k l),
    ← o'.independent_sum_assoc (k (o.weighted_matrix_condition_add_2 (h₁ γ).1 l)) (k c)]
  congr 1
  rw [binary_sum_comm, ← (compatible_pair_at _ 1).independent_sum_assoc
    ((compatible_pair_at _ 1).weighted_matrix_condition_smul_2 (local_height_of_theta_transformation (B.local_sections_of_radial_contraction γ γ.bounded_sum_nat_ceil) 1 0) t) (h₁ γ.bounded_sum_nat_ceil).1, binary_sum_comm _ u]
include hM hN in
theorem frame_integrality_bound (hX : d.PrescribedLocalFactors X X') (hK : Φ.equivariant_expansion_condition X 0) (hγ : d.PrescribedLocalFactors Y (B.frame_vanishing_and_independence γ))
    (h₁ : isi_100 ((B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil).f 1) ^ 2 ≤ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) ((B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil).f 1))
    (h₂ : isi_100 ((B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil).f 1) ^ 2 =
      (p + 1) ^ 2 * isi_100 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    isi_100 Φ.block_diagonal_adjoint ^ 2 = Y.S ^ 2 / 2 ∧ d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀ = d.adjoint_sub_eq_smul_imaginary_unit Φ.b ⊞₂ (B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil).f 1 ∧
      matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) (d.adjoint_sub_eq_smul_imaginary_unit Φ.b) = matrix_family_bilinear_form Φ.H₀ Φ.b ∧
      d.adjoint_sub_eq_smul_imaginary_unit Φ.sig = d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint ⊞₂ B.norm_kronecker_eq_mul γ.root_enumeration_certificate_at_scale_1 γ.galois_weight_kernel 1 ∧
      ∀ δ i, 1 ≤ i → (B.frame_vanishing_and_independence δ).local_height_condition_on_valuation_subring i (d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint) ∧ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.block_diagonal_adjoint) ((B.frame_vanishing_and_independence δ).f i) = 0 := by
  have hb := projected_tensor_condition_succ Φ hN hX hK B
  obtain ⟨e₁, e₂, e₃⟩ := diagonal_norm_sq_eq Φ hM ((hb 0 γ.bounded_sum_nat_ceil).2) h₁ h₂
  refine ⟨e₁, e₂, e₃, by rw [projected_signature_eq Φ hγ, e₂, filtration_estimate_of_indep (hb 0), ← adjoint_decomposition Φ hγ], fun δ i hi => ?_⟩
  rcases i with _ | j; · omega
  rw [adjoint_decomposition Φ hγ]
  exact ((hb j).box ((tensor_condition_of_ne B γ (Nat.succ_ne_zero j).symm).smul _)) δ
end Ari_102.PrimeLocalAnalysis.PrimeMeasureEstimates_3
