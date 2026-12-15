module

public import P.ExistsAlgClosedValuationExtension_M10891
public import P.ResiduePairingLowerBound_M19234
public import P.MapToResidueFieldSmul_M56492
public import P.ResidueMapPreservesInvariants_M93060
public import P.NormKroneckerEqMul_M07387
public import P.DistNormalizeLeOfZero_M88122
public import P.IndependentSumMatrixEstimate_M99878
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field.PrimeIdealModel
open Ari_102 MetricCone
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}

theorem weight_le_add_dist {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) (y : Mri_100 𝔏) {n n' : v.T.toCommensurableSublatticeFamily.X}
    (hn : v.compact_chart_density_gluing n = 0) (hn' : v.compact_chart_density_gluing n' = 0) : v.b y n ≤ v.b y n' + isi_100 y.exists_maximal_ideal_of_valuation * dist n n' := by
  have analytic_polynomial_condition_of_special_linear : ∀ m, v.b 0 m = 0 := by
    intro m
    have h := v.abs_coordinate_le_mul_dist 0 m
    rw [Mri_100.valuation_zero_2] at h
    have h0 : isi_100 (0 : Mri_100 𝔏) = 0 := by simp [isi_100]
    rw [h0, zero_mul] at h
    exact abs_nonpos_iff.mp h
  have h := ((v.filtration_projection_properties y 0).2.2.2.2) n n' hn hn'
  rw [analytic_polynomial_condition_of_special_linear, analytic_polynomial_condition_of_special_linear, sub_zero, sub_zero, Mri_100.valuation_zero_2] at h
  have h' : dist y.exists_maximal_ideal_of_valuation 0 = isi_100 y.exists_maximal_ideal_of_valuation := rfl
  rw [h'] at h
  linarith [(abs_le.mp h).2]

theorem residue_map_dist_le (Z : GradedCoefficientSystem B ι R) (y y' : M.F) :
    dist (Z.map_105 y).exists_maximal_ideal_of_valuation (Z.map_105 y').exists_maximal_ideal_of_valuation ≤ dist y y' := by
  rw [← Z.map_residue_centered, ← Z.map_residue_centered]
  exact (Z.dist_residue_map_le_1 _ _).trans (Mri_100.dist_normalize_le_of_zero B.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral y y')

theorem valuation_norm_eq (Z : GradedCoefficientSystem B ι R) (y : M.F) : isi_100 (Z.map_105 y).exists_maximal_ideal_of_valuation = isi_100 y.exists_maximal_ideal_of_valuation := by
  rw [← Z.map_residue_centered]
  exact (Z.residue_map_preserves_invariants _).2

theorem graded_coefficient_height_bound (Z : GradedCoefficientSystem B ι R) (y z : M.F) (hz : (Set.range z.step).Finite) (s : ℝ≥0) :
    B.exists_alg_closed_valuation_extension.b y (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (s • z)) ≤ s * matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Z.map_105 z).exists_maximal_ideal_of_valuation + 2 * isi_100 y.exists_maximal_ideal_of_valuation := by
  set v := B.exists_alg_closed_valuation_extension with wed_100
  have hm : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := v.pairing_singleton_eq_integral
  set w : M.F := s • z with hw
  set z' : M.F := w.modular_transition 1 0 one_pos with hz'
  have h_finite_105 : (Set.range w.step).Finite := Mri_100.finite_range_step_smul hz s
  have h_finite_113 : (Set.range z'.step).Finite := by
    refine h_finite_105.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, (Mri_100.rounded_filtration_step 1 0 one_pos w a).symm⟩
  have h_loc_14061 : ∀ a : ℝ, z'.step a = z'.step ((⌈a⌉ : ℤ) : ℝ) := by
    intro a
    simp [hz', Mri_100.rounded_filtration_step]
  have hd : dist w z' ≤ 1 := by
    have h1 := Mri_100.dist_discretization_le (θ := 0) one_pos w
    rwa [hm, Real.sqrt_one, one_mul] at h1
  have h_loc_6260 : dist (v.exists_fixed_tripotent_of_idempotent w) (v.exists_fixed_tripotent_of_idempotent z') ≤ 1 :=
    ((v.filtration_projection_properties w z').1).trans ((Mri_100.dist_normalize_le_of_zero hm w z').trans hd)
  have h1 := weight_le_add_dist v y (v.filtration_projection_properties w w).2.1 (v.filtration_projection_properties z' z').2.1
  have hy0 : 0 ≤ isi_100 y.exists_maximal_ideal_of_valuation := dist_nonneg
  have h_loc_21736 : v.b y (v.exists_fixed_tripotent_of_idempotent w) ≤ v.b y (v.exists_fixed_tripotent_of_idempotent z') + isi_100 y.exists_maximal_ideal_of_valuation := by nlinarith
  have h2 : v.b y (v.exists_fixed_tripotent_of_idempotent z') ≤ matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Z.map_105 z').exists_maximal_ideal_of_valuation := residue_map_height_bound Z y h_finite_113 h_loc_14061
  have h3 := pairing_sub_le_dist_mul_norm (Z.map_105 y).exists_maximal_ideal_of_valuation (Z.map_105 z').exists_maximal_ideal_of_valuation (Z.map_105 w).exists_maximal_ideal_of_valuation
  have hdr : dist (Z.map_105 z').exists_maximal_ideal_of_valuation (Z.map_105 w).exists_maximal_ideal_of_valuation ≤ 1 := by
    refine (residue_map_dist_le Z z' w).trans ?_
    rw [dist_comm]
    exact hd
  have hlo_119 : (Z.map_105 w).exists_maximal_ideal_of_valuation = s • (Z.map_105 z).exists_maximal_ideal_of_valuation := by
    rw [hw, Z.map_to_residue_field_smul_2, Mri_100.filtration_value_smul]
  rw [hlo_119, matrix_family_bilinear_form_smul_right, valuation_norm_eq] at h3
  rw [hlo_119] at hdr
  have h5 := mul_le_of_le_one_right hy0 hdr
  linarith

theorem prime_projection_error_bound (Z : GradedCoefficientSystem B ι R) (y z : M.F) (s : ℝ≥0) :
    B.exists_alg_closed_valuation_extension.b y (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (s • z)) ≤ s * matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Z.map_105 z).exists_maximal_ideal_of_valuation + 2 * isi_100 y.exists_maximal_ideal_of_valuation := by
  set v := B.exists_alg_closed_valuation_extension with wed_100
  have hm : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := v.pairing_singleton_eq_integral
  have hy0 : 0 ≤ isi_100 y.exists_maximal_ideal_of_valuation := dist_nonneg
  have hs0 : (0 : ℝ) ≤ s := s.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := 2 * s * isi_100 y.exists_maximal_ideal_of_valuation + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨z₀, hz₀, hfin⟩ := Metric.dense_iff.mp Mri_100.dense_finite_range_steps z (ε / K) (div_pos hε hK0)
  have hd : dist z z₀ < ε / K := by rw [dist_comm]; exact hz₀
  have has_matrix_derivative_at_ratio : 0 ≤ dist z z₀ := dist_nonneg
  have h0 := graded_coefficient_height_bound Z y z₀ hfin s
  have h_loc_6260 : dist (v.exists_fixed_tripotent_of_idempotent (s • z)) (v.exists_fixed_tripotent_of_idempotent (s • z₀)) ≤ s * dist z z₀ :=
    ((v.filtration_projection_properties _ _).1).trans ((Mri_100.dist_normalize_le_of_zero hm _ _).trans (le_of_eq (MetricCone.dist_smul_smul_1 s z z₀)))
  have h1 := weight_le_add_dist v y (v.filtration_projection_properties (s • z) (s • z)).2.1 (v.filtration_projection_properties (s • z₀) (s • z₀)).2.1
  have h_loc_21736 : v.b y (v.exists_fixed_tripotent_of_idempotent (s • z)) ≤ v.b y (v.exists_fixed_tripotent_of_idempotent (s • z₀)) + isi_100 y.exists_maximal_ideal_of_valuation * (s * dist z z₀) :=
    by linarith [mul_le_mul_of_nonneg_left h_loc_6260 hy0]
  have h3 := pairing_sub_le_dist_mul_norm (Z.map_105 y).exists_maximal_ideal_of_valuation (Z.map_105 z₀).exists_maximal_ideal_of_valuation (Z.map_105 z).exists_maximal_ideal_of_valuation
  have hdr : dist (Z.map_105 z₀).exists_maximal_ideal_of_valuation (Z.map_105 z).exists_maximal_ideal_of_valuation ≤ dist z z₀ := by
    refine (residue_map_dist_le Z z₀ z).trans (le_of_eq (dist_comm _ _))
  rw [valuation_norm_eq] at h3
  have h5 : matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Z.map_105 z₀).exists_maximal_ideal_of_valuation ≤ matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Z.map_105 z).exists_maximal_ideal_of_valuation + isi_100 y.exists_maximal_ideal_of_valuation * dist z z₀ := by
    have := mul_le_mul_of_nonneg_left hdr hy0
    linarith
  have abv_100 : (s : ℝ) * matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Z.map_105 z₀).exists_maximal_ideal_of_valuation ≤
      s * matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Z.map_105 z).exists_maximal_ideal_of_valuation + s * (isi_100 y.exists_maximal_ideal_of_valuation * dist z z₀) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h5 hs0
  have h7 : 2 * s * isi_100 y.exists_maximal_ideal_of_valuation * dist z z₀ ≤ ε := by
    have h_loc_9582 : 2 * s * isi_100 y.exists_maximal_ideal_of_valuation * dist z z₀ ≤ K * dist z z₀ :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith) has_matrix_derivative_at_ratio
    have h_loc_102 : K * dist z z₀ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hd.le hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    linarith
  nlinarith [h0, h_loc_21736, abv_100, h7]

end com_125.Field.PrimeIdealModel
