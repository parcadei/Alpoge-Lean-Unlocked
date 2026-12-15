module

public import P.FlatUltrafilterModel_M04735
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089
public import P.NormKroneckerEqMul_M07387
public import P.DistNormalizeLeOfZero_M88122
public import P.IndependentSumMatrixEstimate_M99878
public import P.MatrixFamilyPairingComm_M10674

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone

theorem residue_eq_1 {A : DenseRationalPlaceSystem} (P : Nat.Primes) (y : A.M.F) : (A.map_105 P y).exists_maximal_ideal_of_valuation = A.map_105 P y.exists_maximal_ideal_of_valuation := by
  simp only [Mri_100.exists_maximal_ideal_of_valuation, DenseRationalPlaceSystem.residue_map_preserves_invariants, DenseRationalPlaceSystem.residue_map_commutes_with_scaling]

theorem functional_le_add_norm_mul_dist {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) (y : Mri_100 𝔏) {n n' : v.T.toCommensurableSublatticeFamily.X}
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

theorem local_pairing_residue_bound {A : DenseRationalPlaceSystem} (h : dense_place_measure_condition A) (P : Nat.Primes) (y z : A.M.F)
    (hz : (Set.range z.step).Finite) (s : ℝ≥0) :
    (A.pl P).b y ((A.pl P).exists_fixed_tripotent_of_idempotent (s • z)) ≤
      s * matrix_family_bilinear_form (A.map_105 P y).exists_maximal_ideal_of_valuation (A.map_105 P z).exists_maximal_ideal_of_valuation + 2 * isi_100 y.exists_maximal_ideal_of_valuation := by
  set v := A.pl P with wed_100
  have hm : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := v.pairing_singleton_eq_integral
  set w : A.M.F := s • z with hw
  set z' : A.M.F := w.modular_transition 1 0 one_pos with hz'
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
  have h1 := functional_le_add_norm_mul_dist v y (v.filtration_projection_properties w w).2.1 (v.filtration_projection_properties z' z').2.1
  have hy0 : 0 ≤ isi_100 y.exists_maximal_ideal_of_valuation := dist_nonneg
  have h_loc_21736 : v.b y (v.exists_fixed_tripotent_of_idempotent w) ≤ v.b y (v.exists_fixed_tripotent_of_idempotent z') + isi_100 y.exists_maximal_ideal_of_valuation := by nlinarith
  have h2 : v.b y (v.exists_fixed_tripotent_of_idempotent z') ≤ matrix_family_bilinear_form (A.map_105 P y).exists_maximal_ideal_of_valuation (A.map_105 P z').exists_maximal_ideal_of_valuation := h P y z' h_finite_113 h_loc_14061
  have h3 := pairing_sub_le_dist_mul_norm (A.map_105 P y).exists_maximal_ideal_of_valuation (A.map_105 P z').exists_maximal_ideal_of_valuation (A.map_105 P w).exists_maximal_ideal_of_valuation
  have hdr : dist (A.map_105 P z').exists_maximal_ideal_of_valuation (A.map_105 P w).exists_maximal_ideal_of_valuation ≤ 1 := by
    rw [residue_eq_1, residue_eq_1]
    have h4 := (DenseRationalPlaceSystem.dist_map_to_residue_field_le P).dist_le_mul z'.exists_maximal_ideal_of_valuation w.exists_maximal_ideal_of_valuation
    simp only [NNReal.coe_one, one_mul] at h4
    refine h4.trans ((Mri_100.dist_normalize_le_of_zero hm z' w).trans ?_)
    rw [dist_comm]
    exact hd
  have hnr : isi_100 (A.map_105 P y).exists_maximal_ideal_of_valuation = isi_100 y.exists_maximal_ideal_of_valuation := by
    rw [residue_eq_1, DenseRationalPlaceSystem.integrality_test_map_residue]
  have hlo_119 : (A.map_105 P w).exists_maximal_ideal_of_valuation = s • (A.map_105 P z).exists_maximal_ideal_of_valuation := by
    rw [hw, DenseRationalPlaceSystem.map_to_residue_field_smul_2, Mri_100.filtration_value_smul]
  rw [hlo_119, matrix_family_bilinear_form_smul_right, hnr] at h3
  rw [hlo_119] at hdr
  have h5 := mul_le_of_le_one_right hy0 hdr
  linarith

end com_125
