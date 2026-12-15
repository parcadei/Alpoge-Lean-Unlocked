module

public import P.FlatUltrafilterModel_M04735
public import P.ResidueEq_M84252

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone

theorem prime_projection_error_bound {A : DenseRationalPlaceSystem} (h : dense_place_measure_condition A) (P : Nat.Primes) (y z : A.M.F) (s : ℝ≥0) :
    (A.pl P).b y ((A.pl P).exists_fixed_tripotent_of_idempotent (s • z)) ≤
      s * matrix_family_bilinear_form (A.map_105 P y).exists_maximal_ideal_of_valuation (A.map_105 P z).exists_maximal_ideal_of_valuation + 2 * isi_100 y.exists_maximal_ideal_of_valuation := by
  set v := A.pl P with wed_100
  have hm : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := v.pairing_singleton_eq_integral
  have hy0 : 0 ≤ isi_100 y.exists_maximal_ideal_of_valuation := dist_nonneg
  have hs0 : (0 : ℝ) ≤ s := s.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := 2 * s * isi_100 y.exists_maximal_ideal_of_valuation + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨z₀, hz₀, hfin⟩ := Metric.dense_iff.mp Mri_100.dense_finite_range_steps z (ε / K) (div_pos hε hK0)
  have hd : dist z z₀ < ε / K := by rw [dist_comm]; exact hz₀
  have has_matrix_derivative_at_ratio : 0 ≤ dist z z₀ := dist_nonneg
  have h0 := local_pairing_residue_bound h P y z₀ hfin s
  have h_loc_6260 : dist (v.exists_fixed_tripotent_of_idempotent (s • z)) (v.exists_fixed_tripotent_of_idempotent (s • z₀)) ≤ s * dist z z₀ :=
    ((v.filtration_projection_properties _ _).1).trans ((Mri_100.dist_normalize_le_of_zero hm _ _).trans (le_of_eq (MetricCone.dist_smul_smul_1 s z z₀)))
  have h1 := functional_le_add_norm_mul_dist v y (v.filtration_projection_properties (s • z) (s • z)).2.1 (v.filtration_projection_properties (s • z₀) (s • z₀)).2.1
  have h_loc_21736 : v.b y (v.exists_fixed_tripotent_of_idempotent (s • z)) ≤ v.b y (v.exists_fixed_tripotent_of_idempotent (s • z₀)) + isi_100 y.exists_maximal_ideal_of_valuation * (s * dist z z₀) :=
    by linarith [mul_le_mul_of_nonneg_left h_loc_6260 hy0]
  have h3 := pairing_sub_le_dist_mul_norm (A.map_105 P y).exists_maximal_ideal_of_valuation (A.map_105 P z₀).exists_maximal_ideal_of_valuation (A.map_105 P z).exists_maximal_ideal_of_valuation
  have hdr : dist (A.map_105 P z₀).exists_maximal_ideal_of_valuation (A.map_105 P z).exists_maximal_ideal_of_valuation ≤ dist z z₀ := by
    rw [residue_eq_1, residue_eq_1]
    have h4 := (DenseRationalPlaceSystem.dist_map_to_residue_field_le P).dist_le_mul z₀.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation
    simp only [NNReal.coe_one, one_mul] at h4
    refine h4.trans ((Mri_100.dist_normalize_le_of_zero hm z₀ z).trans ?_)
    rw [dist_comm]
  have hnr : isi_100 (A.map_105 P y).exists_maximal_ideal_of_valuation = isi_100 y.exists_maximal_ideal_of_valuation := by
    rw [residue_eq_1, DenseRationalPlaceSystem.integrality_test_map_residue]
  rw [hnr] at h3
  have h5 : matrix_family_bilinear_form (A.map_105 P y).exists_maximal_ideal_of_valuation (A.map_105 P z₀).exists_maximal_ideal_of_valuation ≤ matrix_family_bilinear_form (A.map_105 P y).exists_maximal_ideal_of_valuation (A.map_105 P z).exists_maximal_ideal_of_valuation + isi_100 y.exists_maximal_ideal_of_valuation * dist z z₀ := by
    have := mul_le_mul_of_nonneg_left hdr hy0
    linarith
  have abv_100 : (s : ℝ) * matrix_family_bilinear_form (A.map_105 P y).exists_maximal_ideal_of_valuation (A.map_105 P z₀).exists_maximal_ideal_of_valuation ≤
      s * matrix_family_bilinear_form (A.map_105 P y).exists_maximal_ideal_of_valuation (A.map_105 P z).exists_maximal_ideal_of_valuation + s * (isi_100 y.exists_maximal_ideal_of_valuation * dist z z₀) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h5 hs0
  have h7 : 2 * s * isi_100 y.exists_maximal_ideal_of_valuation * dist z z₀ ≤ ε := by
    have h_loc_9582 : 2 * s * isi_100 y.exists_maximal_ideal_of_valuation * dist z z₀ ≤ K * dist z z₀ :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith) has_matrix_derivative_at_ratio
    have h_loc_102 : K * dist z z₀ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hd.le hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    linarith
  nlinarith [h0, h_loc_21736, abv_100, h7]

end com_125
