module

public import P.ExistsInvariantSubspace_M12905
public import P.RealPlaceFactorCongr_M90316
import P.FiniteFiberMapEqModification_M81457

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone
variable {p : ℕ} [Fact p.Prime]

theorem square_corner_family_bound {M : Fin_101.{0} (padic_matrix_set_transform p)} {Ξ h_arg_3910 : M.F} (h_loc_23822 : Mri_100.compatible_ring_filtrations Ξ h_arg_3910) (C : Finset (OnePoint (ZMod p)))
    {x y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ C, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (y v)) (h : ∀ v ∈ C, SquareCornerBounds Ξ (x v) (y v)) (s) :
    isi_100 (real_place_factor p C x s) ≤ isi_100 (real_place_factor p C y s) ∧
      (isi_100 (real_place_factor p C y s) ≤ isi_100 (real_place_factor p C x s) → 3 ≤ C.card → s ∉ C → SquareCornerBounds Ξ (real_place_factor p C x s) (real_place_factor p C y s)) := by
  obtain ⟨N, d, V', transfer_invariant_valuation_predicate, bot⟩ := bilinear_form_le_sum Ξ
  have sta_101 : real_place_factor p C (fun v => d.adjoint_sub_eq_smul_imaginary_unit (x v)) s = d.adjoint_sub_eq_smul_imaginary_unit (real_place_factor p C y s) := by
    rw [bot C y s (bilinear_real_place_factor_eq_sum h_loc_23822 hy s).le]
    exact real_place_factor_congr_1 (fun v wed_100 => dist_eq_zero.1 ((weighted_dist_eq_dist_map transfer_invariant_valuation_predicate _ _).symm.trans (h v wed_100))) s
  have transfer_preserves_size : isi_100 (real_place_factor p C (fun v => d.adjoint_sub_eq_smul_imaginary_unit (x v)) s) = isi_100 (real_place_factor p C y s) := by
    rw [sta_101]
    exact (Mri_100.pairing_le_and_norm_eq (d.transfer_invariant_valuation_predicate Unit) (d.rank_transport_eq Unit) (d.top_valuation_decomposition Unit) (real_place_factor p C y s) 0).2
  let x' : OnePoint (padic_matrix_set_transform p) → M.F := fun v => x (Function.invFun (exists_intermediate_field_with_indep_generators p) v)
  refine ⟨(finite_modification_integrality p (C.map (exists_intermediate_field_with_indep_generators p)) x' (exists_intermediate_field_with_indep_generators p s) d (exists_intermediate_field_with_indep_generators p s)).trans transfer_preserves_size.le, fun le h3 hs => ?_⟩
  rw [SquareCornerBounds, weighted_dist_eq_dist_map transfer_invariant_valuation_predicate, ← sta_101, dist_eq_zero]
  exact adjoint_finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) x' d (s := exists_intermediate_field_with_indep_generators p s) (by simpa using h3) (by simpa using hs) (transfer_preserves_size.trans_le le)

end Ari_102.PrimeLocalAnalysis
