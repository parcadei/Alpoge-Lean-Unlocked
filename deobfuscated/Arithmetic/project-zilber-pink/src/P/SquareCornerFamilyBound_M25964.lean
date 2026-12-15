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

theorem square_corner_family_bound {M : Fin_101.{0} (padic_matrix_set_transform p)} {Ξ h_arg_3910 : M.F} (h_loc_23822 : Mri_100.compatible_ring_filtrations Ξ h_arg_3910)
    (C : Finset (OnePoint (ZMod p))) {x y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ C, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (y v)) (h : ∀ v ∈ C, SquareCornerBounds Ξ (x v) (y v)) (s) :
    isi_100 (real_place_factor p C x s) ≤ isi_100 (real_place_factor p C y s) ∧
      (isi_100 (real_place_factor p C y s) ≤ isi_100 (real_place_factor p C x s) → 3 ≤ C.card → s ∉ C →
        SquareCornerBounds Ξ (real_place_factor p C x s) (real_place_factor p C y s)) := by
  obtain ⟨N, d, _, hd, hcomm⟩ := bilinear_form_le_sum Ξ
  have hgx : real_place_factor p C (fun v => d.adjoint_sub_eq_smul_imaginary_unit (x v)) s = real_place_factor p C (fun v => d.adjoint_sub_eq_smul_imaginary_unit (y v)) s :=
    real_place_factor_congr_1 (fun v wed_100 => dist_eq_zero.mp ((weighted_dist_eq_dist_map hd _ _).symm.trans (h v wed_100))) s
  have hfy := hcomm C y s (bilinear_real_place_factor_eq_sum h_loc_23822 hy s).le
  have hny : isi_100 (real_place_factor p C (fun v => d.adjoint_sub_eq_smul_imaginary_unit (x v)) s) = isi_100 (real_place_factor p C y s) := by
    rw [hgx, ← hfy, Fin_101.MeasurePreservingSubmoduleMap.integral_test_invariant_2]
  refine ⟨(finite_modification_integrality p _ _ _ d _).trans hny.le, fun heq h3 hs => ?_⟩
  have hfx : d.adjoint_sub_eq_smul_imaginary_unit (real_place_factor p C x s) = real_place_factor p C (fun v => d.adjoint_sub_eq_smul_imaginary_unit (x v)) s :=
    adjoint_finite_point_modification p _ _ d (by rwa [Finset.card_map]) (by simpa using hs) (hny.le.trans heq)
  unfold SquareCornerBounds
  rw [weighted_dist_eq_dist_map hd, hfx, hgx, ← hfy, dist_self]

end Ari_102.PrimeLocalAnalysis
