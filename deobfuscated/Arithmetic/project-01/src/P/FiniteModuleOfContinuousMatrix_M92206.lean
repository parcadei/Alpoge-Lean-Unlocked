import P.DisjointAverageNormDistBounds_M20993
import P.TendstoZeroOnCompletionOfLipschitz_M65485
set_option autoImplicit false

open Filter Topology
open scoped InnerProductSpace
namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem finite_module_of_continuous_matrix : continuous_matrix_condition_1 → matrix_continuity_condition → completion_basis_and_distance_bound := by
  intro coordinate_evaluation_condition sl S _ _ P hP
  obtain ⟨k, e1, e2, -, -, -, -, -, -, -, -, -, -, -, -, -, nn⟩ := coordinate_evaluation_condition S P hP.1
  have st := (sl S P hP).1
  obtain ⟨J, blo_104⟩ := hP.2
  have ad : ∀ u v, ⟪P.d u, v⟫_ℂ = ⟪u, P.d' v⟫_ℂ := fun u v => by
    rw [e1, e2, LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, k.adj u v, k.split_lie_quotient u v]
  have add_lt_of_lt_1 : ∀ u v, ⟪P.d' u, v⟫_ℂ = ⟪u, P.d v⟫_ℂ := fun u v => by rw [← inner_conj_symm, ← ad v u, inner_conj_symm]
  obtain ⟨n, A, R, hA, hR, e⟩ := (blo_104.homotopy (1 / 4) (by norm_num)).exists
  obtain ⟨m, F, hF⟩ := blo_104.compact n (1 / 4) (by norm_num)
  refine differential_field_condition_11.field_tower_derivation_property_of_uniformity (P.d + P.d') (fun u v => ?_) P.completion_submodule (fun u => (st u).2.2.2) (fun u hu => ?_) F fun s =>
    differential_field_condition_11.pairing_bound_of_geometric_decay ad hA hR (e s) (hF s) (nn s).1 (norm_nonneg _) (norm_nonneg _)
  · rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, ad, add_lt_of_lt_1, add_comm]
  · obtain ⟨s, s1, s2⟩ := (st u).1.1 hu
    have := ((s2 P.exists_real_invertible_intertwiner (by simp)).add (s2 P.disjoint_average_norm_dist_bounds (by simp))).add ((s2 P.complex_linear_endomorphism (by simp)).add (s2 P.complex_endomorphism (by simp)))
    rw [add_zero, add_zero] at this
    refine ⟨s, s1, this.congr fun j => ?_⟩
    exact (congrArg₂ (· + ·) (LinearMap.congr_fun e1 (s j)) (LinearMap.congr_fun e2 (s j))).symm

end ProjectiveVarieties_1.centralizes_rational_vector
