import P.EncardBoundedPolynomialPairsLe_M31690

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

open w_arith.IntermediateFieldIndependence_2 SubfieldAlgebra

theorem monomial_submodule_dimension_bound : algebraic_specialization_condition_2 := by
  intro hL hP hD hS g hg
  have hcop : (2 * g + 1).Coprime (2 * g + 2) := by
    rw [show 2 * g + 2 = 1 + (2 * g + 1) by ring]
    exact Nat.coprime_add_self_right.mpr (Nat.coprime_one_right _)
  obtain ⟨Ω, F, _, _, _, _, _, c, x, y, P, s, mat_106, hgen, trace_bound_of_entry_bounds, hs, halg⟩ :=
    hS g (2 * g + 1) (2 * g + 2) (by omega) (by omega) hcop (by
      rw [show 2 * g + 1 - 1 = 2 * g by omega, show 2 * g + 2 - 1 = 2 * g + 1 by omega]
      nlinarith)
  have hx0 : ∀ e : Ω, x ≠ algebraMap Ω F e := by
    intro e he
    have h1 := mat_106.pole.1
    by_cases he0 : e = 0
    · rw [he, he0, map_zero, P.valuation_eq_exp_neg_order] at h1
      omega
    · rw [he, hL.field_algebra_condition Ω F P e he0] at h1
      omega
  obtain ⟨D, hne_103⟩ := hL.continuous_polynomial_eq Ω F x hx0
  let X : Frame Ω F := ⟨x, D, hne_103⟩
  obtain ⟨θ, h_arg_600, h_arg_2212, -, -⟩ := (hP Ω F X).2
  obtain ⟨h_loc_19067, h_arg_8569⟩ := finite_and_finrank_eq_trdeg hD Ω trace_bound_of_entry_bounds
  obtain ⟨h_finite_8, h_arg_4536⟩ := quadratic_presentation_frame_estimate hL hP hD X rfl mat_106 hcop (by omega) (by omega)
    (by omega) (by omega) halg
  have exists_det_difference_representation := derivation_kernel_of_compatible_lifts hL hP X θ h_arg_2212
  have h_le_389 := riemann_roch_twice_canonical hL X
  have : FiniteDimensional Ω (X.R 2 0) := hL.field_algebra_condition_18 Ω F _
  have hrn := LinearMap.finrank_range_add_finrank_ker (θ.domRestrict (complex_constant_derivations Ω))
  have hle : Module.finrank Ω (LinearMap.range (θ.domRestrict (complex_constant_derivations Ω))) ≤
      Module.finrank Ω (X.R 2 0) :=
    (Submodule.finrank_le _).trans (Subspace.dual_finrank_eq).le
  have h_loc_16134 := Subspace.dual_finrank_eq (K := Ω) (V := X.R 2 0)
  have h_loc_14390 : prime_matrix_condition_of_siegel_geometry Ω F = g := by
    omega
  have htop : LinearMap.range (θ.domRestrict (complex_constant_derivations Ω)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [h_loc_16134]
    omega
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, X, s,
    h_loc_14390, trace_bound_of_entry_bounds, ?_⟩
  intro q hq galois_compatibility_of_surjective_hom
  by_contra tan_101
  have h_ne_zero_449 : (⟨q, hq⟩ : X.R 2 0) ≠ 0 := fun h => tan_101 (congrArg Subtype.val h)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual Ω (X.R 2 0), φ ⟨q, hq⟩ ≠ 0 := by
    by_contra h
    exact h_ne_zero_449 ((Module.forall_dual_apply_eq_zero_iff Ω _).mp fun φ => by_contra fun h' => h ⟨φ, h'⟩)
  obtain ⟨d, hd⟩ : φ ∈ LinearMap.range (θ.domRestrict (complex_constant_derivations Ω)) := htop ▸ Submodule.mem_top
  obtain ⟨hlift, -⟩ := lift_compatible_and_apply hP X ((d : Derivation ℤ Ω Ω), 0)
  have h1 := galois_compatibility_of_surjective_hom d _ d.2 hlift
  rw [h_arg_600 d _ hlift ⟨q, hq⟩] at h1
  apply hφ
  rw [← hd]
  exact h1

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
