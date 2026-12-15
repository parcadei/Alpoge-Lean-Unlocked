import P.EvalSmulOfHomogeneousTernary_M65570
import P.FiniteMatrixCondition_M62944

namespace w_arith.AbelianHeights_1.CoordinateMap

open Complex Matrix ComplexArithmetic.K NumberFieldEmbeddings_1

variable {g : ℕ}

theorem period_translation_formula_2 (τ : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g))
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    eve_101 τ (a + (2 : ℝ) • exists_kernel_vector_or_bounded_multiplier l) = eve_101 τ a + (2 : ℂ) • w_arith.AbelianHeights_1.weierstrass_uniformization_point τ l.1 l.2 := by
  funext i
  simp only [eve_101, complex_of_rooted_direction_system, exists_kernel_vector_or_bounded_multiplier, w_arith.AbelianHeights_1.weierstrass_uniformization_point, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

theorem exists_double_period_of_theta_data_equivalent : exists_double_period_translation_1 := by
  intro g τ z z' hτ h_loc_758
  have h : Adj_101 τ := hτ
  obtain ⟨a, rfl⟩ := scale_map_surjective h z
  obtain ⟨a', rfl⟩ := scale_map_surjective h z'
  obtain ⟨κ, hκ, e⟩ := h_loc_758
  have mat_110 (b : V (Fin g)) : exi_110 2 τ ((2 : ℝ)⁻¹ • b) = exi_109 2 τ b := funext fun t => by
    rw [generic_point_eq_orbit_eval h, ComplexArithmetic.K.exi_110, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  have key : exi_110 2 τ ((2 : ℝ)⁻¹ • a') = (ex (complex_of_rooted_direction_system a'.1 ⬝ᵥ eve_101 τ a') * κ *
      (ex (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 τ a))⁻¹) • exi_110 2 τ ((2 : ℝ)⁻¹ • a) := by
    rw [mat_110, mat_110]
    funext c
    have e' := congrFun e c
    simp only [w_arith.AbelianHeights_1.theta_coordinates, Pi.smul_apply, smul_eq_mul] at e' ⊢
    rw [factorial_threshold_of_tag h, factorial_threshold_of_tag h, e', sub_eq_add_neg, sub_eq_add_neg, ex_add, ex_add]
    field_simp [ex_ne_zero_2]
  obtain ⟨l, hl⟩ := h.has_lattice_difference_of_proportional key
  refine ⟨l.1, l.2, ?_⟩
  have ha' : a' = a + (2 : ℝ) • exists_kernel_vector_or_bounded_multiplier l := by
    have := congrArg (fun v : V (Fin g) => (2 : ℝ) • v) hl
    simpa only [smul_add, smul_inv_smul₀ (two_ne_zero' ℝ)] using this
  rw [ha', period_translation_formula_2]

end w_arith.AbelianHeights_1.CoordinateMap
