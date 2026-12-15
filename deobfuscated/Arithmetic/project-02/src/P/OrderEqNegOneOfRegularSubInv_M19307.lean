import P.GradedCoefficientSystem_M40050

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open Module
open scoped Classical

namespace FieldSubspace

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem order_eq_neg_one_of_regular_sub_inv (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (P : Place_1 k F) {p u : F} (hp : P.valuation_pow_degree_le_of_total_degree_le p = 1)
    (hp0 : p ≠ 0) (h : P.finrank_le_sum_local_contributions 0 (u - p⁻¹)) : P.valuation_pow_degree_le_of_total_degree_le u = -1 := by
  have hinv : P.valuation_pow_degree_le_of_total_degree_le p⁻¹ = -1 := by rw [P.valuation_exponent_inv_3 hM hp0, hp]
  have mul_vec_mem_kernel : p⁻¹ ≠ 0 := inv_ne_zero hp0
  have hu : u ≠ 0 := by
    rintro rfl
    rw [zero_sub] at h
    rcases h with h | h
    · exact mul_vec_mem_kernel (neg_eq_zero.mp h)
    · rw [P.valuation_neg hM, hinv] at h
      omega
  have h1 : P.finrank_le_sum_local_contributions (-1) u := by
    have := hA k F P (-1) _ _ (P.place_order_antitone (by norm_num) h) (Or.inr hinv.ge : P.finrank_le_sum_local_contributions (-1) p⁻¹)
    rwa [sub_add_cancel] at this
  have h2 : ¬ P.finrank_le_sum_local_contributions 0 u := by
    intro hu0
    have := P.local_bound_sub hM hA hu0 h
    rw [sub_sub_cancel] at this
    rcases this with h | h
    · exact mul_vec_mem_kernel h
    · omega
  rcases h1 with h1 | h1
  · exact absurd h1 hu
  · have : ¬ 0 ≤ P.valuation_pow_degree_le_of_total_degree_le u := fun h' => h2 (Or.inr h')
    omega

end FieldSubspace

theorem integral_matrix_condition_25 : binary_value_condition_of_matrix_bounds := by
  intro hL hC hA hS hK hD hM Ω F _ _ _ _ X
  obtain ⟨lift, -, -, -⟩ := hA Ω F X
  obtain ⟨θ, hθ⟩ := hK Ω F X
  refine ⟨lift, θ, hθ, fun d => ?_, fun hV y => ?_, ?_⟩
  · obtain ⟨a, ha, -⟩ := (lift d 0).exists
    constructor
    · intro h0
      by_cases hP : Nonempty (Place_1 Ω F)
      · obtain ⟨y⟩ := hP
        obtain ⟨a', ha', hy, hreg⟩ := hD Ω F X d a y 0 ha fun q hq => by
          rw [zero_mul]
          exact (hθ d a ha ⟨q, hq⟩).trans (by rw [h0]; rfl)
        refine ⟨a', ha', fun P => ?_⟩
        by_cases h_loc_15097 : P = y
        · subst h_loc_15097
          simpa using hy
        · exact hreg P h_loc_15097
      · exact ⟨a, ha, fun P => (hP ⟨P⟩).elim⟩
    · rintro ⟨a', ha', hreg⟩
      refine LinearMap.ext fun q => ?_
      rw [← hθ d a' ha' q, hS Ω F X d a' ∅ (fun P => P.exists_bounded_homogeneous_reduction) 0 ha' ⟨by simp, fun P _ => hreg P⟩ q q.2]
      simp
  · have hz := y.rec_101 hL.algebraic_extension_condition_3
    obtain ⟨log_height_add_le_of_finrank_le, aeval_smul_of_homogeneous_2, -⟩ := hC Ω F X y y.exists_bounded_homogeneous_reduction hz
    let φ : X.R 2 0 →ₗ[Ω] Ω :=
      { toFun := fun q => eval_two_relation_of_algebraic_coefficients X 2 y.exists_bounded_homogeneous_reduction y 0 q
        map_add' := fun q q' => by
          simp only [eval_two_relation_of_algebraic_coefficients, Submodule.coe_add, add_div]
          exact log_height_add_le_of_finrank_le 0 _ _
        map_smul' := fun c q => by
          simp only [eval_two_relation_of_algebraic_coefficients, Submodule.coe_smul, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
          exact aeval_smul_of_homogeneous_2 0 c _ }
    have : FiniteDimensional Ω (X.R 2 0) := hL.field_algebra_condition_18 Ω F _
    have co_mul_vec_eq_map_of_real_mul_vec : (LinearMap.range θ).dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun v wed_100 => Subtype.ext ?_
      rw [Submodule.mem_dualCoannihilator] at wed_100
      exact hV v.1 v.2 fun d a ha => (hθ d a ha v).trans (wed_100 (θ d) ⟨d, rfl⟩)
    have htop : LinearMap.range θ = ⊤ := by
      have := Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range θ)
      rwa [co_mul_vec_eq_map_of_real_mul_vec, Submodule.dualAnnihilator_bot, eq_comm] at this
    obtain ⟨d, hd⟩ : φ ∈ LinearMap.range θ := htop ▸ Submodule.mem_top
    obtain ⟨a, ha, -⟩ := (lift d 0).exists
    obtain ⟨a', ha', hy, hreg⟩ := hD Ω F X d a y 1 ha fun q hq => by
      rw [one_mul]
      exact (hθ d a ha ⟨q, hq⟩).trans (by rw [hd]; rfl)
    refine ⟨d, a', ha', FieldSubspace.order_eq_neg_one_of_regular_sub_inv hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 y hz (y.homogeneous_reduction_ne_zero hL.algebraic_extension_condition_3) ?_,
      hreg⟩
    simpa using hy
  · intro j σ hj d d' hd q q' hq'
    obtain ⟨a, ha, -⟩ := (lift d 0).exists
    obtain ⟨a', ha', galois_compatibility_of_surjective_hom⟩ := hM Ω F X ⟨j, σ, hj⟩ d d' a hd ha
    rw [← hθ d' a' ha' q', ← hθ d a ha q, hq']
    exact galois_compatibility_of_surjective_hom q.1 q.2 (hq' ▸ q'.2)

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
