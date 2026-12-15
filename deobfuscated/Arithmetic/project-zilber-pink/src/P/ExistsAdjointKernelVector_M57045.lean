import Mathlib
import P.ExistsBoundedIntegerKernelGenerators_M39599
import P.ArithmeticAction_M86749
import P.AnalyticPolynomialOfLieReduction_M10736

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis
open Matrix

section Gen
open finite_scale_index.L finite_scale_index.LT finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.indexed_polynomial_row.R
variable {D : IsHypersurfacePresentation}

theorem mem_centralizer_iff_forall_ad_mul_vec_eq_zero_1 {W : RootCorootAxioms D.n} {w : complex_coordinate_condition D.n ℚ} : w ∈ D.exists_common_valuation_denominator W ↔ ∀ x ∈ W, ad D.L ℚ x *ᵥ w = 0 := by
  simp only [IsHypersurfacePresentation.exists_common_valuation_denominator, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem exists_adjoint_kernel_vector {U : RootCorootAxioms D.n} {t : complex_coordinate_condition D.n ℤ} {w : complex_coordinate_condition D.n ℚ} :
    w ∈ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t ↔ w ∈ D.exists_common_valuation_denominator U ∧ ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ w = 0 := by
  simp only [finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion, Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem eq_zero_of_rational_dual_vanishes {v : complex_coordinate_condition D.n ℝ} (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, ⇑φ ∘ v = 0) : v = 0 := by
  funext i; exact (Module.forall_dual_apply_eq_zero_iff ℚ (v i)).1 fun φ => congrFun (h φ) i

theorem coordinate_embedding_add (a b : complex_coordinate_condition D.n ℚ) : cartier_operator_of_perfect_field (a + b) = cartier_operator_of_perfect_field a + cartier_operator_of_perfect_field b := by funext i; simp [cartier_operator_of_perfect_field]

theorem exists_chart_with_common_denominator {U : RootCorootAxioms D.n} {t : complex_coordinate_condition D.n ℤ}
    (hsub : ∀ a ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U, ∀ b ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U, ad D.L ℚ a *ᵥ b ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U)
    (hc : ∀ s ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U, ∀ w ∈ D.exists_common_valuation_denominator U, ad D.L ℚ s *ᵥ w = 0)
    (hab : ∀ w ∈ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t, ∀ w' ∈ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t, ad D.L ℚ w *ᵥ w' = 0) :
    ∀ a ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ⊔ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t, ∀ b ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ⊔ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t,
      ad D.L ℚ a *ᵥ b ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U := by
  intro a ha b hb
  obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨s', hs', w', hw', rfl⟩ := Submodule.mem_sup.1 hb
  have e1 : ad D.L ℚ s *ᵥ w' = 0 := hc s hs w' (exists_adjoint_kernel_vector.1 hw').1
  have e2 : ad D.L ℚ w *ᵥ s' = 0 := by rw [ad_mul_vec_eq_neg_swap, hc s' hs' w (exists_adjoint_kernel_vector.1 hw).1, neg_zero]
  rw [ad_add_3, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, e1, e2, hab w hw w' hw', add_zero, add_zero, add_zero]
  exact hsub s hs s' hs'

theorem complex_structure_mul_negative_projection {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ homogeneous_system_of_integral_extension D.L) : D.complex_structure_intertwine y * D.pm y = -Complex.I • D.pm y := by
  have a3 : D.complex_structure_intertwine y ^ 3 = -D.complex_structure_intertwine y := ad_cube_eq_neg hy
  simp only [IsHypersurfacePresentation.pm]
  calc D.complex_structure_intertwine y * ((2 : ℂ)⁻¹ • (Complex.I • D.complex_structure_intertwine y - D.complex_structure_intertwine y ^ 2))
        = (2 : ℂ)⁻¹ • (Complex.I • (D.complex_structure_intertwine y * D.complex_structure_intertwine y) - D.complex_structure_intertwine y * D.complex_structure_intertwine y ^ 2) := by
          rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul]
    _ = (2 : ℂ)⁻¹ • (Complex.I • D.complex_structure_intertwine y ^ 2 + D.complex_structure_intertwine y) := by rw [← pow_two, ← pow_succ', a3, sub_neg_eq_add]
    _ = -Complex.I • ((2 : ℂ)⁻¹ • (Complex.I • D.complex_structure_intertwine y - D.complex_structure_intertwine y ^ 2)) := by
          rw [smul_comm, smul_sub, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, sub_neg_eq_add,
            add_comm]

theorem linearized_chart_sup_comparison (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (uniform_bounds_of_certificates : algebraic_ratio_approximation) (y : complex_coordinate_condition D.n ℝ) (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (B : ℕ)
    (h : finite_scale_index.indexed_polynomial_row.BoundedCentralizerWitness D y U t B) :
    (D.SmallRangeSequence (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ⊔ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t) y ∧ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ⊔ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t ∧
      (∀ a ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ⊔ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ a = 0) ∧
      (∀ a ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ⊔ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t, (∀ a' ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ⊔ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t, ad D.L ℚ a *ᵥ a' = 0) →
        ∀ b, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0)) ∧
    D.aev_100 (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ⊔ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t) = finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ∧
    ∀ x, D.SmallRangeSequence (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ⊔ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t) x → x ∈ D.analytic_sequence_of_auxiliary_hypotheses (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) y := by
  have hT : D.ultrafilter_bounded U y := h.eventually_common_zero_condition.1.1
  have hN : D.lie_subspace_compatible U y := hT.1
  have h_mem_1729 : D.lie_subspace_compatible (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) y := (finite_scale_index.indexed_polynomial_row.R.ultrafilter_bounded_linearized_chart hT).1
  have center_eq_comap_1 : D.exists_common_valuation_denominator (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) = D.exists_common_valuation_denominator U := (uniform_bounds_of_certificates D U y hT).2.1
  have ht : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ D.exists_common_valuation_denominator U := h.block_perturbation_estimate.1.1
  have hc : ∀ s ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U, ∀ w ∈ D.exists_common_valuation_denominator U, ad D.L ℚ s *ᵥ w = 0 := fun s hs w hw =>
    mem_centralizer_iff_forall_ad_mul_vec_eq_zero_1.1 (center_eq_comap_1 ▸ hw) s hs
  have hab : ∀ w ∈ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t, ∀ w' ∈ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t, ad D.L ℚ w *ᵥ w' = 0 := fun w hw w' hw' =>
    h.block_perturbation_estimate.2.2 w hw w' (exists_adjoint_kernel_vector.1 hw').2
  have hy0 : ∀ w ∈ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field w = 0 := fun w hw =>
    h.block_perturbation_estimate.1.2 w (exists_adjoint_kernel_vector.1 hw).1 (by rw [ad_mul_vec_eq_neg_swap, (exists_adjoint_kernel_vector.1 hw).2, neg_zero])
  have hsub : ∀ a ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U, ∀ b ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U, ad D.L ℚ a *ᵥ b ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U := h_mem_1729.2.1
  have h_loc_19016 := exists_chart_with_common_denominator hsub hc hab
  have hSub : D.Sub (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ⊔ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t) := fun a ha b hb =>
    Submodule.mem_sup_left (h_loc_19016 a ha b hb)
  have h_mem_509 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t := exists_adjoint_kernel_vector.2 ⟨ht, ad_mul_vec_self_1 _⟩
  have hyV : y ∈ derivation_residue_set (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ⊔ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t) := by
    obtain ⟨a, ha, hz⟩ := (count_le_succ_height_mul_pi D U y hN).2.2.1
    have hat : ad D.L ℝ a *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0 := eq_zero_of_rational_dual_vanishes fun φ => by
      rw [linear_map_ad_mul_vec]; exact (mem_centralizer_iff_forall_ad_mul_vec_eq_zero_1.1 ht) _ (mem_real_span_of_rational_duals.1 ha φ)
    have field_condition_of_dehomogenization_1 : ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0 := h.block_perturbation_estimate.1.2 _ ht (ad_mul_vec_self_1 _)
    have hz' : y - a ∈ derivation_residue_set (finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t) := mem_real_span_of_rational_duals.2 fun φ => exists_adjoint_kernel_vector.2 ⟨mem_real_span_of_rational_duals.1 hz φ, by
      rw [ad_mul_vec_eq_neg_swap, ← linear_map_ad_mul_vec, ad_sub_1, Matrix.sub_mulVec, field_condition_of_dehomogenization_1, hat, sub_zero]; funext i; simp⟩
    have : y = a + (y - a) := by abel
    rw [this]
    exact add_mem (derivation_residue_set_le_iff.2 (finite_scale_index.indexed_polynomial_row.R.le_linearized_chart.trans le_sup_left) ha) (derivation_residue_set_le_iff.2 le_sup_right hz')
  have h_loc_8439 : ∀ s ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U, (∀ a ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U, ad D.L ℚ s *ᵥ a = 0) → s = 0 := by
    intro s hs hk
    refine finite_scale_index.local_approximation_bound.eq_zero_of_residue_pairings h_mem_1729 hs fun a ha => ?_
    have hd : D.aev_100 (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) = finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U := ((lie_normalizer_reduction_1 D (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) y).2 (finite_scale_index.indexed_polynomial_row.R.ultrafilter_bounded_linearized_chart hT)).2.1
    rw [← hd] at ha
    refine Submodule.span_induction (p := fun a _ => s ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ a = 0) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, hx, x', hx', rfl⟩
      have := ad_skew_adjoint (L := D.L) x s x'
      rw [ad_mul_vec_eq_neg_swap, hk x hx, neg_zero, zero_dotProduct] at this
      exact neg_eq_zero.1 this.symm
    · simp
    · intro a b _ _ ha hb; rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero]
    · intro c a _ ha; rw [Matrix.mulVec_smul, dotProduct_smul, ha, smul_zero]
  refine ⟨⟨⟨hN.1, hSub, hyV⟩, Submodule.mem_sup_right h_mem_509, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
    rw [Matrix.mulVec_add, ad_mul_vec_eq_neg_swap, hc s hs _ ht, neg_zero, (exists_adjoint_kernel_vector.1 hw).2, add_zero]
  · intro a ha hk b hb
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
    have hs0 : s = 0 := h_loc_8439 s hs fun a' ha' => by
      have := hk a' (Submodule.mem_sup_left ha')
      rw [ad_add_3, Matrix.add_mulVec, ad_mul_vec_eq_neg_swap w, hc a' ha' w (exists_adjoint_kernel_vector.1 hw).1, neg_zero, add_zero] at this
      exact this
    rw [hs0, zero_add]
    exact h.block_perturbation_estimate.2.2 w hw b hb
  · apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact h_loc_19016 a ha b hb
    · have hd : D.aev_100 (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) = finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U := ((lie_normalizer_reduction_1 D (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) y).2 (finite_scale_index.indexed_polynomial_row.R.ultrafilter_bounded_linearized_chart hT)).2.1
      calc finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U = D.aev_100 (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) := hd.symm
        _ ≤ _ := Submodule.span_mono (by
          rintro z ⟨a, ha, b, hb, e⟩; exact ⟨a, Submodule.mem_sup_left ha, b, Submodule.mem_sup_left hb, e⟩)
  · intro x hx
    have h_loc_19944 : D.lie_subspace_compatible (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ⊔ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t) y := ⟨hN.1, hSub, fun v wed_100 => by
      obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 wed_100
      rw [coordinate_embedding_add, Matrix.mulVec_add, hy0 w hw, add_zero]
      exact derivation_residue_set_le_iff.2 le_sup_left (h_mem_1729.2.2 s hs)⟩
    have h_loc_2494 := (count_le_succ_height_mul_pi D _ y h_loc_19944).2.2.2.2.2.1
    have h_loc_8101 := (count_le_succ_height_mul_pi D _ y h_mem_1729).2.2.2.2.2.1
    have hxV : x ∈ D.analytic_sequence_of_auxiliary_hypotheses (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ⊔ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t) y := ⟨hx.1, sub_mem hx.2.2 hyV⟩
    have hac : ∀ a, D.complex_structure_intertwine y *ᵥ rational_to_complex_linear D.n a = block_mem_lie_algebra_iff (ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field a) := fun a => by
      rw [IsHypersurfacePresentation.complex_structure_intertwine, rational_coordinate_eq_block, ad_complexification, ← complexify_mul_vec_1]
    have exists_bounded_automorphy_factor_1 : D.slice (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ⊔ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t) y ≤ D.slice (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) y := by
      intro z hz
      obtain ⟨hzV, v, wed_100⟩ := Submodule.mem_inf.1 hz
      have hle : exists_uniform_bound_of_small_sq_integral (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ⊔ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t) ≤ exists_uniform_bound_of_small_sq_integral (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) ⊔ exists_uniform_bound_of_small_sq_integral (finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t) :=
        finite_scale_index.indexed_polynomial_row.R.linear_map_mem_of_span.2 fun a ha => by
          obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
          rw [map_add]
          exact add_mem (Submodule.mem_sup_left (finite_scale_index.indexed_polynomial_row.R.ex_mem_closed_unit_ball hs)) (Submodule.mem_sup_right (finite_scale_index.indexed_polynomial_row.R.ex_mem_closed_unit_ball hw))
      obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 (hle hzV)
      have hw0 : D.complex_structure_intertwine y *ᵥ w = 0 := by
        have := finite_scale_index.indexed_polynomial_row.R.mul_vec_mem_of_span (V := ⊥) (A := D.complex_structure_intertwine y) (fun a ha => by
          rw [hac, hy0 a ha, Submodule.mem_bot]; funext i; simp [block_mem_lie_algebra_iff]) w hw
        exact (Submodule.mem_bot ℂ).1 this
      have hu1 : D.complex_structure_intertwine y *ᵥ u ∈ exists_uniform_bound_of_small_sq_integral (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) :=
        finite_scale_index.indexed_polynomial_row.R.mul_vec_mem_of_span (A := D.complex_structure_intertwine y) (fun a ha => by rw [hac]; exact finite_scale_index.indexed_polynomial_row.R.block_mem_of_residue (h_mem_1729.2.2 a ha)) u hu
      have coordinate_height_bound_one : D.complex_structure_intertwine y *ᵥ z = -Complex.I • z := by
        rw [← wed_100, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, complex_structure_mul_negative_projection (finite_scale_index.local_approximation_bound.mem_homogeneous_system hN.1), Matrix.smul_mulVec]
      rw [← huw, Matrix.mulVec_add, hw0, add_zero] at coordinate_height_bound_one
      have hw1 : w = Complex.I • (D.complex_structure_intertwine y *ᵥ u + Complex.I • u) := by
        rw [coordinate_height_bound_one, smul_add, smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, neg_smul, one_smul]; abel
      refine Submodule.mem_inf.2 ⟨?_, v, wed_100⟩
      rw [← huw, hw1]
      exact add_mem hu (Submodule.smul_mem _ _ (add_mem hu1 (Submodule.smul_mem _ _ hu)))
    exact (h_loc_8101 x hx.1).2 (exists_bounded_automorphy_factor_1 ((h_loc_2494 x hx.1).1 hxV))
theorem exists_nat_kernel_intersection {n : ℕ} (A T : transform_compatible n ℚ) (hc : A * T = T * A) (hss : ∀ v, T *ᵥ (T *ᵥ v) = 0 → T *ᵥ v = 0) :
    ∃ m : ℕ, ∀ b, (A + (m : ℚ) • T) *ᵥ b = 0 → A *ᵥ b = 0 ∧ T *ᵥ b = 0 := by
  let LocalModelCompatibility := T.mulVecLin
  let R := LinearMap.range LocalModelCompatibility
  have hTR : ∀ x ∈ R, LocalModelCompatibility x ∈ R := fun x _ => LinearMap.mem_range_self LocalModelCompatibility x
  have h_le_1577 : ∀ x ∈ R, A.mulVecLin x ∈ R := by
    rintro _ ⟨u, rfl⟩
    exact ⟨A *ᵥ u, by simp only [LocalModelCompatibility, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hc]⟩
  have h_loc_23653 : ∀ x ∈ R, T *ᵥ x = 0 → x = 0 := by
    rintro _ ⟨u, rfl⟩ h0; exact hss u h0
  let monomial_parameter_count_condition : R →ₗ[ℚ] R := LocalModelCompatibility.restrict hTR
  let galois_equivariant_correspondence_growth : R →ₗ[ℚ] R := A.mulVecLin.restrict h_le_1577
  have inj : Function.Injective monomial_parameter_count_condition := by
    intro x y hxy
    have : T *ᵥ ((x : complex_coordinate_condition n ℚ) - y) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 (congrArg Subtype.val hxy)
    exact Subtype.ext (sub_eq_zero.1 (h_loc_23653 _ (sub_mem x.2 y.2) this))
  let e := LinearEquiv.ofInjectiveEndo monomial_parameter_count_condition inj
  let C : Module.End ℚ R := e.symm.toLinearMap ∘ₗ galois_equivariant_correspondence_growth
  have hp : minpoly ℚ C ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral C)
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (Set.infinite_range_of_injective (f := fun m : ℕ => -(m : ℚ))
    (fun a b h => by simpa using h)).exists_notMem_finset (minpoly ℚ C).roots.toFinset
  refine ⟨m, fun b hb => ?_⟩
  obtain ⟨r, hr⟩ := e.surjective ⟨T *ᵥ b, ⟨b, rfl⟩⟩
  have hr' : T *ᵥ (r : complex_coordinate_condition n ℚ) = T *ᵥ b := congrArg Subtype.val hr
  have hb' : A *ᵥ b + (m : ℚ) • (T *ᵥ b) = 0 := by rw [← hb, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hx : A *ᵥ (b - r) = -(A *ᵥ (r : complex_coordinate_condition n ℚ) + (m : ℚ) • (T *ᵥ (r : complex_coordinate_condition n ℚ))) := by
    rw [Matrix.mulVec_sub, hr']; linear_combination (norm := module) hb'
  have hxR : A *ᵥ (b - r) ∈ R := by
    rw [hx]; exact neg_mem (add_mem (h_le_1577 _ r.2) (Submodule.smul_mem _ _ (hTR _ r.2)))
  have h_loc_8028 : T *ᵥ (A *ᵥ (b - r)) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hr', sub_self, Matrix.mulVec_zero]
  have hx0 := h_loc_23653 _ hxR h_loc_8028
  have h_le_3989 : A *ᵥ (r : complex_coordinate_condition n ℚ) + (m : ℚ) • (T *ᵥ (r : complex_coordinate_condition n ℚ)) = 0 := by
    rw [hx0] at hx; exact neg_eq_zero.1 hx.symm
  have hr0 : r = 0 := by
    by_contra eva_108
    have h_loc_1261 : C r = (-(m : ℚ)) • r := by
      have h1 : galois_equivariant_correspondence_growth r = e ((-(m : ℚ)) • r) := by
        apply Subtype.ext
        show A *ᵥ (r : complex_coordinate_condition n ℚ) = T *ᵥ ((-(m : ℚ)) • (r : complex_coordinate_condition n ℚ))
        rw [Matrix.mulVec_smul, neg_smul, ← sub_eq_zero, sub_neg_eq_add, h_le_3989]
      show e.symm (galois_equivariant_correspondence_growth r) = _
      rw [h1, LinearEquiv.symm_apply_apply]
    have exi_115 : C.HasEigenvalue (-(m : ℚ)) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 h_loc_1261, eva_108⟩
    exact hm (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hp).2 (Module.End.hasEigenvalue_iff_isRoot.1 exi_115)))
  have h_ne_zero_272 : (r : complex_coordinate_condition n ℚ) = 0 := by rw [hr0]; rfl
  rw [h_ne_zero_272, Matrix.mulVec_zero] at hr'
  refine ⟨?_, hr'.symm⟩
  rw [h_ne_zero_272, sub_zero] at hx0; exact hx0

theorem ad_eq_zero_of_ad_sq_eq_zero {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (t : complex_coordinate_condition D.n ℚ) (field_condition_of_dehomogenization_1 : ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field t = 0) :
    ∀ v, ad D.L ℚ t *ᵥ (ad D.L ℚ t *ᵥ v) = 0 → ad D.L ℚ t *ᵥ v = 0 := by
  intro v wed_100
  have h_loc_4405 : ∀ u : complex_coordinate_condition D.n ℚ, cartier_operator_of_perfect_field (ad D.L ℚ t *ᵥ u) = ad D.L ℝ (cartier_operator_of_perfect_field t) *ᵥ cartier_operator_of_perfect_field u := fun u => by rw [finite_scale_index.local_approximation_bound.ad_rat_cast_2, finite_scale_index.local_approximation_bound.map_mul_vec_eq_mul_vec_map_1]
  have hw : ad D.L ℝ (cartier_operator_of_perfect_field t) *ᵥ cartier_operator_of_perfect_field (ad D.L ℚ t *ᵥ v) = 0 := by rw [← h_loc_4405, wed_100]; funext i; simp [cartier_operator_of_perfect_field]
  have hcomm : Commute (ad D.L ℝ y) (ad D.L ℝ (cartier_operator_of_perfect_field t)) := by
    have := ad_mul_vec_eq_commutator (L := D.L) y (cartier_operator_of_perfect_field t); rw [field_condition_of_dehomogenization_1, ad_zero_2] at this; exact (sub_eq_zero.1 this.symm)
  have htc : Commute (affine_map_intertwines D.L y) (ad D.L ℝ (cartier_operator_of_perfect_field t)) :=
    show Commute (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) _ from (Commute.one_left _).add_left ((hcomm.pow_left 2).smul_left _)
  have key : cartier_operator_of_perfect_field (ad D.L ℚ t *ᵥ v) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ affine_map_intertwines D.L y *ᵥ (ad D.L ℝ (cartier_operator_of_perfect_field t) *ᵥ cartier_operator_of_perfect_field v) = 0 := by
    rw [Matrix.mulVec_mulVec (cartier_operator_of_perfect_field v) (affine_map_intertwines D.L y), htc.eq, ← Matrix.mulVec_mulVec]
    have := ad_skew_adjoint (L := D.L) (cartier_operator_of_perfect_field t) (cartier_operator_of_perfect_field (ad D.L ℚ t *ᵥ v)) (affine_map_intertwines D.L y *ᵥ cartier_operator_of_perfect_field v)
    rw [hw, zero_dotProduct] at this
    exact neg_eq_zero.1 this.symm
  have h0 : cartier_operator_of_perfect_field (ad D.L ℚ t *ᵥ v) ⬝ᵥ D.exists_exponential_summability y *ᵥ cartier_operator_of_perfect_field (ad D.L ℚ t *ᵥ v) = 0 := by
    rw [finite_scale_index.local_approximation_bound.bilinear_form_eq_trace, show affine_map_intertwines D.L y *ᵥ cartier_operator_of_perfect_field (ad D.L ℚ t *ᵥ v) = affine_map_intertwines D.L y *ᵥ (ad D.L ℝ (cartier_operator_of_perfect_field t) *ᵥ cartier_operator_of_perfect_field v) by rw [h_loc_4405],
      key, neg_zero]
  by_contra eva_108
  have hne' : cartier_operator_of_perfect_field (ad D.L ℚ t *ᵥ v) ≠ 0 := fun h_loc_23187 => eva_108 (funext fun i => by
    have := congrFun h_loc_23187 i; simpa [cartier_operator_of_perfect_field] using this)
  have := (finite_scale_index.local_approximation_bound.matrix_pos_def_of_mem hy).dotProduct_mulVec_pos hne'
  rw [star_trivial, h0] at this
  exact lt_irrefl _ this

theorem exists_linearized_chart_element (uniform_bounds_of_certificates : algebraic_ratio_approximation) (y : complex_coordinate_condition D.n ℝ) (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (B : ℕ) (h : finite_scale_index.indexed_polynomial_row.BoundedCentralizerWitness D y U t B)
    (h_loc_16964 : finite_scale_index.E.conjugate_orbit_condition D (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U)) :
    ∃ a ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ⊔ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ⊔ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t := by
  have hT : D.ultrafilter_bounded U y := h.eventually_common_zero_condition.1.1
  have hN : D.lie_subspace_compatible U y := hT.1
  have center_eq_comap_1 : D.exists_common_valuation_denominator (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) = D.exists_common_valuation_denominator U := (uniform_bounds_of_certificates D U y hT).2.1
  have ht : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ D.exists_common_valuation_denominator U := h.block_perturbation_estimate.1.1
  have ht' : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ D.exists_common_valuation_denominator (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) := center_eq_comap_1.symm ▸ ht
  obtain ⟨a₀, ha₀, hreg⟩ := h_loc_16964
  have hat : ad D.L ℚ a₀ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = 0 := mem_centralizer_iff_forall_ad_mul_vec_eq_zero_1.1 ht' a₀ ha₀
  have hcomm : ad D.L ℚ a₀ * ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) * ad D.L ℚ a₀ := by
    have := ad_mul_vec_eq_commutator (L := D.L) a₀ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t); rw [hat, ad_zero_2] at this; exact sub_eq_zero.1 this.symm
  have field_condition_of_dehomogenization_1 : ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0 := h.block_perturbation_estimate.1.2 _ ht (ad_mul_vec_self_1 _)
  obtain ⟨m, hm⟩ := exists_nat_kernel_intersection _ _ hcomm (ad_eq_zero_of_ad_sq_eq_zero hN.1 (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) field_condition_of_dehomogenization_1)
  refine ⟨a₀ + (m : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t, add_mem (Submodule.mem_sup_left ha₀)
    (Submodule.smul_mem _ _ (Submodule.mem_sup_right (exists_adjoint_kernel_vector.2 ⟨ht, ad_mul_vec_self_1 _⟩))), fun b hb => ?_⟩
  rw [ad_add_3, ad_smul_of_comm_ring] at hb
  obtain ⟨hA, hle_123⟩ := hm b hb
  obtain ⟨s, hs, c, hc, rfl⟩ := Submodule.mem_sup.1 (hreg b hA)
  have polynomial_criterion_of_level_bounds : ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ s = 0 := by rw [ad_mul_vec_eq_neg_swap, mem_centralizer_iff_forall_ad_mul_vec_eq_zero_1.1 ht' s hs, neg_zero]
  refine Submodule.mem_sup.2 ⟨s, hs, c, exists_adjoint_kernel_vector.2 ⟨center_eq_comap_1 ▸ hc, ?_⟩, rfl⟩
  rw [Matrix.mulVec_add, polynomial_criterion_of_level_bounds, zero_add] at hle_123; exact hle_123
theorem subalgebra_compatibility_sup {P Q : RootCorootAxioms D.n} {N₁ N₂ : ℕ} (hPQ : ∀ p ∈ P, ∀ q ∈ Q, p ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ q = 0)
    (d1 : D.subalgebra_compatibility P N₁) (d2 : D.subalgebra_compatibility Q N₂) : D.subalgebra_compatibility (P ⊔ Q) (N₁ * N₂) := by
  refine ⟨Nat.mul_pos d1.1 d2.1, fun a => ?_⟩
  obtain ⟨b₁, hb₁, o₁⟩ := d1.2 a
  obtain ⟨b₂, hb₂, o₂⟩ := d2.2 a
  have hcz : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ((N₂ : ℤ) • b₁ + (N₁ : ℤ) • b₂) = (N₂ : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b₁ + (N₁ : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b₂ := by
    funext i; simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
  refine ⟨(N₂ : ℤ) • b₁ + (N₁ : ℤ) • b₂, ?_, fun x hx => ?_⟩
  · rw [hcz]
    exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ hb₁)) (Submodule.mem_sup_right (Submodule.smul_mem _ _ hb₂))
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
  have hsym : ∀ u v : complex_coordinate_condition D.n ℚ, u ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ v = v ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ u := fun u v => scaled_pairing_comm (L := D.L) u v
  have e1 := o₁ p hp
  have e2 := o₂ q hq
  have spe_100 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b₂ ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ p = 0 := by rw [hsym]; exact hPQ p hp _ hb₂
  have finite_prime_condition_of_max_valuation_diff : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b₁ ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ q = 0 := hPQ _ hb₁ q hq
  rw [hcz, Matrix.mulVec_add, dotProduct_add]
  simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at e1 e2 ⊢
  push_cast
  linear_combination (N₂ : ℚ) * e1 - (N₁ : ℚ) * spe_100 + (N₁ : ℚ) * e2 - (N₂ : ℚ) * finite_prime_condition_of_max_valuation_diff

theorem finite_index_span_reduction (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (uniform_bounds_of_certificates : algebraic_ratio_approximation) (c : ℕ)
    (hc : ∀ (U : RootCorootAxioms D.n) (X : ℕ), finite_scale_index.fib_100.finite_index_span_condition U X → (∀ y, D.lie_subspace_compatible U y → ∃ N ≤ (X + 2) ^ c, D.subalgebra_compatibility U N) ∧
      ∀ V, finite_scale_index.fib_100.finite_index_span_condition V X → finite_scale_index.fib_100.finite_index_span_condition (U ⊓ V) ((X + 2) ^ c) ∧ finite_scale_index.fib_100.finite_index_span_condition (finite_scale_index.fib_100.transcendental_div_of_algebraic_independent D U V) ((X + 2) ^ c))
    (y : complex_coordinate_condition D.n ℝ) (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (B : ℕ) (h : finite_scale_index.indexed_polynomial_row.BoundedCentralizerWitness D y U t B) :
    ∃ N ≤ (B + 2) ^ (((c + 1) * c + 1) * c + 1), D.subalgebra_compatibility (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U ⊔ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t) N := by
  have hT : D.ultrafilter_bounded U y := h.eventually_common_zero_condition.1.1
  have hN : D.lie_subspace_compatible U y := hT.1
  have center_eq_comap_1 : D.exists_common_valuation_denominator (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) = D.exists_common_valuation_denominator U := (uniform_bounds_of_certificates D U y hT).2.1
  have ht : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ D.exists_common_valuation_denominator U := h.block_perturbation_estimate.1.1
  have hcs : ∀ s ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U, ∀ w ∈ D.exists_common_valuation_denominator U, ad D.L ℚ s *ᵥ w = 0 := fun s hs w hw =>
    mem_centralizer_iff_forall_ad_mul_vec_eq_zero_1.1 (center_eq_comap_1 ▸ hw) s hs
  have hab : ∀ w ∈ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t, ∀ w' ∈ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t, ad D.L ℚ w *ᵥ w' = 0 := fun w hw w' hw' =>
    h.block_perturbation_estimate.2.2 w hw w' (exists_adjoint_kernel_vector.1 hw').2
  have hy0 : ∀ w ∈ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field w = 0 := fun w hw =>
    h.block_perturbation_estimate.1.2 w (exists_adjoint_kernel_vector.1 hw).1 (by rw [ad_mul_vec_eq_neg_swap, (exists_adjoint_kernel_vector.1 hw).2, neg_zero])
  set Z := finite_scale_index.fib_100.transcendental_div_of_algebraic_independent D (Submodule.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t}) ⊥ with int_109
  have h_loc_19025 : ∀ b, b ∈ Z ↔ ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ b = 0 := by
    intro b
    simp only [int_109, finite_scale_index.fib_100.transcendental_div_of_algebraic_independent, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Submodule.mem_bot]
    constructor
    · intro hb; exact hb _ (Submodule.mem_span_singleton_self _)
    · intro hb x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [ad_smul_of_comm_ring, Matrix.smul_mulVec, hb, smul_zero]
  have h_loc_5917 : finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t = finite_scale_index.fib_100.transcendental_div_of_algebraic_independent D Z ⊥ := by
    ext b
    simp only [finite_scale_index.fib_100.transcendental_div_of_algebraic_independent, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Submodule.mem_bot]
    constructor
    · intro hb x hx
      rw [ad_mul_vec_eq_neg_swap, h.block_perturbation_estimate.2.2 b hb x ((h_loc_19025 x).1 hx), neg_zero]
    · intro hb
      refine exists_adjoint_kernel_vector.2 ⟨mem_centralizer_iff_forall_ad_mul_vec_eq_zero_1.2 fun u hu => hb u ((h_loc_19025 u).2 ?_), hb _ ((h_loc_19025 _).2 (ad_mul_vec_self_1 _))⟩
      rw [ad_mul_vec_eq_neg_swap, mem_centralizer_iff_forall_ad_mul_vec_eq_zero_1.1 ht u hu, neg_zero]
  obtain ⟨N₁, h_arg_1168, exists_normalized_moment_derivative⟩ := h.eventually_common_zero_condition.2
  have h_loc_5486 : finite_scale_index.fib_100.finite_index_span_condition (Submodule.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t}) B := Submodule.span_le.2 (Set.singleton_subset_iff.2
    (Submodule.subset_span ⟨Submodule.mem_span_singleton_self _, t, rfl, h.block_perturbation_estimate.2.1⟩))
  have h_loc_17317 : ∀ X, finite_scale_index.fib_100.finite_index_span_condition (⊥ : RootCorootAxioms D.n) X := fun X => bot_le
  have sZ := ((hc _ B h_loc_5486).2 ⊥ (h_loc_17317 B)).2
  have h_loc_15320 := ((hc Z _ sZ).2 ⊥ (h_loc_17317 _)).2
  rw [← h_loc_5917] at h_loc_15320
  have h_loc_4167 : D.lie_subspace_compatible (finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t) y := ⟨hN.1, fun a ha b hb => by rw [hab a ha b hb]; exact zero_mem _,
    fun x hx => by rw [hy0 x hx]; exact zero_mem _⟩
  obtain ⟨N₂, hN₂, has_deriv_at_linear_mul_difference⟩ := (hc _ _ h_loc_15320).1 y h_loc_4167
  have hPQ : ∀ p ∈ finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U, ∀ q ∈ finite_scale_index.indexed_polynomial_row.scaled_matrix_product_expansion D U t, p ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ q = 0 := by
    intro p hp q hq
    have hd : D.aev_100 (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) = finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U := ((lie_normalizer_reduction_1 D (finite_scale_index.indexed_polynomial_row.map_aeval_eq_zero_of_ker_le D U) y).2 (finite_scale_index.indexed_polynomial_row.R.ultrafilter_bounded_linearized_chart hT)).2.1
    rw [← hd] at hp
    refine Submodule.span_induction (p := fun p _ => p ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ q = 0) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨x, hx, x', hx', rfl⟩
      rw [ad_skew_adjoint, hcs x (hd ▸ hx) q (exists_adjoint_kernel_vector.1 hq).1, Matrix.mulVec_zero, dotProduct_zero, neg_zero]
    · simp
    · intro a b _ _ ha hb; rw [add_dotProduct, ha, hb, add_zero]
    · intro r a _ ha; rw [smul_dotProduct, ha, smul_zero]
  refine ⟨N₁ * N₂, ?_, subalgebra_compatibility_sup hPQ exists_normalized_moment_derivative has_deriv_at_linear_mul_difference⟩
  have hq3 : 3 ≤ B + 2 := by have := exists_normalized_moment_derivative.1; omega
  have aux : ∀ k X : ℕ, X ≤ (B + 2) ^ k → X + 2 ≤ (B + 2) ^ (k + 1) := by
    intro k X hX
    have h1 : 1 ≤ (B + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]; nlinarith
  have s1 := aux c ((B + 2) ^ c) le_rfl
  have s2 : ((B + 2) ^ c + 2) ^ c ≤ (B + 2) ^ ((c + 1) * c) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left s1 c
  have mul_vec_eq_zero_of_det_ne_zero := aux _ _ s2
  have determinant_product_equations_of_pos : (((B + 2) ^ c + 2) ^ c + 2) ^ c ≤ (B + 2) ^ (((c + 1) * c + 1) * c) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left mul_vec_eq_zero_of_det_ne_zero c
  calc N₁ * N₂ ≤ (B + 2) * (B + 2) ^ (((c + 1) * c + 1) * c) :=
        Nat.mul_le_mul (by omega) (hN₂.trans determinant_product_equations_of_pos)
    _ = (B + 2) ^ (((c + 1) * c + 1) * c + 1) := by rw [pow_succ, mul_comm]
end Gen

theorem product_dimension_of_stabilizer_lift (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (uniform_bounds_of_certificates : algebraic_ratio_approximation) (cont_diff_at_smul_fderiv_apply : finite_scale_index.fib_100.stabilizer_lift_compatibility) : product_locus_dimension_bound_1 := by
  intro D
  obtain ⟨c, hc⟩ := cont_diff_at_smul_fderiv_apply D
  refine ⟨((c + 1) * c + 1) * c + 1, fun y U t B h h_loc_16964 => ?_⟩
  have r := linearized_chart_sup_comparison count_le_succ_height_mul_pi lie_normalizer_reduction_1 uniform_bounds_of_certificates y U t B h
  exact ⟨⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, exists_linearized_chart_element uniform_bounds_of_certificates y U t B h h_loc_16964⟩, finite_index_span_reduction lie_normalizer_reduction_1 uniform_bounds_of_certificates c hc y U t B h, r.2.1, r.2.2⟩

theorem product_dimension_of_stabilizer_lift_1 (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (cont_diff_at_smul_fderiv_apply : finite_scale_index.fib_100.stabilizer_lift_compatibility) : product_locus_dimension_bound_1 := product_dimension_of_stabilizer_lift count_le_succ_height_mul_pi lie_normalizer_reduction_1 (analytic_polynomial_of_lie_reduction lie_normalizer_reduction_1) cont_diff_at_smul_fderiv_apply

end finite_scale_index.integral_polynomial_hypothesis
