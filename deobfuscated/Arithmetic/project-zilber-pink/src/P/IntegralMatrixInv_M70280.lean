import P.ExistsCommonValuationDenominator_M37873
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem integral_matrix_mem_symplectic_group (R : Type) [Field R] (γ : GermExpressionBound g) : integral_matrix_over_ring R γ ∈ symplecticGroup (Fin g) R := by
  have h := congrArg (fun x : upper_half_plane_relation g ℤ => x.map (Int.castRingHom R)) (SymplecticGroup.mem_iff.1 γ.2)
  simp only [Matrix.map_mul, map_J] at h
  exact SymplecticGroup.mem_iff.2 h
theorem integral_matrix_inv (R : Type) [Field R] (γ : GermExpressionBound g) : (integral_matrix_over_ring R γ)⁻¹ = integral_matrix_over_ring R γ⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [← integral_matrix_mul, mul_inv_cancel, integral_matrix_one])

theorem intermediate_field_valuation_condition_44 : intermediate_valuation_of_extension_and_descent := by
  intro m1 dot_product_singleton_words _ dg g r Γ _ π b c B L A a ha ⟨s₀, t₀, hei_103, h_ne_143⟩ x hx S hS
  classical
  let W := ℚ × ↥(matrix_subspace_2 g ℚ) × is_projective_tensor_power g r ℚ × IteratedIdealBounds r ℚ
  let Y : W →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ := assemble_block_linear_map m1 ℚ ∘ₗ LinearMap.id.prodMap ((matrix_subspace_2 g ℚ).subtype.prodMap LinearMap.id)
  have hY : ∀ w : W, Y w = bounded_aeval_of_common_denominator w.1 w.2.1.1 w.2.2.1 w.2.2.2 := fun _ => rfl
  obtain ⟨n, ⟨β⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) ℚ W) := ⟨_, ⟨Module.finBasis ℚ W⟩⟩
  obtain ⟨G, hG⟩ : ∃ G : Γ → upper_half_plane_relation (g + r) ℚ, ∀ γ, G γ = rel_index_bound_and_finite_cover (integral_matrix_over_ring ℚ (π γ)) (b γ) (c γ) := ⟨_, fun _ => rfl⟩
  have hc : ∀ γ (w : W), G γ * Y w * (G γ)⁻¹ - Y w = bounded_aeval_of_common_denominator 0 (period_relation_action ℚ (π γ) w.2.1.1 - w.2.1.1)
      (integral_matrix_over_ring ℚ (π γ) * w.2.2.1 - w.2.2.1 + (w.1 • b γ - period_relation_action ℚ (π γ) w.2.1.1 * b γ))
      (bilinear_operation_bound (b γ) (integral_matrix_over_ring ℚ (π γ) * w.2.2.1) - (2 : ℚ)⁻¹ • bilinear_operation_bound (b γ) (period_relation_action ℚ (π γ) w.2.1.1 * b γ) + (2 * w.1) • c γ) := by
    intro γ w
    obtain ⟨shifted_commutator_sandwich_eq_zero, -, mul_106⟩ := (dot_product_singleton_words g r).1 ℚ
    have u := SymplecticGroup.symplectic_det ((shifted_commutator_sandwich_eq_zero _).2 ⟨_, integral_matrix_mem_symplectic_group ℚ (π γ), b γ, c γ, A.automorphy_factor_action.auxiliary_polynomial_substitution_1 γ, hG γ⟩).1
    rw [hY, hG, (mul_106 _ (integral_matrix_mem_symplectic_group ℚ (π γ)) (b γ) (c γ)).2.2 _ _ _ _ w.2.1.2, ← hG, Matrix.mul_nonsing_inv_cancel_right _ _ u,
      has_complexity_bound_subring m1, integral_matrix_inv, sub_self]
    congr 1 <;> rw [period_relation_action] <;> abel
  have key : (fun k => bounded_aeval_of_common_denominator 0 a x S * Y (β k) - Y (β k) * bounded_aeval_of_common_denominator 0 a x S) ∈
      Submodule.span ℚ (Set.range fun γ k => G γ * Y (β k) * (G γ)⁻¹ - Y (β k)) := by
    refine mem_submodule_of_annihilator_vanishes _ _ fun φ hφ => ?_
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin n → (ℚ × upper_half_plane_relation g ℚ × is_projective_tensor_power g r ℚ × IteratedIdealBounds r ℚ) →ₗ[ℚ] ℚ,
        ∀ F : Fin n → ℚ × upper_half_plane_relation g ℚ × is_projective_tensor_power g r ℚ × IteratedIdealBounds r ℚ, φ (fun k => assemble_block_linear_map m1 ℚ (F k)) = ∑ k, ψ k (F k) :=
      ⟨fun k => φ ∘ₗ LinearMap.single ℚ (fun _ => upper_half_plane_relation (g + r) ℚ) k ∘ₗ assemble_block_linear_map m1 ℚ, fun F => by
        rw [← Finset.univ_sum_single (fun k => assemble_block_linear_map m1 ℚ (F k)), map_sum]; rfl⟩
    obtain ⟨psi_cast_add, psi_middle_block, psi_right_coordinate, hψ'⟩ : ∃ (psi_cast_add : Fin n → upper_half_plane_relation g ℚ →ₗ[ℚ] ℚ) (psi_middle_block : Fin n → is_projective_tensor_power g r ℚ →ₗ[ℚ] ℚ)
        (psi_right_coordinate : Fin n → IteratedIdealBounds r ℚ →ₗ[ℚ] ℚ), ∀ (a' : Fin n → upper_half_plane_relation g ℚ) (v' : Fin n → is_projective_tensor_power g r ℚ) (S' : Fin n → IteratedIdealBounds r ℚ),
        φ (fun k => bounded_aeval_of_common_denominator 0 (a' k) (v' k) (S' k)) = ∑ k, (psi_cast_add k (a' k) + psi_middle_block k (v' k) + psi_right_coordinate k (S' k)) :=
      ⟨fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _,
        fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _,
        fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _, fun a' v' S' =>
        (hψ fun k => (0, a' k, v' k, S' k)).trans (Finset.sum_congr rfl fun k _ => by
          simp only [LinearMap.comp_apply, ← map_add, LinearMap.inr_apply, LinearMap.inl_apply, Prod.mk_add_mk,
            add_zero, zero_add])⟩
    have valuation_test_element : ∀ z : upper_half_plane_relation g ℚ, ChainMatrixConditions π fun γ => period_relation_action ℚ (π γ) z := fun z =>
      (chain_matrix_representation.mul (chain_matrix_const z)).mul fun i j => deriv_variable_eq_neg_sum (inv_comp_mem_coefficient_space (chain_matrix_representation i j)) fun γ => by simp only [map_inv]
    have hd := dg g r Γ π b c B L A (fun _ => ∑ k, (2 * (β k).1) • psi_right_coordinate k)
      (fun γ => ∑ k, (-(2 : ℚ)⁻¹) • ((tensor_power_pairing ℚ).compr₂ (psi_right_coordinate k)).compl₂
        (mulLeftLinearMap (Fin r) ℚ (period_relation_action ℚ (π γ) (β k).2.1.1)))
      (fun γ => ∑ k, ((β k).1 • psi_middle_block k - psi_middle_block k ∘ₗ mulLeftLinearMap (Fin r) ℚ (period_relation_action ℚ (π γ) (β k).2.1.1) +
        psi_right_coordinate k ∘ₗ (tensor_power_pairing ℚ).flip (integral_matrix_over_ring ℚ (π γ) * (β k).2.2.1)))
      (fun γ => ∑ k, (psi_cast_add k (period_relation_action ℚ (π γ) (β k).2.1.1 - (β k).2.1.1) + psi_middle_block k (integral_matrix_over_ring ℚ (π γ) * (β k).2.2.1 - (β k).2.2.1)))
      (fun _ => constant_mem_expansion _)
      (fun y z => deriv_variable_eq_neg_sum (pointwise_sum_mem fun k => coeff_expansion_mul_mem (constant_mem_expansion (-(2 : ℚ)⁻¹))
        (((valuation_test_element (β k).2.1.1).mul (chain_matrix_const z)).polynomial_expression_bound_map_of_monomials (psi_right_coordinate k ∘ₗ tensor_power_pairing ℚ y))) fun γ => by
          rw [LinearMap.sum_apply, LinearMap.sum_apply]; rfl)
      (fun y => deriv_variable_eq_neg_sum (pointwise_sum_mem fun k => add_mem_coefficient_space (expansion_mem_sub (constant_mem_expansion ((β k).1 * psi_middle_block k y))
        (((valuation_test_element (β k).2.1.1).mul (chain_matrix_const y)).polynomial_expression_bound_map_of_monomials (psi_middle_block k)))
        ((chain_matrix_representation.mul (chain_matrix_const (β k).2.2.1)).polynomial_expression_bound_map_of_monomials (psi_right_coordinate k ∘ₗ tensor_power_pairing ℚ y))) fun γ => by rw [LinearMap.sum_apply]; rfl)
      (pointwise_sum_mem fun k => add_mem_coefficient_space (ChainMatrixConditions.polynomial_expression_bound_map_of_monomials (fun i j => expansion_mem_sub (valuation_test_element (β k).2.1.1 i j) (constant_mem_expansion _)) (psi_cast_add k))
        (ChainMatrixConditions.polynomial_expression_bound_map_of_monomials (fun i j => expansion_mem_sub ((chain_matrix_representation.mul (chain_matrix_const (β k).2.2.1)) i j) (constant_mem_expansion _)) (psi_middle_block k)))
      (fun γ => by
        have h1 := hφ _ (Submodule.subset_span ⟨γ, rfl⟩)
        simp only [hc] at h1
        rw [hψ'] at h1
        rw [← h1]
        simp only [LinearMap.sum_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.compr₂_apply, LinearMap.flip_apply, tensor_power_pairing_eq,
          mulLeftLinearMap_apply, smul_eq_mul]
        ring)
    have e1 := (hd 1).1 S hS
    have e2 := ((hd 1).2.1 x hx).2
    have spe_100 : ∑ k, (psi_cast_add k (a * (β k).2.1.1 - (β k).2.1.1 * a) + psi_middle_block k (a * (β k).2.2.1)) = 0 := by
      have h1 : ∀ v : is_projective_tensor_power g r ℚ, a * v = ∑ γ ∈ s₀, t₀ γ • (integral_matrix_over_ring ℚ (π γ) * v - v) := fun v => by
        conv_lhs => rw [hei_103]
        simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
      simp only [h_ne_143, h1, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun γ _ => by rw [← Finset.smul_sum, (hd γ).2.2, smul_zero]
    have finite_prime_condition_of_max_valuation_diff := fun k => block_matrix_commutator m1 (c := 0) (v := x) (S := S) (c' := (β k).1) (a' := (β k).2.1.1) (v' := (β k).2.2.1)
      (S' := (β k).2.2.2) ha (β k).2.1.2
    simp only [hY, finite_prime_condition_of_max_valuation_diff]
    rw [hψ', ← add_zero (0 : ℚ), ← add_zero (0 + 0 : ℚ)]
    refine Eq.trans ?_ (congrArg₂ _ (congrArg₂ _ e1 e2) spe_100)
    simp only [LinearMap.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, tensor_power_pairing_eq, mulLeftLinearMap_apply, smul_eq_mul, map_one, period_relation_action,
      inv_one, integral_matrix_one, Matrix.one_mul, Matrix.mul_one]
    ring
  obtain ⟨t, ht⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 key
  refine ⟨t.support, t, fun Z ⟨int_109, c₀, hc₀⟩ => ?_⟩
  obtain ⟨a', v', S', h1, -, rfl⟩ := ((m1 g r).2.1 ℚ Z (-c₀)).1 ⟨int_109, by simpa only [neg_neg] using hc₀⟩
  have hD : (LinearMap.mulLeft ℚ (bounded_aeval_of_common_denominator 0 a x S) - LinearMap.mulRight ℚ (bounded_aeval_of_common_denominator 0 a x S)) ∘ₗ Y =
      ∑ γ ∈ t.support, t γ • (LinearMap.mulRight ℚ (G γ)⁻¹ ∘ₗ LinearMap.mulLeft ℚ (G γ) - LinearMap.id) ∘ₗ Y :=
    β.ext fun k => by
      have h2 := congrFun ht k
      rw [Finsupp.sum, Finset.sum_apply] at h2
      rw [LinearMap.sum_apply]
      exact h2.symm
  have h3 := LinearMap.congr_fun hD (-c₀, ⟨a', h1⟩, v', S')
  rw [LinearMap.sum_apply] at h3
  simp only [← hG]
  exact h3

open scoped MatrixOrder ComplexOrder in
theorem matrix_submodule_differentiability : analytic_variation_condition := by
  intro l1 count_le_succ_height_mul_pi g r 𝔫 τ N x hn hN
  obtain ⟨hcc, -, hQ, dif_105, -⟩ := (l1 g).1 τ hn.1
  obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  have ht : ∀ z : upper_half_plane_relation g ℝ, (exists_nonzero_twisted_power_sum z)ᴴ = exists_nonzero_twisted_power_sum zᵀ := fun z => by ext i j; simp [exists_nonzero_twisted_power_sum]
  have hQ' : exists_nonzero_twisted_power_sum (finite_type_of_open_fiber_point τ) = (exists_nonzero_twisted_power_sum P)ᴴ * exists_nonzero_twisted_power_sum P := by rw [ht, ← real_matrix_map_mul, hP]; rfl
  have h_loc_20176 : ∀ z : is_projective_tensor_power g r ℂ, (zᴴ * (exists_nonzero_twisted_power_sum (finite_type_of_open_fiber_point τ) * z)).trace = 0 → z = 0 := fun z hz => by
    rw [hQ', Matrix.mul_assoc, ← Matrix.mul_assoc zᴴ, ← conjTranspose_mul, trace_conjTranspose_mul_self_eq_zero_iff] at hz
    have h1 : exists_nonzero_twisted_power_sum (finite_type_of_open_fiber_point τ)⁻¹ * exists_nonzero_twisted_power_sum (finite_type_of_open_fiber_point τ) = 1 := by
      rw [← real_matrix_map_mul, Matrix.nonsing_inv_mul _ (by rw [dif_105]; exact isUnit_one)]
      exact Matrix.map_one _ ofReal_zero ofReal_one
    rw [← Matrix.one_mul z, ← h1, hQ', Matrix.mul_assoc, Matrix.mul_assoc, hz, Matrix.mul_zero, Matrix.mul_zero]
  have hadj : ∀ a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, ∃ a' ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, aᴴ * exists_nonzero_twisted_power_sum (finite_type_of_open_fiber_point τ) = exists_nonzero_twisted_power_sum (finite_type_of_open_fiber_point τ) * a' := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨A, hA, rfl⟩ := hz
      refine ⟨_, twisted_power_sum_mem_submodule ((count_le_succ_height_mul_pi g 𝔫 τ hn).1 _ (rat_matrix_mem_extension_iff (U := 𝔫.toSubmodule) hA)), ?_⟩
      have commuting_matrix_polynomial_relation := eq_neg_of_add_eq_zero_left (finite_span_of_bounded_images (Rat.castHom ℝ).toAddMonoidHom (hn.2.1 A hA))
      change (A.map (Rat.cast : ℚ → ℝ))ᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * A.map (Rat.cast : ℚ → ℝ)) at commuting_matrix_polynomial_relation
      rw [is_admissible_matrix.toC, ← rational_matrix_fixed, ht, ← real_matrix_map_mul, ← real_matrix_map_mul, finite_type_of_open_fiber_point, Matrix.mul_neg, ← Matrix.mul_assoc, commuting_matrix_polynomial_relation, Matrix.neg_mul,
        Matrix.neg_mul, neg_neg, Matrix.mul_assoc (complex_of_rooted_direction_system τ), Matrix.mul_assoc _ (complex_of_rooted_direction_system τ), ← Matrix.mul_assoc (complex_of_rooted_direction_system τ) (complex_of_rooted_direction_system τ),
        hcc, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨y', h1, h2⟩ := hy
      obtain ⟨z', h3, h4⟩ := hz
      exact ⟨_, add_mem h1 h3, by rw [conjTranspose_add, Matrix.add_mul, h2, h4, Matrix.mul_add]⟩
    | smul t y _ hy =>
      obtain ⟨y', h1, h2⟩ := hy
      exact ⟨star t • y', Submodule.smul_mem _ _ h1, by rw [conjTranspose_smul, Matrix.smul_mul, h2, Matrix.mul_smul]⟩
  let β : LinearMap.BilinForm ℝ (is_projective_tensor_power g r ℂ) := LinearMap.mk₂ ℝ (fun u w => (wᴴ * (exists_nonzero_twisted_power_sum (finite_type_of_open_fiber_point τ) * u)).trace.re)
    (fun _ _ _ => by simp only [Matrix.mul_add, trace_add, add_re])
    (fun _ _ _ => by simp only [Matrix.mul_smul, trace_smul, smul_re])
    (fun _ _ _ => by simp only [conjTranspose_add, Matrix.add_mul, trace_add, add_re])
    (fun _ _ _ => by simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, trace_smul, smul_re])
  have hβ : ∀ u w, β u w = (wᴴ * (exists_nonzero_twisted_power_sum (finite_type_of_open_fiber_point τ) * u)).trace.re := fun _ _ => rfl
  have hrefl : β.IsRefl := fun u w h => by
    rw [hβ] at h ⊢
    rw [← h, ← conj_re, ← star_def, ← trace_conjTranspose, hQ']
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h_loc_2977 : ∀ y ∈ β.orthogonal (N.restrictScalars ℝ), ∀ z ∈ N, (yᴴ * (exists_nonzero_twisted_power_sum (finite_type_of_open_fiber_point τ) * z)).trace = 0 := by
    intro y hy z hz
    have h1 : β z y = 0 := hy z hz
    have h2 : β (I • z) y = 0 := hy _ (N.smul_mem I hz)
    rw [hβ, Matrix.mul_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, I_mul_re, neg_eq_zero] at h2
    exact Complex.ext h1 h2
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (W := N.restrictScalars ℝ) hrefl).2
    (Submodule.disjoint_def.2 fun z h1 h2 => h_loc_20176 z (h_loc_2977 z h2 z h1))
  obtain ⟨n, hn', y, hy, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := x)))
  refine ⟨y, by rwa [add_sub_cancel_right], fun a ha => h_loc_20176 _ ?_⟩
  obtain ⟨a', h1, h2⟩ := hadj a ha
  have h3 : a * y ∈ N := by
    have := N.sub_mem (hN a ha).1 ((hN a ha).2 n hn')
    rwa [Matrix.mul_add, add_sub_cancel_left] at this
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ, h2, Matrix.mul_assoc]
  exact h_loc_2977 y hy _ ((hN a' h1).2 _ h3)

theorem exists_linear_projection (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) {𝔫 : Lie g} {τ : WittCoordinateLift g} (hn : SiegelGeometry.lie_subspace_compatible 𝔫 τ) :
    (∀ Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, (∀ Z ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, (Z * Y).trace = 0) → Y = 0) ∧ ∃ p : upper_half_plane_relation g ℂ →ₗ[ℂ] upper_half_plane_relation g ℂ,
      ∀ Y, p Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫 ∧ ∀ Z ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, (Z * (Y - p Y)).trace = 0 := by
  have h1 : ∀ Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, (∀ Z ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, (Z * Y).trace = 0) → Y = 0 := fun Y hY h =>
    (Submodule.mem_bot ℂ).1 (mem_of_rational_projections ⊥ Y fun l => by
      have h2 := (count_le_succ_height_mul_pi g 𝔫 τ hn).2.1 _ (rat_matrix_mem_extension_iff (U := 𝔫.toSubmodule) (mul_vec_mem_of_span hY l)) fun Z int_109 =>
        extended_matrix_subspace_le (U := 𝔫.toSubmodule) (LinearMap.ker (Matrix.traceLinearMap _ ℝ ℝ ∘ₗ
          LinearMap.mulLeft ℝ ((Y.map l).map Rat.cast))) (fun A hA => by
            change ((Y.map l).map (Rat.cast : ℚ → ℝ) * A.map (Rat.cast : ℚ → ℝ)).trace = 0
            have h3 : (Y.map l * A).trace = 0 := by
              rw [trace_mul_comm, ← map_rational_matrix_mul_3, ← AddMonoidHom.map_trace l]
              exact (congrArg l (h _ (complexification_mem_span hA))).trans (map_zero l)
            rw [← rat_cast_matrix_mul]
            exact (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm.trans (by rw [h3, map_zero])) int_109
      rw [← rational_matrix_fixed, h2]
      exact (Submodule.mem_bot ℂ).2 (Matrix.map_zero _ ofReal_zero))
  let β : LinearMap.BilinForm ℂ (upper_half_plane_relation g ℂ) := (LinearMap.mul ℂ (upper_half_plane_relation g ℂ)).compr₂ (Matrix.traceLinearMap _ ℂ ℂ)
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := β) (W := is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫)
    fun u w h => (trace_mul_comm w u).trans h).2 (Submodule.disjoint_def.2 fun z h2 h3 => h1 z h2 h3)
  refine ⟨h1, (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫).projection _ hc, fun Y => ⟨Submodule.projection_apply_mem hc Y, ?_⟩⟩
  refine (Submodule.projection_apply_eq_zero_iff hc).1 ?_
  rw [map_sub, Submodule.projection_apply_of_mem_left hc (Submodule.projection_apply_mem hc Y), sub_self]

theorem commute_of_centralizer {𝔫 : Lie g} {a : upper_half_plane_relation g ℂ}
    (h : ∀ z : upper_half_plane_relation g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * is_admissible_matrix.toC z = is_admissible_matrix.toC z * a) (z : upper_half_plane_relation g ℂ)
    (hz : ∀ b ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, z * b = b * z) : a * z = z * a :=
  mem_matrix_centralizer_iff.1 (mem_of_rational_projections (exists_common_valuation_denominator a) z fun l => mem_matrix_centralizer_iff.2 (h _ fun b hb => by
    rw [← map_mul_rat_cast_matrix, ← map_rational_matrix_mul_3]
    exact congrArg (fun x : upper_half_plane_relation g ℂ => x.map l) (hz _ (complexification_mem_span hb))))

theorem matrix_submodule_continuity_1 : analytic_section_condition := by
  intro _ count_le_succ_height_mul_pi g 𝔫 τ a hn ha h1 h2
  obtain ⟨nd, p, hp⟩ := exists_linear_projection count_le_succ_height_mul_pi hn
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := hp a
  generalize p a = n at shifted_commutator_sandwich_eq_zero mul_106
  have s1 : PlaceSpecialization (a - n) := (matrix_subspace_2 g ℂ).sub_mem ha (place_specialization_of_lie_mem hn.2.1 shifted_commutator_sandwich_eq_zero)
  have c1 : ∀ b ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, (a - n) * b = b * (a - n) := fun b hb => by
    refine sub_eq_zero.1 (nd _ ?_ fun Z int_109 => ?_)
    · convert (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫).sub_mem (h2 b hb) (commutator_mem_scalar_extension shifted_commutator_sandwich_eq_zero hb) using 1
      noncomm_ring
    · rw [← mul_106 _ (commutator_mem_scalar_extension hb int_109)]
      generalize a - n = ζ
      simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_assoc]
      rw [trace_mul_comm b, Matrix.mul_assoc]
  have c2 : ∀ z : upper_half_plane_relation g ℂ, (∀ b ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, z * b = b * z) → (a - n) * z = z * (a - n) := fun z hz => by
    rw [Matrix.sub_mul, Matrix.mul_sub, commute_of_centralizer h1 z hz, hz n shifted_commutator_sandwich_eq_zero]
  refine ⟨a - n, by rwa [sub_sub_cancel], s1, ?_, c1, c2, fun y hy => ?_⟩
  · obtain ⟨A, hA, hA'⟩ := (count_le_succ_height_mul_pi g 𝔫 τ hn).2.2.2.2.1
    have h3 := c2 (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ - A)) fun b hb => mem_matrix_centralizer_iff.1 (linear_map_mem_of_span (exists_common_valuation_denominator _) (fun B hB => mem_matrix_centralizer_iff.2 (by
      rw [is_admissible_matrix.toC, ← rational_matrix_fixed, ← real_matrix_map_mul, ← real_matrix_map_mul, (hA' _ (rat_matrix_mem_extension_iff (U := 𝔫.toSubmodule) hB)).1])) hb)
    rw [matrix_transform_sub, Matrix.mul_sub (a - n), Matrix.sub_mul _ _ (a - n), c1 _ (twisted_power_sum_mem_submodule hA)] at h3
    exact sub_left_injective h3
  · have e : ∀ b : upper_half_plane_relation g ℂ, PlaceSpecialization b → b * (vecMulVec y y * J (Fin g) ℂ) - vecMulVec y y * J (Fin g) ℂ * b =
        (vecMulVec (b *ᵥ y) y + vecMulVec y (b *ᵥ y)) * J (Fin g) ℂ := fun b hb => by
      rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right hb, Matrix.mul_neg, sub_neg_eq_add, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, mul_vecMulVec, vecMulVec_mul y y bᵀ, vecMul_transpose, Matrix.add_mul]
    have h3 := c2 (vecMulVec y y * J (Fin g) ℂ) fun b hb => (sub_eq_zero.1 (by
      rw [e b (place_specialization_of_lie_mem hn.2.1 hb), hy b hb]; simp)).symm
    rw [← sub_eq_zero, e _ s1] at h3
    have h4 := congrArg (fun X : upper_half_plane_relation g ℂ => X * J (Fin g) ℂ) h3
    simp only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, Matrix.zero_mul, neg_eq_zero] at h4
    by_cases h0 : y = 0
    · rw [h0, mulVec_zero]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
    generalize (a - n) *ᵥ y = u at h4
    have h5 : ∀ i, u i * y j + y i * u j = 0 := fun i => congrFun (congrFun h4 i) j
    have abv_100 : u j = 0 := (mul_eq_zero.1 (show u j * y j = 0 by linear_combination h5 j / 2)).resolve_right hj
    ext i
    exact (mul_eq_zero.1 (show u i * y j = 0 by linear_combination h5 i - y i * abv_100)).resolve_right hj

end is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
