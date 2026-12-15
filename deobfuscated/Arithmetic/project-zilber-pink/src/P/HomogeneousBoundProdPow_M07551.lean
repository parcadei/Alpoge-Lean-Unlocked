import P.SquareCornerBounds_M28939

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate
open SiegelGeometry is_admissible_matrix PolynomialMatrix_4
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem EncodingSizeBounds.mono {g r M R R' : ℕ} {𝔲 : Sub r} {D : dist_le_of_observable_family_close g r M 𝔲} (h : EncodingSizeBounds D R) (l : R ≤ R') : EncodingSizeBounds D R' :=
  ⟨⟨h.1.1.trans l, h.1.2.trans l⟩, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, h.2.2.2.trans (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩
theorem homogeneous_bound_prod_pow {g r N N' : ℕ} {𝔥 : Lie (g + r)} (h : PolynomialExpressionBound 𝔥 N) (l : N ≤ N') : PolynomialExpressionBound 𝔥 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩

def valuative_field_condition_2 : Prop := ∀ g M, Ari_100 9 g M → ContainsSpecialLinear_1 M ∧ Ari_100 7 g M ∧ ∀ r 𝔲 (D : dist_le_of_observable_family_close g r M 𝔲),
  F.Spec (theta_coordinate_value_pow_four_transform g r) D.θ D.is_subalgebra_orbit_image D.map_aeval_eq_zero_of_ker_le D.BoundedCoefficientFamily (dou_100 M) ∧ ∀ R, rep_top_eq_smul g r M R → D.BoundedCoefficientFamily (theta_coordinate_value_pow_four_transform g r) (E 9 R)

theorem polynomial_height_of_field_condition (matrix_coordinate_polynomial_of_nondegenerate : matrix_coordinate_polynomial) (exists_nonzero_specialization_factor : valuative_field_condition_2) (pt : uniform_polynomial_growth_condition) (dg : orbit_image_count_and_theta_bound) (all : square_corner_polynomial_condition) : square_corner_polynomial_hypothesis_1 := by
  intro g M lv r 𝔲 D R exists_common_period_mod_ideal
  obtain ⟨bM, base_le_threshold, s⟩ := exists_nonzero_specialization_factor g M lv
  have h_loc_15100 : ContainsSpecialLinear_1 R := (bM.E 95).mono exists_common_period_mod_ideal.1.1
  have local_congruence_of_intertwining : ∀ S N N', N ≤ N' → D.BoundedCoefficientFamily S N → D.BoundedCoefficientFamily S N' := fun S N N' l ⟨𝔥, T, a, b, c⟩ => ⟨𝔥, T, a, homogeneous_bound_prod_pow b l, c⟩
  have p := pt g M lv r 𝔲 D _ (exists_common_period_mod_ideal.mono (le_expansion 1 R))
  beta_reduce at p
  rw [exp_iterate_add] at p
  have l : ∀ {k}, k ≤ 30 → E k R ≤ E (600 * ((g + r) ^ 2 + 2) + 1) R := fun h => exp_bound_mono (by omega) R
  have h := all _ _ _ _ _ _ _ _ _ R _ D.model (s r 𝔲 D).1 h_loc_15100 (by simpa using exists_common_period_mod_ideal.2.1) (le_expansion _ R)
    (local_congruence_of_intertwining _ _ _ (l (by norm_num)) ((s r 𝔲 D).2 R exists_common_period_mod_ideal.1))
    (fun S ⟨𝔥, T, a, _, c⟩ => let ⟨N, b⟩ := (matrix_coordinate_polynomial_of_nondegenerate g r).1 𝔥; ⟨N, 𝔥, T, a, b, c⟩) local_congruence_of_intertwining (fun N => by
      have u := Nat.pow_le_pow_right (show 0 < N + 2 by omega) (l le_rfl)
      obtain ⟨a, b⟩ := dg g M base_le_threshold r 𝔲 D R exists_common_period_mod_ideal N
      refine ⟨a.trans u, fun S x y c => ?_⟩
      obtain ⟨P, p1, ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, p2⟩, projection_eq_of_bracket_eq_zero⟩ := b S x y c
      exact ⟨P, p1, ⟨⟨k, shifted_commutator_sandwich_eq_zero.trans u, mul_106⟩, p2⟩, projection_eq_of_bracket_eq_zero⟩) p
  rw [exp_iterate_add] at h
  intro μ hμ 𝒢 h𝒢 a d H ha
  obtain ⟨ω, a1, a2⟩ := h μ hμ 𝒢 h𝒢 a d H ha
  refine ⟨ω, a1.trans (pow_le_pow_right₀ ?_ (exp_bound_mono (by omega) R)), a2⟩
  obtain ⟨k, _, y, -, -, h⟩ := ha
  have : 0 ≤ galois_equivariant_correspondence_growth.ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) d]

end differentiable_function_integral_estimate
