import P.ArithmeticGrowthOfAuxiliaryBounds_M40018
import P.AlgebraicRelationOfCofiniteSpecializat_M36641

set_option autoImplicit false
noncomputable section
namespace SmoothHypersurfaces_1.EffectiveForm_1
open estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions PolynomialSubstitution_20
namespace galois_extension_condition_3
variable (K : NormalLevelSubgroup) (V : parametric_polynomial_definability) {Γ : BoundedCoefficientFamily} {J κ : Γ.α → Type} [∀ a, period_endomorphism_algebra (J a)] [∀ a, Fintype (J a)] [∀ a, period_endomorphism_algebra (κ a)]
  {b c N : Γ.α → ℕ} {Y : ∀ a, J a → ℂ} {z Q : ∀ a, Fin (c a) → ℂ}
include K

theorem complexity_select_option {h : ∀ a, Fin (c a) → κ a → ℂ} {k : ∀ a, Fin (c a) → κ a}
    (hh : complex_coordinate_condition Γ fun a (q : Fin (c a) × κ a) => h a q.1 q.2) (hk : IsHypersurfacePresentation Γ k) : complex_coordinate_condition Γ fun a j => h a j (k a j) :=
  coordinate_condition_of_hypersurfaces K fun _ _ m _ hj => (is_term_of_coordinate_selection K m hh (bounded_bilinear_relation_complexity K hj (padic_differential_relation K (map_polynomial_coefficients_2 K m hk :) hj :) :) :)

include V
theorem exists_bounded_irreducible_cover_1 (t : SelfAdjointLieProjection Γ J) (hb : GeometricallyPrimeLinearPresentation Γ b) (hc : GeometricallyPrimeLinearPresentation Γ c) (hN : GeometricallyPrimeLinearPresentation Γ N) (hY : complex_coordinate_condition Γ Y) (hz : complex_coordinate_condition Γ z) (hQ : complex_coordinate_condition Γ Q) :
    DefinableFormula Γ fun a => (∀ j, Val (b a) (Y a) (Q a j)) ∧ (N a : ℂ) = ∑ j, z a j * Q a j := by
  have s1 := definable_formula_forall_of_reindex K (analytic_relation_fraction K hc) (Φ := fun a j => Val (b a) (Y a) (Q a j)) fun Δ σ m j hj =>
    (V Δ (fun e => J (σ e)) (self_adjoint_lie_projection_reindex K m t) (fun e => b (σ e)) (fun e => Y (σ e)) (fun e => Q (σ e) (j e)) (mul_le_small_rpow K m hb)
      (coordinate_condition_comp K m hY :) (is_term_of_coordinate_selection K m hQ hj :)).1
  have s2 := eq K (first_factor_relation_of_product K hN) (cont_diff_at_smul_fderiv_apply K (analytic_relation_fraction K hc) (exists_bounded_conjugate_cocharacter K hz hQ))
  exact ana_103 K s1 s2

theorem exists_bounded_integral_linear_combination (t : SelfAdjointLieProjection Γ J) (hb : GeometricallyPrimeLinearPresentation Γ b) (hc : GeometricallyPrimeLinearPresentation Γ c) (hY : complex_coordinate_condition Γ Y) (hz : complex_coordinate_condition Γ z) :
    DefinableFormula Γ fun a => ∃ N ≤ b a, 0 < N ∧ ∃ Q : Fin (c a) → ℂ, (∀ j, Val (b a) (Y a) (Q j)) ∧ (N : ℂ) = ∑ j, z a j * Q j :=
  definable_bounded_exists K hb (Φ := fun a N => 0 < N ∧ ∃ Q : Fin (c a) → ℂ, (∀ j, Val (b a) (Y a) (Q j)) ∧ (N : ℂ) = ∑ j, z a j * Q j)
    fun _ σ m N hN => ana_103 K (padic_inv_norm_le_of_dvd K (algebraic_relation_of_cofinite_specializations 1) hN :) (definable_exists_coordinates K (analytic_relation_fraction K (mul_le_small_rpow K m hc))
      (Φ := fun e Q => (∀ j, Val (b (σ e)) (Y (σ e)) (Q j)) ∧ (N e : ℂ) = ∑ j, z (σ e) j * Q j) fun _ _ m' _ hQ =>
        (exists_bounded_irreducible_cover_1 K V (self_adjoint_lie_projection_reindex K (exists_computable_bound K m m') t :) (mul_le_small_rpow K (exists_computable_bound K m m') hb) (mul_le_small_rpow K (exists_computable_bound K m m') hc) (mul_le_small_rpow K m' hN) (coordinate_condition_comp K (exists_computable_bound K m m') hY :)
          (coordinate_condition_comp K (exists_computable_bound K m m') hz :) hQ :))
end galois_extension_condition_3

theorem finite_level_of_normal_subgroup : NormalLevelSubgroup → laurent_arithmetic_geometry_condition → parametric_polynomial_definability → auxiliary_polynomial_bounds_definable := by
  intro K _ V Γ ι _ _ t κ _ _ b c y h h' u hb hc hy hh hh'
  refine definable_formula_forall_of_reindex K (projection_option_family K u hc) (Φ := fun a k => ∃ N ≤ b a, 0 < N ∧ ∃ Q : Fin (c a) → ℂ,
    (∀ j, Val (b a) (Sum.elim (y a) (Sum.elim (fun j => h a j (k j)) fun j => h' a j (k j))) (Q j)) ∧
      (N : ℂ) = ∑ j, h a j (k j) * Q j) fun Δ σ m k hk => ?_
  have f := analytic_relation_fraction K (mul_le_small_rpow K m hc)
  have z := galois_extension_condition_3.complexity_select_option K (h := fun e => h (σ e)) (coordinate_condition_comp K m hh :) hk
  have z' := galois_extension_condition_3.complexity_select_option K (h := fun e => h' (σ e)) (coordinate_condition_comp K m hh' :) hk
  have s := galois_extension_condition_3.exists_bounded_integral_linear_combination K V (self_adjoint_lie_projection_sum K (self_adjoint_lie_projection_reindex K m t) (self_adjoint_lie_projection_sum K f f)) (mul_le_small_rpow K m hb) (mul_le_small_rpow K m hc)
    (has_deriv_at_matrix_subst K (self_adjoint_lie_projection_reindex K m t) (coordinate_condition_comp K m hy :) (has_deriv_at_matrix_subst K f z z')) z
  exact s

end SmoothHypersurfaces_1.EffectiveForm_1
