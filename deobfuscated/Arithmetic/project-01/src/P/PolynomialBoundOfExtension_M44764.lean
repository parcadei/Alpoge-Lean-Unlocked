import P.SharpConductorHypotheses_M17918
import P.ExistsMonicDivisionDegreeBound_M47785

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.C
open MvPolynomial estimate_le_of_index_le estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20 ProjectiveVarieties_1.E
attribute [local irreducible] row_100 WittCoordinateLift complex_coordinate_families_condition IsTerm DefinableFormula IsHypersurfacePresentation SelfAdjointLieProjection DifferentialLieComparison

theorem polynomial_bound_of_extension_1 : PolynomialExtensionAxioms → multivariate_polynomial_condition_100 := by
  intro o Γ J _ _ t N G hN hG n d m e hn hd hm he
  have K : NormalLevelSubgroup := o.toEffectiveLevelHypotheses.toNormalLevelSubgroup
  have y := analytic_relation_fraction K hN
  obtain ⟨s, sg⟩ := o.polynomial_family_condition_6.2 Γ J t N G hN hG
  constructor
  · have a1 := definable_exists_coordinates K y (Φ := fun a x => x ∈ {x | WittCoordinateLift (G a) x}) fun Δ σ c x hx => pow_mul_mem_of_span_mul_le K (self_adjoint_lie_projection_reindex K c y) (S := fun b => {x | WittCoordinateLift (G (σ b)) x}) (pS K c s) hx
    have a2 := o.auxiliary_polynomial_condition_5.2.2 Γ (fun _ => Fin 2) (paired_anticommutator_eq_zero K Γ) N e (fun a q => ¬ ((∀ x ∈ {x | WittCoordinateLift (G a) x}, eval x (q 0 * q 1) = 0) →
      (∀ x ∈ {x | WittCoordinateLift (G a) x}, eval x (q 0) = 0) ∨ ∀ x ∈ {x | WittCoordinateLift (G a) x}, eval x (q 1) = 0)) hN he fun Δ σ q c hq => by
        have q0 := analytic_polynomial_hypothesis_1.coordinate_field_of_presentation K (G := q) hq (bounded_polynomial_projection Δ (0 : Fin 2))
        have bracket_quadratic_form_le := analytic_polynomial_hypothesis_1.coordinate_field_of_presentation K (G := q) hq (bounded_polynomial_projection Δ (1 : Fin 2))
        have v := fun f hf => analytic_polynomial_hypothesis_1.exists_computable_phase_bound K (self_adjoint_lie_projection_reindex K c y) (S := fun b => {x | WittCoordinateLift (G (σ b)) x}) (pS K c s) (f := f) hf
        exact not_adjoint_spectral_of_saturation K (res_100 K (v _ (coordinate_field_mul K q0 bracket_quadratic_form_le)) (definable_formula_or_1 K (v _ q0) (v _ bracket_quadratic_form_le)))
    exact symplectic_similitude_restriction (ana_103 K a1 (not_adjoint_spectral_of_saturation K a2)) fun a => and_congr Iff.rfl ⟨fun H ⟨q, u, v⟩ => v (H (q 0) (q 1) (u 0) (u 1)),
      fun H p q u v => by_contra fun w => H ⟨![p, q], Fin.forall_fin_two.2 ⟨u, v⟩, w⟩⟩
  have n1 : GeometricallyPrimeLinearPresentation Γ fun a => n a + 1 := prime_linear_presentation_add K hn (algebraic_relation_of_cofinite_specializations 1)
  have hc : GeometricallyPrimeLinearPresentation Γ fun a => N a - (n a + 1) := prime_linear_presentation_sub K hN n1
  have hb : GeometricallyPrimeLinearPresentation Γ fun a => e a + m a * ((N a - (n a + 1)) * (d a - 1)) := prime_linear_presentation_add K he (prime_presentation_mul K hm (prime_presentation_mul K hc (prime_linear_presentation_sub K hd (algebraic_relation_of_cofinite_specializations 1))))
  have hE : GeometricallyPrimeLinearPresentation Γ fun a => e a + m a * (n a + 1) := prime_linear_presentation_add K he (prime_presentation_mul K hm n1)
  have is_term_binary_apply := projection_option_family K t hc
  have span_pow_le_derivation_filtration := projection_option_family K y hc
  have h_mem_1071 := pri_110 K y is_term_binary_apply
  have combined_coordinate_index := analytic_relation_fraction K n1
  have hM := PolynomialMatrices_5.exists_integral_regular_representation K (Γ := Γ) (G := fun a (u : (Fin (N a - (n a + 1)) → J a) × (Fin (N a - (n a + 1)) → Fin (N a))) => row_100 (G a) u.1 u.2)
    fun _ σ c _ hu => (analytic_polynomial_hypothesis_1.exists_coordinate_slice_degree_lt_three K c (G := fun a => exists_character_of_lie_compatibility (N a - (n a + 1)) (G a)) (sg _ hc) (analytic_polynomial_hypothesis_1.hypersurface_presentation_inr K (J := fun b => J (σ b)) hu :) :)
  have a := o.auxiliary_polynomial_condition_5.2.2 Γ _ (pri_110 K combined_coordinate_index h_mem_1071) N _ (fun a q => (∀ r, (q r).IsHomogeneous (e a + m a * ((N a - (n a + 1)) * (d a - 1))) ∧
      ∀ v : (Fin (N a) × (Fin (N a - (n a + 1)) → J a)) × (Fin (N a - (n a + 1)) → Fin (N a)), ∀ x ∈ {x | WittCoordinateLift (G a) x},
        x v.1.1 ^ (e a + m a * (n a + 1)) * eval x (q (r.1, r.2)) * eval x (row_100 (G a) v.1.2 v.2) ^ m a =
          x r.2.1 ^ (e a + m a * (n a + 1)) * eval x (q (r.1, v.1)) * eval x (row_100 (G a) r.2.2 v.2) ^ m a) ∧
      ∃ (x : Fin (N a) → ℂ) (u : _) (w : Fin (n a) → Fin (N a) → ℂ), x ∈ {x | WittCoordinateLift (G a) x} ∧ (∀ b j, ∑ i, eval x (pderiv i (G a j)) * w b i = 0) ∧
        ∀ c : Fin (n a + 1) → ℂ, ∑ i, c i * eval x (q (i, u)) = 0 → (∀ b, ∑ i, c i * ∑ j, eval x (pderiv j (q (i, u))) * w b j = 0) → c = 0)
    hN hb fun Δ σ q c hq => by
      refine ana_103 K (definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K c (pri_110 K combined_coordinate_index h_mem_1071)) fun Θ τ c' r hr => ?_) (constraint_indicator_product.ex K (self_adjoint_lie_projection_reindex K c y) (self_adjoint_lie_projection_reindex K c combined_coordinate_index) (self_adjoint_lie_projection_reindex K c (analytic_relation_fraction K hn)) (self_adjoint_lie_projection_reindex K c t)
        (g := fun b => G (σ b)) (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K c (G := G) hG) (S := fun b => {x | WittCoordinateLift (G (σ b)) x}) (pS K c s) (self_adjoint_lie_projection_reindex K c h_mem_1071) (h := q) hq)
      have k := exists_computable_bound K c c'
      have p := PolynomialMatrices_5.exists_integral_regular_representation K (Γ := Θ) (G := fun z u => q (τ z) ((r z).1, u)) fun _ _ l _ hu =>
        (analytic_polynomial_hypothesis_1.exists_coordinate_slice_degree_lt_three K (exists_computable_bound K c' l) (G := q) hq (bounded_bilinear_relation_complexity K (map_polynomial_coefficients_2 K l (hypersurface_presentation_fst_snd K hr).1 :) hu :) :)
      exact ana_103 K ((o.auxiliary_polynomial_condition_5.1 Θ _ (self_adjoint_lie_projection_reindex K k y)).2 (fun _ => Set.univ) (fun z => q (τ z) (r z)) _ (analytic_polynomial_hypothesis_1.rational_box_approximation_univ_1 K Θ) (analytic_polynomial_hypothesis_1.exists_coordinate_slice_degree_lt_three K c' (G := q) hq hr :) (mul_le_small_rpow K k hb :)).2.2.1
        (constraint_indicator_product.admissible_polynomial_family_estimate K (self_adjoint_lie_projection_reindex K k y) (self_adjoint_lie_projection_reindex K k is_term_binary_apply) (self_adjoint_lie_projection_reindex K k span_pow_le_derivation_filtration) (S := fun b => {x | WittCoordinateLift (G (σ (τ b))) x}) (pS K k s) (h := fun z u => q (τ z) ((r z).1, u))
          (M := fun z u => row_100 (G (σ (τ z))) u.1 u.2) p (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K k (G := fun a u => row_100 (G a) (Prod.fst u) (Prod.snd u)) hM :) (mul_le_small_rpow K k hE :) (mul_le_small_rpow K k hm :)
          (hypersurface_presentation_fst_snd K hr).2)
  have g : ∀ a (h : Fin (N a) × (Fin (N a - (n a + 1)) → J a) → is_polynomial_map (N a) ℂ) u u' κ x, eval x (flat_bound_of_surjective_tests (n a) (m a) (e a) (G a) h u u' κ) = 0 ↔
      x u'.1 ^ (e a + m a * (n a + 1)) * eval x (h u) * eval x (row_100 (G a) u'.2 κ) ^ m a =
        x u.1 ^ (e a + m a * (n a + 1)) * eval x (h u') * eval x (row_100 (G a) u.2 κ) ^ m a := fun a h u u' κ x => by
    simp only [flat_bound_of_surjective_tests, map_sub, map_mul, map_pow, eval_X, sub_eq_zero]
  refine symplectic_similitude_restriction a fun a => ⟨?_, ?_⟩
  · rintro ⟨h, u, v⟩
    exact ⟨fun r => h r.1 r.2, fun r => (u r.1 r.2).1.totalDegree_le, fun r => ⟨(u r.1 r.2).1, fun w x p =>
      (g a (h r.1) r.2 w.1 w.2 x).1 ((u r.1 r.2).2 w.1 w.2 x p)⟩, v⟩
  · rintro ⟨q, -, u, v⟩
    exact ⟨fun i r => q (i, r), fun i r => ⟨(u (i, r)).1, fun r' κ x p => (g a (fun r => q (i, r)) r r' κ x).2 ((u (i, r)).2 (r', κ) x p)⟩, v⟩
end ProjectiveVarieties_1.C
