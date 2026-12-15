import P.PrimeQuotientSubstitutionRelations_M89595
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.RingConditionOfBaseChange_M43434
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration MvPolynomial
open Lie (ProductFieldAutomorphism)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses Over permutation_support_condition)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
variable {p m : ℕ} {R A B W O κ' : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing W] [CommRing O]
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L N M : ℕ} {κ : transform_compatible D.n (EventuallyRingHom p)}
theorem ideal_bound_of_valuation (w : automorphic_norm_condition_1) (el : polynomial_integrality_principle) (f670928 : mv_polynomial_integrality_condition_1) (cl : irreducibility_polynomial_measure_condition) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (definable_coordinate_bounds : valued_polynomial_hypothesis_1) (exists_unique_adic_variable_lift : ring_hom_condition_of_over) (up : uniform_local_section_family_condition) : subspace_weight_transfer := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up (
  bounded_coeff_family_transfer definable_coordinate_bounds <| bounded_coeff_family_transfer exists_unique_adic_variable_lift <| bounded_coeff_family_transfer up <| prime_reduction_of_matrix_case fun D 𝒞 p _ e _ h3 _ up _ exists_unique_adic_variable_lift _ ⟨E₀, definable_coordinate_bounds⟩ M scaled_observable_family a m O _ j φ ⟨o, _, _, k⟩ N a' m' c com_124 η g κ x _ x' Γ exists_invariant_of_bounded_degree _ _ _ P i f h => by
  obtain ⟨U, x₀, t₀, u⟩ := relation_height_data eval_eq_zero_of_aeval_eq_zero_of_indep (exists_nonarchimedean_approximation w e.toLoc) ⟨a'.aeval_mem_span_of_quotient_span, a'.tendsto_of_completion_fixed⟩ (double_pair_ring_condition a')
  obtain ⟨y₀, mixed_anticommutator_eq_scaled_delta, rfl⟩ := u O j (x'.comp η) o.2
  obtain ⟨B, _, ι, ζ, h1, h2, h4, h5⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep p _ _ U.S η prod_vars_is_homogeneous ⟨c.aeval_mem_span_of_quotient_span, c.tendsto_of_completion_fixed⟩ (exists_unique_adic_variable_lift M scaled_observable_family c com_124 M scaled_observable_family a' m' η g 1 identity_intertwining exists_invariant_of_bounded_degree) x₀ U.pad.1
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := h5 O y₀ x' o.2 mixed_anticommutator_eq_scaled_delta.symm
  have ev : ∀ (T : Type) [CommRing T] (z : B →+* T) (ξ : a.R →+* T) (Δ : transform_compatible e.s.N T), (f.eval₂ (C.comp (ι.comp U.j)) (Sum.elim (X ∘ Sum.inl)
      (Sum.elim (C.comp ζ) fun l => (g⁻¹.1.map (C.comp ζ) * of fun r s => X (Sum.inr (r, s)) :
        transform_compatible e.s.N (MvPolynomial (a.R ⊕ Fin e.s.N × Fin e.s.N) B)) l.1 l.2))).eval₂ z (Sum.elim ξ fun l => Δ l.1 l.2) =
      val e a c (z.comp (ι.comp U.j)) ξ (z.comp ζ) (g⁻¹.1.map (z.comp ζ) * Δ) f := fun T _ z ξ Δ =>
    (hom_eval₂ f _ (eval₂Hom z _) _).trans (congrArg₂ f.eval₂ (RingHom.ext fun _ => eval₂Hom_C _ _ _) (funext (by
      rintro (_ | _ | _) <;> simp [Matrix.mul_apply])))
  have exists_uniform_adjoint_residual_bound : ∀ (T : Type) [CommRing T] (z : c.R →+* T) (s : GL (Fin e.s.N) c.R) (Δ : transform_compatible e.s.N T), s⁻¹.1.map z * (s.1.map z * Δ) = Δ :=
    fun T _ z s Δ => by rw [← mul_assoc, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero z) (map_one z), one_mul]
  have := integral_specialization_of_prime_condition el f670928 cl (exists_nonarchimedean_approximation w e.toLoc) ⟨a'.aeval_mem_span_of_quotient_span, a'.tendsto_of_completion_fixed⟩ (double_pair_ring_condition a') (U := U.up ι h1 h2) (x := ζ.comp η)
    (fun l => (DFunLike.congr_fun h4 _).trans (congrArg ι (t₀ l))) o k y (Sum.elim x fun l : Fin e.s.N × Fin e.s.N => (g.1.map (y.comp ζ) * Γ) l.1 l.2)
    {s | ∃ α r, ∃ (ξ : a.R →+* e.W) (Δ : transform_compatible e.s.N e.W), s.2 = Sum.elim ξ (fun l : Fin e.s.N × Fin e.s.N => Δ l.1 l.2) ∧ WeightReflectionOrbit e N α r ∧
      IndicatorDecomposition e N a a' κ α r (e.ι.comp ξ) (e.ι.comp s.1) (Δ.map e.ι)} i (fun F q => by
      have := arithmetic_projector_orbit_transfer definable_coordinate_bounds scaled_observable_family m m' P i (rename (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)) F) fun α r ξ coordinate_values Δ s t =>
        (q (coordinate_values, _) ⟨α, r, ξ, Δ, rfl, s, t⟩).trans (dvd_of_eq (by
          rw [val, eval₂_rename]; exact congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))
      rw [val, eval₂_rename] at this
      exact this.trans (dvd_of_eq (congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))) _ (by
      rintro ⟨coordinate_values, _⟩ ⟨α, r, ξ, Δ, rfl, s, t⟩ z q (rfl : _ = coordinate_values)
      refine Dvd.dvd.trans (dvd_of_embedding_dvd e.toLoc ?_) (ev _ z ξ Δ).symm.dvd
      obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c com_124 η g (e.ι.comp (z.comp ζ)) _ _ exists_invariant_of_bounded_degree t.2.1
      rw [map_pow, map_natCast, val_map_ring_hom, show z.comp (ι.comp U.j) = _ from q]
      refine h α r _ _ _ s (evaluation_congruence h3 (dvd_mul_right _ _) exists_invariant_of_bounded_degree n ?_)
      rwa [← exists_uniform_adjoint_residual_bound _ (z.comp ζ) g⁻¹ Δ, Matrix.map_mul] at t)
  rwa [ev, exists_uniform_adjoint_residual_bound] at this)
def prime_polynomial_degree_condition_4 : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 8)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ _ p _} e _ => padic_specialization_property e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ,
  comm_ring_condition p O → (differential_lie_comparison_reindex p O).IsMaximal → subspace_weight e N a a' κ j x x' Γ → IntegralFieldRealization e a j x
theorem ring_condition_of_prime (w : automorphic_norm_condition_1) (el : polynomial_integrality_principle) (f670928 : mv_polynomial_integrality_condition_1) (cl : irreducibility_polynomial_measure_condition) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (eval_sum_smul_basis : analytic_polynomial_family_condition_2) (definable_coordinate_bounds : valued_polynomial_hypothesis_1) (nb : valuation_polynomial_hypothesis_2) : prime_polynomial_degree_condition_4 := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up (
  bounded_coeff_family_transfer definable_coordinate_bounds <| bounded_coeff_family_transfer nb <| prime_reduction_of_matrix_case fun D 𝒞 p _ e _ h3 _ nb _ ⟨E₀, definable_coordinate_bounds⟩ M scaled_observable_family a m a' m' N κ O _ j x x' Γ o k P => by
  obtain ⟨U, x₀, t₀, u⟩ := relation_height_data eval_eq_zero_of_aeval_eq_zero_of_indep (exists_nonarchimedean_approximation w e.toLoc) ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩ (double_pair_ring_condition a)
  obtain ⟨y₀, rfl, rfl⟩ := u O j x o.2
  obtain ⟨V, π, y, h1, h2, rfl⟩ := power_series_map_of_derivations (exists_nonarchimedean_approximation w e.toLoc) eval_sum_smul_basis o.2 k.isPrime y₀
  rw [h1.sec_103] at P ⊢
  by_contra n
  refine k.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ?_))
  simpa using integral_specialization_of_prime_condition el f670928 cl (exists_nonarchimedean_approximation w e.toLoc) ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩ (double_pair_ring_condition a) (x := π.comp x₀) (fun l => (congrArg π (t₀ l)).trans (h1.2 l)) o k y _
    {s | ∃ r E, a.power_series_evaluation_condition (e.ι.comp s.1) r E} 1 (fun F q => arithmetic_projector_orbit_transfer definable_coordinate_bounds scaled_observable_family m m' P 1 F fun α r ξ coordinate_values Δ _ ⟨_, _, E, _, t, _⟩ => q (ξ, _) ⟨r, E, t⟩) 1
    fun s ⟨r, E, t⟩ z q v => (n ⟨_, r, E, t, fun c d => by
      obtain ⟨b, hb⟩ := ((nb M scaled_observable_family a m).1 c d).2 V.S V.j (π.comp x₀) V.pad h2
      exact ⟨b, congrArg e.ι ((DFunLike.congr_fun q b).symm.trans ((congrArg z hb).trans (DFunLike.congr_fun v c))),
        (congrArg y hb).symm⟩⟩).elim)
def prime_matrix_action_order_lifting : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 8)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ _ p _} e _ => padic_specialization_property e fun a => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ x G k, action_order_condition p φ φ (RingHom.id O) →
  IntegralFieldRealization e a j x → transform_compatible_at e a φ x G → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G) → ∃ (J : weighted_degree e) (φ₀ : _) (I : complex_power_series_subring a J φ₀ k) (T : Type) (_ : CommRing T) (ψ : T →+* T)
    (i : O →+* T) (z : J.S →+* T), integral_matrix_polynomial_bound.Lift a φ₀ ∧ ScaleDominates a J I.x ∧ action_order_condition p φ ψ i ∧ i.comp x = z.comp I.x ∧ i.comp j = z.comp J.j
theorem ring_bound_of_prime_condition (w : automorphic_norm_condition_1) (eval_sum_smul_basis : analytic_polynomial_family_condition_2) (spe_100 : mv_polynomial_integrality) (un : theta_integrality_condition) (nb : valuation_polynomial_hypothesis_2) (hf : prime_ideal_decomposition_condition) : prime_matrix_action_order_lifting := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up (
  bounded_coeff_family_transfer nb <| bounded_coeff_family_transfer hf <| prime_reduction_of_matrix_case fun D 𝒞 p _ e _ h3 _ hf _ nb M scaled_observable_family a m O _ j φ x G k o P F u => by
  obtain ⟨-, ⟨U, x₀, n₀, q⟩, nb⟩ := nb M scaled_observable_family a m
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := q O j x o.1.2 P
  obtain ⟨φ₀, l, -⟩ := id F
  obtain ⟨V, π, h1, h2, -, -, h5⟩ := (eval_sum_smul_basis p _ _ U (exists_nonarchimedean_approximation w e.toLoc)).2.2.2.2.1 (exists_open_root_multiplicity_bound e.H e.μ ((e.Φ a φ₀).map x₀))
  obtain ⟨v, rfl, -⟩ := h5 O y o.1.2 (polynomial_expression_map y ▸ hf _ a m O φ _ G φ₀ o.1 o.2.2.1 l F u)
  obtain ⟨J, I, π', ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩, -⟩ := (nb V _ (n₀.pull h1)).2.2 φ₀ k l (h2.imp fun _ u => u.trans (polynomial_expression_map π).symm)
  let := π'.toAlgebra
  have : Module.Finite V.S J.S := matrix_submodule_bound_combined
  have := o.2.1.isPrime
  obtain ⟨Q, -, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ((differential_lie_comparison_reindex p O).comap v) (⊥ : Ideal J.S) fun r h =>
    mem_span_singleton.2 (prime_dvd_map v (integral_base_of_positive_level r ⟨0, (show π' r = 0 from h).trans (mul_zero _).symm⟩))
  obtain ⟨T, _, ψ, i, z, r1, r2, -⟩ := un.1 p _ _ O π' prod_vars_is_homogeneous J.pad ((spe_100 p _ _ V (exists_nonarchimedean_approximation w e.toLoc)).1 _ _ t1) φ v Q o bracket_quadratic_form_le definable_formula_exists_arrays
  exact ⟨J, φ₀, I, T, _, ψ, i, z, l, t2 ▸ (n₀.pull h1).pull t1, r1, by rw [t2, ← RingHom.comp_assoc _ π', r2]; rfl,
    by rw [h1.sec_103, ← t1.sec_103, r2]; rfl⟩)
end finite_scale_index.period_coordinate_list
