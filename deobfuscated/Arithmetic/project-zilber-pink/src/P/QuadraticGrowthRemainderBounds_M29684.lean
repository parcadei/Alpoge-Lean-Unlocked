import P.DefinableVectorCombination_M48657
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.ExistsMonicDivisionDegreeBound_M25418
import P.ExistsBoundedCounterexampleCondition_M42346
import P.NondegenerateEvaluationFrame_M04871

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4.IntegralPolynomialExtensions_1
open Matrix finite_scale_index finite_scale_index.RankedValueSpace AckermannBounds_1 PolynomialMethods.K
variable {R n l : ℕ} {ι : Type} {v : ι → complex_coordinate_condition n ℂ}

theorem mem_span_of_valuation_tests {x : complex_coordinate_condition n ℂ} : x ∈ Submodule.span ℂ (Set.range v) ↔ ∀ φ : complex_coordinate_condition n ℂ, (∀ t, φ ⬝ᵥ v t = 0) → φ ⬝ᵥ x = 0 := by
  refine ⟨fun h φ a => Submodule.span_induction (p := fun x _ => φ ⬝ᵥ x = 0) (by rintro _ ⟨t, rfl⟩; exact a t) (dotProduct_zero _)
    (fun _ _ _ _ p q => by rw [dotProduct_add, p, q, add_zero]) (fun c _ _ p => by rw [dotProduct_smul, p, smul_zero]) h,
    fun h => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ x).1 fun f hf => ?_⟩
  obtain ⟨φ, rfl⟩ := (dotProductEquiv ℂ (Fin n)).surjective f
  exact h φ fun t => (Submodule.mem_dualAnnihilator _).1 hf _ (Submodule.subset_span ⟨t, rfl⟩)
theorem finite_span_of_bounded_images {k : Type} [Field k] (f : k →+* ℂ) {S : Set (complex_coordinate_condition n k)} {W : Submodule ℂ (complex_coordinate_condition n ℂ)} (h : ∀ x ∈ S, f ∘ x ∈ W) {x}
    (hx : x ∈ Submodule.span k S) : f ∘ x ∈ W := Submodule.span_induction (p := fun x _ => f ∘ x ∈ W) h
  ((show f ∘ (0 : complex_coordinate_condition n k) = 0 from funext fun _ => map_zero f) ▸ W.zero_mem)
  (fun x y _ _ p q => (show f ∘ (x + y) = f ∘ x + f ∘ y from funext fun _ => map_add f _ _) ▸ W.add_mem p q)
  (fun c x _ p => (show f ∘ (c • x) = f c • f ∘ x from funext fun _ => map_mul f _ _) ▸ W.smul_mem _ p) hx
theorem integral_specialization_height_estimate {U : RootCorootAxioms n} (h : prime_finset_condition_6.InvariantLieSubalgebra R U) : Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set U : Set (complex_coordinate_condition n ℝ))) =
    Submodule.span ℂ (Set.range fun t : {x // x ∈ U ∧ prime_finset_condition_6.valuation_tuple_equivalent R x} => block_mem_lie_algebra_iff (cartier_operator_of_perfect_field t.1)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨y, hy, rfl⟩
    refine finite_span_of_bounded_images Complex.ofRealHom ?_ hy
    rintro _ ⟨x, hx, rfl⟩
    exact finite_span_of_bounded_images (Complex.ofRealHom.comp (Rat.castHom ℝ)) (fun x a => Submodule.subset_span
      (Set.mem_range_self (f := fun t : {x // x ∈ U ∧ prime_finset_condition_6.valuation_tuple_equivalent R x} => block_mem_lie_algebra_iff (cartier_operator_of_perfect_field t.1)) ⟨x, a⟩)) (h hx)
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨_, t.2.1, rfl⟩, rfl⟩
theorem valuation_parameter_of_projector {β : Type} [WeightedAutomorphyFactor ℂ β] {S : Unit × β → Prop} (b : ContainsSpecialLinear_1 R) (c : smooth_transition_chain_rule ℂ β ≤ R) (h : bounded_automorphy_condition R S) {x} (hx : S ((), x)) :
    ∃ y, S ((), y) ∧ dependent_automorphy_entries ℂ (A 3 R) y :=
  have z : ∀ R, smooth_transition_chain_rule ℂ Unit ≤ R := fun _ => Fintype.card_empty.trans_le (Nat.zero_le _)
  let ⟨y, p, q⟩ := (box_parametrization_principle.polynomial_methods_valuation_extension_principle Unit β R b (z _) c _ h () () x hx).1
  ⟨y, p, fun j => is_dependent_over_set_mono_1 (box_parametrization_principle.weighted_vanishing_transfer.1 Unit β _ (NumberFieldPolynomials_5.exi_138 b) (z _) (NumberFieldPolynomials_5.polynomial_sum_range_bound c) () y (fun j => j.elim) q j) NumberFieldPolynomials_5.iterate_bound_add.le⟩
set_option synthInstance.maxSize 99999 in
set_option synthInstance.maxHeartbeats 300000 in
theorem transition_bound_and_automorphy (b : ContainsSpecialLinear_1 R) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l) (L : IntegralLieBracket n) (h1 : projective_point_field_condition H.L R) (h2 : projective_point_field_condition L R) (wed_100 : ∀ t, prime_finset_condition_6.valuation_tuple_equivalent R (v t)) :
    smooth_transition_chain_rule ℂ (transform_compatible n ℂ) ≤ A 30 R ∧ bounded_automorphy_condition (A 30 R) fun p : Unit × transform_compatible n ℂ => p.2.det ≠ 0 ∧
      (∀ x, p.2 * ad H.L ℂ x = ad L ℂ (p.2 *ᵥ x) * p.2) ∧
      ∀ x : complex_coordinate_condition n ℂ, (∀ i, H.wt i ≠ 0 → x i = 0) → ∀ φ : complex_coordinate_condition n ℂ, (∀ t, φ ⬝ᵥ v t = 0) → φ ⬝ᵥ p.2 *ᵥ x = 0 := by
  have := box_parametrization_principle.number_field_valuation_condition_holds_6.coordinate_row_pairing b
  have : ScaleDominates (coordinate_row_pairing b) n 0 := ⟨h1.1⟩
  have z : ∀ {L : IntegralLieBracket n}, projective_point_field_condition L R → ∀ k, BoundedProjectionData ℂ (coordinate_row_pairing b) ((L.c k).map (Int.cast : ℤ → ℂ)) 0 := fun h k =>
    ⟨fun y => exists_int_eq_coordinate (h.2 k y.1 y.2.1) (P.exists_rescaled_parameter_bounds b)⟩
  have := z h1
  have := z h2
  have : ∀ t, BoundedProjectionData ℂ (coordinate_row_pairing b) (v t) 0 := fun t => ⟨fun y => wed_100 t y.1⟩
  clear z
  unfold ad
  exact ⟨o097893 (coordinate_row_pairing b) _ 30, quotient_mem_of_not_exceptional (coordinate_row_pairing b) 30⟩
theorem submodule_bound_of_generators (exists_generators_and_derivations : RankedValueSpace.exists_compatible_level_operators) : graded_growth_condition (A 34) := fun D 𝔱 R complexity_select_option b => by
  obtain ⟨-, l, H, P, m1, dot_product_singleton_words, -, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := exists_generators_and_derivations D 𝔱 complexity_select_option b.2.1
  have B := b.1.1
  obtain ⟨H', e, σ, s, β, u, sh, m⟩ := growth_subalgebra.differential_span_of_derivation_stability m1 b.1.2.1.1 (growth_subalgebra.lower_bound_of_contains_special_linear B)
  have s' : projective_point_field_condition H'.L (A 1 R) := projective_point_field_condition_mono_1 s (growth_subalgebra.refinement_bound_le B (by have := growth_subalgebra.lower_bound_of_contains_special_linear B; omega))
  rw [integral_specialization_height_estimate b.2.2.1] at number_field_polynomial_data_2 ⊢
  obtain ⟨c, d⟩ := transition_bound_and_automorphy (v := fun t : {x // x ∈ 𝔱 ∧ prime_finset_condition_6.valuation_tuple_equivalent R x} => block_mem_lie_algebra_iff (cartier_operator_of_perfect_field t.1)) (NumberFieldPolynomials_5.exi_138 B) H' D.L s' (projective_point_field_condition_mono_1 b.1.2.1 (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl))
    fun t i => is_dependent_over_set_mono_1 ((congrArg (is_dependent_over_set R) (Complex.ofReal_ratCast _)).mpr (dependent_block_coordinate (t.2.2 i))) (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)
  obtain ⟨P', ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩, a⟩ := valuation_parameter_of_projector (NumberFieldPolynomials_5.exi_138 (NumberFieldPolynomials_5.exi_138 B)) c d (x := P * β) ⟨((isUnit_iff_isUnit_det _).1 (dot_product_singleton_words.mul u)).ne_zero,
    fun x => by rw [mul_assoc, m, ← mul_assoc, ad_cube_apply_eq_ad_apply, mulVec_mulVec, mul_assoc], fun x hx => mem_span_of_valuation_tests.1 (mulVec_mulVec x P β ▸
      number_field_polynomial_data_2 _ fun i hi => show ∑ j, β i j * x j = 0 from Finset.sum_eq_zero fun j _ => (eq_or_ne (H.wt j) 0).elim
        (fun z => mul_eq_zero_of_left (sh i j (by rwa [z, sub_zero])) _) fun z => mul_eq_zero_of_right _ (hx j (e ▸ z)))⟩
  exact ⟨l, H', P', projective_point_field_condition_mono_1 s' (NumberFieldPolynomials_5.level_bound_mono (by omega)), fun i j => is_dependent_over_set_mono_1 (a (i, j, ())) (by rw [NumberFieldPolynomials_5.iterate_bound_add, NumberFieldPolynomials_5.iterate_bound_add]), σ,
    (isUnit_iff_isUnit_det _).2 p1.isUnit, p2, fun x hx => mem_span_of_valuation_tests.2 (projection_eq_of_bracket_eq_zero x hx)⟩
theorem quadratic_growth_remainder_bounds {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (exists_bounded_degree_coefficients : RankedValueSpace.automorphic_norm_condition_1) (exists_generators_and_derivations : RankedValueSpace.exists_compatible_level_operators) (g : GradedFractionGenerators F) (nm : ExplicitInequalities_1 F S) (sl : prime_finset_condition_6.scale_valuation_restriction_condition F)
    (mod : M.uniform_valuative_condition F S fun R 𝒢 => ∀ a ∈ 𝒢, PolynomialMethods.C.FiniteMatrixPresentation R a) (all : M.even_theta_integrality F S) : theta_relation_condition (mem_succ_of_bounded_iteration F) S :=
  graded_fraction_submodule_bound g box_parametrization_principle.arithmetic_valuation_condition_holds box_parametrization_principle.exists_bounded_conjugate_fields exists_bounded_degree_coefficients (fun D R s => (nm.nm D 3 R s ⟨by omega, dvd_rfl, P.exists_rescaled_parameter_bounds s.1⟩).r) sl (submodule_bound_of_generators exists_generators_and_derivations) (generated_subring_le g (by omega)) mod all

end PolynomialMethods.ArithmeticPolynomial_4.IntegralPolynomialExtensions_1
