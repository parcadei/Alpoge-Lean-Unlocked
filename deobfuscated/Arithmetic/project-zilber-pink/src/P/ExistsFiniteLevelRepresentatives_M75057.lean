import P.BlockMatrixCommutatorEq_M17472
import P.ScalarTowerPolynomialComparison_M63434
import P.ExistsMonicDivisionDegreeBound_M25418
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.IntegralPolynomialExtensions_1
open finite_scale_index Matrix PolynomialMethods.AckermannBounds_1
open PolynomialMethods.K (product_coordinate_model_of_automorphic_norm ScaleDominates BoundedProjectionData quotient_mem_of_not_exceptional o097893)
open finite_scale_index.LT.M (SubmoduleLimitModel AffineLieEmbedding exists_compatible_submodule_limit_model lie_representation_comparison galois_action_sum_smul)
variable {F G : Sc} {R n r : ℕ} {L : IntegralLieBracket n} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_bounded_degree_coefficients (g : GradedFractionGenerators F) {β : Type} [WeightedAutomorphyFactor ℂ β] {S : Unit × β → Prop} (b : ContainsSpecialLinear_1 R) (c : smooth_transition_chain_rule ℂ β ≤ R ∧ bounded_automorphy_condition R S) {x} (hx : S ((), x)) :
    ∃ y, S ((), y) ∧ dependent_automorphy_entries ℂ (F R) y :=
  have z : ∀ R, smooth_transition_chain_rule ℂ Unit ≤ R := fun _ => Fintype.card_empty.trans_le (Nat.zero_le _)
  let ⟨y, p, q⟩ := (K.box_parametrization_principle.polynomial_methods_valuation_extension_principle Unit β R b (z _) c.1 _ c.2 () () x hx).1
  ⟨y, p, fun j => is_dependent_over_set_mono_1 (K.box_parametrization_principle.weighted_vanishing_transfer.1 Unit β _ (NumberFieldPolynomials_5.exi_138 b) (z _) (NumberFieldPolynomials_5.polynomial_sum_range_bound c.1) () y (fun j => j.elim) q j) (NumberFieldPolynomials_5.iterate_bound_add.le.trans (graded_fraction_bound_1 (F := F) g R))⟩
section
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 400000
theorem smooth_chain_rule_of_graded_generators (g : GradedFractionGenerators F) (s : EvenHeightInequalities R L) (c : Fintype.card ι ≤ R) {e f : Fin r → complex_coordinate_condition n ℂ} {X Y : Fin r → Matrix ι ι ℂ}
    (h : ∀ i, valuation_tuple_equivalent R (e i) ∧ valuation_tuple_equivalent R (f i)) (h' : ∀ i, WeightedIrreducibilityBounds R (X i) ∧ WeightedIrreducibilityBounds R (Y i)) :
    smooth_transition_chain_rule ℂ (Fin n → Matrix ι ι ℂ) ≤ F^[30] R ∧ bounded_automorphy_condition (F^[30] R) fun p : Unit × (Fin n → Matrix ι ι ℂ) =>
      (∀ i, ∑ k, e i k • p.2 k = X i ∧ ∑ k, f i k • p.2 k = Y i) ∧ (∀ x y : complex_coordinate_condition n ℂ, ∑ k, (ad L ℂ x *ᵥ y) k • p.2 k =
        (∑ k, x k • p.2 k) * (∑ k, y k • p.2 k) - (∑ k, y k • p.2 k) * ∑ k, x k • p.2 k) ∧
      ∀ x : complex_coordinate_condition n ℂ, (∀ i, ad L ℂ x *ᵥ e i = 0 ∧ ad L ℂ x *ᵥ f i = 0) → ∑ k, x k • p.2 k = 0 := by
  have b := s.1
  have := K.box_parametrization_principle.number_field_valuation_condition_holds_6.product_coordinate_model_of_automorphic_norm g b
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) n 0 := ⟨s.2.1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (Fintype.card ι) 0 := ⟨c⟩
  have : ∀ k, BoundedProjectionData ℂ (product_coordinate_model_of_automorphic_norm g b) ((L.c k).map (Int.cast : ℤ → ℂ)) 0 := fun k => ⟨fun y => exists_int_eq_coordinate (s.2.2 k y.1 y.2.1) (blm_100 b)⟩
  have : ∀ i, BoundedProjectionData ℂ (product_coordinate_model_of_automorphic_norm g b) (e i) 0 := fun i => ⟨fun y => (h i).1 y.1⟩
  have : ∀ i, BoundedProjectionData ℂ (product_coordinate_model_of_automorphic_norm g b) (f i) 0 := fun i => ⟨fun y => (h i).2 y.1⟩
  have : ∀ i, BoundedProjectionData ℂ (product_coordinate_model_of_automorphic_norm g b) (X i) 0 := fun i => ⟨fun y => (h' i).1 y.1 y.2.1⟩
  have : ∀ i, BoundedProjectionData ℂ (product_coordinate_model_of_automorphic_norm g b) (Y i) 0 := fun i => ⟨fun y => (h' i).2 y.1 y.2.1⟩
  unfold ad
  exact ⟨o097893 (product_coordinate_model_of_automorphic_norm g b) _ 30, quotient_mem_of_not_exceptional (product_coordinate_model_of_automorphic_norm g b) 30⟩
omit [DecidableEq ι] in
theorem normalized_coordinate_holomorphy (g : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R) (c : Fintype.card ι ≤ R) {a : Fin r → ℂ} (h : valuation_tuple_equivalent R a) (o : ι) (T : ι → ι → Fin r → Prop) :
    smooth_transition_chain_rule ℂ (ι → ℂ) ≤ F^[30] R ∧ bounded_automorphy_condition (F^[30] R) fun p : Unit × (ι → ℂ) => p.2 o = 1 ∧ ∀ m m' i, T m m' i → p.2 m' * a i = p.2 m := by
  have := K.box_parametrization_principle.number_field_valuation_condition_holds_6.product_coordinate_model_of_automorphic_norm g b
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (Fintype.card ι) 0 := ⟨c⟩
  have : ∀ i, BoundedProjectionData ℂ (product_coordinate_model_of_automorphic_norm g b) (a i) 0 := fun i => ⟨fun _ => h i⟩
  exact ⟨o097893 (product_coordinate_model_of_automorphic_norm g b) _ 30, quotient_mem_of_not_exceptional (product_coordinate_model_of_automorphic_norm g b) 30⟩
end
theorem exists_finite_level_representatives (h : domain_vector_condition F G) (pj : is_admissible_sequence F) : intermediate_field_polynomial_condition_22 G := fun D E r A P R s cm sp norm_bound_operator_action => by
  have g := h.1
  have sl := (height_growth_bounds_iff.1 s).1
  obtain ⟨r1, c1, -⟩ := pj D R _ E r A ⊤ P sl (mem_connectedComponentIn D.mem) cm sp
  obtain ⟨t, o, matrix_reduction_of_auxiliary_bounds, Q, val, z, hh⟩ := exists_compatible_submodule_limit_model P D.mem cm norm_bound_operator_action
  have c : Fintype.card t ≤ F R := (Fintype.card_coe t).trans_le (matrix_reduction_of_auxiliary_bounds.trans ((NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (j := 0) s.1 (blm_100 s.1) (r1.trans sl.2.1)).trans (graded_fraction_bound_1 (F := F) g R)))
  have em : ∀ i, WeightedIrreducibilityBounds (F R) (AffineLieEmbedding t i) := fun i p q => by
    rw [AffineLieEmbedding, of_apply]; split_ifs; exacts [eq_one_iff_eventually_eq_one (definable_vector_combination (F := F) g s.1), zero_is_dependent (blm_100 (definable_vector_combination (F := F) g s.1))]
  obtain ⟨X, ⟨x1, deformed_anticommutator, cubic_parameter_bound⟩, delta_le_initial_mul_pow_two⟩ := exists_bounded_degree_coefficients g (contains_special_linear_iterate g s.1 31) (smooth_chain_rule_of_graded_generators g (sl.mono (diagonal_exponent_le_add_one (F := F) g R)) c (Y := fun i => (AffineLieEmbedding t i)ᵀ) (sp.mono (diagonal_exponent_le_add_one (F := F) g R)).2
    fun i => ⟨em i, fun p q => em i q p⟩) (x := fun k => Q.ρ (Pi.single k 1)) (by
      simp only [← galois_action_sum_smul Q.ρ]; exact ⟨val, Q.lie, z⟩)
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_bounded_degree_coefficients g (contains_special_linear_iterate g s.1 32) (normalized_coordinate_holomorphy g (contains_special_linear_iterate g s.1 2) (c.trans (diagonal_exponent_le_add_one (F := F) g _)) (a := fun i => -P.c i)
    (fun i => dependent_neg (F := F) g (definable_vector_combination (F := F) g s.1) (c1 i)) ⟨0, o⟩ fun m m' i => m'.1 = m.1 + Pi.single i 1) ((hh _).2 rfl)
  have u : ∀ k, F (F^[k] R) = F^[k + 1] R := fun k => (Function.iterate_succ_apply' F k R).symm
  refine ⟨t, ⟨0, o⟩, Q, c.trans (h.valuation_le_aeval_pow R 1), fun m => (hh y).1 mixed_anticommutator_eq_scaled_delta ▸ is_dependent_over_set_mono_1 (y2 (m, ())) ((u 32).trans_le (h.valuation_le_aeval_pow R 33)), fun k p q => ?_⟩
  rw [← lie_representation_comparison P D.mem cm (ρ := Fintype.linearCombination ℂ X) deformed_anticommutator Q.lie (fun i => ⟨(x1 i).1.trans (val i).1.symm,
    (x1 i).2.trans (val i).2.symm⟩) (fun x a => (cubic_parameter_bound x a).trans (z x a).symm), Fintype.linearCombination_apply_single, one_smul]
  exact is_dependent_over_set_mono_1 (delta_le_initial_mul_pow_two (k, p, q, ())) ((u 31).trans_le (h.valuation_le_aeval_pow R 32))

end PolynomialMethods.prime_finset_condition_6.IntegralPolynomialExtensions_1
