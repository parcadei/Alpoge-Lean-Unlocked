import P.ExistsMonicDivisionDegreeBound_M25418
import P.ExistsUltraproductFieldMaps_M63421

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_measure_bound_condition_1
open finite_scale_index finite_scale_index.BinaryPolynomial_1 finite_scale_index.BinaryPolynomial_1.W Matrix finite_scale_index.L PolynomialMethods.K
open finite_scale_index.Lie (exists_integral_commutator_expansion)

section
variable {s : Sc} {i j n : ℕ} {α ι : Type} [WeightedAutomorphyFactor ℂ α] [Fintype ι] [ScaleDominates s n 0] {x : α → complex_coordinate_condition n ℂ}
theorem bounded_relation_complexity_and {S S' : complex_automorphic_norm.W → α → Prop} (h : HasBoundedRelationComplexity complex_automorphic_norm s S i) (h' : HasBoundedRelationComplexity complex_automorphic_norm s S' i) : HasBoundedRelationComplexity complex_automorphic_norm s (fun w a => S w a ∧ S' w a) i :=
  (HasBoundedRelationComplexity.eve_100 (h := h) (h' := h')).up
variable [h : PadicComplexValuation ℂ s x i]
instance valuation_linear_combination {r : α → Fin n → Matrix ι ι ℂ} [PadicComplexValuation ℂ s r j] : PadicComplexValuation ℂ s (fun a => Fintype.linearCombination ℂ (r a) (x a)) (max i j + 2) :=
  have : ScaleDominates s (smooth_transition_chain_rule ℂ α) i := ⟨h.c⟩
  (inferInstance : PadicComplexValuation ℂ s (fun a => ∑ k, x a k • r a k) _).up
instance padic_valuation_ad {L : IntegralLieBracket n} [c : BoundedProjectionData ℂ s (fun k => (L.c k).map (Int.cast : ℤ → ℂ)) 1] : PadicComplexValuation ℂ s (fun a => ad L ℂ (x a)) (i + 3) :=
  have : ScaleDominates s (smooth_transition_chain_rule ℂ α) i := ⟨h.c⟩
  have := PadicComplexValuation.const (α := α) (h := c)
  (valuation_linear_combination (r := fun _ k => (L.c k).map (Int.cast : ℤ → ℂ))).up
instance bounded_kernel_membership {A : α → transform_compatible n ℂ} [PadicComplexValuation ℂ s A j] : HasBoundedRelationComplexity complex_automorphic_norm s (fun _ a => x a ∈ exists_bounded_integer_kernel_generators (A a)) (max i j + 4) :=
  have : ScaleDominates s (smooth_transition_chain_rule ℂ α) i := ⟨h.c⟩
  (inferInstance : HasBoundedRelationComplexity complex_automorphic_norm s (fun _ a => A a *ᵥ x a = 0) _).up
end

set_option synthInstance.maxSize 99999 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 4000000 in
theorem valuation_bound_of_radius (s : Sc) [ProductCoordinateModel complex_automorphic_norm s] {n c₀ : ℕ} {L : IntegralLieBracket n} {ι : Type} [Fintype ι] [DecidableEq ι] (h1 : n ≤ s.R)
    (h2 : ∀ i j k, |L.c i j k| ≤ s.R) (h3 : Fintype.card ι ≤ s.R) (h4 : c₀ ≤ s.R) : valuation_subring_family_condition (s.arithmetic_function_family_of_intertwining 99) (subspace_weight c₀ L ι) := by
  have : ScaleDominates s n 0 := ⟨h1⟩
  have : ScaleDominates s (Fintype.card ι) 0 := ⟨h3⟩
  have z : ∀ m : ℤ, |m| ≤ s.R → ScaleDominates s m.natAbs 0 := fun m h => ⟨Int.ofNat_le.1 ((Int.natCast_natAbs m).trans_le h)⟩
  have : BoundedProjectionData ℂ s (fun k => (L.c k).map (Int.cast : ℤ → ℂ)) 1 :=
    ⟨fun y => (BoundedProjectionData.int (K := ℂ) (E := ℂ) (h := z _ (h2 y.1 y.2.1 y.2.2.1))).al y.2.2.2⟩
  have := fun m : Finset.Icc (-c₀ : ℤ) c₀ => z m.1 ((abs_le.2 (Finset.mem_Icc.1 m.2)).trans (Int.ofNat_le.2 h4))
  clear z
  suffices HasBoundedRelationComplexity complex_automorphic_norm s (fun O a => subspace_weight c₀ L ι O.1 a) 99 from this.h
  simp only [subspace_weight]
  iterate 8 refine HasBoundedRelationComplexity.ex (h := ?_)
  simp only [SubspaceDivisorData, level_lattice_pair, Lie.Sub, exists_integral_commutator_expansion, com_120, EquivariantThetaMap, GeneratedFunctionAlgebra, complex_matrix_condition_9, valuation_root_condition_1, NormalizedWeightCoordinates, BoundedCentralizerWitness, iterated_ratio_closure, Submodule.mem_sup, dot_killing_mul_vec_eq_trace_2]
  repeat' refine bounded_relation_complexity_and ?_ ?_
  all_goals exact HasBoundedRelationComplexity.up inferInstance (by decide)

theorem transfer_definable_iff_from_distinguished_model (finite_closure_of_mul_sub_mul : finite_valuation_hypothesis) {F : ℕ → ℕ} (g : GradedFractionGenerators F) : admissible_growth (mem_succ_of_bounded_iteration F) := fun _ _ _ _ _ _ _ b => have := finite_closure_of_mul_sub_mul.product_coordinate_model_of_automorphic_norm g b; valuation_bound_of_radius (product_coordinate_model_of_automorphic_norm g b)
theorem admissible_growth_of_valuation (finite_closure_of_mul_sub_mul : finite_valuation_hypothesis) : admissible_growth (A 99) := fun _ _ _ _ _ _ _ b => have := finite_closure_of_mul_sub_mul.coordinate_row_pairing b; valuation_bound_of_radius (coordinate_row_pairing b)
theorem valuation_growth_of_local_bounds (bifiltration_and_deriv_compatibility_of_over : lie_algebra_eq_and_is_killing) (v2 : paired_coordinate_map_2) (finite_closure_of_mul_sub_mul : finite_valuation_hypothesis) : tagged_matrix_uniform_bound (A 100) :=
  (valuation_growth_of_admissible_growth bifiltration_and_deriv_compatibility_of_over v2 (legendre_parameter 99) (admissible_growth_of_valuation finite_closure_of_mul_sub_mul)).mono fun R => (Function.iterate_add_apply _ 1 99 R).ge
theorem nonzero_intertwining_implies_approximation (bifiltration_and_deriv_compatibility_of_over : lie_algebra_eq_and_is_killing) (v2 : paired_coordinate_map_2) (finite_closure_of_mul_sub_mul : finite_valuation_hypothesis) {F : ℕ → ℕ} (g : GradedFractionGenerators F) : tagged_matrix_uniform_bound (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F)) :=
  stable_field_bound bifiltration_and_deriv_compatibility_of_over v2 ⟨g.mono.iterate 99, fun R => (g.le R).trans (Function.id_le_iterate_of_id_le (fun x =>
    (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) 9 x).trans (g.le x)) 98 _)⟩ (transfer_definable_iff_from_distinguished_model finite_closure_of_mul_sub_mul g)

end PolynomialMethods.prime_measure_bound_condition_1
