import P.DifferentialWeierstrassCoordinates_M32608
import P.ExistsMaximalIdealOfValuation_M21504
import P.HomogeneousRelationsChangeBasis_M56365
import P.TendstoOfFlatValuationTransfer_M35207

set_option autoImplicit false
namespace UniformBounds_1.IndependentFieldGenerators
open Submodule Set
open scoped Pointwise

theorem coordinate_derivation_identity {k R τ κ : Type} [Field k] [Field R] [Algebra k R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → R) (D : τ ⊕ κ → Derivation k R R)
    (h : ∀ a b, D a (t b) = if a = .inl b then 1 else 0) (f : Option κ → R) (n0 : f none ≠ 0) :
    exists_auxiliary_polynomial_degree_bound (D <| .inr ·) f = f none ^ (Fintype.card κ + 1) * ValuedFieldExtensions_3.DifferentialGeneratingSystem.exists_section_derivative_matrix D (Sum.elim t fun b => f (some b) / f none) :=
  (det_derivation_eq_pow_mul_det_div (fun a => D (.inr a)) f n0).trans (congrArg (_ * ·) (det_aeval_ne_zero_of_independent (Matrix.of fun a b => D a (Sum.elim t (fun b => f (some b) / f none) b)) h).symm)

theorem addition_formula_derivatives : UniformBounds_1.arithmetic_family_specialization_condition := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C hp f₀ fr hC M x θ e N a m l j J d dyadic_quadratic_valuation_bound ha hm hq blo_104 hN _ hl H
  obtain ⟨C₀, h₀⟩ := ValuedFieldExtensions_3.DifferentialGeneratingSystem.valuation_extension_condition_holds_3 p k Ω _ _ _ hp f₀
  have homogeneous_relations_change_basis := ValuedFieldExtensions_3.DifferentialGeneratingSystem.homogeneous_relations_change_basis p k R _ _ _ hp fr C
  obtain ⟨q, eq⟩ : ∃ q, q = m * j := ⟨_, rfl⟩
  rw [← eq] at hq
  subst hq
  have E : GermExpressionBound Ω (D <| .inr ·) x θ a 1 = span Ω {θ ^ a} * directional_polynomial_function_condition Ω (D <| .inr ·) x * map_aeval_eq_zero_of_ker_le Ω x := by
    rw [GermExpressionBound, pow_one, show a - 1 * (Fintype.card κ + 1) = 1 by omega, pow_one]
  have E' : span Ω {θ ^ a} * directional_polynomial_function_condition Ω (D <| .inr ·) x * map_aeval_eq_zero_of_ker_le Ω x = span Ω ({θ ^ a} * range (fun I : Option κ → Fin M => exists_auxiliary_polynomial_degree_bound (D <| .inr ·) (x ∘ I)) * range x) := by
    rw [← span_mul_span, ← span_mul_span]; rfl
  intro h hh
  rw [E, E'] at hh
  rw [E]
  refine lead hC.lin (fun h m => ?_) h hh
  obtain ⟨_, m', _, ⟨i, rfl⟩, rfl⟩ := Set.mem_mul.1 m
  obtain ⟨_, m'', _, ⟨I, rfl⟩, rfl⟩ := Set.mem_mul.1 m'
  rw [mem_singleton_iff.1 m'']
  by_cases wei_121 : exists_auxiliary_polynomial_degree_bound (D <| .inr ·) (x ∘ I) = 0
  · exact ⟨0, zero_mem _, fun c => by rw [smul_zero, map_zero]; exact (mul_eq_zero_of_right _ (mul_eq_zero_of_left (mul_eq_zero_of_right _ wei_121) _)).symm⟩
  obtain ⟨l', lt, d', md', P, P0, hP, component_mul_projection_apply⟩ := H I wei_121
  have n0 : (x ∘ I) none ≠ 0 := det_ne_zero_of_field_tower (fun a => D (.inr a)) (x ∘ I) wei_121
  have weighted_idempotent_presentation := coordinate_derivation_identity (algebraMap Ω R ∘ t) D (fun a b => fr.dual a (.inl b)) (x ∘ I) n0
  obtain ⟨C', hC', assemble_modular_levels⟩ := homogeneous_relations_change_basis _ hC (right_ne_zero_of_mul fun z => wei_121 (weighted_idempotent_presentation.trans z))
  have summand_witt_lift : ∀ i, x i ∈ map_aeval_eq_zero_of_ker_le Ω x := fun i => subset_span ⟨i, rfl⟩
  have matrix_reduction_of_auxiliary_bounds := dyadic_quadratic_valuation_bound.cert
  rw [add_assoc] at matrix_reduction_of_auxiliary_bounds
  exact exists_quartic_duplication_matrix hC'.lin (ValuedFieldExtensions_3.DifferentialGeneratingSystem.exists_iterate_close_to_constant h₀ hC') hC.lin (top (ValuedFieldExtensions_3.DifferentialGeneratingSystem.exists_iterate_close_to_constant h₀ hC)) assemble_modular_levels matrix_reduction_of_auxiliary_bounds ha hm eq blo_104 hN hl (fun b => (mul_div_cancel₀ _ n0).symm) (fun b => summand_witt_lift _) (summand_witt_lift i)
    (subset_span ⟨I, rfl⟩) weighted_idempotent_presentation lt md' P0 hP component_mul_projection_apply
end UniformBounds_1.IndependentFieldGenerators
