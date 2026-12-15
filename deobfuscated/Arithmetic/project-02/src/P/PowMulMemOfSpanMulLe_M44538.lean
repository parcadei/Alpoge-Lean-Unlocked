import P.Bounded_M94421

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor

namespace ValuedFieldGeometry
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem mul (h : has_rational_function_value q f a) (h' : has_rational_function_value q g b) : has_rational_function_value q (f * g) (a * b) := has_rational_function_value_mul q h h'

theorem pow (h : has_rational_function_value q f a) (m : ℕ) : has_rational_function_value q (f ^ m) (a ^ m) := has_rational_function_value_pow q h m

theorem exi_104 (h : has_rational_function_value q f a) (h' : a ≠ 0) : has_rational_function_value q f⁻¹ a⁻¹ := rational_function_value_inv q bound_index.dedekind_integrality h h'

theorem plane_interpolation_bound (h : has_rational_function_value q f a) (h' : has_rational_function_value q g b) (e : f = g) : a = b :=
  rational_function_value_unique q bound_index.dedekind_integrality h (e ▸ h')

theorem pow_mul_mem_of_span_mul_le (h : has_rational_function_value q f a) : f ∈ localRing_1 (combine_projector_height_bounds q) := mem_local_ring_of_value q h

theorem ex (h : f ∈ localRing_1 (combine_projector_height_bounds q)) : ∃ a, has_rational_function_value q f a := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨_, a, rfl, rfl⟩

theorem lattice_condition_mul_vec_iff (h : has_rational_function_value q f a) : a ≠ 0 ↔ is_unit_at (combine_projector_height_bounds q) f := by
  obtain ⟨φ, hφ, h_le_170⟩ := (bound_index.dedekind_integrality X L q).1
  obtain ⟨m, rfl⟩ := (hφ _ _).1 h
  exact h_le_170 _

theorem valuation_comparison_of_linear_forms {n : ℕ} {s : Fin n → X.functionField} {u : X.functionField} (h : IntegralDifferentialBasis (combine_projector_height_bounds q) s u) :
    ∃ a : Fin n → L, (∀ i, has_rational_function_value q (u * s i) (a i)) ∧ ∃ i, a i ≠ 0 := by
  choose a ha using fun i => ex (h.1 i)
  obtain ⟨i, hi⟩ := h.2
  exact ⟨a, ha, i, (lattice_condition_mul_vec_iff (ha i)).2 hi⟩

end ValuedFieldGeometry
end w_arith.UniformTestBounds.separates_subsets
