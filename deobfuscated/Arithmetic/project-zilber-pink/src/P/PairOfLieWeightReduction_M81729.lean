import P.PadicComplexValuation_M53575

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row
open Matrix
open W (valuative_differential_condition)
open finite_scale_index.Lie (exists_integral_commutator_expansion)
def prime_matrix_condition_12 : Prop := lie_valuation_induction fun {n} L K _ I => ∀ h_arg_3013, ∀ a ∈ I, ∀ h h_arg_9587, LieWeightReduction L I h_arg_3013 a h h_arg_9587 → ∀ b ∈ h_arg_3013, ∃ x ∈ exists_maximal_ideal_of_valuation L I a, ∀ (m : ℕ)
  (ρ : complex_coordinate_condition n K →ₗ[K] transform_compatible m K), (∀ u v, ρ (exists_integral_commutator_expansion L K u v) = ρ u * ρ v - ρ v * ρ u) → (ρ b).charpoly = (ρ x).charpoly
def pair_of_lie_weight_reduction : Prop := ∀ (D : IsHypersurfacePresentation) (l : ℕ) [Fact l.Prime] (ε : transform_compatible D.n (weighted_integrality_condition l)) h_arg_3013, ∀ a ∈ LinearMap.range ε.mulVecLin, ∀ h h_arg_9587, ∀ y ∈ D.X,
  valuative_differential_condition D → (¬ ∃ g m, Nonempty (Sym_100.SeparatingFormFamily D.L D.y₀ g m)) → satisfies_hypersurface_equations D ε → LieWeightReduction D.L (LinearMap.range ε.mulVecLin) h_arg_3013 a h h_arg_9587 →
  hypersurface_polynomial_compatibility D y ε h_arg_3013 → Pair D.L (LinearMap.range ε.mulVecLin) a h_arg_9587
end finite_scale_index.indexed_polynomial_row
