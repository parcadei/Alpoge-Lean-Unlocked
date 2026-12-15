import Mathlib.Algebra.Module.StablyFree.Basic
import P.ExistsBoundedCounterexampleCondition_M79665
import P.CompatiblePolynomialPresentation_M27302

section

open ExplicitBounds_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds
namespace NumberFieldEmbeddings_1

open Matrix Submodule

section
variable {F ι : Type} [Field F] [Fintype ι] {R : Set (ι → F)}

theorem mem_span_iff_orthogonal {w : ι → F} :
    w ∈ span F R ↔ ∀ d, (∀ r ∈ R, d ⬝ᵥ r = 0) → d ⬝ᵥ w = 0 := by
  classical
  refine ⟨fun h d k => span_le (p := LinearMap.ker (dotProductBilin F F d)) |>.2 k h, fun h =>
    by_contra fun o => ?_⟩
  obtain ⟨φ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem o inferInstance
  have e (v) : (fun i => φ (Pi.single i 1)) ⬝ᵥ v = φ v := by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [dotProduct, mul_comm]
  exact h₁ (e w ▸ h _ fun r hr => (e r).trans (h₂.le (mem_map_of_mem (subset_span hr))))

end

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1

theorem CompatiblePolynomialPresentation.uniformization_kernel_comparison {K : faltings_data} {x : intermediate_field_type} {A B : AbelianVariety_2 K}
    (h : CompatiblePolynomialPresentation x A) (k : CompatiblePolynomialPresentation x B) :
    Isomorphic_1 A B := by
  obtain ⟨-, -, c, z, h⟩ := h
  obtain ⟨-, -, c', z', k⟩ := k
  exact affine_cover_comparison c c' (fun y => (h y).trans (k y).symm) z z'

end NumberFieldEmbeddings_1

end
