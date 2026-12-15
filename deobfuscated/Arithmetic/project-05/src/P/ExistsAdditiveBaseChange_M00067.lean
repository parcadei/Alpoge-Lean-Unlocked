import Mathlib.NumberTheory.Height.NumberField
import P.ExistsTorsionScalarTranslate_M79049

section

open ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1

open NumberField Height Matrix Module

variable {g : ℕ}

noncomputable def theta_constant (Ω : Matrix (Fin g) (Fin g) ℂ) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) :
    ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + (c.1 i : ℂ) / 8) ⬝ᵥ
    (Ω *ᵥ (fun i => n i + (c.1 i : ℂ) / 8) + fun i => (c.2 i : ℂ) / 4)))

def period_matrix_height_condition (H : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ (L : faltings_data) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), theta_constant Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ H ∧ mulHeight y ≤ H

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1

theorem exists_additive_base_change {K : faltings_data} (X : AbelianVariety_2 K) (σ : K →+* ℂ) :
    ∃ (U : _) (t : Fin (faltings_bound X) → _) (u : _ →+ integral_realization_type X σ),
      SurjectiveSectionParametrization (U := U) t u := by
  obtain ⟨c⟩ := nonempty_local_expansion_coordinates K ⟨X.X, X.grp, X.proper, X.integral⟩
  obtain ⟨u, h⟩ := c.exp σ
  exact ⟨c.U, c.t, u, h.1, h.2, h.3, h.4⟩

end NumberFieldEmbeddings_1

end
