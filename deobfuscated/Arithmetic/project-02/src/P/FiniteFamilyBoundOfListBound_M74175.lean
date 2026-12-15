module
public import P.VanishingOfOppositeLinearForms_M23309

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Core
open w_arith

def finite_family_finiteness_condition : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, DifferentialHypotheses ι κ φ n s k J₀ Q

theorem finite_family_bound_of_list_bound {constantSizeC_1 : ℕ → ℕ} (hM : exists_polynomial_trace_realization_2) (hC : constant_size_condition constantSizeC_1) : finite_family_finiteness_condition := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 abv_100
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 abv_100
  obtain ⟨J₀, Q, hH⟩ := exists_uniform_polynomial_trace_realization hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

end w_arith.exists_symplectic_action_with_shift.Core
