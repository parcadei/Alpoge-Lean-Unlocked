module
public import P.PadicCoordinateEval_M43401
public import P.Bounded_M51105

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1
open MvPolynomial NumberField Module AbcStatement_1
open w_arith.translated_modular_norm (number_field_log_bound)
open w_arith.V.EffectiveForm_1 (Num_100 Bounded_1)

def polynomial_system_local_height_estimate (G : ℕ → ℕ) : Prop :=
  Num_100 G ∧ ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι)
    (β : φ → ι) (s : ℕ), 0 < s → Fintype.card ι ≤ s → Fintype.card ζ ≤ s → Fintype.card φ ≤ s →
    (∀ q ∈ S, Bounded_1 s q) → polynomial_ideal_relation (Ideal.span S) z β s →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), number_field_log_bound F ≤ J / G s →
        vanishes_on_ideal_1 (Ideal.span S) t → (∀ f i, ht (t (z f i)) ≤ s * J) → (∀ f, ht (t (β f)) ≤ s * J) →
        (∀ f, t (β f) ≠ 0) →
        (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (J / G s)) →
        place_selection_height (fun f => t (β f)) a b < J / s

end w_arith.scalar_extension_condition_1
