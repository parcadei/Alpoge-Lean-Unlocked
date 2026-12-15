module
public import P.PrimeFieldCompatibility_M69225

@[expose] public section

noncomputable section
namespace w_arith.quadratic_field_conjugate_height_bound.Frame.Local_1
open Polynomial NumberField Module w_arith.quadratic_field_conjugate_height_bound.Frame

def polynomial_height_condition_29 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F[X]), interior_coefficients g ≠ 0 →
  (Function.support fun w : FinitePlace F => Real.log (polynomial_absolute_size_2 w.1 g)).Finite ∧
    (g.natDegree.factorial : ℝ) * number_field_polynomial_height g =
      ∑ v : InfinitePlace F, v.mult * Real.log (polynomial_absolute_size_2 v.1 g) + ∑ᶠ w : FinitePlace F, Real.log (polynomial_absolute_size_2 w.1 g)

def polynomial_extension_conclusion : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  (Function.support fun w : FinitePlace F => Real.log (w x)).Finite ∧
    ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0

def finite_place_log_sum_nat_inv : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 1 ≤ n →
  (Function.support fun w : FinitePlace F => Real.log (max 1 (w (n : F)⁻¹))).Finite ∧
    ∑ᶠ w : FinitePlace F, Real.log (max 1 (w (n : F)⁻¹)) = finrank ℚ F * Real.log n

def polynomial_degree_condition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Finite ι] (x : ι → F),
  (∀ i, x i ≠ 0) → ∀ q : FinitePlace F → ι, (Function.support fun w : FinitePlace F => Real.log (w (x (q w)))).Finite

end w_arith.quadratic_field_conjugate_height_bound.Frame.Local_1
