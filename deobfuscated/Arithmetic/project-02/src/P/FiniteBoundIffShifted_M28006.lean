import P.ExistsCountableCompatibleExtension_M14867

noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

def genus_rank_bound (g r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E], finrank ℚ F ≤ r → ∀ (A : Subalgebra F F⸨X⸩) (S : Finset (FinitePlace F)), laurent_genus_condition g A →
  (∀ w ∉ S, GoodReduction_1 g A w.1) → ∀ m : ℕ, 0 < m → laurent_subalgebra_height_bound m (exists_countable_compatible_extension A E) (m * finrank F E *
    (a * finite_place_set_weight (S : Set (FinitePlace F)) + b * Real.log |(NumberField.discr F : ℝ)| + B))

theorem finite_bound_iff_shifted (g r : ℕ) (ε B : ℝ) : genus_rank_bound_1 g r ε B ↔ genus_rank_bound g r (1 + ε) (1 + ε) B := by
  simp only [genus_rank_bound_1, genus_rank_bound, mul_add (1 + ε)]

def exceptional_place_bound : Prop := ∀ a < (1 : ℝ), ∀ b B, ¬ genus_rank_bound 2 1 a b B

def not_genus_rank_bound_of_lt_one : Prop := ∀ b < (1 : ℝ), ∀ a B,
  ¬ genus_rank_bound 2 2 a b B ∧ ∀ r, 2 ≤ r → ¬ genus_rank_bound (2 * r - 1) r a b B

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
