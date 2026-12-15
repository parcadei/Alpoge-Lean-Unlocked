module
public import P.ExtensionDegreeCondition_M52356
public import P.NatFunctionGrowthCondition_M78596

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open NumberField Module Real AbcStatement_1 Height
open Corollaries_1.is_local_equation_pair Corollaries_1.Curves_1 Corollaries_1.DedekindExtensions_1 Corollaries_1.DifferentialMatrixModel w_arith.V.EffectiveForm_1

def auxiliary_size_bound (B : ℕ) : ℕ := B + 10200

def height_bound_constant_1 (B : ℕ) : ℕ := 136 * (2 * auxiliary_size_bound B ^ 2 + 10)

def combined_extension_degree_bound (R C : ℕ → ℕ → ℕ) (U : ℕ → ℕ) (B : ℕ) : ℕ :=
  dedekind_size_bound (auxiliary_size_bound B ^ 2) (R (auxiliary_size_bound B ^ 2) (height_bound_constant_1 B))
      (C (auxiliary_size_bound B ^ 2) (height_bound_constant_1 B) + 10) +
    2 * (2 * auxiliary_size_bound B) *
      (B + valuation_size_bound_2 (2 * auxiliary_size_bound B) (U (4 * (4 * (2 * auxiliary_size_bound B) + 1) ^ 3))) + 1

def uniform_real_bound (R C : ℕ → ℕ → ℕ) (U : ℕ → ℕ) (B : ℕ) : ℕ :=
  B + 2 + combined_extension_degree_bound R C U (B + 2) + 1

def dimension_degree_bound (M t : ℕ) : ℕ := (2 * M + 2) * (t + 1) + (2 * M ^ 2 + 3 * M + 2)

def growth_cutoff (G : ℕ → ℕ) : ℕ :=
  uniform_real_bound (fun M t => G (dimension_degree_bound M t) + M) (fun M t => G (dimension_degree_bound M t) + 1)
    (fun c => G (c + 2)) (G 7)

def pair_product_coordinates {K : Type} [Field K] {M : ℕ} (e e' : Fin M → K) :
    (Fin M ⊕ Fin M) ⊕ (Fin M × Fin M ⊕ Fin M × Fin M) → K :=
  Sum.elim (Sum.elim e e') (Sum.elim (fun p => e p.1 - e p.2) fun p => e' p.1 - e' p.2)

def witt_coordinate_lift_of_vector_1 {K : Type} [Field K] {M : ℕ} (e : Fin M → K) (x : K) : Unit ⊕ Fin M → K :=
  Sum.elim (fun _ => x) fun a => x - e a

def local_valuation_property : Prop :=
  ∀ (G : ℕ → ℕ) (g M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (T : Set K),
    degree_bound_condition_1 G → 2 * M ^ 2 + 3 * M + 2 ≤ g → finrank ℚ K ≤ g → (G g + M : ℕ) < T.encard →
      ∃ x ∈ T, (∀ a, x ≠ e a) ∧ projective_integrality_at (pair_product_coordinates e e') (witt_coordinate_lift_of_vector_1 e x) (fun _ _ => 1)
        (1 / ((g : ℝ) + 1) * (∑ j, logHeight₁ (pair_product_coordinates e e' j) +
          ∑ l, logHeight₁ (witt_coordinate_lift_of_vector_1 e x l)) + (log |(discr K : ℝ)| / (g + 1) + G g))

def real_height_condition_1 : Prop :=
  ∀ (M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (x : K) (E : ℝ), 0 < M →
    admissible_tuple e → admissible_tuple e' → (∀ a, x ≠ e a) →
      projective_integrality_at (pair_product_coordinates e e') (witt_coordinate_lift_of_vector_1 e x) (fun _ _ => 1) E →
        finrank ℚ K * exists_large_parameter_threshold e e' x ≤ E

def real_height_condition : Prop :=
  ∀ (G : ℕ → ℕ) (M t : ℕ), 0 < M → degree_bound_condition_1 G →
    dimension_bound_condition_1 M 2 t (G (dimension_degree_bound M t) + M) (G (dimension_degree_bound M t) + 1)

def real_height_condition_2 : Prop := local_valuation_property → real_height_condition_1 → real_height_condition

def real_number_field_estimate : Prop :=
  exists_integral_model_1 → sharp_uniform_mordell_count → ∀ G : ℕ → ℕ, nat_function_growth_condition_2 G → squarefree_sextic_solution_card_bound (G 7)

end Corollaries_1.ArithmeticHeights_1
