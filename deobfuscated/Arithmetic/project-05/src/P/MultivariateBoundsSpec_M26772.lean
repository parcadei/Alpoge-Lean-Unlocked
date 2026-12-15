module
public import P.PointXCoord_M93409
public import P.CoordinateMinor_M82343
public import P.DegreeHeightCondition_M54094

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField Height Real Module MvPolynomial AbcStatement_1 w_arith.V.EffectiveForm_1 is_local_equation_pair IntegralWeierstrassModels_1

def ideal_coordinate_condition {N m : ℕ} (g : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N) : Prop :=
  (∀ p : MvPolynomial (Fin m) ℚ, rename I p ∈ P → p = 0) ∧
    ∀ a, ∃ H : MvPolynomial (Option (Fin m)) ℤ, H ≠ 0 ∧ Bounded_1 g H ∧
      aeval (fun o : Option (Fin m) => o.elim (X a) fun j => X (I j)) H ∈ P

def multivariate_bounds_spec (B : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    rational_ideal_condition P → ideal_coordinate_condition g P I → ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) →
    ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), ideal_point_condition P e →
      admissible_tuple e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
        Exceptional_1 (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, family_height (update_coordinates (S i) e (x i)) ≤ coordinate_family_height S e x +
            (1 / (g + 1) : ℝ) * family_height (extended_coordinate_tuple e x) +
              C g (finrank ℚ L) * (1 + log |(discr L : ℝ)|)

def binary_polynomial_bound_condition (B : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    rational_ideal_condition P → ideal_coordinate_condition g P I →
    ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), ideal_point_condition P e →
      admissible_tuple e → (∀ i a, x i ≠ e a) →
        Exceptional_1 (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, family_height (translate_family e (x i)) ≤ vector_pair_norm e x +
            (1 / (g + 1) : ℝ) * family_height (extended_coordinate_tuple e x) +
              C g (finrank ℚ L) * (1 + log |(discr L : ℝ)|)

def polynomial_bound_comparison (B C : ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    rational_ideal_condition P → ideal_coordinate_condition g P I → ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g → ∀ (e : Fin N → L) (x : Fin k → L),
      ideal_point_condition P e → admissible_tuple e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
        Exceptional_1 (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, family_height (update_coordinates (S i) e (x i)) ≤ coordinate_family_height S e x +
            (1 / (g + 1) : ℝ) * family_height (extended_coordinate_tuple e x) +
              log |(discr L : ℝ)| / finrank ℚ L + C g

def unary_polynomial_bound_condition (B C : ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    rational_ideal_condition P → ideal_coordinate_condition g P I →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g → ∀ (e : Fin N → L) (x : Fin k → L),
      ideal_point_condition P e → admissible_tuple e → (∀ i a, x i ≠ e a) →
        Exceptional_1 (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, family_height (translate_family e (x i)) ≤ vector_pair_norm e x +
            (1 / (g + 1) : ℝ) * family_height (extended_coordinate_tuple e x) +
              log |(discr L : ℝ)| / finrank ℚ L + C g

def genus_add_three_pow_self (g : ℕ) : ℕ := (g + 3) ^ (g + 3)

def number_field_parameter_bound_3 (B : ℕ → ℕ) (g : ℕ) : ℕ := B (genus_add_three_pow_self g)

def specialized_degree_bound (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := C (genus_add_three_pow_self g) d

def polynomial_bound_at_genus (C : ℕ → ℕ) (g : ℕ) : ℕ := C (genus_add_three_pow_self g)

def number_field_mvpoly_condition : Prop := ∀ B C, bombieri_lang_height_bound_4 B C →
  multivariate_bounds_spec (number_field_parameter_bound_3 B) (specialized_degree_bound C)

def number_field_mvpoly_property : Prop := ∀ B C, multivariate_bounds_spec B C → binary_polynomial_bound_condition B C

def number_field_mvpoly_criterion : Prop := ∀ B C, w_arith.V.EffectiveHeightBounds.degree_height_condition_1 B C →
  polynomial_bound_comparison (number_field_parameter_bound_3 B) (polynomial_bound_at_genus C)

def number_field_mvpoly_hypothesis : Prop :=
  ∀ B C, polynomial_bound_comparison B C → unary_polynomial_bound_condition B C

def number_field_mvpoly_relation : Prop :=
  Computable genus_add_three_pow_self ∧ (∀ B : ℕ → ℕ, Computable B → Computable (number_field_parameter_bound_3 B)) ∧
    ∀ C : ℕ → ℕ → ℕ, Computable₂ C → Computable₂ (specialized_degree_bound C)

end Corollaries_1
