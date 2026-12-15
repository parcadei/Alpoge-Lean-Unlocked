module
public import P.BinaryMapArithmeticCondition_M31937
public import P.NumberRingIdealFactorizationCondition_M07829
public import P.WeierstrassIntegralityCondition_M97360
public import P.DedekindFieldHypothesis_M49273
public import P.DedekindArithmeticCondition_M61146
public import P.IntegralZeroSetBounds_M77382

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def ideal_norm_bound_4 (C : ℕ → ℕ) : Prop :=
  ∀ δ : ℕ, 2 ≤ δ → ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousBinaryMap F δ)
    (x : Fin (δ ^ j) → Fin 2 → F), pair_family_condition x → (∀ i, f.projective_iterates_proportional (x i)) →
      pair_family_height_1 x ≤ (C δ : ℝ) * ((δ ^ j : ℕ) : ℝ) * j * f.size

def number_field_height_bound_8 (C : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousBinaryMap F δ) (x : Fin 2 → F),
    f.projective_iterates_proportional x → logHeight x ≤ (C δ : ℝ) * f.size

def number_field_bound_function_condition (C : ℕ → ℕ) : Prop :=
  ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ →
      log |(discr F : ℝ)| ≤ (C d : ℝ) * J

def bounded_log_height_encard_bound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def dedekind_degree_bound_4 (C : ℕ → ℕ) : Prop :=
  ∀ k, 13 ≤ k → ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F), pair_family_condition x →
    pair_family_height x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (permuted_coordinate_product x) - pair_family_height_1 x) +
      10 * k ^ 2 * pair_family_height_1 x + (C k : ℝ) * finrank ℚ F

def polynomial_growth_condition_4 (n : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousBinaryMap F δ),
    f.RelatedMatrixImages → (finrank ℚ F : ℝ) ≤ 1 / ((n δ : ℝ) + 1) * f.size → ∀ u : Fin k → Fin 2 → F,
      (∀ i, f.projective_iterates_proportional (u i)) → (∀ s, pair_family_condition (choice f u s)) →
        ∃ s, 1 / ((n δ : ℝ) + 1) * k ^ 4 * f.size ≤ pair_family_height (choice f u s)

def arithmetic_index_bound_1 (n : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousBinaryMap F δ),
    binary_map_arithmetic_condition f → (finrank ℚ F : ℝ) ≤ 1 / ((n δ : ℝ) + 1) * f.size → ∀ u : Fin k → Fin 2 → F,
      (∀ i, f.projective_iterates_proportional (u i)) → (∀ s, pair_family_condition (choice f u s)) →
        ∃ s, 1 / ((n δ : ℝ) + 1) * k ^ 4 * f.size ≤ pair_family_height (choice f u s)

def uniform_ideal_bound_9 (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ δ, 1 ≤ δ → ∀ k E e, e ≤ E → ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, binary_form_degree_condition G e →
    ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousBinaryMap F δ), ¬ f.binary_map_bound_condition (B δ k E) → ∃ u : Fin k → Fin 2 → F,
      (∀ i, f.projective_iterates_proportional (u i)) ∧ ∀ s, pair_family_condition (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0

def homogeneous_family_growth_bound (B : ℕ → ℕ → ℕ) (δ d : ℕ) : ℕ := 2 * δ + 3 + ∑ d' ∈ Finset.range (d + 1), B δ d'

def polynomial_growth_dedekind_ideal_condition : Prop :=
  ∀ B : ℕ → ℕ → ℕ, (∀ δ, 2 ≤ δ → ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : HomogeneousBinaryMap F δ, f.RelatedMatrixImages → f.binary_map_bound_condition (B δ d)) →
  ∀ δ, 2 ≤ δ → ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : HomogeneousBinaryMap F δ, f.binary_map_bound_condition (homogeneous_family_growth_bound B δ d)

def prime_ideal_bound_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ),
    (∀ δ, 2 ≤ δ → ∀ f : HomogeneousBinaryMap F δ, binary_map_arithmetic_condition f → f.binary_map_bound_condition (B δ)) →
      ∀ δ, 2 ≤ δ → ∀ f : HomogeneousBinaryMap F δ, f.binary_map_bound_condition (B δ + 2)

def arithmetic_bound_condition_5 (E C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k, 4 ≤ k → ∀ d n, ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ), e ≤ E k d n ∧ binary_form_degree_condition G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, pair_family_condition x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (permuted_coordinate_product x) ≤ pair_family_height_1 x + 1 / ((n : ℝ) + 1) * pair_family_height x + log |(discr F : ℝ)| +
          (C k d n : ℝ)

def joint_arithmetic_bounds_1 (E C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k, 4 ≤ k → ∀ d n, ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ), e ≤ E k d n ∧ binary_form_degree_condition G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, pair_family_condition x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (permuted_coordinate_product x) ≤ pair_family_height_1 x + 1 / ((n : ℝ) + 1) * pair_family_height x +
          (C k d n : ℝ) * (1 + log |(discr F : ℝ)|)

end w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1
