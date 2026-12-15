import P.ExistsGeometricBoundOfGenerators_M40116

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open Fintype (card)

def split_system_bounds {s r : ℕ} {φ : Type} [Fintype φ] (D W T θ e t g : ℕ) (P : SplitIndexSystem s r φ)
    (𝓛 : PointedFieldExtension (Fin s) r) : Prop :=
  P.RankLevelSizeBounds W T θ g ∧ 𝓛.Pol_100 g ∧ s + r + D + W + T + e + t + card φ ≤ g

def split_system_polynomial_image_condition : Prop := ∀ (s r : ℕ) (φ : Type) [Fintype φ],
  card (polynomial_index_family s r φ) ≤ (card φ + 1) * (s + r + 2) ^ 3

def bounded_mul_prod_pow_sub : Prop := bombieri_lang_height_conjecture_1 → ∀ (σ ι : Type) [Fintype ι] (F : ι → MvPolynomial σ ℤ)
  (a : MvPolynomial σ ℤ) (N B b : ℕ) (k : ι → ℕ), Bounded_1 b a → (∀ i, Bounded_1 B (F i)) →
    Bounded_1 (b + card ι * (N * B)) (a * ∏ i, F i ^ (N - k i))

def quadratic_polynomial_bound : Prop := bombieri_lang_height_conjecture_1 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
    ∀ i, Bounded_1 (3 * (g + 2) ^ 2) (split_index_polynomial P 𝓛 i)

def polynomial_divisibility_condition_2 : Prop := bombieri_lang_height_conjecture_1 → bounded_mul_prod_pow_sub → quadratic_polynomial_bound →
  ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r),
    split_system_bounds D W T θ e t g P 𝓛 → Bounded_1 ((g + 2) ^ 20) (exists_denominator_of_polynomial_relation P 𝓛 g) ∧
      ∀ k a, Bounded_1 ((g + 2) ^ 4) a → Bounded_1 ((g + 2) ^ 20) (exists_affine_germ_fraction P 𝓛 g k a)

def auxiliary_complexity_bounds : Prop := bombieri_lang_height_conjecture_1 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
    (∀ l : Fin s ⊕ Fin r, Bounded_1 ((g + 2) ^ 4) (exists_geometric_bound_of_generators (γ := 𝓛.γ) (φ := φ) l)) ∧
    (∀ (l : Fin s ⊕ Fin r) (k : Fin s), Bounded_1 ((g + 2) ^ 4) (distance_sq_extrapolation_bound (γ := 𝓛.γ) (φ := φ) l k)) ∧
    (∀ a, Bounded_1 ((g + 2) ^ 4) (eventually_norm_sub_fderiv_le_second_variable (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ a, Bounded_1 ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)), Bounded_1 ((g + 2) ^ 4) (matrix_entry_poly (γ := 𝓛.γ) j f q)) ∧
    (∀ j f i, Bounded_1 ((g + 2) ^ 4) (split_coordinate_poly (γ := 𝓛.γ) P j f i)) ∧
    (∀ f l, Bounded_1 ((g + 2) ^ 4) (source_coordinate_polynomial P 𝓛 f l)) ∧
    (∀ f l, Bounded_1 ((g + 2) ^ 4) (target_coordinate_polynomial P 𝓛 f l)) ∧ ∀ f, Bounded_1 ((g + 2) ^ 4) (parameter_polynomial P 𝓛 e t f)

def split_indexed_coordinate_poly_bound : Prop := bombieri_lang_height_conjecture_1 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
    ∀ j f l i, Bounded_1 ((g + 2) ^ 4) (split_index_coordinate_polynomial P 𝓛 j f l i)

def coordinate_poly_bound_of_split_system : Prop := bombieri_lang_height_conjecture_1 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
    ∀ j f, Bounded_1 ((g + 2) ^ 4) (coordinate_poly_1 P 𝓛 D T j f)

def coordinate_complexity_bound : Prop := bombieri_lang_height_conjecture_1 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
    ∀ i, Bounded_1 ((g + 2) ^ 20) (universal_bounded_polynomial (φ := φ) 𝓛 i)

def substitution_and_option_coordinate_bounds : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] [DecidableEq φ]
  (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r),
    (∀ k a, Bounded_1 ((g + 2) ^ 4) a → Bounded_1 ((g + 2) ^ 20) (exists_affine_germ_fraction P 𝓛 g k a)) →
    (∀ a, Bounded_1 ((g + 2) ^ 4) (eventually_norm_sub_fderiv_le_second_variable (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ a, Bounded_1 ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)), Bounded_1 ((g + 2) ^ 4) (matrix_entry_poly (γ := 𝓛.γ) j f q)) →
    (∀ j f i, Bounded_1 ((g + 2) ^ 4) (split_coordinate_poly (γ := 𝓛.γ) P j f i)) →
    (∀ f l, Bounded_1 ((g + 2) ^ 4) (source_coordinate_polynomial P 𝓛 f l)) →
    (∀ f l, Bounded_1 ((g + 2) ^ 4) (target_coordinate_polynomial P 𝓛 f l)) → (∀ f, Bounded_1 ((g + 2) ^ 4) (parameter_polynomial P 𝓛 e t f)) →
    (∀ j f l i, Bounded_1 ((g + 2) ^ 4) (split_index_coordinate_polynomial P 𝓛 j f l i)) →
    (∀ j f, Bounded_1 ((g + 2) ^ 4) (coordinate_poly_1 P 𝓛 D T j f)) →
    (∀ j f i, Bounded_1 ((g + 2) ^ 20) (variable_substitution_1 P 𝓛 g j f i)) ∧
      ∀ o f, Bounded_1 ((g + 2) ^ 20) (option_coordinate_poly P 𝓛 D W T e t g o f)

def multivariate_polynomial_condition_21 : Prop := ∀ (R : Type) [CommRing R] (ι : Type) [Fintype ι] (F : ι → R) (N : ℕ)
  (k : ι → ℕ) (E a : R), (∀ i, k i ≤ N) → E * ∏ i, F i ^ N = 1 →
    E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = a

def split_system_coefficient_condition : Prop := ∀ (s r : ℕ) (φ γ R : Type) [CommRing R] (P : SplitIndexSystem s r φ) (c : γ → R)
  (x : polynomial_index_family s r φ → R) (z : WeightedLevelRepresentation s r φ R), (∀ l k, z.ν l k = eval_nested_mv_polynomial c x (distance_sq_extrapolation_bound l k)) →
    (∀ j l k, eval_nested_mv_polynomial c x (P.valuation_comparison_of_linear_forms (polynomial_level_representation (γ := γ)) j l k) = P.valuation_comparison_of_linear_forms z j l k) ∧
      ∀ j, eval_nested_mv_polynomial c x (split_index_polynomial_1 (γ := γ) P j) = ((P.valuation_comparison_of_linear_forms z j).submatrix finSumFinEquiv.symm id).det

def univariate_reduction_1 : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : PointedFieldExtension (Fin s) r)
  (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R),
    eval (fun l => eval_nested_mv_polynomial c x (exists_geometric_bound_of_generators l)) (complement_jacobian fun i => subst c (𝓛.ρ i)) =
      eval_nested_mv_polynomial c x (etale_jacobian_matrix (φ := φ) 𝓛)

def univariate_specialization_condition : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : PointedFieldExtension (Fin s) r)
  (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (z : WeightedLevelRepresentation s r φ R), (∀ l, z.x l = eval_nested_mv_polynomial c x (exists_geometric_bound_of_generators l)) →
    (∀ l k, z.ν l k = eval_nested_mv_polynomial c x (distance_sq_extrapolation_bound l k)) →
      ∀ i, witt_constraint_polynomials (fun i => subst c (𝓛.ρ i)) z i = eval_nested_mv_polynomial c x (universal_bounded_polynomial (φ := φ) 𝓛 i)

def auxiliary_scalar_identities : Prop := multivariate_polynomial_condition_21 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (E : R),
    eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1 → let z := weighted_level_of_coordinates P 𝓛 D W T e t g c x E
    z.v false = 1 ∧ ∀ f, let κ := P.shape f; let u := z.u κ.real
      (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
        z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
      z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e)

def weighted_row_factorization : Prop := multivariate_polynomial_condition_21 → split_system_coefficient_condition → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (E : R),
    eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1 → let z := weighted_level_of_coordinates P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
      ∀ l k, u * v ^ P.σ j k * P.valuation_comparison_of_linear_forms z j l k =
        ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)

def polynomial_composition_condition_2 : Prop := multivariate_polynomial_condition_21 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (E : R),
    eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1 → let z := weighted_level_of_coordinates P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      z.β (some j) f * u ^ κ.coordinate_pow_mem_of_homogeneous_system D W * v ^ P.G j =
        (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, z.b j f (i, i)) ^ (T - 2 * P.y j - 1)

def specialization_preserves_constraints : Prop := multivariate_polynomial_condition_21 → split_system_coefficient_condition → univariate_reduction_1 → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r),
  split_system_bounds D W T θ e t g P 𝓛 →
  (∀ k a, Bounded_1 ((g + 2) ^ 4) a → Bounded_1 ((g + 2) ^ 20) (exists_affine_germ_fraction P 𝓛 g k a)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (E : R),
    eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ polynomial_index_family s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * eval_nested_mv_polynomial c x A
    let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
    let z := weighted_level_of_coordinates P 𝓛 D W T e t g c x E
    P.ScaleSeparationBounds z q' ∧ q' (eval z.x (complement_jacobian fun i => subst c (𝓛.ρ i)))

def weighted_level_bounded_degree_representation : Prop := multivariate_polynomial_condition_21 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
  (∀ k a, Bounded_1 ((g + 2) ^ 4) a → Bounded_1 ((g + 2) ^ 20) (exists_affine_germ_fraction P 𝓛 g k a)) →
  (∀ j f i, Bounded_1 ((g + 2) ^ 20) (variable_substitution_1 P 𝓛 g j f i)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (E : R),
    eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ polynomial_index_family s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * eval_nested_mv_polynomial c x A
    P.absolute_value_predicate_condition (weighted_level_of_coordinates P 𝓛 D W T e t g c x E) q

def scaled_coordinate_evaluation : Prop := multivariate_polynomial_condition_21 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (E : R),
    eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1 → let z := weighted_level_of_coordinates P 𝓛 D W T e t g c x E
    ∀ (j : Option (Fin (s + 1))) f, z.β j f = E * eval_nested_mv_polynomial c x (option_coordinate_poly P 𝓛 D W T e t g j f) ∧
      ∀ i, P.eval2_pderiv_sum_smul_map z j f i = E * eval_nested_mv_polynomial c x (variable_substitution_1 P 𝓛 g (j.getD 0) f i)

def filtered_witt_construction_satisfies_predicate : Prop := ∀ (s r : ℕ) (φ F : Type) [Field F] (P : SplitIndexSystem s r φ) (z : WeightedLevelRepresentation s r φ F)
  (q : F → Prop), P.absolute_value_predicate_condition z q → ∀ l, q (filtered_witt_construction z l)

def subst_eval_nonvanishing_condition : Prop := split_system_coefficient_condition → univariate_reduction_1 → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : WeightedLevelRepresentation s r φ F), P.ScaleSeparationBounds z (· ≠ 0) →
    eval z.x (complement_jacobian fun i => subst c (𝓛.ρ i)) ≠ 0 → eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_denominator_of_polynomial_relation P 𝓛 g) ≠ 0

def normalized_evaluation_identities : Prop := multivariate_polynomial_condition_21 → split_system_coefficient_condition → univariate_reduction_1 → subst_eval_nonvanishing_condition → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r),
  split_system_bounds D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : WeightedLevelRepresentation s r φ F), P.AuxiliarySizeBounds z D W T e t → P.ScaleSeparationBounds z (· ≠ 0) →
    eval z.x (complement_jacobian fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := eval_nested_mv_polynomial c (filtered_witt_construction z); let δ := ev (exists_denominator_of_polynomial_relation P 𝓛 g)
    ∀ (j : Fin (s + 1)) f,
      (∀ o, ev (variable_substitution_1 P 𝓛 g j f (.inl (.inl (.inl o)))) / δ = P.eval2_pderiv_sum_smul_map z j f (.inl (.inl (.inl o)))) ∧
      (∀ l, ev (variable_substitution_1 P 𝓛 g j f (.inl (.inl (.inr l)))) / δ = P.eval2_pderiv_sum_smul_map z j f (.inl (.inl (.inr l)))) ∧
      (∀ i, ev (variable_substitution_1 P 𝓛 g j f (.inl (.inr (none, i)))) / δ = P.eval2_pderiv_sum_smul_map z j f (.inl (.inr (none, i)))) ∧
      (∀ o, ev (variable_substitution_1 P 𝓛 g j f (.inr o)) / δ = P.eval2_pderiv_sum_smul_map z j f (.inr o)) ∧
      ∀ o, ev (option_coordinate_poly P 𝓛 D W T e t g o f) / δ = z.β o f

def variable_substitution_eval_div_eq_coordinate : Prop := multivariate_polynomial_condition_21 → split_system_coefficient_condition → univariate_reduction_1 → subst_eval_nonvanishing_condition → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r),
  split_system_bounds D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : WeightedLevelRepresentation s r φ F), P.AuxiliarySizeBounds z D W T e t → P.ScaleSeparationBounds z (· ≠ 0) →
    eval z.x (complement_jacobian fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := eval_nested_mv_polynomial c (filtered_witt_construction z); let δ := ev (exists_denominator_of_polynomial_relation P 𝓛 g)
    ∀ (j : Fin (s + 1)) f l i, ev (variable_substitution_1 P 𝓛 g j f (.inl (.inr (some l, i)))) / δ =
      z.y j f (some l, i)

end w_arith.FixedDegree_1
