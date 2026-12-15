import P.MapOfEquivAddSmul_M83433
import P.SharpAbcAllDegrees_M33178

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1 MvPolynomial Height _root_.AbcStatement_1 w_arith.V.EffectiveForm_1
open Fintype (card)

def rational_direction_bound {ι Φ : Type} [Fintype ι] {s : ℕ} (ξ : Φ → MvPolynomial ι ℤ) (y : ι → ℚ)
    (v : Fin s → ι → ℚ) (V : ℝ) :
    Prop := directional_valuation_estimate (fun i : {i // aeval y (ξ i) ≠ 0} => aeval y (ξ i))
  (fun i a => map_of_equiv_add_smul y (v a) (ξ i) / aeval y (ξ i)) V

def rational_tuple_condition (m E : ℕ) (J : ℝ) {k : ℕ} (t : Fin k → ℚ) : Prop :=
  ∃ X : ℕ, 2 ≤ X ∧ m * Real.log X ≤ J ∧ IntegralPolynomialModel.bounded_field_coordinates X E t

def bounded_column_condition {ι Φ κ : Type} [Fintype ι] (ξ : Φ → MvPolynomial ι ℤ) (y : ι → ℚ) (M ρ : ℕ)
    (exists_bounded_column_map : (ι → ℚ) → κ) :
    Prop := ∃ v v', v ≠ v' ∧ exists_bounded_column_map v = exists_bounded_column_map v' ∧ ∀ i, weighted_integer_polynomial_condition M y (v - v') (ξ i) ∧
        (aeval y (ξ i) ≠ 0 →
  |map_of_equiv_add_smul y v (ξ i)| ≤ ρ * |aeval y (ξ i)| ∧ |map_of_equiv_add_smul y v' (ξ i)| ≤ ρ * |aeval y (ξ i)|)

def polynomial_elimination_step : Prop := ∀ (X b k : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ)
  (y : ι → ℚ) (t : Fin k ↪ ι) (H : MvPolynomial ι ℤ), 2 ≤ X → polynomial_coordinate_family_condition T ρ y → H ≠ 0 → H.vars ⊆ T →
      IntegralPolynomialModel.projective_point_field_condition X b H →
  aeval y H = 0 → IntegralPolynomialModel.bounded_field_coordinates X b (y ∘ t) ∨ ∃ j ∈ T, j ∉ Set.range t ∧
    ∃ R, IntegralPolynomialModel.projective_point_field_condition X ((b + 1) ^ 2) R ∧ polynomial_coordinate_family_condition (T.erase j) (Function.update ρ j R) y

def bounded_polynomial_coordinate_presentation : Prop := ∀ (X b c s : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (e : Fin s ↪ ι)
  (ρ : ι → MvPolynomial ι ℤ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ), 2 ≤ X →
      (∀ i, IntegralPolynomialModel.projective_point_field_condition X b (ρ i)) →
  polynomial_coordinate_family_condition (Finset.univ.map e) ρ y → (∀ i, Bounded_1 c (ξ i)) → (∀ a, y (e a) ≠ 0) →
    ∃ (v : Fin s → ι → ℚ) (r : ℕ) (ρ' : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)
        (x : Fin s ⊕ Fin r → ℚ)
      (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) (f : {i // aeval y (ξ i) ≠ 0} → Fin s ⊕ Fin r),
          LinearIndependent ℚ v ∧
      0 < r ∧ s + r ≤ card ι + card Φ + 1 ∧
          (∀ i, IntegralPolynomialModel.projective_point_field_condition X (2 * (b + c) + 2) (ρ' i) ∧ aeval x (ρ' i) = 0) ∧
      aeval x (NumberFieldPolynomials_7.FiltrationBreakpoints.complement_jacobian ρ') ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
          NumberFieldPolynomials_7.dedekind_domain_field_condition_2.HomogeneousOppositeMap ρ' x V ∧
          (∀ a, x (.inl a) = y (e a)) ∧
      (∀ i, x (f i) = aeval y (ξ i) ∧ ∀ a, V a (f i) = map_of_equiv_add_smul y (v a) (ξ i)) ∧
      ∀ l, ∃ P : MvPolynomial ι ℤ, Bounded_1 (c + 2) P ∧ x l = aeval y P

def polynomial_height_condition_69 : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (f : Φ → ℚ) (V : Matrix (Fin s) Φ ℚ)
  (W : ℝ), (∀ i, f i ≠ 0) → (¬ directional_valuation_estimate f (fun i a => V a i / f i) W) →
      NumberFieldPolynomials_7.dedekind_domain_field_condition_2.matrix_coordinate_bound f V (W - s ^ 2)

def log_height_aeval_le_of_bounded_polynomial : Prop := ∀ (c : ℕ) (ι : Type) [Fintype ι] (y : ι → ℚ) (P : MvPolynomial ι ℤ)
  (h : ℝ), Bounded_1 c P → (∀ l, logHeight₁ (y l) ≤ h) → logHeight₁ (aeval y P) ≤ c * (card ι * h + 1)

def valuation_index_bound (A L : ℕ) : ℕ := NumberFieldPolynomials_7.dedekind_domain_field_condition_2.polynomial_degree_bound_3 (2 ^ (4 * A + 4)) 1 (L + 2)

def polynomial_weight_bound_3 : Prop := ∀ (A L m X s : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (e : Fin s ↪ ι)
  (ρ : ι → MvPolynomial ι ℤ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (J : ℝ), card ι + card Φ ≤ A →
      A ≤ L → 0 < s →
  2 ≤ X → (∀ i, IntegralPolynomialModel.projective_point_field_condition X (2 ^ 2 ^ L) (ρ i)) → polynomial_coordinate_family_condition (Finset.univ.map e) ρ y →
      (∀ i, Bounded_1 (2 ^ A) (ξ i)) →
  (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) → ((m + 2) ^ 2 ^ 2 ^ valuation_index_bound A L : ℕ) * Real.log X ≤ J →
    (∃ v : Fin s → ι → ℚ, LinearIndependent ℚ v ∧ rational_direction_bound ξ y v (2 * J)) ∨
        IntegralPolynomialModel.tuple_height_bound_1 (2 ^ 2 ^ valuation_index_bound A L) m J (y ∘ e)

def polynomial_height_index (A : ℕ) : ℕ := tower_1 3 (100 * (A + 1) ^ 2)

def polynomial_transfer_valuation_bounds : Prop := ∀ (A m k : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (y : ι → ℚ)
    (ξ : Φ → MvPolynomial ι ℤ)
  (t : Fin k ↪ ι) (J : ℝ), card ι + card Φ ≤ A → 0 < k → (∀ i, Bounded_1 (2 ^ A) (ξ i)) →
  (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) → ((m + 2) ^ polynomial_height_index A : ℕ) ≤ J →
    rational_tuple_condition m (polynomial_height_index A) J (y ∘ t) ∨ ∃ (s : ℕ) (v : Fin s → ι → ℚ), k ≤ s ∧
        LinearIndependent ℚ v ∧ rational_direction_bound ξ y v (2 * J)

def polynomial_degree_condition_88 : Prop := ∀ (A m k M ρ C : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (y : ι → ℚ)
  (ξ : Φ → MvPolynomial ι ℤ) (t : Fin k ↪ ι) (J : ℝ) (exists_bounded_column_map : (ι → ℚ) → Fin C), card ι + card Φ ≤
      A → 0 < k → 0 < M →
  (∀ i, Bounded_1 (2 ^ A) (ξ i)) → (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) →
      ((m + 2) ^ polynomial_height_index (3 * A + 2) : ℕ) ≤ J →
  4 * ((A + 1) * ρ) ≤ Real.exp (J / 2) →
    C * (4 * ((A + 1) * ρ) + 1) * M * Real.exp (2 * J) < ρ ^ k →
        rational_tuple_condition m (polynomial_height_index (3 * A + 2)) J (y ∘ t) ∨ bounded_column_condition ξ y M ((A + 1) * ρ) exists_bounded_column_map

def exists_tuple_avoiding_bounded_condition : Prop := ∀ (a k E : ℕ) (J : ℝ) (T : Finset ℚ), 0 < a →
  (4 * a * (E + 2) ^ (k + 1) : ℕ) ≤ J → Real.exp (J / a) ≤ T.card → ∃ t : Fin k → ℚ,
      (∀ j, t j ∈ T) ∧ ¬ rational_tuple_condition (4 * a * (E + 2) ^ (k + 1)) E J t

def field_point_polynomial_reduction : Prop := LocalArithmetic_1.directional_derivative_nonneg_criterion.intermediate_field_iteration_condition → polynomial_height_condition_69
def explicit_polynomial_bound : Prop := bounded_polynomial_coordinate_presentation → polynomial_height_condition_69 → NumberFieldPolynomials_7.dedekind_domain_field_condition_2.s_integer_polynomial_condition → log_height_aeval_le_of_bounded_polynomial
    → NumberFieldPolynomials_7.dedekind_domain_field_condition_2.arithmetic_polynomial_condition_107 → polynomial_weight_bound_3
def polynomial_specialization_property : Prop := polynomial_elimination_step → polynomial_weight_bound_3 → polynomial_transfer_valuation_bounds
def polynomial_degree_of_height_and_field_conditions : Prop := bombieri_lang_height_conjecture_1 → exists_distinct_bounded_vectors_same_image → polynomial_transfer_valuation_bounds → polynomial_degree_condition_88

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
