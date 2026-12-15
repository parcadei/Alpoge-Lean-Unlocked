module
public import P.EtaleSolution_M71087
public import P.FinitePlaceOrder_M44073
public import P.DedekindConditionOfLocalHypotheses_M15260

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real Filter Topology WeierstrassCurve

def curve_of_invariants (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

def weierstrass_invariant (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

noncomputable def weierstrass_height_1 (A B : ℤ) : ℝ :=
  Real.log (max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2)

abbrev weierstrass_model (A B : ℤ) : Type := (curve_of_invariants A B).toAffine.Point

noncomputable def binary_map_height {A B : ℤ} (P : weierstrass_model A B) : ℝ :=
  limUnder atTop (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m)

def has_integral_x {A B : ℤ} : weierstrass_model A B → Prop
  | .zero => False
  | .some x _ _ => ∃ n : ℤ, x = n

def uniform_nontorsion_height_lower_bound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B →
    ∀ P : weierstrass_model A B, ¬ IsOfFinAddOrder P → c * weierstrass_height_1 A B ≤ binary_map_height P

def weierstrass_polynomial_condition_5 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B →
    ∀ P : weierstrass_model A B, ¬ IsOfFinAddOrder P →
      c * Real.log |(weierstrass_invariant A B : ℝ)| ≤ binary_map_height P

def uniform_weierstrass_torsion_order_bound : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ P : weierstrass_model A B, IsOfFinAddOrder P →
    addOrderOf P ≤ N

def uniform_weierstrass_torsion_card_bound : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ s : Finset (weierstrass_model A B),
    (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N

def weierstrass_polynomial_relation_5 : Prop :=
  ∃ C : ℕ, ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B →
    ∀ G : AddSubgroup (weierstrass_model A B), G.FG → ∀ s : Finset (weierstrass_model A B),
      (∀ P ∈ s, P ∈ G ∧ has_integral_x P) → s.card ≤ C ^ (1 + Module.finrank ℤ G)

def weierstrass_polynomial_of_szpiro : Prop := szpiro_conjecture_1 → uniform_nontorsion_height_lower_bound

def weierstrass_polynomial_condition_22 : Prop := szpiro_conjecture_1 → weierstrass_polynomial_condition_5

def weierstrass_polynomial_condition_13 : Prop := szpiro_conjecture_1 → uniform_weierstrass_torsion_order_bound

def weierstrass_coordinate_condition_3 : Prop := szpiro_conjecture_1 → uniform_weierstrass_torsion_card_bound

def weierstrass_polynomial_criterion_2 : Prop := szpiro_conjecture_1 → integral_weierstrass_log_height_bound → weierstrass_polynomial_relation_5

def weierstrass_polynomial_condition : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ P : weierstrass_model A B,
    Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 (binary_map_height P))

def weierstrass_polynomial_condition_3 : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ (P : weierstrass_model A B) (n : ℤ),
    binary_map_height (n • P) = (n : ℝ) ^ 2 * binary_map_height P

def elliptic_curve_condition_1 : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ P Q : weierstrass_model A B,
    binary_map_height (P + Q) + binary_map_height (P - Q) = 2 * binary_map_height P + 2 * binary_map_height Q

def weierstrass_coefficient_condition : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ P : weierstrass_model A B,
    |binary_map_height P - P.naiveHeight| ≤ C * weierstrass_height_1 A B

def weierstrass_multivariate_condition_2 : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ P : weierstrass_model A B, binary_map_height P = 0 ↔ IsOfFinAddOrder P

def weierstrass_polynomial_condition_12 : Prop :=
  weierstrass_polynomial_condition ∧ weierstrass_polynomial_condition_3 ∧ elliptic_curve_condition_1 ∧ weierstrass_multivariate_condition_2

def weierstrass_coordinate_map {R : Type} [CommRing R] (A B : ℤ) (v : Fin 2 → R) : Fin 2 → R :=
  ![v 0 ^ 4 - 2 * A * v 0 ^ 2 * v 1 ^ 2 - 8 * B * v 0 * v 1 ^ 3 + A ^ 2 * v 1 ^ 4,
    4 * v 1 * (v 0 ^ 3 + A * v 0 * v 1 ^ 2 + B * v 1 ^ 3)]

def weierstrass_polynomial_condition_11 : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ P : weierstrass_model A B,
    ∃ t : ℚ, t ≠ 0 ∧ (2 • P).xRep = t • weierstrass_coordinate_map A B P.xRep

def weierstrass_polynomial_condition_10 : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ a b : ℤ, IsCoprime a b →
    (Int.gcd (weierstrass_coordinate_map A B ![a, b] 0) (weierstrass_coordinate_map A B ![a, b] 1) : ℤ) ∣ 4 * weierstrass_invariant A B

def weierstrass_polynomial_condition_9 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
    |Real.log ‖weierstrass_coordinate_map A B v‖ - 4 * Real.log ‖v‖| ≤ C * weierstrass_height_1 A B

noncomputable def iterate_coordinate_polynomials (A B : ℤ) : ℕ → Fin 2 → MvPolynomial (Fin 2) ℤ
  | 0 => ![MvPolynomial.X 0, MvPolynomial.X 1]
  | i + 1 => weierstrass_coordinate_map A B (iterate_coordinate_polynomials A B i)

noncomputable def weierstrass_word_polynomial (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) : MvPolynomial (Fin 2) ℤ :=
  ∏ i : Fin j, iterate_coordinate_polynomials A B i 0 ^ (a i : ℕ) * iterate_coordinate_polynomials A B i 1 ^ (3 - (a i : ℕ))

def weierstrass_word_linear_independence : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ j : ℕ,
    LinearIndependent ℚ (fun a : Fin j → Fin 4 => MvPolynomial.map (Int.castRingHom ℚ) (weierstrass_word_polynomial A B j a))

noncomputable def weierstrass_integer_matrix (A B : ℤ) (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ) :
    Matrix (Fin j → Fin 4) (Fin j → Fin 4) ℤ :=
  Matrix.of fun a b => MvPolynomial.eval (v b) (weierstrass_word_polynomial A B j a)

def weierstrass_integer_matrix_det_ne_zero : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    (∀ b, v b ≠ 0) → (∀ b b', b ≠ b' → v b 0 * v b' 1 ≠ v b' 0 * v b 1) →
      (weierstrass_integer_matrix A B j v).det ≠ 0

def weierstrass_polynomial_condition_transfer : Prop := weierstrass_word_linear_independence → weierstrass_integer_matrix_det_ne_zero

def rational_prime_condition_2 (p : ℕ) (q : ℚ) : Prop := 0 ≤ padicValRat p q

def rational_prime_condition (p : ℕ) (q : ℚ) : Prop := q = 0 ∨ 0 < padicValRat p q

def affine_point_prime_condition {A B : ℤ} (p : ℕ) : weierstrass_model A B → Prop
  | .zero => False
  | .some x y _ => rational_prime_condition_2 p x ∧ rational_prime_condition p y ∧ rational_prime_condition p (3 * x ^ 2 + A)

def weierstrass_polynomial_condition_14 : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ weierstrass_invariant A B →
    ∀ (j : ℕ), 1 ≤ j → ∀ v : (Fin j → Fin 4) → Fin 2 → ℤ,
      (p : ℤ) ^ (4 ^ (j - 1) * (4 ^ (j - 1) - 1) / 2) ∣ (weierstrass_integer_matrix A B j v).det

def weierstrass_equation_condition_1 : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ P : weierstrass_model A B,
    ¬ affine_point_prime_condition p P → ∀ a b : ℤ, IsCoprime a b → (∃ t : ℚ, ![(a : ℚ), b] = t • P.xRep) →
      ¬ (p : ℤ) ∣ (Int.gcd (weierstrass_coordinate_map A B ![a, b] 0) (weierstrass_coordinate_map A B ![a, b] 1) : ℤ)

def weierstrass_prime_log_sum_bound : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ j : ℕ, 1 ≤ j →
    ∀ P : (Fin j → Fin 4) → weierstrass_model A B, (∀ b, P b ≠ 0) →
      Function.Injective (fun b => (P b).xRep) →
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ weierstrass_invariant A B ∧
          ∀ b (i : ℕ), ¬ affine_point_prime_condition p ((2 ^ i) • P b)) →
        ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
          ((4 ^ j : ℝ) - 1) * ∑ b, binary_map_height (P b) + C * 4 ^ j * j * weierstrass_height_1 A B

def weierstrass_polynomial_condition_4 : Prop :=
  weierstrass_polynomial_condition → weierstrass_polynomial_condition_11 → weierstrass_polynomial_condition_10 → weierstrass_polynomial_condition_9 → weierstrass_integer_matrix_det_ne_zero →
    weierstrass_polynomial_condition_14 → weierstrass_equation_condition_1 → weierstrass_prime_log_sum_bound

def finite_prime_weierstrass_polynomial_condition : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ P Q : weierstrass_model A B,
    ¬ affine_point_prime_condition p P → ¬ affine_point_prime_condition p Q → ¬ affine_point_prime_condition p (P - Q)

def weierstrass_relation_condition : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ weierstrass_invariant A B →
    ¬ (p : ℤ) ∣ A → ∀ P : weierstrass_model A B,
      ¬ affine_point_prime_condition p ((padicValInt p (weierstrass_invariant A B) + 2).factorial • P)

def weierstrass_height_condition : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ weierstrass_invariant A B →
    (p : ℤ) ∣ A → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B) → ∀ P : weierstrass_model A B,
      ¬ affine_point_prime_condition p (12 • P)

def exceptional_indices_2 (A B : ℤ) : Finset ℕ :=
  (weierstrass_invariant A B).natAbs.primeFactors.filter fun p => 5 ≤ p ∧ padicValInt p (weierstrass_invariant A B) ≤ 56

def affine_curve_hypothesis : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B →
    weierstrass_height_1 A B / 20 - C ≤ ∑ p ∈ exceptional_indices_2 A B, Real.log p

def weierstrass_polynomial_hypothesis : Prop := szpiro_conjecture_1 → affine_curve_hypothesis

def weierstrass_system_bound : Prop :=
  ∃ c J₀ : ℝ, 0 < c ∧ ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B → J₀ ≤ weierstrass_height_1 A B →
    ∀ P : weierstrass_model A B, ¬ IsOfFinAddOrder P → c * weierstrass_height_1 A B ≤ binary_map_height P

def large_height_nontorsion_bound_reduction : Prop :=
  weierstrass_polynomial_condition_3 → weierstrass_prime_log_sum_bound → finite_prime_weierstrass_polynomial_condition → weierstrass_relation_condition → weierstrass_height_condition →
    affine_curve_hypothesis → weierstrass_system_bound

def uniform_nontorsion_bound_of_large_height_bound : Prop :=
  weierstrass_coefficient_condition → weierstrass_multivariate_condition_2 → weierstrass_system_bound → uniform_nontorsion_height_lower_bound

def weierstrass_polynomial_condition_8 : Prop := uniform_nontorsion_height_lower_bound → weierstrass_polynomial_condition_5

def weierstrass_polynomial_condition_1 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B →
    ∀ P : weierstrass_model A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def weierstrass_form_condition : Prop :=
  weierstrass_multivariate_condition_2 → weierstrass_prime_log_sum_bound → finite_prime_weierstrass_polynomial_condition → weierstrass_relation_condition → weierstrass_height_condition →
    affine_curve_hypothesis → weierstrass_coefficient_condition → weierstrass_polynomial_condition_1

def weierstrass_multivariate_condition : Prop :=
  ∀ A B u : ℤ, u ≠ 0 → weierstrass_invariant A B ≠ 0 →
    Nonempty (weierstrass_model A B ≃+ weierstrass_model (u ^ 4 * A) (u ^ 6 * B))

def szpiro_pair_scaling_spec : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∃ A' B' u : ℤ, u ≠ 0 ∧ szpiro_pair_condition A' B' ∧
    A = u ^ 4 * A' ∧ B = u ^ 6 * B'

def weierstrass_polynomial_of_coordinate_conditions : Prop :=
  weierstrass_multivariate_condition → szpiro_pair_scaling_spec → weierstrass_polynomial_condition_1 → uniform_weierstrass_torsion_order_bound

def curve_condition_of_torsion_order_bound : Prop :=
  weierstrass_polynomial_condition_11 → uniform_weierstrass_torsion_order_bound → uniform_weierstrass_torsion_card_bound

def weierstrass_equation_condition : Prop :=
  integral_weierstrass_log_height_bound → uniform_nontorsion_height_lower_bound → weierstrass_coefficient_condition → elliptic_curve_condition_1 → weierstrass_polynomial_condition_3 →
    uniform_weierstrass_torsion_card_bound → weierstrass_polynomial_relation_5

theorem finite_prime_condition_of_weierstrass (hH : weierstrass_polynomial_condition_12) (hF : weierstrass_polynomial_condition_11) (hC : weierstrass_polynomial_condition_10)
    (hA : weierstrass_polynomial_condition_9) (hI : weierstrass_word_linear_independence) (analytic_norm_bound_eq : weierstrass_polynomial_condition_transfer)
    (matrix_geometry_eq : weierstrass_polynomial_condition_14) (hN : weierstrass_equation_condition_1) (h_le_1990 : weierstrass_polynomial_condition_4) : weierstrass_prime_log_sum_bound :=
  h_le_1990 hH.1 hF hC hA (analytic_norm_bound_eq hI) matrix_geometry_eq hN

theorem weierstrass_condition_of_auxiliary_condition (hH : weierstrass_polynomial_condition_12) (h_loc_17484 : weierstrass_coefficient_condition) (h_arg_5372 : weierstrass_prime_log_sum_bound)
    (h_lt_325 : finite_prime_weierstrass_polynomial_condition) (coefficient_norm_4 : weierstrass_relation_condition) (hL2 : weierstrass_height_condition)
    (hS : weierstrass_polynomial_hypothesis) (hE : large_height_nontorsion_bound_reduction) (hle_121 : uniform_nontorsion_bound_of_large_height_bound) :
    weierstrass_polynomial_of_szpiro :=
  fun h_loc_3168 => hle_121 h_loc_17484 hH.2.2.2 (hE hH.2.1 h_arg_5372 h_lt_325 coefficient_norm_4 hL2 (hS h_loc_3168))

theorem weierstrass_polynomial_condition_of_descent (hL : weierstrass_polynomial_of_szpiro) (hD : weierstrass_polynomial_condition_8) :
    weierstrass_polynomial_condition_22 :=
  fun h_loc_3168 => hD (hL h_loc_3168)

theorem weierstrass_condition_of_local_estimate (hH : weierstrass_polynomial_condition_12) (h_loc_17484 : weierstrass_coefficient_condition)
    (h_arg_5372 : weierstrass_prime_log_sum_bound) (h_lt_325 : finite_prime_weierstrass_polynomial_condition) (coefficient_norm_4 : weierstrass_relation_condition)
    (hL2 : weierstrass_height_condition) (hS : weierstrass_polynomial_hypothesis) (hT : weierstrass_form_condition)
    (h_loc_8485 : weierstrass_multivariate_condition) (h_loc_9872 : szpiro_pair_scaling_spec) (projective_residue_value_3 : weierstrass_polynomial_of_coordinate_conditions) :
    weierstrass_polynomial_condition_13 :=
  fun h_loc_3168 => projective_residue_value_3 h_loc_8485 h_loc_9872 (hT hH.2.2.2 h_arg_5372 h_lt_325 coefficient_norm_4 hL2 (hS h_loc_3168) h_loc_17484)

theorem weierstrass_polynomial_auxiliary_bound (hO : weierstrass_polynomial_condition_13) (hF : weierstrass_polynomial_condition_11)
    (hC : curve_condition_of_torsion_order_bound) : weierstrass_coordinate_condition_3 :=
  fun h_loc_3168 => hC hF (hO h_loc_3168)

theorem weierstrass_polynomial_criterion (hH : weierstrass_polynomial_condition_12) (h_loc_17484 : weierstrass_coefficient_condition)
    (hL : weierstrass_polynomial_of_szpiro) (hT : weierstrass_coordinate_condition_3) (hI : weierstrass_equation_condition) :
    weierstrass_polynomial_criterion_2 :=
  fun h_loc_3168 hHL => hI hHL (hL h_loc_3168) h_loc_17484 hH.2.2.1 hH.2.1 (hT h_loc_3168)

end Corollaries_1
