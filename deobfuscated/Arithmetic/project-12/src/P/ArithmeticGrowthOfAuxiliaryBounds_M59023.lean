module
public import P.PointSetCondition_M19707
public import P.ExceptionalPrimeWeightBoundOfPowerRati_M52396
public import P.LinearFactorProdNormalization_M12109
public import P.Local_M27145
public import P.SplitQuinticSquareFiberBound_M74903

@[expose] public section

namespace Corollaries_1.IntegralWeierstrassModels
open NumberField Height Real Module Polynomial w_arith.quadratic_field_conjugate_height_bound Corollaries_1.DifferentialMatrixModel

def arithmetic_growth_quartic (k : ℕ) : ℕ := 2 * (k + 3) ^ 2 * (k + 4) * (6 * k + 11)

def combined_growth_and_auxiliary_bound (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (k e Λ : ℕ) : ℕ :=
  G (arithmetic_growth_quartic k) + B e ((2 * k + 8) * (G (arithmetic_growth_quartic k + e) * (1 + Λ) + e))

def auxiliary_degree_bound_13 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (N s e Λ : ℕ) : ℕ :=
  N * (combined_growth_and_auxiliary_bound G B (s - 2) e Λ + combined_growth_and_auxiliary_bound G B (s - 3) e Λ) + s

def uniform_degree_bound_5 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : ℕ := combined_growth_and_auxiliary_bound G B 3 1 0 + 5

def bounded_log_height_encard_bound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d → {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def field_tuple_finset_condition {L : Type} [Field L] {k : ℕ} (N : ℕ) (ρ : Fin (k + 1) → L) (c : L) (X : Finset L) : Prop :=
  ∀ x ∈ X, specialized_monomial_linear_map ρ x ≠ 0 ∧ ∃ y : L, y ≠ 0 ∧ y ^ N = c * specialized_monomial_linear_map ρ x

def field_polynomial_growth_bound (G : ℕ → ℕ) : Prop :=
  ∀ N k : ℕ, Hyperbolic_1 N (k + 2) → ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L), field_tuple_condition ρ →
    ∀ (c : L) (X : Finset L), field_tuple_finset_condition N ρ c X → G (arithmetic_growth_quartic k) < X.card → ∃ x ∈ X,
      tuple_local_size ρ x + finrank ℚ L ≤
        (2 * k + 8) * (G (arithmetic_growth_quartic k + finrank ℚ L) * (1 + log |(discr L : ℝ)|) + finrank ℚ L)

def number_field_polynomial_bound_122 (G : ℕ → ℕ) : Prop :=
  ∀ N k : ℕ, Hyperbolic_1 N (k + 2) → ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L), field_tuple_condition ρ →
    ∀ (c : L) (X : Finset L), field_tuple_finset_condition N ρ c X → G (arithmetic_growth_quartic k) < X.card → projective_tuple_height ρ ≤
      3 * (k + 1) * (2 * k + 8) * (G (arithmetic_growth_quartic k + finrank ℚ L) * (1 + log |(discr L : ℝ)|) + finrank ℚ L)

def ternary_bound_condition_2 (S : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k Λ : ℕ, Hyperbolic_1 N (k + 2) → ∀ (L : Type) [Field L] [NumberField L], log |(discr L : ℝ)| ≤ Λ →
    ∀ ρ : Fin (k + 1) → L, field_tuple_condition ρ → ∀ (c : L) (X : Finset L), field_tuple_finset_condition N ρ c X → X.card ≤ S k (finrank ℚ L) Λ

def uniform_field_polynomial_bound (B : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N s Λ : ℕ, dedekind_parameter_condition_1 N s → ∀ (F : Type) [Field F] [NumberField F], log |(discr F : ℝ)| ≤ Λ →
    ∀ f : F[X], Squarefree f → f.natDegree = s → Multiset.card f.roots = s →
      (curve_points N f).encard ≤ B N s (finrank ℚ F) Λ

def field_polynomial_threshold (B : ℕ) : Prop := ∀ (c : ℚ) (e : Fin 5 → ℚ), c ≠ 0 → Function.Injective e →
  {x : ℚ | IsSquare (c * ∏ i, (x - e i))}.encard ≤ B

def uniform_bound_condition_12 (B : ℕ) : Prop :=
  (∀ q : ℚ, q ≠ 0 → ∀ S : Set ℚ, 0 ∉ S → (∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsSquare (a * b + q)) → S.encard ≤ (B + 5 : ℕ)) ∧
  (∀ A A' : Set ℚ, 5 ≤ A.encard → (∀ a ∈ A, ∀ b ∈ A', IsSquare (a + b)) → A'.encard ≤ B) ∧
  (∀ A : Set ℚ, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsSquare (a + b)) → A.encard ≤ (B + 5 : ℕ)) ∧
  (∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), B + 4 ≤ D → Function.Injective (fun T : Finset (Fin D) => a₀ + ∑ i ∈ T, a i) →
    ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)) ∧
  ∀ N : Fin 5 → ℕ, Function.Injective N → (∀ i, 0 < N i) → {d : ℕ | ∀ i, ∃ b : ℕ, b * (b + d) = N i}.encard ≤ B

def rat_polynomial_number_field_condition (L : Type) [Field L] [NumberField L] (k R t : ℕ) (E : ℝ) : Prop :=
  ∀ ρ : Fin (k + 1) → L, field_tuple_condition ρ → ∀ (x₀ : L) (X : Finset L), specialized_monomial_linear_map ρ x₀ ≠ 0 → (∀ x ∈ X, specialized_monomial_linear_map ρ x ≠ 0) →
    R < X.card → ∃ x ∈ X, tuple_local_size ρ x ≤ prime_power_weight_bound (exceptional_prime_set_1 ρ x \ (coordinate_prime_support ρ ∪ exceptional_prime_set_1 ρ x₀)) +
      (logHeight₁ x + logHeight₁ x₀ + projective_tuple_height ρ + finrank ℚ L) / t + E

def log_height_eq_sum_selected_place_logs : Prop := ∀ (L : Type) [Field L] [NumberField L] (r : ℕ) (β : Fin (r + 1) → L), (∀ i, β i ≠ 0) →
  ∃ (a : InfinitePlace L → Fin (r + 1)) (b : FinitePlace L → Fin (r + 1)),
    logHeight β = ∑ w : InfinitePlace L, w.mult * log (w (β (a w))) + ∑ᶠ w : FinitePlace L, log (w (β (b w)))

def number_field_polynomial_condition_185 : Prop := ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ : L),
  ∑ a, ∑ b, logHeight₁ (integral_family_over_fraction_field ρ a - integral_family_over_fraction_field ρ b) + ∑ b, logHeight₁ (x₀ - integral_family_over_fraction_field ρ b) +
      (logHeight₁ x + ∑ b, logHeight₁ (x - integral_family_over_fraction_field ρ b)) ≤
    (k + 3) ^ 2 * (logHeight₁ x + logHeight₁ x₀ + projective_tuple_height ρ + finrank ℚ L)

def number_field_polynomial_condition_210 : Prop := log_height_eq_sum_selected_place_logs → number_field_polynomial_condition_185 →
  ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), rational_fiber_card_bound N Q err → ∀ k t g : ℕ, 0 < t →
    (k + 3) ^ 2 * t ≤ g → ∀ (L : Type) [Field L] [NumberField L], Q g (finrank ℚ L) →
      rat_polynomial_number_field_condition L k (N g) t (err g (finrank ℚ L) (log |(discr L : ℝ)|))

def number_field_root_condition : Prop := dedekind_local_condition → exceptional_prime_weight_bound_of_power_ratio → ∀ G : ℕ → ℕ,
  (∀ (k : ℕ) (L : Type) [Field L] [NumberField L], rat_polynomial_number_field_condition L k (G (arithmetic_growth_quartic k)) (2 * (k + 4) * (6 * k + 11))
    (G (arithmetic_growth_quartic k + finrank ℚ L) * (1 + log |(discr L : ℝ)|))) → field_polynomial_growth_bound G

def number_field_factorization_condition_1 : Prop := dedekind_local_condition → ∀ G : ℕ → ℕ, field_polynomial_growth_bound G →
  number_field_polynomial_bound_122 G ∧ ∀ B, bounded_log_height_encard_bound B → ternary_bound_condition_2 (combined_growth_and_auxiliary_bound G B)

def number_field_degree_bound_14 : Prop := linear_factor_prod_normalization → number_field_polynomial_condition_176 → ∀ G B, ternary_bound_condition_2 (combined_growth_and_auxiliary_bound G B) →
  uniform_field_polynomial_bound (auxiliary_degree_bound_13 G B)

def number_field_coefficient_bound_2 : Prop := linear_factor_prod_normalization → ∀ G B, ternary_bound_condition_2 (combined_growth_and_auxiliary_bound G B) → field_polynomial_threshold (uniform_degree_bound_5 G B)

def number_field_specialization_condition_4 : Prop := ∀ B, field_polynomial_threshold B → uniform_bound_condition_12 B

def polynomial_valuation_condition_8 : Prop := ∀ G B, Computable G → Computable₂ B →
  Computable fun p : ℕ × ℕ × ℕ × ℕ => auxiliary_degree_bound_13 G B p.1 p.2.1 p.2.2.1 p.2.2.2

theorem arithmetic_growth_of_auxiliary_bounds (h₁ : log_height_eq_sum_selected_place_logs) (h₂ : number_field_polynomial_condition_185) (h₃ : number_field_polynomial_condition_210) (h₄ : number_field_root_condition)
    (h₅ : number_field_factorization_condition_1) (h₆ : number_field_degree_bound_14) (h₇ : number_field_coefficient_bound_2) (h₈ : number_field_specialization_condition_4)
    (config : dedekind_local_condition) (meet : exceptional_prime_weight_bound_of_power_ratio) (affine : linear_factor_prod_normalization) (drop : number_field_polynomial_condition_176)
    {G : ℕ → ℕ} {B : ℕ → ℕ → ℕ} (fibre : linear_ideal_degree_growth_condition G) (count : bounded_log_height_encard_bound B) :
    field_polynomial_growth_bound G ∧ number_field_polynomial_bound_122 G ∧ uniform_field_polynomial_bound (auxiliary_degree_bound_13 G B) ∧ field_polynomial_threshold (uniform_degree_bound_5 G B) ∧
      uniform_bound_condition_12 (uniform_degree_bound_5 G B) := by
  have integral_coordinate_specialization : field_polynomial_growth_bound G := h₄ config meet G fun k L _ _ =>
    h₃ h₁ h₂ _ _ _ fibre k _ (arithmetic_growth_quartic k) (by positivity) (le_of_eq (by unfold arithmetic_growth_quartic; ring)) L trivial
  have twist := (h₅ config G integral_coordinate_specialization).2 B count
  exact ⟨integral_coordinate_specialization, (h₅ config G integral_coordinate_specialization).1, h₆ affine drop G B twist, h₇ affine G B twist, h₈ _ (h₇ affine G B twist)⟩

theorem uniform_field_polynomial_bound.integral_model_degree_step_bound {B : ℕ → ℕ → ℕ → ℕ → ℕ} (h : uniform_field_polynomial_bound B) : dedekind_pair_condition := by
  intro F _ _ n hn
  refine ⟨B 2 n (finrank ℚ F) ⌈log |(discr F : ℝ)|⌉₊, fun f hd hs hr => h 2 n _ ?_ F (Nat.le_ceil _) f hs hd hr⟩
  unfold dedekind_parameter_condition_1 Hyperbolic_1
  split_ifs with h2
  · rw [(Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega : (n - 1) % 2 = 1))).gcd_eq_one]
    omega
  · rw [(Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega : n % 2 = 1))).gcd_eq_one]
    omega

theorem valuation_extension_of_finite_bounds {B : ℕ} (q : field_polynomial_threshold B) (h : uniform_bound_condition_12 B) :
    intermediate_field_valuation_extension_condition.split_quintic_square_fiber_bound ∧ intermediate_field_valuation_extension_condition.finite_family_condition_8 ∧ intermediate_field_valuation_extension_condition.uniform_card_bound_of_square_sums ∧
      intermediate_field_valuation_extension_condition.finite_index_condition_22 ∧ intermediate_field_valuation_extension_condition.finite_configuration_condition_2 ∧ intermediate_field_valuation_extension_condition.finite_index_condition_49 :=
  ⟨⟨_, q⟩, ⟨_, h.1⟩, ⟨_, h.2.1⟩, ⟨_, h.2.2.1⟩, ⟨_, h.2.2.2.1⟩, ⟨_, h.2.2.2.2⟩⟩

end Corollaries_1.IntegralWeierstrassModels
