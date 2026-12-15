import P.ExistsUniformValuationBoundOfIsAlgebra_M95527

noncomputable section
namespace w_arith.F
open NumberField Module w_arith.translated_modular_norm
open Ari_102.Pri_101.PrimeSupport_2 (ex)

def log_residue_norm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def log_ideal_norm {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def exists_bounded_degree_map {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2
def chart_eval_hom (z : ℂ) : ℂ := 4 * z / (1 + z) ^ 2

def integral_degree_bound_5 (d : ℕ) : ℕ := 100 * (d + 1) ^ 3
def ideal_complexity_bound (d r : ℕ) : ℕ := 100 * (integral_degree_bound_5 d + (d + 1) * r ^ 4)

def ideal_norm_condition_27 : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ number_field_log_bound F

def arithmetic_point_stability : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y ∧ lie_hom_of_commutator (x + y) ≤ max (lie_hom_of_commutator x) (lie_hom_of_commutator y) + 1 ∧ lie_hom_of_commutator (-x) = lie_hom_of_commutator x ∧ 0 ≤ lie_hom_of_commutator x ∧
  (y ≠ 0 → lie_hom_of_commutator x ≤ lie_hom_of_commutator (x * y) + ((finrank ℚ F : ℝ) - 1) * lie_hom_of_commutator y) ∧
  (x ≠ 0 → 0 ≤ log_residue_norm x ∧ log_residue_norm x ≤ finrank ℚ F * lie_hom_of_commutator x) ∧ (x ≠ 0 → y ≠ 0 → log_residue_norm (x * y) = log_residue_norm x + log_residue_norm y) ∧
  ∀ n : ℤ, lie_hom_of_commutator (n : 𝓞 F) = derivation_finset_prod n ∧ log_residue_norm (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|

def number_field_ideal_condition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (number_field_log_bound F) * t w

def ideal_norm_condition_42 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * AbcStatement_1.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    log_residue_norm c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))

def exists_integral_fraction_with_height_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F) (B : ℝ), 0 ≤ B →
  (∀ w : InfinitePlace F, w X ≤ Real.exp B) → ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧
    lie_hom_of_commutator c ≤ AbcStatement_1.ht X + number_field_log_bound F ∧ lie_hom_of_commutator a ≤ AbcStatement_1.ht X + number_field_log_bound F + B ∧ lie_hom_of_commutator (c - a) ≤ AbcStatement_1.ht X + number_field_log_bound F + B + 1 ∧
    finrank ℚ F * (AbcStatement_1.ht X - B) ≤ log_residue_norm c ∧ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * number_field_log_bound F

def differential_exactness_dedekind_property : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), a ≠ 0 → c ≠ 0 → c - a ≠ 0 →
  log_ideal_norm (Ideal.span {a}) + log_ideal_norm (Ideal.span {c - a}) + log_ideal_norm (Ideal.span {c}) ≤
    finrank ℚ F * AbcStatement_1.logarithmicRadical_1 ((a : F) / c) + 3 * Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ)

def place_mv_polynomial_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
    (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - log_ideal_norm I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)

def MatrixSplittingConditions : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y₂ : 𝓞 F), n ≠ 0 ∧
    Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * number_field_log_bound F ∧ (n : 𝓞 F) * y = (∏ j, u j ^ ex r j) * y₂ ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → lie_hom_of_commutator (∏ j, u j ^ k j) ≤ lie_hom_of_commutator y + (r : ℝ) ^ 4 * number_field_log_bound F) ∧
    (1 - 2 / (r : ℝ)) * log_residue_norm y - log_ideal_norm (Ideal.span {y}) ≤ log_residue_norm (∏ j, u j ^ (ex r j - 1))

def number_field_ideal_condition_26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * number_field_log_bound F ∧
    lie_hom_of_commutator (y * ζ ^ r) ≤ log_residue_norm y / finrank ℚ F + r * number_field_log_bound F ∧ lie_hom_of_commutator α ≤ lie_hom_of_commutator y / r + finrank ℚ F * number_field_log_bound F

def ideal_norm_and_size_estimates : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  ∃ (s t : 𝓞 F) (M₀ : ℤ), M₀ ≠ 0 ∧ s * a + t * c = M₀ ∧
    Real.log |(M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) + integral_degree_bound_5 (finrank ℚ F) * number_field_log_bound F ∧
    lie_hom_of_commutator s ≤ finrank ℚ F * lie_hom_of_commutator c + integral_degree_bound_5 (finrank ℚ F) * number_field_log_bound F

def UniformBoxBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  AbcStatement_1.ht (y + 1) ≤ AbcStatement_1.ht y + Real.log 2 ∧ AbcStatement_1.ht (2 * y) ≤ AbcStatement_1.ht y + Real.log 2 ∧
  AbcStatement_1.ht y⁻¹ = AbcStatement_1.ht y ∧ AbcStatement_1.ht (y ^ 2) = 2 * AbcStatement_1.ht y ∧ AbcStatement_1.ht (-y) = AbcStatement_1.ht y

def transformed_height_within_five_of_double : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ -1 →
  2 * AbcStatement_1.ht X - 5 ≤ AbcStatement_1.ht (exists_bounded_degree_map X) ∧ AbcStatement_1.ht (exists_bounded_degree_map X) ≤ 2 * AbcStatement_1.ht X + 5

def logarithmic_radical_map_le : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ 0 → X ≠ 1 → X ≠ -1 →
  AbcStatement_1.logarithmicRadical_1 (exists_bounded_degree_map X) ≤ AbcStatement_1.logarithmicRadical_1 X + AbcStatement_1.ht X + 2

def ideal_class_bound : Prop := ∀ (d : ℕ) (z : ℂ) (i j : ℕ), i < j → j ≤ i + d → (2 : ℝ) * 16 ^ d < ‖chart_eval_hom^[i] z‖ →
  ‖chart_eval_hom^[j] z‖ ≤ (2 : ℝ) * 16 ^ d

def Bounded_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
  AbcStatement_1.logarithmicRadical_1 x ≤ (1 - δ) * AbcStatement_1.ht x → 5 ≤ AbcStatement_1.ht x →
  ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
    AbcStatement_1.ht x ≤ AbcStatement_1.ht X ∧
    δ / 2 ^ (finrank ℚ F + 2) * AbcStatement_1.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement_1.ht X - AbcStatement_1.logarithmicRadical_1 X

def invariant_pair_family : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F),
  X ≠ 0 → X ≠ 1 → (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) →
  δ * AbcStatement_1.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement_1.ht X - AbcStatement_1.logarithmicRadical_1 X →
  (ideal_complexity_bound (finrank ℚ F) r : ℝ) * number_field_log_bound F ≤ AbcStatement_1.ht X →
  ∃ z : IntegralLieBracketBasis r → 𝓞 F, BoundedIntegralSolution (finrank ℚ F) r δ (AbcStatement_1.ht X) (ideal_complexity_bound (finrank ℚ F) r * number_field_log_bound F) z

def ideal_index_condition_5 : Prop := UniformBoxBounds → transformed_height_within_five_of_double
def ideal_height_condition_10 : Prop := transformed_height_within_five_of_double → logarithmic_radical_map_le → ideal_class_bound → Bounded_1
def integral_fraction_bounds_of_ideal_norm : Prop := number_field_ideal_condition_3 → ideal_norm_condition_42 → arithmetic_point_stability → exists_integral_fraction_with_height_bounds
def adjoint_spectral_of_integral_extension : Prop := place_mv_polynomial_condition → number_field_ideal_condition_3 → arithmetic_point_stability → MatrixSplittingConditions
def ideal_factorization_condition_26 : Prop := number_field_ideal_condition_3 → arithmetic_point_stability → number_field_ideal_condition_26

end w_arith.F
