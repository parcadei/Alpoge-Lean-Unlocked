import P.MeasurableSetArithmeticFamily_M59107

open scoped BigOperators
noncomputable section
namespace w_arith.E.ConstantFamily_1

def is_adic_complete_span_singleton (b : ℕ) : ℝ := (2 * (b : ℝ)) ^ b
def annihilate_creation_prod_of_vanish (b : ℕ) : ℝ := 5 * (13 * (b : ℝ) + 1)
def isa_101 (b : ℕ) : ℝ := is_adic_complete_span_singleton b * b
def fueter_polya_constant (b : ℕ) : ℝ := is_adic_complete_span_singleton b * (8 * b)
def fueter_polya_bound (b : ℕ) : ℝ := 8 * b * is_adic_complete_span_singleton b
def fueter_polya_threshold (b : ℕ) (C₀ : ℝ) : ℝ := fueter_polya_bound b + |C₀| * (2 + fueter_polya_bound b)
def fueter_polya_bound_1 (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (isa_101 b + (1 + isa_101 b) * |C₀| + 10 * b)
def growth_constant (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (fueter_polya_constant b + 2 * |C₀| + 10 * b) + 2
def real_growth_constant (b : ℕ) (C₀ : ℝ) : ℝ := fueter_polya_bound_1 b C₀ + growth_constant b C₀ + 2
def pairing_growth_constant (b : ℕ) (C₀ : ℝ) : ℝ := real_growth_constant b C₀ + 20 * b + fueter_polya_bound b + fueter_polya_threshold b C₀ + 4 * |C₀|
def real_growth_factor (b : ℕ) (C₀ : ℝ) : ℝ := real_growth_constant b C₀ + 20 * b + fueter_polya_bound_1 b C₀ + fueter_polya_threshold b C₀
def pairing_bound_1 (b : ℕ) : ℝ :=
  6 * max (max (max (pairing_growth_constant b (annihilate_creation_prod_of_vanish b)) (real_growth_factor b (annihilate_creation_prod_of_vanish b))) (real_growth_constant b (annihilate_creation_prod_of_vanish b))) (fueter_polya_bound_1 b (annihilate_creation_prod_of_vanish b))

def packing_coefficient_bound_1 (b k : ℕ) : ℝ := min 1 (min (1 / (100 * ((b : ℝ) + 1))) ((1 / (k : ℝ)) / (pairing_bound_1 b * k + 1)))

def pairing_error_bound (b n : ℕ) (ε : ℝ) : ℝ :=
  4 * n * max 5 (Real.sqrt ((b + 2) * Real.log (1 / ε) + b * Real.log 3))
def approximation_error (b n : ℕ) (ε : ℝ) : ℝ := ε / pairing_error_bound b n ε
def shift_profile_2 (b n : ℕ) (ε : ℝ) : ℝ :=
  (Real.exp (-(pairing_error_bound b n ε) ^ 2 / 2) / (2 * Real.pi * n)) ^ b * (ε * approximation_error b n ε) ^ b
def error_scale (b n : ℕ) (ε : ℝ) : ℝ :=
  max (5 * approximation_error b n ε) (Real.sqrt ((b * n : ℝ) / (ε ^ 2 * (shift_profile_2 b n ε * (ε * approximation_error b n ε) ^ b))))
def fueter_polya_error_1 (b n : ℕ) (ε : ℝ) : ℝ := shift_profile_2 b n ε * (approximation_error b n ε / b) ^ b
def fueter_polya_error_2 (b n : ℕ) (ε : ℝ) : ℝ := max 3 (8 / (ε * (ε * approximation_error b n ε)))
def fueter_polya_error (b n : ℕ) (ε : ℝ) : ℝ := max 2 (|error_scale b n ε + ε * (ε / pairing_error_bound b n ε)| + 2)

def comparisonConstant_1 (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100

def comparisonConstantDiagonal_1 (k : ℕ) : ℕ := comparisonConstant_1 (k ^ 2) k k

end w_arith.E.ConstantFamily_1
