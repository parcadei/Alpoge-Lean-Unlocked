module

public import P.ExistsColumnChoiceForDetProduct_M03686

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.GaloisIntegers

open com_125

def log_scale_constant (a : ℝ) (cH : ℕ) : ℝ := (a + 12) * cH + 10 * (a + 8)

def exponential_estimate_1 (d q₀ : ℕ) (x a : ℝ) : ℝ := (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30))

def logarithmic_cutoff_2 (x a : ℝ) : ℕ := ⌈x ^ (2 * (a + 30))⌉₊

def logarithmic_cutoff_1 (x a : ℝ) (P : ℕ) : ℕ := ⌈Real.log P * x ^ (a + 30)⌉₊

def logarithmic_scale_index (x a : ℝ) (q₀ P : ℕ) : ℕ := logarithmic_cutoff_1 x a P + ⌈3 * logarithmic_cutoff_1 x a P * Real.log q₀ / Real.log P⌉₊

def log_prime_scale (x a : ℝ) (P : ℕ) : ℝ := Real.log P / (logarithmic_cutoff_2 x a * logarithmic_cutoff_1 x a P)

def galois_infinite_place (h x : ℝ) (q₀ : ℕ) : ℝ := h * x / (q₀ : ℝ) ^ 3

def finite_ball_of_log_scale (x a h : ℝ) (q₀ P : ℕ) (hβ : 0 < galois_infinite_place h x q₀) (hη : 0 < log_prime_scale x a P)
    (complex_coordinates : log_prime_scale x a P ≤ 1 / 50) : FiniteSetWithZeroAndFinset :=
  ⟨galois_infinite_place h x q₀, log_prime_scale x a P, logarithmic_cutoff_2 x a * logarithmic_scale_index x a q₀ P, hβ, hη, complex_coordinates⟩

def logarithmic_scale_index_1 (lo : ℝ) (P : ℕ) : ℕ := ⌈Real.log (lo ^ 2) / Real.log P⌉₊

def log_scale_index_1 (x η' : ℝ) (q₀ : ℕ) : ℕ := ⌈Real.log ((q₀ : ℝ) ^ 2 / x) / η'⌉₊

def geometric_ball_data (x η' h : ℝ) (q₀ K₁ : ℕ) (hh : 0 < h) (hη : 0 < η') (complex_coordinates : η' ≤ 1 / 50) : FiniteSetWithZeroAndFinset :=
  ⟨h * Real.exp (-(log_scale_index_1 x η' q₀ * η')), η', log_scale_index_1 x η' q₀ + K₁, mul_pos hh (Real.exp_pos _), hη, complex_coordinates⟩

end ExtendedRiemannHypothesis_1.GaloisIntegers
