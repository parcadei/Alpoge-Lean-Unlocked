module
public import P.AbcPolynomialBound_M44426
public import P.NumberFieldHeight_M96927

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

def IsLinearRecurrence_1 {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)

def recurrenceCharPoly_1 {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

def IsSimpleRecurrence_1 (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  IsLinearRecurrence_1 a u ∧ (recurrenceCharPoly_1 a).Separable ∧ (recurrenceCharPoly_1 a).coeff 0 ≠ 0 ∧
    (∀ i, |a i| ≤ H) ∧ ∀ i < k, |u i| ≤ H

def exponential_power_sum {n : ℕ} (e z : Fin n → ℂ) (m : ℕ) : ℂ := ∑ s, e s * z s ^ m

def scaled_exponential_sum {n : ℕ} (e z : Fin n → ℂ) (R : ℝ) (m : ℕ) : ℂ :=
  ∑ s ∈ Finset.univ.filter (fun s => ‖z s‖ = R), e s * z s ^ m

def all_coordinates_norm_one {n : ℕ} (x : Fin n → ℂ) : Prop := ∀ j, ‖x j‖ = 1

def laurent_monomial {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) : ℂ := ∏ j, x j ^ b j

def laurent_polynomial_eval {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ) (x : Fin s → ℂ) : ℂ :=
  ∑ i, c i * laurent_monomial x (e i)

def complex_vector_weight {s : ℕ} (D : ℕ) (x : Fin s → ℂ) : ℝ :=
  ∑ j, (x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re

def skolem_positivity_bound_degree_height (d h : ℕ) : ℕ := 2 * 3 ^ (d * (4 * h + 1))

def skolem_dimension_bound (d : ℕ) : ℕ := 4 * d ^ 2 * (2 ^ (d + 2) + 1) ^ (d + 1)

def positivity_bound_1 (n d h : ℕ) : ℕ := (n * h * skolem_dimension_bound d + 2 * n + 2) ^ n + 1

def skolem_positivity_bound_of_n_beta (n β : ℕ) : ℕ := n.factorial * (β + 1) ^ n

def positivity_index_bound_1 (n k : ℕ) : ℕ := 16 * (n + 1) ^ 2 * k ^ 4

def positivity_index_bound_2 (n k κ : ℕ) : ℕ := 4 * κ * (2 * positivity_index_bound_1 n k + 1) ^ n + 1

def positivity_threshold (s D₀ : ℕ) : ℕ := 2 * s * D₀ + 1

def exponent_of_fin {s : ℕ} (D : ℕ) (b : Fin s → Fin (2 * D)) : Fin s → ℤ := fun j => (b j : ℤ) - D

def positivity_cutoff (s D₀ : ℕ) : ℕ := (s * (2 * s * D₀ + 2 * D₀ + 1) + 1) * (s + 1)

def skolem_positivity_bound (s m D₀ h : ℕ) : ℕ :=
  m * ((m + 1) ^ positivity_cutoff s D₀ * (positivity_cutoff s D₀ * (h + D₀ + 1) + 1) + h + 1)

def polynomial_matrix_charpoly {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Polynomial R)) : Polynomial (Polynomial R) :=
  Matrix.det (Matrix.of fun a b =>
    (if a = b then Polynomial.C Polynomial.X else 0) - (A a b).map Polynomial.C)

def positivity_height_bound (N T hA : ℕ) : ℕ := N.factorial * (T + 2) ^ N * (N * hA + 1)

def positivity_index_bound (d s m D₀ h : ℕ) : ℕ :=
  ((2 * positivity_threshold s D₀) ^ s + 1) *
    3 ^ (2 * d * positivity_height_bound ((2 * positivity_threshold s D₀) ^ s) (positivity_cutoff s D₀) (skolem_positivity_bound s m D₀ h))

def torsionBound_1 (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

def skolem_iteration_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n d h D : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup (fun n' => A n' 0 d (2 * skolem_positivity_bound_degree_height d h * n * h)) *
      (1 + 2 * n * h + D) + 2 * skolem_positivity_bound_degree_height d h * (n + 2 * d * h) + 1

def dimension_degree_height_bound (n d h : ℕ) : ℕ :=
  let Lt := torsionBound_1 d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  let δ := positivity_index_bound d n (2 * n) (skolem_positivity_bound_of_n_beta n (positivity_bound_1 n d hν)) hc
  let k := 2 * n * 3 ^ (d * hc) * δ + 1
  2 * Lt * (positivity_index_bound_2 n k (3 ^ (d * (n * positivity_index_bound_1 n k * hν + 1))) + 2)

def recurrence_height_bound_1 (k H : ℕ) : ℕ := 8 * k ^ 3 * (H + 1)

def positivity_search_bound (k H d : ℕ) : ℕ := k * (recurrence_height_bound_1 k H + torsionBound_1 d * H + 1)

def positivity_search_bound_1 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k.factorial + 1)).sup fun d => torsionBound_1 d *
    ((Finset.range (k + 1)).sup (fun n => skolem_iteration_bound A n d (positivity_search_bound k H d) (C k d * (1 + k * H))) + 1)

def combined_growth_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k.factorial + 1)).sup fun d => torsionBound_1 d *
    ((Finset.range (k + 1)).sup (fun n => skolem_iteration_bound A n d (positivity_search_bound k H d) (C k d * (1 + k * H)) +
      dimension_degree_height_bound n d (positivity_search_bound k H d)) + 1)

end w_arith.Roth_1.Subspace_1
