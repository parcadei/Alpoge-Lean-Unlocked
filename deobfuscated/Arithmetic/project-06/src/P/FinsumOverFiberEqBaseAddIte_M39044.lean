import P.ExistsConjugateCompanionOfTraceZero_M62511
import P.EtaleSolution_M27190

noncomputable section
namespace w_arith.RelativeForm_1
open Polynomial NumberField Module w_arith.One w_arith.AllDegreesForm_1
open AbcStatement_1 (ht logarithmicRadical_1)

section Defs
variable (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

def projective_coefficient_polynomial (d : ℕ) (x₀ : F) : Fin d → k := fun i => (Algebra.lmul k F x₀).charpoly.coeff i

def exists_large_parameter_threshold (x₀ : F) : ℝ := ht x₀ - logarithmicRadical_1 x₀ - log_discriminant F

variable {k} {d : ℕ}

def finsum_over_fiber_eq_base_add_ite (x₀ : F) (u : Fin d → k) : F :=
  let μ := rootMultiplicity x₀ ((polynomial_of_tuple (projective_coefficient_polynomial k d x₀)).map (algebraMap k F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀ (derivative (hasseDeriv μ (polynomial_of_tuple (projective_coefficient_polynomial k d x₀))))

def matrix_orbit_condition (t u : Fin d → k) (γ : Fin d → PowerSeries k) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ tuple_to_list γ, PowerSeries.coeff 0 f = 0 → f = 0

def extended_substitution (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ) : k :=
  (∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.aeval t f

def rational_direction_condition {σ ι : Type} [Fintype σ] (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → k) (v : Matrix σ (Fin d) k) : Prop :=
  ∀ c : σ → k, ∃ γ : Fin d → PowerSeries k, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, MvPolynomial.aeval a (ξ i) = 0 → MvPolynomial.aeval γ (ξ i) = 0

def height_one_prime_extension_condition (P : FinitePlace F) (w : FinitePlace k) : Prop := ∃ m : ℕ, 0 < m ∧ ∀ z, P (algebraMap k F z) = w z ^ m
end Defs

def bounded_directional_polynomial_tests : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ degree_cutoff d ∧
  (∀ i, V.EffectiveForm_1.Bounded_1 (degree_cutoff d) (ξ i)) ∧ ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (x₀ : F) (s : ℕ) (v : Matrix (Fin s) (Fin d) k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
    LinearIndependent k v.row → rational_direction_condition ξ (projective_coefficient_polynomial k d x₀) v →
    matrix_coordinate_bound (fun i : {i // MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) (ξ i) ≠ 0} => MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) (MvPolynomial.pderiv l (ξ i)) * v b l)
      (s * exists_large_parameter_threshold x₀ - degree_cutoff d)

def witt_coordinate_rational_approximation : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (d n q : ℕ) (N : ℝ)
  (ρ : L) (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 → x ≠ 0 →
  (∀ s ∈ recursive_coefficients n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (witt_coordinate s) ≤ 1) → q.Prime → d < q → IsNonarchimedean w →
  w q < 1 → 1 < N → w ρ ≤ 1 →
  (∀ s ∈ recursive_coefficients n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧ w (witt_coordinate s - ρ * e) < 1) →
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧ w (witt_coordinate x - ρ * e) < 1

def archimedean_absolute_value_bound : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Field L]
  [CharZero L] [IsAlgClosed L] [Algebra k L] (d : ℕ) (x₀ : F) (σ : Fin d ≃ (F →ₐ[k] L)) (u : Fin d → k)
  (γ : Fin d → PowerSeries k), finrank k F = d → matrix_orbit_condition (projective_coefficient_polynomial k d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    polynomial_of_tuple (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (finsum_over_fiber_eq_base_add_ite x₀ u)

def place_norm_bound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  matrix_orbit_condition (projective_coefficient_polynomial k d x₀) u γ → (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (algebraMap k F (extended_substitution (projective_coefficient_polynomial k d x₀) u f)) ≤ 1) →
    w (finsum_over_fiber_eq_base_add_ite x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (finsum_over_fiber_eq_base_add_ite x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f ≠ 0 →
        ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f)) = N ^ (-e) ∧
          w (algebraMap k F (extended_substitution (projective_coefficient_polynomial k d x₀) u f - ρ * e)) < 1) → w x₀ = 1 → w (finsum_over_fiber_eq_base_add_ite x₀ u) < 1

def fiber_sum_number_field_height_bound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) k), finrank k F = d → LinearIndependent k v.row → (∀ b, ∃ γ, matrix_orbit_condition (projective_coefficient_polynomial k d x₀) (v b) γ) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L) (ψ : Fin s → F →ₐ[k] L),
      (Matrix.of fun b a => ψ a (finsum_over_fiber_eq_base_add_ite x₀ (v b))).det ≠ 0 ∧ ∀ C : Matrix (Fin s) (Fin s) k,
        (Matrix.of fun b a => ψ a (finsum_over_fiber_eq_base_add_ite x₀ ((C * v) b))).det =
          algebraMap k L C.det * (Matrix.of fun b a => ψ a (finsum_over_fiber_eq_base_add_ite x₀ (v b))).det

def fiber_sum_absolute_value_condition : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (ι : K →+* L),
  (∃ (below : FinitePlace L → FinitePlace K) (m : FinitePlace L → ℕ), (∀ W, 0 < m W ∧ ∀ z, W (ι z) = below W z ^ m W) ∧
    ∀ w, ∃ s : Finset (FinitePlace L), (∀ W, W ∈ s ↔ below W = w) ∧ finrank ℚ K * ∑ W ∈ s, m W = finrank ℚ L) ∧
  ∀ f : InfinitePlace K → ℝ, (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, W.mult * f (W.comap ι) =
    finrank ℚ L * ∑ w : InfinitePlace K, w.mult * f w

def ramification_log_norm_sum_bound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  (s : Finset (FinitePlace F)) (e : FinitePlace F → ℤ),
  (∀ P ∈ s, ∃ (w : FinitePlace k) (π : k), height_one_prime_extension_condition P w ∧ order w π = 1 ∧ order P (algebraMap k F π) = e P) →
    ∑ P ∈ s, ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤ finrank ℚ F * log_discriminant F

def log_min_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → y ≠ 1 →
  ∑ w : InfinitePlace F, w.mult * Real.log (min (w y) (w (1 - y))) +
    ∑ᶠ P : FinitePlace F, Real.log (min (P y) (P (1 - y))) ≤ finrank ℚ F * (2 - ht y)

def finsum_over_fiber_local_height_bound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ) (x₀ : F),
  finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → ∃ (s : Finset (FinitePlace F)) (local_log_height : FinitePlace F → ℝ), (∀ P ∉ s, local_log_height P = 0) ∧
    ∑ P ∈ s, local_log_height P ≤ finrank ℚ F * (logarithmicRadical_1 x₀ + log_discriminant F + 10 * (d + 1) ^ 3) ∧
    ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), height_one_prime_extension_condition P w →
      (∀ t : k, ∃ γ, matrix_orbit_condition (projective_coefficient_polynomial k d x₀) (t • u) γ) → w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
      (∀ f ∈ tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f ≠ 0 →
        w (extended_substitution (projective_coefficient_polynomial k d x₀) u f -
          c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f)) ≤ 1) →
      P (finsum_over_fiber_eq_base_add_ite x₀ u) ≤ Real.exp (local_log_height P) * min (P x₀) (P (1 - x₀))

def fiber_sum_absolute_value_comparison : Prop := ∀ (k F ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s e : ℕ)
  (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  LinearIndependent k v.row → (∀ c : Fin s → k, ∃ γ, matrix_orbit_condition (projective_coefficient_polynomial k d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f ∧
      ∀ b, V b l / x l = extended_substitution (projective_coefficient_polynomial k d x₀) (v b) f) →
  matrix_coordinate_bound x V (s * exists_large_parameter_threshold x₀ - degree_cutoff d)

def witt_approximation_of_absolute_value_bounds : Prop := absolute_value_polynomial_condition_1 → absolute_value_polynomial_bound_3 → coefficient_absolute_value_bound → witt_coordinate_rational_approximation
def arithmetic_absolute_value_bound : Prop := companion_polynomial_absolute_value_bound → absolute_value_polynomial_bound_3 → archimedean_absolute_value_bound
def place_norm_bound_of_auxiliary_conditions : Prop := companion_polynomial_absolute_value_bound → archimedean_absolute_value_bound → absolute_polynomial_bound_2 → absolute_evaluation_condition → witt_coordinate_rational_approximation → place_norm_bound
def fiber_absolute_height_condition : Prop := archimedean_absolute_value_bound → fiber_sum_number_field_height_bound
def absolute_value_field_condition : Prop := place_norm_bound → ramification_log_norm_sum_bound → finsum_over_fiber_local_height_bound
def fiber_sum_absolute_value_condition_1 : Prop := place_norm_bound → fiber_sum_number_field_height_bound → fiber_sum_absolute_value_condition → log_min_height_bound → finsum_over_fiber_local_height_bound → fiber_sum_absolute_value_comparison
def place_absolute_value_condition : Prop := companion_polynomial_absolute_value_bound → fiber_sum_absolute_value_comparison → bounded_directional_polynomial_tests

end w_arith.RelativeForm_1
