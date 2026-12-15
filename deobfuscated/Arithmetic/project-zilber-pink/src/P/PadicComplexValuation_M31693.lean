import P.DerivationFinsetProd_M31363
import P.NormKroneckerEqMul_M76228

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue
open MvPolynomial Complex Matrix
open scoped Real Classical

abbrev V (a : ℕ) := Fin a → ℂ
abbrev InvolutionPreservingRepresentation (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def BoundedMatrixComparison (ρ : ℝ) (a : ℕ) : Set (V a) := {x | ∀ j, x j ≠ 0 ∧ ‖x j‖ < ρ}
def GeneratedFunctionAlgebra (a : ℕ) : Set (V a) := {x | ∀ j, x j ≠ 0 ∧ ‖x j‖ ≤ 1}
section
variable {s a m r : ℕ} (ζ : V s) (R : ℕ)
def complex_polynomial_condition_2 {κ : Type} (Q : MvPolynomial κ ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin s ⊕ κ) ℤ, PolynomialExpressionBound R P ∧ Q = aeval (Sum.elim (fun i => C (ζ i)) X) P
structure GradedGeneratorBounds (F : ℕ → ℕ) : Prop where
  transfer_invariant_valuation_predicate : GradedFractionGenerators F
  up : s ≤ F 0 ∧ ∀ i, ‖ζ i‖ ≤ F 0
  lo : ∀ R (P : MvPolynomial (Fin s) ℤ), PolynomialExpressionBound R P → aeval ζ P ≠ 0 → 1 ≤ F R * ‖aeval ζ P‖
def characters_agree_on_domain (S : Set (V a)) (f : V a → ℂ) : Prop :=
  ∃ Q : MvPolynomial (Option (Fin a)) ℂ, complex_polynomial_condition_2 ζ R Q ∧ Q ≠ 0 ∧ ∀ x ∈ S, eval (fun o => o.elim (f x) x) Q = 0
def PadicComplexValuation (S : Set (V a)) (f : V a → V m) (g : V a → ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin m) ℂ, P.totalDegree ≤ R ∧ ∀ x ∈ S, g x = eval (f x) P
def GeometricallyPrimeLinearPresentation (S : Set (V a)) (f : V a → V m) : Prop :=
  AnalyticOnNhd ℂ f S ∧ ∀ i j, PadicComplexValuation R S f fun x => fderiv ℂ f x (Pi.single j 1) i
def MinimalPole (ρ : ℝ) (φ : V a → V r) : Prop := a ≤ R ∧ r ≤ R ∧ ∃ m ≤ R, ∃ f : V a → V m, GeometricallyPrimeLinearPresentation R (BoundedMatrixComparison ρ a) f ∧
  (∀ i, characters_agree_on_domain ζ R (BoundedMatrixComparison ρ a) (f · i)) ∧ ∀ k, ∃ i, ∀ x ∈ BoundedMatrixComparison ρ a, φ x k = f x i
def OppositeUnipotentFactorization (ρ : ℝ) (φ : V a → V r) : Prop := MinimalPole ζ R ρ φ ∧ ∀ x ∈ BoundedMatrixComparison ρ a, Function.Injective (fderiv ℂ φ x)
def AuxiliaryPolynomialBounds (S : Set (V r)) (Q : ∀ a, (V a → V r) → Prop) : Prop := ∃ N ≤ R, ∃ (a : Fin N → ℕ) (φ : ∀ i, V (a i) → V r),
  (∀ i, OppositeUnipotentFactorization ζ R 1000 (φ i) ∧ Q _ (φ i)) ∧ ∀ p ∈ S, ∃ i, ∃ x ∈ GeneratedFunctionAlgebra (a i), φ i x = p
def theta_family_condition (a : ℕ) (φ : V a → V r) : Prop := ∀ Q : MvPolynomial (Fin r) ℂ, complex_polynomial_condition_2 ζ R Q →
  (∀ x ∈ BoundedMatrixComparison 1000 a, eval (φ x) Q = 0) ∨ ∀ x ∈ BoundedMatrixComparison 1000 a, eval (φ x) Q ≠ 0
def mono (M : Matrix (Fin a) (Fin a) ℕ) (w : V a) : V a := fun j => ∏ i, w i ^ M j i
def exi_113 (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) : Polynomial ℂ :=
  aeval (fun o => o.elim Polynomial.X fun i => Polynomial.C (p i)) Q
end
def power_series_evaluation_condition (k : ℕ) (P : ∀ {s : ℕ}, V s → ℕ → ℕ → Prop) : Prop := ∀ s (ζ : V s) F R, GradedGeneratorBounds ζ F → ContainsSpecialLinear_1 R → P ζ R (F^[k] R)

def complexity_derivative_condition : Prop := power_series_evaluation_condition 2 fun ζ R R' => ∀ a m ρ (g : V a → V m) (h : V a → ℂ) (Q : MvPolynomial (Option (Fin m)) ℂ), a ≤ R → m ≤ R →
  AnalyticOnNhd ℂ g (BoundedMatrixComparison ρ a) → AnalyticOnNhd ℂ h (BoundedMatrixComparison ρ a) → (∀ i, characters_agree_on_domain ζ R (BoundedMatrixComparison ρ a) (g · i)) → complex_polynomial_condition_2 ζ R Q →
  (∀ x ∈ BoundedMatrixComparison ρ a, (exi_113 Q (g x)).eval (h x) = 0) → (∃ x ∈ BoundedMatrixComparison ρ a, exi_113 Q (g x) ≠ 0) → characters_agree_on_domain ζ R' (BoundedMatrixComparison ρ a) h
def general_type_finite_sup_condition : Prop := power_series_evaluation_condition 4 fun ζ R R' => ∀ a r ρ (φ : V a → V r), MinimalPole ζ R ρ φ → AnalyticOnNhd ℂ φ (BoundedMatrixComparison ρ a) ∧
  (∀ R₁ ρ₁, R ≤ R₁ → ρ₁ ≤ ρ → MinimalPole ζ R₁ ρ₁ φ) ∧
  (∀ a' ρ' (ψ : V a' → V a), MinimalPole ζ R ρ' ψ → Set.MapsTo ψ (BoundedMatrixComparison ρ' a') (BoundedMatrixComparison ρ a) → MinimalPole ζ R' ρ' (φ ∘ ψ)) ∧
  (∀ r' (φ' : V a → V r'), MinimalPole ζ R ρ φ' → MinimalPole ζ R' ρ fun x => Fin.append (φ x) (φ' x)) ∧
  ∀ r' ≤ R, ∀ (h : V a → V r') (Q : Fin r' → MvPolynomial (Option (Fin r)) ℂ), AnalyticOnNhd ℂ h (BoundedMatrixComparison ρ a) →
    (∀ i, complex_polynomial_condition_2 ζ R (Q i) ∧ ∀ x ∈ BoundedMatrixComparison ρ a, (exi_113 (Q i) (φ x)).eval (h x i) = 0 ∧ (exi_113 (Q i) (φ x)).derivative.eval (h x i) ≠ 0) →
      MinimalPole ζ R' ρ h
def analytic_field_condition : Prop := power_series_evaluation_condition 2 fun ζ R R' => ∀ a ≤ R, ∀ f, AnalyticOnNhd ℂ f (BoundedMatrixComparison 1000 a) → characters_agree_on_domain ζ R (BoundedMatrixComparison 1000 a) f →
  ∀ x ∈ BoundedMatrixComparison 900 a, ‖f x‖ * ∏ j, ‖x j‖ ^ R ≤ R'
def nonvanishing_analytic_monomial_comparison : Prop := power_series_evaluation_condition 3 fun ζ R R' => ∀ a ≤ R, ∀ f, AnalyticOnNhd ℂ f (BoundedMatrixComparison 1000 a) → characters_agree_on_domain ζ R (BoundedMatrixComparison 1000 a) f →
  (∀ x ∈ BoundedMatrixComparison 1000 a, f x ≠ 0) → ∃ α : Fin a → ℤ, (∀ j, |α j| ≤ R') ∧
    ∀ x ∈ BoundedMatrixComparison 800 a, ‖f x‖ ≤ R' * ∏ j, ‖x j‖ ^ α j ∧ ∏ j, ‖x j‖ ^ α j ≤ R' * ‖f x‖
def analytic_lipschitz_on_inner_domain : Prop := ∀ a (f : V a → ℂ) (B : ℝ), AnalyticOnNhd ℂ f (BoundedMatrixComparison 3 a) → (∀ x ∈ BoundedMatrixComparison 3 a, ‖f x‖ ≤ B) →
  ∀ x ∈ BoundedMatrixComparison 2 a, ∀ y ∈ BoundedMatrixComparison 2 a, ‖f x - f y‖ ≤ a * B * ‖x - y‖
def maps_to_and_image_diameter_bound : Prop := power_series_evaluation_condition 1 fun ζ R R' => ∀ a ≤ R, AuxiliaryPolynomialBounds ζ R' (GeneratedFunctionAlgebra a) fun a' ψ =>
  Set.MapsTo ψ (BoundedMatrixComparison 1000 a') (BoundedMatrixComparison (1 + 1 / R) a) ∧ ∀ x ∈ BoundedMatrixComparison 1000 a', ∀ y ∈ BoundedMatrixComparison 1000 a', ‖ψ x - ψ y‖ ≤ 1 / R
def even_theta_compatibility : Prop := power_series_evaluation_condition 1 fun ζ R R' => ∀ a ≤ R, (∀ (M : Matrix (Fin a) (Fin a) ℕ) ρ, (∀ i j, M i j ≤ R) →
    (M.map (Nat.cast : ℕ → ℤ)).det ≠ 0 → OppositeUnipotentFactorization ζ R' ρ (mono M)) ∧
  ∀ Γ : Finset (Fin a → ℤ), Γ.card ≤ R → (∀ γ ∈ Γ, ∀ j, |γ j| ≤ R) → ∃ 𝒜 : Finset (Matrix (Fin a) (Fin a) ℕ), 𝒜.card ≤ R' ∧
    (∀ M ∈ 𝒜, (∀ i j, M i j ≤ R') ∧ (M.map (Nat.cast : ℕ → ℤ)).det ≠ 0 ∧
      ∀ γ ∈ Γ, 0 ≤ γ ᵥ* M.map Nat.cast ∨ γ ᵥ* M.map Nat.cast ≤ 0) ∧ ∀ x ∈ GeneratedFunctionAlgebra a, ∃ M ∈ 𝒜, ∃ w ∈ GeneratedFunctionAlgebra a, mono M w = x
def integrability_condition : Prop := power_series_evaluation_condition 2 fun ζ R R' => ∀ r ≤ R, ∀ Q : MvPolynomial (Option (Fin r)) ℂ, complex_polynomial_condition_2 ζ R Q → ∀ p p' : V r,
  (∀ P, complex_polynomial_condition_2 ζ R' P → (eval p P = 0 ↔ eval p' P = 0)) →
    (exi_113 Q p).degree = (exi_113 Q p').degree ∧ (exi_113 Q p).roots.toFinset.card = (exi_113 Q p').roots.toFinset.card
def analytic_regularity_1 : Prop := ∀ (a d k : ℕ) (ρ : ℝ) (P : V a → Polynomial ℂ), 0 < ρ → (∀ i, AnalyticOnNhd ℂ (fun x => (P x).coeff i) (BoundedMatrixComparison (ρ ^ d.factorial) a)) →
  (∀ x ∈ BoundedMatrixComparison (ρ ^ d.factorial) a, (P x).degree = d ∧ (P x).roots.toFinset.card = k) → ∃ r : V a → V k, AnalyticOnNhd ℂ r (BoundedMatrixComparison ρ a) ∧
    ∀ w ∈ BoundedMatrixComparison ρ a, Function.Injective (r w) ∧ ∀ Y, (P (w ^ d.factorial)).eval Y = 0 ↔ Y ∈ Set.range (r w)
def analytic_continuation_hypothesis_1 : Prop := power_series_evaluation_condition 60 fun ζ R R' => ∀ a k (r : V a → V k), MinimalPole ζ R 1000 r → (∀ x ∈ BoundedMatrixComparison 1000 a, Function.Injective (r x)) →
  AuxiliaryPolynomialBounds ζ R' {p : V (a + 1) | Fin.tail p ∈ GeneratedFunctionAlgebra a ∧ p 0 ∉ Set.range (r (Fin.tail p))} fun a' ψ =>
    ∀ w ∈ BoundedMatrixComparison 1000 a', Fin.tail (ψ w) ∈ BoundedMatrixComparison 1000 a ∧ ψ w 0 ∉ Set.range (r (Fin.tail (ψ w)))
def saturated_subfield_valuation_obstruction : Prop := ∀ s (ζ : V s) F R R₁ r, GradedGeneratorBounds ζ F → ContainsSpecialLinear_1 R → r ≤ R → F^[5] R ≤ R₁ →
  AuxiliaryPolynomialBounds ζ R₁ (Set.univ : Set (V r)) (theta_family_condition ζ (F^[5] R)) → AuxiliaryPolynomialBounds ζ (F^[110] R₁) (Set.univ : Set (V (r + 1))) (theta_family_condition ζ R)
def analytic_polynomial_system_condition : Prop := ∀ s (ζ : V s) F R r, GradedGeneratorBounds ζ F → ContainsSpecialLinear_1 R → r ≤ R → AuxiliaryPolynomialBounds ζ (F^[115 * r] R) (Set.univ : Set (V r)) (theta_family_condition ζ R)
def exists_graded_generator_bounds : Prop := ∀ s (ζ : V s), ∃ F, GradedGeneratorBounds ζ F
def analytic_polynomial_bound_condition : Prop := ∀ s (ζ : V s) R, ContainsSpecialLinear_1 R → s ≤ R → (∀ i, is_dependent_over_set R (ζ i)) → GradedGeneratorBounds ζ fun t => A 10 (t + R)

def WeightedColumnData (η : ℝ) (a : ℕ) : Set (V a) := {z | ∀ j, -η < (z j).im}
def PolarizedPeriodData (a : ℕ) : Set (V a) := {z | ∀ j, |(z j).re| < 1 ∧ -(1 / 4) < (z j).im}
def eval_product_coeff_relation {a : ℕ} (z : V a) : V a := fun j => exp (2 * π * I * z j)
def polynomial_function_sum (N : ℕ) (p : ℕ → Polynomial ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ := ∑ i ∈ Finset.range N, (p i).eval z * iteratedDeriv i g z
def number_field_mv_polynomial_condition : Prop := ∀ n K : ℕ, ∃ p : ℕ → Polynomial ℂ, (∀ i, (p i).natDegree ≤ n) ∧
  (∀ q : Polynomial ℂ, q.natDegree < n → ∀ z, polynomial_function_sum (n * (K + 2) + 1) p q.eval z = q.eval 0) ∧
  ∀ (g : ℂ → ℂ) (B : ℝ), AnalyticOnNhd ℂ g {z | -(1 / 2) < z.im} →
    (∀ z : ℂ, -(1 / 2) < z.im → (fwdDiff 1)^[n] g z = 0) →
    (∀ z : ℂ, -(1 / 2) < z.im → |z.re| ≤ n + 2 → ‖g z‖ ≤ B * Real.exp (2 * π * K * z.im)) →
    ∀ z : ℂ, -(1 / 4) < z.im → |z.re| < 1 → ‖polynomial_function_sum (n * (K + 2) + 1) p g z‖ ≤ exists_ring_maps_with_nilpotent_images 3 (n + K + 9) * B ∧
      ‖deriv (polynomial_function_sum (n * (K + 2) + 1) p g) z‖ ≤ exists_ring_maps_with_nilpotent_images 3 (n + K + 9) * B * Real.exp (-π * z.im)
def polynomial_coefficient_condition_5 : Prop := ∀ a L (f : V a → ℂ) (B : ℝ), AnalyticOnNhd ℂ f (WeightedColumnData (3 / 4) a) →
  (∀ z ∈ WeightedColumnData (3 / 4) a, ‖f z‖ ≤ B ∧ ∀ j, f (z + Pi.single j 1) = f z) → ∃ P : MvPolynomial (Fin a) ℂ, P.totalDegree ≤ a * L ∧
    ∀ z ∈ WeightedColumnData (1 / 2) a, ‖f z - eval (eval_product_coeff_relation z) P‖ ≤ (9 * (L + 1)) ^ a * B / 2 ^ L
abbrev analytic_polynomial_indices (n m : ℕ) := Matrix (Fin n) (Fin m) ℂ
structure dist_le_of_observable_family_close (R : ℕ) {a n q : ℕ} (G : V a → analytic_polynomial_indices n q) (G' : V a → analytic_polynomial_indices q n) (T : Fin a → InvolutionPreservingRepresentation n) : Prop where
  dim : a ≤ R ∧ n ≤ R ∧ q ≤ R
  ana_103 : ∀ i k, AnalyticOnNhd ℂ (G · i k) (WeightedColumnData (3 / 4) a) ∧ AnalyticOnNhd ℂ (G' · k i) (WeightedColumnData (3 / 4) a)
  exists_universal_support_polynomial : ∀ j, (T j - 1) ^ 3 = 0 ∧ (∀ l, Commute (T j) (T l)) ∧ ∀ i k, ‖T j i k‖ ≤ R
  eve_101 : ∀ z ∈ WeightedColumnData (3 / 4) a, G z * G' z = 1 ∧ ∀ j, G (z + Pi.single j 1) = T j * G z ∧ G' (z + Pi.single j 1) * T j = G' z
  transfer_invariant_valuation_predicate : ∀ z ∈ WeightedColumnData (3 / 4) a, (∀ j, |(z j).re| ≤ 1) → ∀ i k,
    ‖G z i k‖ ≤ R * Real.exp (R * ∑ j, ((z j).im + 1)) ∧ ‖G' z k i‖ ≤ R * Real.exp (R * ∑ j, ((z j).im + 1))
def DerivationEmbeddingInvariance (R : ℕ) {a n q m : ℕ} (f : V a → V m) (G : V a → analytic_polynomial_indices n q) : Prop := ∀ j, ∃ Ω : V a → InvolutionPreservingRepresentation q,
  (∀ i k, PadicComplexValuation R (WeightedColumnData (3 / 4) a) f (Ω · i k)) ∧ ∀ z ∈ WeightedColumnData (3 / 4) a, ∀ i k, fderiv ℂ (G · i k) z (Pi.single j 1) = (G z * Ω z : analytic_polynomial_indices n q) i k
def theta_stabilizer_action_norm_bound : Prop := ∀ R a n q m (f : V a → V m) (G : V a → analytic_polynomial_indices n q) G' T, ContainsSpecialLinear_1 R → dist_le_of_observable_family_close R G G' T → GeometricallyPrimeLinearPresentation R (WeightedColumnData (3 / 4) a) f → DerivationEmbeddingInvariance R f G →
  (∀ j, PadicComplexValuation R (WeightedColumnData (3 / 4) a) f (· j) ∧ PadicComplexValuation R (WeightedColumnData (3 / 4) a) f (eval_product_coeff_relation · j) ∧ PadicComplexValuation R (WeightedColumnData (3 / 4) a) f fun z => (eval_product_coeff_relation z j)⁻¹) →
  ∃ B : V a → analytic_polynomial_indices q n, (∀ i k, PadicComplexValuation (A 1 R) (WeightedColumnData (3 / 4) a) f (B · i k)) ∧ ∀ z ∈ PolarizedPeriodData a, ∀ i k, ‖(G z * B z - 1 : InvolutionPreservingRepresentation n) i k‖ ≤ 1 / (2 * n) ∧
    ∀ j, ‖fderiv ℂ (fun w => (G w * B w : InvolutionPreservingRepresentation n) i k) z (Pi.single j 1)‖ ≤ A 1 R * Real.exp (-π * (z j).im)

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue
