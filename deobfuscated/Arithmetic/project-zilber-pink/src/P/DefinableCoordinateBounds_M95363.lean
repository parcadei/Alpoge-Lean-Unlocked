import P.NumberFieldApproximationData_M32103
import P.DifferentialHeightData_M93254

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Matrix Polynomial
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le Eqv exists_monic_division_degree_bound)
open IntegralValuations_3 (val_166)
open Top (BoundedLieFiltration)

abbrev InvariantTensorStabilizer := ℂ ≃+* ℂ
def bou_100 (k : BoundedLieFiltration) (σ : InvariantTensorStabilizer) : Prop := ∀ a ∈ k, σ a = a
def One {p : ℕ} (v : Pad_200 p) (k : BoundedLieFiltration) : Prop := val_166 v ∧ ∀ a ∈ k, ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε
def frobenius_tensor_condition {p : ℕ} (v : Pad_200 p) (e : ℕ) (τ : InvariantTensorStabilizer) : Prop := 0 < e ∧ ∀ a, IsAlgebraic ℚ a → v.ν a ≤ 1 → v.ν (τ a - a ^ p ^ e) < 1
def CartierOperator {n : ℕ} (M : ℕ) (α β : transform_compatible n ℚ) : Prop := ∃ (d : ℕ) (A : transform_compatible n ℤ), d.Coprime M ∧ (d : ℚ) • (α - β) = (M : ℚ) • pairing_condition_of_abs_det_le A
abbrev definable_coordinate_bounds {n : ℕ} (δ : transform_compatible n ℚ) : Set ℂ := (minpoly ℚ δ).rootSet ℂ
def rational_polynomial_condition (R : Set ℂ) (P : ℚ[X]) : Prop := ∀ a ∈ R, aeval a P ≠ 0 ∧ ∀ b ∈ R, a * b ∈ R → aeval (a * b) P = aeval a P * aeval b P

def integral_polynomial_condition_9 : Prop := ∀ (k E : BoundedLieFiltration) (τ : InvariantTensorStabilizer) (r : ℕ), FiniteDimensional ℚ E → k ≤ E → bou_100 k τ → 0 < r →
  ∃ (p : ℕ) (v : Pad_200 p), ¬ p ∣ r ∧ One v k ∧ ∀ a ∈ E, v.σ a = τ a
def integral_polynomial_condition_4 : Prop := E.analytic_matrix_condition_17 → IntegralValuations_3.valuation_conditions_comap_iff → integral_polynomial_condition_9
def field_valuation_bound : Prop := ∀ (f : ℚ[X]) (F : ℂ → ℂ), (∀ σ : InvariantTensorStabilizer, ∀ a ∈ f.rootSet ℂ, σ (F a) = F (σ a)) →
  ∃ P : ℚ[X], ∀ a ∈ f.rootSet ℂ, aeval a P = F a
def height_bound_condition_3 : Prop := ∀ (K : BoundedLieFiltration) [FiniteDimensional ℚ K] (θ : K) (m : ℕ), IsIntegral ℤ θ → 0 < m →
  (∀ q, q.Prime → q ≤ Module.finrank ℚ K → q ∣ m) → ∃ (a : K) (t : ℕ), IsIntegral ℤ ((a - θ) / m) ∧ 0 < t ∧
    ∏ φ : K →ₐ[ℚ] ℂ, φ a = t ∧ ∀ q, q.Prime → q ∣ t → ¬ q ∣ m → ∃ w : Pad_200 q, One w K ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1
def finite_extension_of_coprime_index : Prop := ∀ (k E : BoundedLieFiltration) (p e m : ℕ) (v : Pad_200 p) (τ : InvariantTensorStabilizer), FiniteDimensional ℚ E → k ≤ E → bou_100 k τ → frobenius_tensor_condition v e τ →
  0 < m → m.Coprime p → ∃ (K : BoundedLieFiltration) (_ : FiniteDimensional ℚ K) (a : K) (s : Finset ℕ) (j i : ℕ → ℕ), k ≤ K ∧
    IsIntegral ℤ ((a - 1) / m) ∧ ∏ φ : K →ₐ[ℚ] ℂ, φ a = (p ^ e * ∏ q ∈ s, q ^ j q : ℕ) ∧ bou_100 E (τ ^ (1 + ∑ q ∈ s, i q * j q)) ∧
    ∀ q ∈ s, ¬ q ∣ m * p ∧ ∃ w : Pad_200 q, One w k ∧ (∀ b ∈ E, w.σ b = (τ ^ i q) b) ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1
def integral_polynomial_condition_8 : Prop := height_bound_condition_3 → finite_extension_of_coprime_index
def integral_specialization_condition_2 : Prop := ∀ (n N : ℕ) (δ₀ : transform_compatible n ℚ) (wt : ℂ → ℤ) (k : BoundedLieFiltration) (u : InvariantTensorStabilizer → ℕ → transform_compatible n ℤ), 0 < N → (minpoly ℚ δ₀).Separable →
  FiniteDimensional ℚ k → (∀ b ∈ definable_coordinate_bounds δ₀, b ∈ k ∧ ‖b‖ = 1 ∧ |wt b| ≤ 1 ∧ wt b⁻¹ = -wt b) →
  (∀ M, 0 < M → (∀ σ σ', bou_100 k σ → bou_100 k σ' → ConjugatePeriodLattice M (u (σ * σ') M) (u σ M * u σ' M)) ∧
    (∀ σ M', bou_100 k σ → M' ∣ M → ConjugatePeriodLattice M' (u σ M') (u σ M)) ∧ ∃ E : BoundedLieFiltration, FiniteDimensional ℚ E ∧ ∀ σ, bou_100 E σ → ConjugatePeriodLattice M (u σ M) 1) →
  (∀ q (w : Pad_200 q), ¬ q ∣ N → One w k → ∃ P : ℚ[X], (∀ b ∈ definable_coordinate_bounds δ₀, ‖aeval b P‖ = 1 ∧ w.ν (aeval b P) = w.ν q ^ wt b) ∧
    ∀ M, 0 < M → M.Coprime q → Eqv q M (aeval δ₀ P) (pairing_condition_of_abs_det_le (u w.σ M))) →
  ∀ p e (v : Pad_200 p) τ, bou_100 k τ → frobenius_tensor_condition v e τ → ∃ P : ℚ[X], (∀ b ∈ definable_coordinate_bounds δ₀, ‖aeval b P‖ = 1 ∧ IsIntegral ℤ (p ^ e * aeval b P)) ∧
    ∀ M, 0 < M → M.Coprime p → Eqv p M (aeval δ₀ P) (pairing_condition_of_abs_det_le (u τ M))
def integral_multivariate_condition : Prop := field_valuation_bound → finite_extension_of_coprime_index → integral_specialization_condition_2
def hypersurface_data : Prop := ∀ (L : BoundedLieFiltration) (a : ℂ) (e : ℕ), Complex.I ∈ L → a ∈ L → FiniteDimensional ℚ L → 0 < e →
  (∀ σ, bou_100 L σ → ∃ b, b ^ e = a ∧ σ b = b) → ∃ b ∈ L, b ^ e = a
def integral_polynomial_extension_condition : Prop := ∀ n, ∃ c, 0 < c ∧ ∀ (δ : transform_compatible n ℚ) (e N : ℕ), 0 < e → 0 < N → (minpoly ℚ δ).Separable → δ.det ≠ 0 →
  (∀ (l : ℕ) [Fact l.Prime], ¬ l ∣ N → ∃ g : transform_compatible n ℚ_[l], g ^ e = δ.map Rat.cast) → ∃ P : ℚ[X], aeval δ P ^ e = δ ^ c ∧ rational_polynomial_condition (definable_coordinate_bounds δ) P
def integral_polynomial_condition_6 : Prop := integral_polynomial_condition_9 → field_valuation_bound → hypersurface_data → integral_polynomial_extension_condition
def projector_of_arbitrarily_small_translates : Prop := ∀ (n r : ℕ) [Fact r.Prime], ∃ c, 0 < c ∧ ∀ (ζ : transform_compatible n ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1
def integral_polynomial_condition_40 : Prop := ∀ (k : BoundedLieFiltration) (c N : ℕ), FiniteDimensional ℚ k → 0 < c → 0 < N → ∃ c', 0 < c' ∧
  ∀ (l : ℕ) (G : Submonoid InvariantTensorStabilizer) (E : BoundedLieFiltration), l.Prime → FiniteDimensional ℚ E → (∀ σ, bou_100 E σ → σ ∈ G) →
    (∀ ρ, bou_100 k ρ → ∀ σ ∈ G, ρ * σ * ρ⁻¹ ∈ G) → (∀ p (v : Pad_200 p), ¬ p ∣ N * l → One v k → v.σ ^ (c * exists_monic_division_degree_bound c p) ∈ G) →
    ∀ σ, bou_100 k σ → σ ^ c' ∈ G
def integral_polynomial_condition_61 : Prop := integral_polynomial_condition_9 → integral_polynomial_condition_40
def continuous_field_condition : Prop := ∀ (n m : ℕ) (δ : transform_compatible n ℚ) (F : Type) [Field F] [CharZero F] (Q : MvPolynomial (Fin n × Fin n) F), 0 < m →
  (minpoly ℚ δ).Separable → CartierOperator 3 δ 1 → (∀ j, MvPolynomial.eval (fun i => ((δ ^ (m * j)) i.1 i.2 : F)) Q = 0) →
    ∀ j, MvPolynomial.eval (fun i => ((δ ^ j) i.1 i.2 : F)) Q = 0
def integral_series_condition_1 : Prop := ∀ n c : ℕ, Set.Finite {R : Set (Fin n → ℤ) | ∃ (p : ℕ) (f : ℚ[X]) (a : Fin n → ℂ), p.Prime ∧ f.natDegree ≤ n ∧
  (∀ b ∈ f.rootSet ℂ, ‖b‖ = 1 ∧ IsIntegral ℤ (p ^ c * b)) ∧ (∀ i, a i ∈ f.rootSet ℂ) ∧ R = {m | IsOfFinOrder (∏ i, a i ^ m i)}}

end finite_scale_index.has_prescribed_valuation_exponents
