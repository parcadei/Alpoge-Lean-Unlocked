module
public import P.VanishingOfOppositeLinearForms_M23309

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField

def fueter_polya_constant_1 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

def primitiveElementConstant_1 (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
def normFormConstant_1 (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
def packing_polynomial_degree_bound_1 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
def blockSize_1 (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (packing_polynomial_degree_bound_1 k k + normFormConstant_1 k + primitiveElementConstant_1 k)
def packing_polynomial_constant (k : ℕ) : ℝ := 1 / (20 * (k : ℝ) ^ 2)

theorem one_le_fueter_polya_constant (F : Type) [Field F] [NumberField F] : 1 ≤ fueter_polya_constant_1 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold fueter_polya_constant_1
  linarith

theorem block_size_pos (k : ℕ) : 0 < blockSize_1 k := by
  unfold blockSize_1 primitiveElementConstant_1
  positivity

theorem square_le_block_size (k : ℕ) : k ^ 2 ≤ blockSize_1 k := by
  unfold blockSize_1
  have h1 : k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
  have h2 : 1 ≤ packing_polynomial_degree_bound_1 k k + normFormConstant_1 k + primitiveElementConstant_1 k := by
    have : 0 < primitiveElementConstant_1 k := by unfold primitiveElementConstant_1; positivity
    omega
  calc k ^ 2 ≤ (k + 1) ^ 2 * 1 := by rw [mul_one]; exact h1
    _ ≤ 32 * (k + 1) ^ 2 * (packing_polynomial_degree_bound_1 k k + normFormConstant_1 k + primitiveElementConstant_1 k) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num)) h2

structure MonicFieldPresentation (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) : Prop where
  rank : Module.finrank ℚ F = d
  monic : f.Monic
  nat_degree_eq_1 : f.natDegree = d
  root : Polynomial.aeval θ f = 0
  indep : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))
  exists_integer_of_power_basis_exists_root : ∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ
  ne : Δ ≠ 0
  derivation_prod_le_log_bound : derivation_finset_prod Δ ≤ primitiveElementConstant_1 d * fueter_polya_constant_1 F
  coeff_le_log_bound : ∀ i, derivation_finset_prod (f.coeff i) ≤ primitiveElementConstant_1 d * fueter_polya_constant_1 F
  hθ : Real.log (max 1 (house (θ : F))) ≤ primitiveElementConstant_1 d * fueter_polya_constant_1 F
  coord : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)
  coeff_le_log_house_add : ∀ x a, derivation_finset_prod (co x a) ≤ Real.log (max 1 (house (x : F))) + primitiveElementConstant_1 d * fueter_polya_constant_1 F

def exists_homogeneous_substitution {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))

def sign_normalized_coordinate_polynomial {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (z : ι → 𝓞 F) (u : ℕ → ι) (j : ℕ) : MvPolynomial (ι × Fin d) ℤ :=
  C (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) * rename (fun a => (u j, a)) Nf

def prime_approximation_condition (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] (n s k' : ℕ) (ρ' : κ → MvPolynomial ι ℤ)
    (τ' : ι → ℝ) (γ' : ℕ → ℝ) (u' : ℕ → MvPolynomial ι ℤ) (g : ℕ → ℕ) (z' : ι → ℤ) : Prop :=
  ∀ G ∈ null (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k' (fun i => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ' i)) τ' γ'
      (fun j _ => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u' j)) ^ g j) s,
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z') G = 0

def witt_polynomial_substitution_1 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (n s k : ℕ) (σ : Fin d → (𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => exists_universal_support_polynomial p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, disjoint_average_norm_dist_bounds p _ _ (X (u j, i))) ^ g j) s,
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end w_arith
