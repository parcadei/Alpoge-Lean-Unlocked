import P.AdjointRelationOfTraceSqEq_M13756
import P.DisjointAverageNormDistBounds_M58801
import P.AffineRelationSystem_M56484
import P.ExistsBoundedIntEvalNeZero_M71008
import P.MatrixListProdBound_M52671
import P.ExistsUniformValuationBoundOfIsAlgebra_M95527
import P.VanishingOfOppositeLinearForms_M23309
import P.EtaleSolutionCombinedBound_M98778
import P.ExistsNonzeroHomogeneousAuxiliary_M29992
import P.ExistsMultipleOfEigenvalueMem_M48689
import P.EtaleSolution_M71087
import P.RadicalBoundCondition_M07174

section

noncomputable section

namespace ExplicitBounds_1.ArithmeticCoefficients

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField

def pairing_degree_bound (d : ℕ) : ℕ := 16 * (d + 1) ^ 3

def fueter_polya_degree_bound_2 (d : ℕ) : ℕ := 16 * (d + 2) ^ 5

def homogeneous_extension_degree_bound (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5

def scaled_sum_of_pairing_degree_bounds (k : ℕ) : ℕ :=
  32 * (k + 1) ^ 2 * (homogeneous_extension_degree_bound k k + fueter_polya_degree_bound_2 k + pairing_degree_bound k)

def packing_polynomial_constant (k : ℕ) : ℝ := 1 / (20 * (k : ℝ) ^ 2)

theorem square_le_pairing_degree_bound (k : ℕ) : k ^ 2 ≤ scaled_sum_of_pairing_degree_bounds k := by
  have : 0 < pairing_degree_bound k := by unfold pairing_degree_bound; positivity
  calc k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
    _ ≤ scaled_sum_of_pairing_degree_bounds k := by unfold scaled_sum_of_pairing_degree_bounds; nlinarith

structure NumberFieldPresentation (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) : Prop where
  finrank_eq : Module.finrank ℚ F = d
  monic : f.Monic
  natDegree_eq : f.natDegree = d
  aeval_eq_zero : Polynomial.aeval θ f = 0
  linearIndependent : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))
  exists_resultant_bezout_coeffs : ∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ
  ne_zero : Δ ≠ 0
  bound_trans : w_arith.derivation_finset_prod Δ ≤ pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F
  polynomial_witness_eq : ∀ i, w_arith.derivation_finset_prod (f.coeff i) ≤ pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F
  log_height_le_of_place_bound : Real.log (max 1 (house (θ : F))) ≤ pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F
  mul_eq_sum_support_product : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)
  integral_power_basis_relation :
    ∀ x a, w_arith.derivation_finset_prod (co x a) ≤ Real.log (max 1 (house (x : F))) + pairing_degree_bound d *
        w_arith.translated_modular_norm.number_field_log_bound F

def exists_homogeneous_extension {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) :
    MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))

def norm_coordinate_polynomial {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type}
    (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ) (z : ι → 𝓞 F) (u : ℕ → ι) (j : ℕ) :
    MvPolynomial (ι × Fin d) ℤ :=
  C (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) * rename (fun a => (u j, a)) Nf

def bounded_polynomial_substitution_data (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (n s k : ℕ) (ρ' : κ → MvPolynomial ι ℤ) (τ' : ι → ℝ) (γ' : ℕ → ℝ)
    (u' : ℕ → MvPolynomial ι ℤ) (g : ℕ → ℕ) (z' : ι → ℤ) : Prop :=
  ∀ G ∈ w_arith.null (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k
      (fun i => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ' i)) τ' γ'
      (fun j _ => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u' j)) ^ g j) s,
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z') G = 0

def witt_integral_coordinates (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] (n s k : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ w_arith.null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k
      (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
        (fun l => exists_universal_support_polynomial p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, q.2)) (ρ q.1))
      (fun q => τ q.1) γ (fun j _ => (∏ i, disjoint_average_norm_dist_bounds p _ _ (X (u j, i))) ^ g j) s,
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end ExplicitBounds_1.ArithmeticCoefficients
