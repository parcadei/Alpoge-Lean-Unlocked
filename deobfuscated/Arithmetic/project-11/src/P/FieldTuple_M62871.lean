import P.MemIffSupportWeightLe_M28137
import P.ExistsWittLiftOfSimpleRoot_M27402
import P.ParametricPolynomialData_M30371

section

noncomputable section

namespace ExplicitBounds_1.PolynomialAlgebra_2

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 Polynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def witt_evaluation_submodule {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (k : ℝ) :
    Submodule K S :=
  (weight_filtration_1 p (fun _ : η => n) K 1 k).map (ev K _ x).toLinearMap

def witt_vector_size_bound {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (c : ℝ)
    (a : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j ∈ witt_evaluation_submodule p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n)

end

def polynomial_model_condition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S),
    Monotone (witt_evaluation_submodule p K n x) ∧ (1 : S) ∈ witt_evaluation_submodule p K n x 0 ∧
    (∀ a b y z, y ∈ witt_evaluation_submodule p K n x a → z ∈ witt_evaluation_submodule p K n x b → y * z ∈ witt_evaluation_submodule p K n x (a + b)) ∧
    (∀ l, witt_vector_size_bound p K n x 1 (x l)) ∧ (∀ m : ℤ, witt_vector_size_bound p K n x 0 m) ∧
    (∀ (c : ℕ) a b, witt_vector_size_bound p K n x c a → witt_vector_size_bound p K n x c b →
      witt_vector_size_bound p K n x c (a + b) ∧ witt_vector_size_bound p K n x c (-a)) ∧
    (∀ (c c' : ℕ) a b, witt_vector_size_bound p K n x c a → witt_vector_size_bound p K n x c' b →
      witt_vector_size_bound p K n x (c + c' : ℕ) (a * b)) ∧
    ∀ (η' : Type) (y : η' → WittVector p S) (c : ℕ) (k : ℝ), (∀ l, witt_vector_size_bound p K n x c (y l)) →
      witt_evaluation_submodule p K n y k ≤ witt_evaluation_submodule p K n x (c * k)

def polynomial_congruence_condition_3 : Prop := ∀ G c n : ℕ, ∃ c' : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
      [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
      (u : S),
    g.natDegree ≤ G → (∀ k, witt_vector_size_bound p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
    witt_vector_size_bound p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    witt_vector_size_bound p K n x c (WittVector.teichmuller p u) → witt_vector_size_bound p K n x c' θ

def polynomial_parametrization_condition_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (v u : S) (c k : ℕ),
    0 < n → v * u = 1 →
    witt_vector_size_bound p K n x c (WittVector.teichmuller p v) →
    ∀ y ∈ witt_evaluation_submodule p K n (fun o : Option η => o.elim (WittVector.teichmuller p u) x) k,
      v ^ (k * p ^ (n - 1)) * y ∈ witt_evaluation_submodule p K n x ((c + 1) * k : ℕ)

def coordinate_factor_1 {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (i : Fin N) : S :=
  (derivative (∏ j, (X - C (ε j)))).eval (ε i) * ε i

def witt_splitting_of_separable_reduction : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  (W : (WittVector p Ω)[X]), W.Monic → (W.map WittVector.constantCoeff).Separable →
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧
      Function.Injective fun i => (Θ i).coeff 0

theorem polynomial_specialization_bound_holds : witt_splitting_of_separable_reduction := fun _ _ _ _ _ _ W hW hs =>
  ExplicitBounds_1.witt_vector_ring.exists_witt_factorization_distinct_residues W hW hs

def FieldTuple : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ) (p : ℕ)
  [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (f : φ)
  (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n) (k : ℝ), 0 < n → 𝒜.W = X →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω] (x : WittCoordinateLift p (σ ⊕ ν) Ω)
      (β : WittVector p Ω) (Z : WittCoordinateLift p ζ Ω),
      let c' := fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω) (c g)
      Function.Injective (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n) x) →
      (eval_sum_vars c' x 𝒜.D).coeff 0 ≠ 0 →
      (∀ i, eval_sum_vars c' x 𝒜.D * Z i = eval_parameter_polynomial c' x 0 (𝒜.z f i)) →
      eval_sum_vars c' x 𝒜.D * β = eval_parameter_polynomial c' x 0 (𝒜.β f) →
      ∃ y ∈ witt_evaluation_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) n Z k,
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * y) →
    ∃ R ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k, 𝒜.uniform_atlas_condition p n c f Q₀ R

abbrev polynomial_grid (N M : ℕ) (ζ : Type) : Type := Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit

structure TrivialPolynomialSpecialization {γ σ ν ζ φ : Type} (𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
    (ℬ : ParametricPolynomialData γ (σ ⊕ Option ν) (polynomial_grid 𝒜.W.natDegree M ζ) φ) : Prop where
  trivial : ℬ.W = X
  values : ∀ (S : Type) [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S), IsUnit (eval_sum_vars c x
      ℬ.D) →
    let χ := eval_sum_vars c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    ∃ u : S, u * (derivative (𝒜.W.map χ)).eval ϑ = 1 ∧ IsUnit (χ 𝒜.D) ∧ ∀ f,
        IsUnit (((𝒜.β f).map χ).eval ϑ) ∧
      let η := (𝒜.W.map χ).eval ϑ * u
      (∀ β, eval_sum_vars c x ℬ.D * β = eval_parameter_polynomial c x 0 (ℬ.β f) → χ 𝒜.D * β = ((𝒜.β f).map
          χ).eval ϑ) ∧
      ∀ Z : polynomial_grid 𝒜.W.natDegree M ζ → S,
          (∀ w, eval_sum_vars c x ℬ.D * Z w = eval_parameter_polynomial c x 0 (ℬ.z f w)) →
        (∀ j, Z (.inl j) = (-1) ^ (𝒜.W.natDegree - j) *
          (hasseDeriv (𝒜.W.natDegree - j) (𝒜.W.map χ)).eval ϑ * η ^ (𝒜.W.natDegree - j - 1) * u) ∧
        (∀ i j, χ 𝒜.D * Z (.inr (.inl (some i, j))) =
          (hasseDeriv j ((𝒜.z f i).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        (∀ j, ((𝒜.β f).map χ).eval ϑ * Z (.inr (.inl (none, j))) =
          (hasseDeriv j ((𝒜.β f).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        MvPolynomial.aeval (fun j => Z (.inl j)) τ * Z (.inr (.inr ())) = 1
  ne_zero : ∀ (F : Type) [Field F] (c : γ → F) (x : σ ⊕ Option ν → F),
    let χ := eval_sum_vars c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    χ 𝒜.D ≠ 0 → (𝒜.W.map χ).eval ϑ = 0 → (derivative (𝒜.W.map χ)).eval ϑ ≠ 0 →
      (∀ f, ((𝒜.β f).map χ).eval ϑ ≠ 0) →
      MvPolynomial.aeval (fun j : Fin 𝒜.W.natDegree =>
          if (j : ℕ) + 1 = 𝒜.W.natDegree then (-1 : F) else 0) τ ≠ 0 →
      eval_sum_vars c x ℬ.D ≠ 0

def integer_mv_polynomial_size_bound {N : ℕ} (E : ℕ) (τ : MvPolynomial (Fin N) ℤ) : Prop :=
  ∀ (S : Type) [CommRing S] (ε : Fin N → S),
    MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, coordinate_factor_1 ε i ^ E

def witt_polynomial_atlas_condition {γ σ ν ζ φ : Type} (𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k :
    ℕ)
    (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (f : φ)
    (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S),
    let c' := fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g)
    (eval_sum_vars c' x 𝒜.D).coeff 0 ≠ 0 → ∃ R ∈ weight_filtration_1 p (fun _ : ζ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k,
      ∀ (Θ β : WittVector p S) (Z : WittCoordinateLift p ζ S), eval_parameter_polynomial c' x Θ 𝒜.W = 0 →
        (∀ i, eval_sum_vars c' x 𝒜.D * Z i = eval_parameter_polynomial c' x Θ (𝒜.z f i)) →
        eval_sum_vars c' x 𝒜.D * β = eval_parameter_polynomial c' x Θ (𝒜.β f) →
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev
            (PrimeLocalAnalysis.padic_matrix_set_transform p) _ Z R

end ExplicitBounds_1.PolynomialAlgebra_2
