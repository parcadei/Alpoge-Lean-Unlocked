module
public import P.ExistsSectionDerivativeMatrix_M93135
public import P.AnalyticCoordinateData_M99312

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.EffectiveForm_1
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData pull GrowthDualityHypotheses)

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type}

def aeval_witt_coordinates (f : MvPolynomial ι ℤ) : WittVector p (AnalyticCoordinateData K 2 ι) := aeval (exists_universal_support_polynomial p (fun _ : ι => 2) K) f

def padic_polynomial_hom (f : MvPolynomial ι ℤ) : AnalyticCoordinateData K 2 ι := (aeval_witt_coordinates p K f).coeff 0 ^ p

def bounded_coordinate_submodule (ρ : κ → MvPolynomial ι ℤ) (b : ℕ) : Submodule K (AnalyticCoordinateData K 2 ι) :=
  Submodule.span K {a | ∃ i, ∃ j < 2, a = (aeval_witt_coordinates p K (ρ i)).coeff j} * weight_filtration_1 p _ K 1 b

def analytic_coordinate_submodule (ρ : κ → MvPolynomial ι ℤ) (b : ℕ) : Submodule K (AnalyticCoordinateData K 2 ι) :=
  associated_submodule_2 p K 2 b (fun i => aeval_witt_coordinates p K (ρ i)) * weight_filtration_1 p _ K 1 b

structure WeightedOperatorDegreeBound (ρ : κ → MvPolynomial ι ℤ) (Δ : MvPolynomial ι ℤ) (t : ℕ)
    (𝒯 : AnalyticCoordinateData K 2 ι →ₗ[K] AnalyticCoordinateData K 2 ι) : Prop where
  degree : ∀ (τ : ι → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ weight_filtration_1 p _ K τ γ,
    𝒯 A ∈ weight_filtration_1 p _ K τ (γ + t * t₀)
  map_mul_left_1 : ∀ h A, 𝒯 (padic_polynomial_hom p K h * A) = padic_polynomial_hom p K h * 𝒯 A
  value : ∀ x : WittCoordinateLift p ι K, witt_polynomial_system (Set.range ρ) Δ x → ∀ A,
    ev K _ x (𝒯 A) = (aeval x Δ).coeff 0 ^ (2 * p) * ev K _ x A
  null : ∀ b, ∀ A ∈ bounded_coordinate_submodule p K ρ b, 𝒯 A ∈ analytic_coordinate_submodule p K ρ (b + t)
end Defs

def integral_polynomial_system_bound {ι κ : Type} [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (Δ : MvPolynomial ι ℤ) (c : ℕ) : Prop :=
  ∀ N : ℕ, ∃ η : ι → MvPolynomial (ι ⊕ Option κ) ℤ,
    (∀ l, ∀ m ∈ (η l).support, 1 ≤ ∑ i, m (.inr (some i)) ∧ m (.inr none) ≤ 2 * ∑ i, m (.inr (some i)) ∧
      ∑ l', m (.inl l') ≤ c * ∑ i, m (.inr (some i))) ∧
    ∀ i, aeval (fun l => X (.inl l) + η l) (ρ i) - (rename .inl (ρ i) - X (.inr (some i))) ∈
      Ideal.span (Set.range fun i : κ => (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ)) ^ N ⊔
        Ideal.span {X (.inr none) * rename .inl Δ - 1}

def polynomial_section_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] [CharP K p] (f : MvPolynomial ι ℤ),
  (∀ (c : ℕ) (τ : ι → ℝ) (t : ℝ), f.totalDegree ≤ c → 0 ≤ t → (∀ l, τ l ≤ t) →
    (aeval_witt_coordinates p K f).coeff 0 ∈ weight_filtration_1 p _ K τ (c * t / p) ∧ (aeval_witt_coordinates p K f).coeff 1 ∈ weight_filtration_1 p _ K τ (c * t)) ∧
  padic_polynomial_hom p K f = disjoint_average_norm_dist_bounds p _ K (map (Int.castRingHom K) f) ∧
  ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittCoordinateLift p ι S), ∀ j < 2,
    ev K _ x ((aeval_witt_coordinates p K f).coeff j) = (aeval x f).coeff j

def polynomial_evaluation_condition_9 : Prop := ∀ (K β : Type) [Field K] [IsAlgClosed K] [Fintype β] (ν : β → Polynomial K)
  (h : MvPolynomial β K), (∀ b, ν b ≠ 0) →
  (∀ x : β → K, (∀ b, (ν b).eval (x b) = 0 ∧ (Polynomial.derivative (ν b)).eval (x b) ≠ 0) → eval x h = 0) →
    (∏ b, Polynomial.aeval (X b) (Polynomial.derivative (ν b))) ^ 2 * h ∈
      Ideal.span (Set.range fun b => (Polynomial.aeval (X b) (ν b) : MvPolynomial β K))

def polynomial_specialization_condition_2 : Prop := ∀ (K β : Type) [Field K] [Fintype β] (ν : β → Polynomial K) (r : MvPolynomial β K),
  r ∈ Ideal.span (Set.range fun b => (Polynomial.aeval (X b) (ν b) : MvPolynomial β K)) →
    (∀ b, r.degreeOf b < (ν b).natDegree) → r = 0

def polynomial_coefficient_condition_69 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
  (Δ : MvPolynomial ι ℤ) (c : ℕ), integral_polynomial_system_bound ρ Δ c → (∀ i, (ρ i).totalDegree ≤ c) → Δ.totalDegree ≤ c →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], p ≠ 2 → (aeval_witt_coordinates p K Δ).coeff 0 ≠ 0 →
    ∃ 𝒯, WeightedOperatorDegreeBound p K ρ Δ (9 * c + 2) 𝒯

variable (G : ℕ → ℕ)

def polynomial_degree_condition_7 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : PolynomialEliminationData ι) (g : ℕ), 𝒟.Sized_1 g →
  integral_polynomial_system_bound 𝒟.rel 𝒟.exists_section_derivative_matrix (G g) ∧ (∀ l, Bounded_1 (G g) (𝒟.rel l)) ∧ Bounded_1 (G g) 𝒟.exists_section_derivative_matrix ∧ Bounded_1 (G g) 𝒟.lead

def polynomial_specialization_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : PolynomialEliminationData ι) (g : ℕ), 𝒟.Sized_1 g →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ∀ A ∈ weight_filtration_1 p (fun _ : ι => 2) K 1 g,
    ∃ A' ∈ weight_filtration_1 p (fun _ : ι => 2) K 1 (G g), (∀ l ∉ 𝒟.T, A'.degreeOf ⟨(l, 1), Nat.one_lt_two⟩ = 0) ∧
      padic_polynomial_hom p K 𝒟.exists_section_derivative_matrix ^ g * A - A' ∈ bounded_coordinate_submodule p K 𝒟.rel (G g)

def scalar_tower_polynomial_relation_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : PolynomialEliminationData ι) (g : ℕ), 𝒟.Sized_1 g →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ∀ A ∈ weight_filtration_1 p (fun _ : ι => 2) K 1 g,
    ∃ r : AnalyticCoordinateData K 2 ι, (∀ l : {l // l ∉ 𝒟.T}, r.degreeOf ⟨(l.1, 0), Nat.two_pos⟩ < (𝒟.ν l).natDegree) ∧
      padic_polynomial_hom p K 𝒟.lead ^ g * A - r ∈
        Submodule.span K (Set.range fun l => (aeval_witt_coordinates p K (𝒟.rel l)).coeff 0) * weight_filtration_1 p _ K 1 (G g)

def BoundedIntegralPolynomialData : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : PolynomialEliminationData ι) (g : ℕ), 𝒟.Sized_1 g →
  ∃ e ≤ G g, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
    ∀ A ∈ weight_filtration_1 p (fun _ : ι => 2) K 1 g, (∀ x : WittCoordinateLift p ι K, witt_polynomial_system (Set.range 𝒟.rel) 𝒟.E x → ev K _ x A = 0) →
      padic_polynomial_hom p K 𝒟.E ^ e * A ∈ bounded_coordinate_submodule p K 𝒟.rel (G g)

def complex_coordinate_relation_1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : PolynomialEliminationData ι) (g : ℕ), 𝒟.Sized_1 g →
  ∃ t ≤ G g, ∀ a : ℕ, ∃ e k : ℕ, e + k ≤ G (g + a) ∧
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p], p ≠ 2 →
    ∀ (u : ι) (τ : ι → ℝ) (t₀ γ : ℝ) (P R : AnalyticCoordinateData K 2 ι) (x₀ : WittCoordinateLift p ι K), (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      P ∈ weight_filtration_1 p _ K τ γ → P ∈ weight_filtration_1 p _ K 1 g → R ∈ weight_filtration_1 p _ K 1 g →
      (∀ x : WittCoordinateLift p ι K, witt_polynomial_system (Set.range 𝒟.rel) 𝒟.E x → ev K _ x P = (x u).coeff 0 ^ p * ev K _ x R) →
      witt_polynomial_system (Set.range 𝒟.rel) 𝒟.E x₀ → ev K _ x₀ P ≠ 0 →
      ∃ Y B : AnalyticCoordinateData K 2 ι, Y ∈ weight_filtration_1 p _ K τ (a * γ + t * t₀) ∧ Y ∈ weight_filtration_1 p _ K 1 k ∧ B ∈ weight_filtration_1 p _ K 1 k ∧
        padic_polynomial_hom p K 𝒟.E ^ e * (Y - padic_polynomial_hom p K (X u) ^ a * B) ∈ analytic_coordinate_submodule p K 𝒟.rel k ∧ ev K _ x₀ Y ≠ 0

def witt_rational_substitution {ι κ : Type} (ρ : κ → MvPolynomial ι ℤ) (E : MvPolynomial ι ℤ) (u : ι) (a e : ℕ) :
    κ ⊕ Fin 2 → MvPolynomial (ι ⊕ Fin 3) ℤ := Sum.elim (fun i => rename .inl (ρ i))
  ![X (.inr 1) - X (.inr 0) * rename .inl E, X (.inr 2) - X (.inl u) ^ a * X (.inr 1) ^ e]

def polynomial_degree_condition_143 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (E : MvPolynomial ι ℤ)
  (u : ι) (d a e k g : ℕ), d + a + e + k ≤ g → E.totalDegree ≤ g → ∀ k' ≥ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (τ : ι ⊕ Fin 3 → ℝ) (γ' : ℝ) (γ : ℕ → ℝ)
    (Y B : Fin d → AnalyticCoordinateData K 2 ι), (∀ i, Y i ∈ weight_filtration_1 p _ K (τ ∘ .inl) γ' ∧ Y i ∈ weight_filtration_1 p _ K 1 k ∧ B i ∈ weight_filtration_1 p _ K 1 k ∧
      padic_polynomial_hom p K E ^ e * (Y i - padic_polynomial_hom p K (X u) ^ a * B i) ∈ analytic_coordinate_submodule p K ρ k) →
    d * (γ' + e * τ (.inr 1)) ≤ γ 0 →
    ∏ i, disjoint_average_norm_dist_bounds p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) (Y i) ∈
      null (ι := (ι ⊕ Fin 3) × Fin d) (κ := (κ ⊕ Fin 2) × Fin d) (φ := Unit) p K 2 k'
        (fun q => aeval (fun l => exists_universal_support_polynomial p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (l, q.2)) (witt_rational_substitution ρ E u a e q.1))
        (fun q => τ q.1) γ (fun _ _ => (∏ i, disjoint_average_norm_dist_bounds p _ K (X (.inr 2, i))) ^ 1) 1

def polynomial_coefficient_bound_14 : Prop := ∀ G G', Lift G G' → polynomial_degree_condition_7 G'
def polynomial_substitution_condition_5 : Prop := polynomial_section_condition → polynomial_coefficient_condition_69
def polynomial_expansion_property_1 : Prop := polynomial_section_condition → ∀ G G', Lift G G' → polynomial_degree_condition_7 G → polynomial_specialization_condition G'
def bound_on_number_field_valuations : Prop := polynomial_section_condition → multivariate_polynomial_condition_95 → ∀ G G', Lift G G' → polynomial_degree_condition_7 G → scalar_tower_polynomial_relation_condition G'
def mv_polynomial_condition_2 : Prop := polynomial_section_condition → homogenization_condition_1 → polynomial_evaluation_condition_9 → polynomial_specialization_condition_2 → ∀ G G', Lift G G' →
  polynomial_degree_condition_7 G → polynomial_specialization_condition G → scalar_tower_polynomial_relation_condition G → BoundedIntegralPolynomialData G'
def polynomial_witness_of_weight_and_ring : Prop := polynomial_section_condition → polynomial_coefficient_condition_69 → ∀ G G', Lift G G' → polynomial_degree_condition_7 G → BoundedIntegralPolynomialData G → complex_coordinate_relation_1 G'
def polynomial_evaluation_condition_1 : Prop := GrowthDualityHypotheses → polynomial_section_condition → ∀ G G', Lift G G' → polynomial_degree_condition_143 G'

end w_arith.scalar_extension_condition_1.EffectiveForm_1
