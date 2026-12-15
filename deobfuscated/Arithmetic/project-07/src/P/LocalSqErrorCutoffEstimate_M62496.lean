module
public import P.WittCoordinateLift_M36453

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def relation_term_degree (dep : ι → ℕ) : RelationTerm dep → ℕ := fun β => β.1.2 + 1

def weighted_span_value (ω : ι → ℝ) (a : Mat_100 dep) : ℝ := Finsupp.weight (fun β => ω β.1.1 / (p : ℝ) ^ β.1.2) a

def affineHeight_1 (a : Mat_100 dep) : ℝ := Finsupp.weight (fun β => (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2) a

section
variable (dep) (K : Type) [CommRing K]
def weighted_filtration (ω : ι → ℝ) (γ : ℝ) : Submodule K (Pol_101 K dep) := restrictSupport K {a | weighted_span_value p ω a ≤ γ}
def weighted_polynomial_space_1 (ω : ι → ℝ) (γ : ℝ) : Submodule K (Pol_101 K dep) := restrictSupport K {a | weighted_span_value p ω a < γ}
def weight_filtration_submodule_1 (ω : ι → ℝ) (γ : ℝ) : Submodule K (Pol_101 K dep) := restrictSupport K {a | γ ≤ weighted_span_value p ω a}
end

variable {p} [Fact p.Prime] {K : Type} [Field K] {E : Type} [Ring E] [Algebra K E]

def val (t : Mat_100 dep →₀ E) (ε : WittCoordinateLift p ι K) : E := t.sum fun I x => ev K dep ε (monomial I 1) • x

variable (p K) in
structure PeriodicSubmodule (t : Mat_100 dep →₀ E) : Prop where
  zero : t 0 = 1
  add : ∀ ε ε' : WittCoordinateLift p ι K, val t (ε + ε') = val t ε * val t ε'

variable [DecidableEq ι]

variable (p K) in
def local_sq_error_cutoff_estimate (t : Mat_100 dep →₀ E) (S : (ι → ℕ) → Prop) : Submodule K E :=
  Submodule.span K {x | ∃ I, S (exists_ring_maps_with_nilpotent_images p I) ∧ x = t I}

variable (p K) in
def relation_coefficient_span (D : ℕ) (t : Mat_100 (relation_term_degree dep) →₀ E) (s : Mat_100 dep) : Submodule K E :=
  local_sq_error_cutoff_estimate p K t fun w => ∀ β, w β = p ^ D * s β

variable (p K dep) in
structure PolynomialQuotientPresentation [Fintype ι] (π : ∀ N : ℝ, Pol_101 K dep →ₗ[K] height_parameter_space p dep K N) (e : (ι → ℤ) → Pol_101 K dep) : Prop where
  surj : ∀ N : ℝ, N ≤ p → Function.Surjective (π N)
  ker : ∀ N : ℝ, N ≤ p → LinearMap.ker (π N) = weight_filtration_submodule_1 p dep K 1 N
  aeval_sum_eq_zero_iff_coeff : ∀ z, constantCoeff (e z) = 1
  finite_set_estimate_10 : ∀ N : ℝ, N ≤ p → ∀ z (T : Finset ι) (θ : ℝ),
    ((weighted_filtration p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ).map (LinearMap.mulLeft K (e z))).map (π N) =
      exists_bounded_integral_polynomial p dep K N (weight_filtration_submodule dep K (integer_witt_lift p K z) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ)
  nonproportional_of_distinct_unit_residues : ∀ N : ℝ, N ≤ p → ∀ τ : ι → ℝ, (∀ l, 0 ≤ τ l) → ∀ γ : ℝ,
    (weight_filtration_submodule_1 p dep K τ γ).map (π N) = exists_bounded_integral_polynomial p dep K N (weight_filtration p dep K τ γ)

variable (p K) in
structure Lift [Fintype ι] (D : ℕ) (t : Mat_100 (relation_term_degree dep) →₀ E) (e : (ι → ℤ) → Pol_101 K dep)
    (ϱ : Pol_101 K dep →ₐ[K] E) (ν : RelationTerm dep → E) : Prop where
  coordinate_mem_first_power : ∀ β, ν β ∈ relation_coefficient_span p K D t (Finsupp.single β 1)
  lead : ∀ a : Mat_100 dep, ∀ L : List (RelationTerm dep), L.Nodup → (∀ β, β ∈ L) →
    ϱ (monomial a 1) - (L.map fun β => ν β ^ a β).prod ∈
      ⨆ s ∈ {s : Mat_100 dep | (∀ l, weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) s = weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) a) ∧ affineHeight_1 p a < affineHeight_1 p s}, relation_coefficient_span p K D t s
  point : ∀ z : ι → ℤ, ∃ J ∈ local_sq_error_cutoff_estimate p K t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ (e z) - val t (integer_witt_lift p K fun β : RelationTerm dep => z β.1.1) * J ∈
      local_sq_error_cutoff_estimate p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
  top : ∀ β : RelationTerm dep, ∃ J ∈ local_sq_error_cutoff_estimate p K t fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0,
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧
      val t (integer_witt_lift p K (Pi.single β ((p : ℤ) ^ β.1.2))) * J = Polynomial.aeval (ν β ^ p ^ β.1.2) f

end Ari_102.Pri_101.PolynomialElimination_2
