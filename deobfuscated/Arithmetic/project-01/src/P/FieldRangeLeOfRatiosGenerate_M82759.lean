import P.AnalyticLocalSection_M94713

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces_1 MeasureTheory
open Filter hiding map
open scoped InnerProductSpace

namespace ProjectiveVarieties_1

structure ValuativeRankOneBounds where
  (N n d N' d' r q e : ℕ)
  l : Fin q → Fin r → Fin N
  S : Fin q → Fin r → Fin n → Fin N

structure CompatibleCoordinateModel (σ : ValuativeRankOneBounds) (A : Type) [CommRing A] where
  h : Fin σ.q → is_polynomial_map σ.N' A
  u : Fin σ.q → is_polynomial_map σ.N' A
  ψ : Fin σ.q → Fin σ.r → Fin σ.N → is_polynomial_map σ.N' A

variable {σ : ValuativeRankOneBounds} {A J J' : Type} [CommRing A] {p : ℕ}

def CompatibleCoordinateModel.eval_eq_zero_of_aeval_eq_zero_of_indep {B : Type} [CommRing B] (φ : A →+* B) (P : CompatibleCoordinateModel σ A) : CompatibleCoordinateModel σ B :=
  ⟨fun β => map φ (P.h β), fun β => map φ (P.u β), fun β i j => map φ (P.ψ β i j)⟩

def CompatibleCoordinateModel.field_range_le_of_ratios_generate (P : CompatibleCoordinateModel σ A) {k : Type} [Field k] (φ : A →+* k) (β : Fin σ.q) (x : Fin σ.N' → k) (i : Fin σ.r) :
    Fin σ.N → k := fun j => eval₂ φ x (P.ψ β i j) / eval₂ φ x (P.h β)

def CompatibleCoordinateModel.gram_form_eq_quadratic_of_sum (P : CompatibleCoordinateModel σ A) {k : Type} [Field k] (φ : A →+* k) (β : Fin σ.q) (x : Fin σ.N' → k)
    (w : Fin σ.r × Fin σ.n → Fin σ.N' → k) : k := eval₂ φ x (P.u β) / eval₂ φ x (P.h β) *
  (Matrix.of fun a b : Fin σ.r × Fin σ.n => ∑ m, eval₂ φ x (P.h β * pderiv m (P.ψ β b.1 (σ.S β b.1 b.2)) -
    P.ψ β b.1 (σ.S β b.1 b.2) * pderiv m (P.h β)) / eval₂ φ x (P.h β) ^ 2 * w a m).det

structure HomogeneousCoordinateCompatibility (G : J → is_polynomial_map σ.N A) (G' : J' → is_polynomial_map σ.N' A) (P : CompatibleCoordinateModel σ A) : Prop where
  hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e
  homogeneous_system_of_integral_extension : ∀ (k : Type) [Field k] (φ : A →+* k) x, power_series_evaluation_condition (gen G') φ x → (∃ β, eval₂ φ x (P.h β) ≠ 0) ∧
    ∀ β, eval₂ φ x (P.h β) ≠ 0 → (∀ i, power_series_evaluation_condition (gen G) φ (P.field_range_le_of_ratios_generate φ β x i)) ∧ ∀ β', eval₂ φ x (P.h β') ≠ 0 →
      (∀ i, ∃ t : k, P.field_range_le_of_ratios_generate φ β' x i = t • P.field_range_le_of_ratios_generate φ β x i) ∧
        ∀ w, (∀ a, w a ∈ tangent_1 (gen G') φ x) → P.gram_form_eq_quadratic_of_sum φ β' x w = P.gram_form_eq_quadratic_of_sum φ β x w

structure Isc_100 (U : Set (Fin p → ℂ)) (G : (Fin p → ℂ) → J → GeneratedDegreeBound σ.N) (G' : (Fin p → ℂ) → J' → GeneratedDegreeBound σ.N')
    (P : (Fin p → ℂ) → CompatibleCoordinateModel σ ℂ) : Prop where
  base : SmoothHomogeneousFamily σ.n σ.d 0 0 U G
  top : SmoothHomogeneousFamily (σ.r * σ.n) σ.d' 0 0 U G'
  holo : ∀ β, generated_degree_family_condition U (fun y => (P y).h β) ∧ generated_degree_family_condition U (fun y => (P y).u β) ∧ ∀ i j, generated_degree_family_condition U fun y => (P y).ψ β i j
  patch : ∀ y ∈ U, HomogeneousCoordinateCompatibility (G y) (G' y) (P y)

abbrev indexed_valuation_space (σ : ValuativeRankOneBounds) (J' : Type) : Type :=
  (J' → GeneratedDegreeBound σ.N') → CompatibleCoordinateModel σ ℂ → ∀ j : ℕ, MultilinearMap ℂ (fun _ : Fin j => J' → GeneratedDegreeBound σ.N') analytic_parameter_space_3

def valuation_le_aeval_pow (ϑ : indexed_valuation_space σ J') (G' : (Fin p → ℂ) → J' → GeneratedDegreeBound σ.N') (P : (Fin p → ℂ) → CompatibleCoordinateModel σ ℂ) (y : Fin p → ℂ) {j : ℕ}
    (v : Fin j → Fin p → ℂ) : analytic_parameter_space_3 := ϑ (G' y) (P y) j fun i => has_deriv_at_matrix_subst σ.d' G' y (v i)

def uniform_coordinate_family_property (J J' : Type) (Q : ∀ (p : ℕ) (_ : Set (Fin p → ℂ)) (_ : (Fin p → ℂ) → J → GeneratedDegreeBound σ.N)
    (_ : (Fin p → ℂ) → J' → GeneratedDegreeBound σ.N') (_ : (Fin p → ℂ) → CompatibleCoordinateModel σ ℂ), Prop) : Prop :=
  ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G G' P, Isc_100 U G G' P → Q p U G G' P

structure WeightedVanishingCondition (J : Type) (u u' : ℕ) (θ : reindexed_weighted_element σ.N' J') (ϑ : indexed_valuation_space σ J') (ν : (J' → GeneratedDegreeBound σ.N') → CompatibleCoordinateModel σ ℂ → ℝ) : Prop where
  nil : uniform_coordinate_family_property J J' fun _ U _ G' P => ∀ y ∈ U, ∀ v : Fin (σ.r * σ.n + 1) → _, valuation_le_aeval_pow ϑ G' P y v = 0
  const : uniform_coordinate_family_property J J' fun _ U _ G' P => ∀ y ∈ U, ∀ᶠ y' in 𝓝 y, ν (G' y') (P y') = ν (G' y) (P y)
  step : uniform_coordinate_family_property J J' fun _ U _ G' P => ∀ y ∈ U, ∀ (j : ℕ) (v₀) (v : Fin j → _),
    ‖valuation_le_aeval_pow ϑ G' P y (Fin.cons v₀ v : Fin (j + 1) → _)‖ ≤ ν (G' y) (P y) * ‖exists_rational_intertwiner_of_weight_vanishing σ.d' θ G' y v₀‖ * ‖valuation_le_aeval_pow ϑ G' P y v‖
  integral_of_derivation_valuation_bounds : uniform_coordinate_family_property J J' fun p U _ G' P => ∀ y ∈ U, ∃ (m : ℕ) (T : (Fin p → ℂ) → (Fin m → ℂ) →ₗ[ℂ] analytic_parameter_space_3),
    (∀ a b, ContinuousAt (fun y' => ⟪T y' a, T y' b⟫_ℂ) y) ∧ Function.Injective (T y) ∧ ∀ (j : ℕ) (v : Fin j → _),
      ∃ η : (Fin p → ℂ) → Fin m → ℂ, AnalyticAt ℂ η y ∧ ∀ᶠ y' in 𝓝 y, valuation_le_aeval_pow ϑ G' P y' v = T y' (η y')
  last : uniform_coordinate_family_property J J' fun p U _ G' P => ∀ y ∈ U, ∀ (j m : ℕ) (v : Fin m → Fin j → Fin p → ℂ),
    (∀ a v₀, valuation_le_aeval_pow ϑ G' P y (Fin.cons v₀ (v a) : Fin (j + 1) → _) = 0) → 0 < vector_family_size (fun a => valuation_le_aeval_pow ϑ G' P y (v a)) → ∀ w,
      local_growth_condition (fun t => vector_family_size fun a => valuation_le_aeval_pow ϑ G' P (y + t • w) (v a)) 0 0
  first : uniform_coordinate_family_property J J' fun _ U _ G' P => ∀ y ∈ U, valuation_le_aeval_pow ϑ G' P y ![] ≠ 0 → ∀ w,
    local_growth_condition (fun t => ‖valuation_le_aeval_pow ϑ G' P (y + t • w) ![]‖ ^ 2) 0 (-(‖valuation_le_aeval_pow ϑ G' P y ![w]‖ ^ 2 / ‖valuation_le_aeval_pow ϑ G' P y ![]‖ ^ 2))
  ne : uniform_coordinate_family_property J J' fun _ U _ G' P => ∀ y ∈ U, valuation_le_aeval_pow ϑ G' P y ![] = 0 → ∀ x ∈ con_100 (G' y), ∀ β w,
    (∀ a, w a ∈ tangent_1 (gen (G' y)) (RingHom.id ℂ) x) → (P y).gram_form_eq_quadratic_of_sum (RingHom.id ℂ) β x w = 0
  link : ∃ B : ℝ, uniform_coordinate_family_property J J' fun p U G G' P => ∀ (G₁ : (Fin p → ℂ) → J → GeneratedDegreeBound σ.N)
    (g : (Fin p → ℂ) → Matrix (Fin σ.N) (Fin σ.N) ℂ), SmoothHomogeneousFamily σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ con_100 (G₁ y) ↔ (g y).mulVec x ∈ con_100 (G y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 ≤ ρ →
      (∀ m α, ‖(G₁ y m).coeff α‖ ≤ R ∧ ∀ i, ‖(has_deriv_at_matrix_subst σ.d G₁ y (v i) m).coeff α‖ ≤ 1) →
      (∀ x ∈ con_100 (G₁ y), ‖x‖ = 1 → ∃ (ι : Fin (σ.N - (σ.n + 1)) → J) (κ : Fin (σ.N - (σ.n + 1)) → Fin σ.N),
        ρ ≤ ‖eval x (row_100 (G₁ y) ι κ)‖) →
      ‖valuation_le_aeval_pow ϑ G' P y v‖ * ρ ^ (u' * j) ≤ (B * R ^ u) ^ j * ‖valuation_le_aeval_pow ϑ G' P y ![]‖
  sup : uniform_coordinate_family_property J J' fun _ U G G' P => ∀ y ∈ U, ∀ s : ℝ, (∀ x ∈ con_100 (G' y), ∀ β, eval x ((P y).h β) ≠ 0 →
      ∀ w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ,
        (∀ i, (∀ a, w i a ∈ tangent_1 (gen (G y)) (RingHom.id ℂ) ((P y).field_range_le_of_ratios_generate (RingHom.id ℂ) β x i)) ∧
          ∀ S : Fin (σ.n + 1) → Fin σ.N,
            ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖(P y).field_range_le_of_ratios_generate (RingHom.id ℂ) β x i‖ ^ (σ.n + 1)) →
        ‖eval x ((P y).u β) / eval x ((P y).h β) *
          ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det‖ ≤ s) →
    ‖valuation_le_aeval_pow ϑ G' P y ![]‖ ^ 2 ≤ ν (G' y) (P y) * s ^ 2
  mass : uniform_coordinate_family_property J J' fun p U _ G' P => Nonempty (Fin σ.q) →
    ∃ (D : ℕ → Set ((Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ)))
      (x : ℕ → (Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ) → Fin σ.N' → ℂ) (β : ℕ → Fin σ.q),
      (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧ eval (x i z) ((P z.1).h (β i)) ≠ 0 ∧
        (∀ᶠ z' in 𝓝 z, x i z' ∈ con_100 (G' z'.1)) ∧
        ∀ i', ∀ z' ∈ D i', ∀ t : ℂ, z'.1 = z.1 → x i' z' = t • x i z → i' = i ∧ z' = z) ∧
      ∀ y ∈ U, ENNReal.ofReal (‖valuation_le_aeval_pow ϑ G' P y ![]‖ ^ 2) ≤ ∑' i, ∫⁻ z in {z | (y, z) ∈ D i},
        ‖(P y).gram_form_eq_quadratic_of_sum (RingHom.id ℂ) (β i) (x i (y, z)) fun a => fderiv ℂ (x i) (y, z) (0, Pi.single a 1)‖ₑ ^ 2

def arithmetic_valuation_hypothesis_3 : Prop := ∀ N n d : ℕ, ∃ u u' : ℕ, ∀ (σ : ValuativeRankOneBounds) (J J' : Type) [Fintype J] [Fintype J'], σ.N = N → σ.n = n →
  σ.d = d → ∃ (c : ℝ) (θ : reindexed_weighted_element σ.N' J') (ϑ : indexed_valuation_space σ J') (ν : (J' → GeneratedDegreeBound σ.N') → CompatibleCoordinateModel σ ℂ → ℝ),
    IntertwinerKernelBounds (σ.r * σ.n) σ.d' 0 0 c θ ∧ WeightedVanishingCondition J u u' θ ϑ ν

end ProjectiveVarieties_1
