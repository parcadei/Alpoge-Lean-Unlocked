import P.FieldValuedPoint_M24945
import P.Value_M93817

noncomputable section

namespace ExplicitBounds_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module IntegralPolynomialModel
open _root_.AbcStatement_1 (ht)

def eval_sum_vars {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) :
    MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def eval_parameter_polynomial {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (eval_sum_vars c x) Θ

def vanishes_on_ideal {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) :
    Prop :=
  ∀ g ∈ I, aeval c g = 0

def tuple_height_bound_1 {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧
    eval t H = 0

def place_selection_height {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) : ℝ :=
  -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) +
    ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

structure ParametricPolynomialData (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace ParametricPolynomialData

variable {γ σ ν ζ φ : Type} (𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ)

def OpenFlagRestriction (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S), vanishes_on_ideal I c →
    eval_sum_vars c x 𝒜.D ≠ 0 → eval_parameter_polynomial c x Θ 𝒜.W = 0 →
    eval_parameter_polynomial c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def uniform_atlas_condition (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (f : φ)
    (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n) (R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S)
    (Θ β : WittVector p S) (Z : WittCoordinateLift p ζ S),
    let c' := fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g)
    (eval_sum_vars c' x 𝒜.D).coeff 0 ≠ 0 → eval_parameter_polynomial c' x Θ 𝒜.W = 0 →
    (∀ i, eval_sum_vars c' x 𝒜.D * Z i = eval_parameter_polynomial c' x Θ (𝒜.z f i)) →
    eval_sum_vars c' x 𝒜.D * β = eval_parameter_polynomial c' x Θ (𝒜.β f) →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ =
      β.coeff 0 ^ p ^ (n - 1) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ Z R

def lift_compatibility (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p),
    vanishes_on_ideal I c →
    ∃ (m : ℕ) (Q A : Fin m → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n)
      (R : Fin m → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ζ => n) (h : MvPolynomial σ (PrimeLocalAnalysis.padic_matrix_set_transform p)),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ disjoint_average_norm_dist_bounds p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ weight_filtration_1 p _ _ 1 k ∧ ∀ f, R i f ∈ weight_filtration_1 p _ _ 1 k ∧ 𝒜.uniform_atlas_condition p n c f (Q i) (R i f)

def int_mv_polynomial_ideal_height_condition (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C : ℝ) : Prop :=
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → vanishes_on_ideal I c →
      (∀ g, ht (c g) ≤ ρ * J) →
      (∀ l, ht (t l) ≤ C * J) → ht ϑ ≤ C * J → eval_sum_vars c t 𝒜.D ≠ 0 →
      eval_parameter_polynomial c t ϑ 𝒜.W = 0 → (∀ f, eval_parameter_polynomial c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i,
        w (eval_parameter_polynomial c t ϑ (𝒜.z (b w) i) / eval_sum_vars c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i,
        v (eval_parameter_polynomial c t ϑ (𝒜.z (a v) i) / eval_sum_vars c t 𝒜.D) ≤ 1) →
      δ * J ≤ place_selection_height (fun f => eval_parameter_polynomial c t ϑ (𝒜.β f) / eval_sum_vars c t 𝒜.D) a b →
      tuple_height_bound_1 e (r * J) fun l => t (.inl l)

end ParametricPolynomialData

def number_field_polynomial_condition_59 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ),
    q 𝒜.W.natDegree → 0 < n → 𝒜.OpenFlagRestriction I → 𝒜.lift_compatibility I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.int_mv_polynomial_ideal_height_condition I d e δ C

def presentation_ideal_condition_1 {γ Φ B : Type} {s : ℕ} (𝓜 : ParametricPolynomialPresentation γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
    vanishes_on_ideal I c →
    IsUnit (eval_sum_vars c T 𝓜.dl) → eval_parameter_polynomial c T Θ 𝓜.W = 0 →
    (∀ f, eval_sum_vars c T 𝓜.dl * v f = eval_parameter_polynomial c T Θ (𝓜.el f)) →
    IsUnit (eval_parameter_polynomial c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.normalized_coordinate_ratio 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, eval_sum_vars c (𝓜.optional_coordinate_values v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * eval_sum_vars c (𝓜.optional_coordinate_values v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) *
          eval_sum_vars c (𝓜.optional_coordinate_values v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.normalized_coordinate_ratio β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.normalized_coordinate_ratio (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def presentation_ideal_condition {γ Φ B : Type} {s : ℕ} (𝓜 : ParametricPolynomialPresentation γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
    vanishes_on_ideal I c → IsUnit (eval_sum_vars c T 𝓜.dl) → eval_parameter_polynomial c T Θ 𝓜.W = 0 →
    (∀ f, eval_sum_vars c T 𝓜.dl * v f = eval_parameter_polynomial c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * eval_sum_vars c T 𝓜.dl = 1 ∧
      v e * eval_parameter_polynomial c T Θ (Polynomial.derivative 𝓜.W) = 1

def admissible_number_field_degrees (𝒟 : Set ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ParametricPolynomialPresentation γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)), 0 < s → presentation_ideal_condition_1 𝓜 I → presentation_ideal_condition 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → vanishes_on_ideal I c →
          (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) →
          eval_sum_vars c t 𝓜.dl ≠ 0 → eval_parameter_polynomial c t ϑ 𝓜.W = 0 →
          (∀ f, eval_sum_vars c t 𝓜.dl * v f = eval_parameter_polynomial c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤
              w_arith.V.adelic_height (fun β => (v (𝓜.normalized_coordinate_ratio β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            tuple_height_bound_1 e (r * J) t

def arithmetic_polynomial_condition_58 : Prop := ∀ 𝒟, admissible_number_field_degrees 𝒟 → degree_set_condition 𝒟

end ExplicitBounds_1
