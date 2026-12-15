module
public import P.FieldValuedPoint_M53298
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M98485

@[expose] public section

noncomputable section
namespace w_arith.V
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

def eval_nested_mv_polynomial {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def eval_polynomial_mv_polynomial {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S := a.eval₂ (eval_nested_mv_polynomial c x) Θ

def graded_configuration_bound {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) : Prop := ∀ g ∈ I, aeval c g = 0

def bounded_field_coordinates {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧ eval t H = 0

def place_selection_height {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

structure SeparatingFormFamily (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace SeparatingFormFamily
variable {γ σ ν ζ φ : Type} (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ)

def IsIntegralPlanePresentation (I : Ideal (MvPolynomial γ ℤ)) : Prop := ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S),
  graded_configuration_bound I c → eval_nested_mv_polynomial c x 𝒜.D ≠ 0 → eval_polynomial_mv_polynomial c x Θ 𝒜.W = 0 → eval_polynomial_mv_polynomial c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def CommonFormallyEtaleHypersurfaceChart (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (f : φ)
    (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n) (R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S) (Θ β : WittVector p S)
    (Z : WittCoordinateLift p ζ S), let c' := fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g)
    (eval_nested_mv_polynomial c' x 𝒜.D).coeff 0 ≠ 0 → eval_polynomial_mv_polynomial c' x Θ 𝒜.W = 0 →
    (∀ i, eval_nested_mv_polynomial c' x 𝒜.D * Z i = eval_polynomial_mv_polynomial c' x Θ (𝒜.z f i)) → eval_nested_mv_polynomial c' x 𝒜.D * β = eval_polynomial_mv_polynomial c' x Θ (𝒜.β f) →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ Z R

def lift_compatibility (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p), graded_configuration_bound I c →
    ∃ (m : ℕ) (Q A : Fin m → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n) (R : Fin m → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ζ => n)
      (h : MvPolynomial σ (PrimeLocalAnalysis.padic_matrix_set_transform p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ disjoint_average_norm_dist_bounds p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ weight_filtration_1 p _ _ 1 k ∧ ∀ f, R i f ∈ weight_filtration_1 p _ _ 1 k ∧ 𝒜.CommonFormallyEtaleHypersurfaceChart p n c f (Q i) (R i f)

def invariant_family_growth (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C : ℝ) : Prop := ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → graded_configuration_bound I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → eval_nested_mv_polynomial c t 𝒜.D ≠ 0 → eval_polynomial_mv_polynomial c t ϑ 𝒜.W = 0 → (∀ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (eval_polynomial_mv_polynomial c t ϑ (𝒜.z (b w) i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (eval_polynomial_mv_polynomial c t ϑ (𝒜.z (a v) i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ 1) →
      δ * J ≤ place_selection_height (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) a b →
      bounded_field_coordinates e (r * J) fun l => t (.inl l)
end SeparatingFormFamily

def nat_predicate_condition (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.IsIntegralPlanePresentation I → 𝒜.lift_compatibility I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.invariant_family_growth I d e δ C

def projective_ideal_condition {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), graded_configuration_bound I c →
    IsUnit (eval_nested_mv_polynomial c T 𝓜.dl) → eval_polynomial_mv_polynomial c T Θ 𝓜.W = 0 → (∀ f, eval_nested_mv_polynomial c T 𝓜.dl * v f = eval_polynomial_mv_polynomial c T Θ (𝓜.el f)) →
    IsUnit (eval_polynomial_mv_polynomial c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.normalized_coordinate_ratio 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, eval_nested_mv_polynomial c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * eval_nested_mv_polynomial c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * eval_nested_mv_polynomial c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.normalized_coordinate_ratio β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.normalized_coordinate_ratio (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def projective_ideal_condition_1 {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), graded_configuration_bound I c →
    IsUnit (eval_nested_mv_polynomial c T 𝓜.dl) → eval_polynomial_mv_polynomial c T Θ 𝓜.W = 0 → (∀ f, eval_nested_mv_polynomial c T 𝓜.dl * v f = eval_polynomial_mv_polynomial c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * eval_nested_mv_polynomial c T 𝓜.dl = 1 ∧ v e * eval_polynomial_mv_polynomial c T Θ (Polynomial.derivative 𝓜.W) = 1

def admissible_number_field_degrees (𝒟 : Set ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → projective_ideal_condition 𝓜 I → projective_ideal_condition_1 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          graded_configuration_bound I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          eval_nested_mv_polynomial c t 𝓜.dl ≠ 0 → eval_polynomial_mv_polynomial c t ϑ 𝓜.W = 0 → (∀ f, eval_nested_mv_polynomial c t 𝓜.dl * v f = eval_polynomial_mv_polynomial c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤ adelic_height (fun β => (v (𝓜.normalized_coordinate_ratio β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            bounded_field_coordinates e (r * J) t

def intermediate_field_integrality_condition_1 : Prop := field_valued_point_place_bound_condition → nat_predicate_condition (· = 1)
def separated_basis_arithmetic_scheme_condition : Prop := nat_predicate_condition (· = 1) → nat_predicate_condition fun _ => True
def intermediate_field_hypothesis : Prop := (nat_predicate_condition fun _ => True) → admissible_number_field_degrees Set.univ
def finite_index_of_admissible_degrees : Prop := ∀ 𝒟, admissible_number_field_degrees 𝒟 → FiniteIndexData 𝒟

theorem finite_index_of_field_conditions (exists_bounded_rational_representation : intermediate_field_integrality_condition_1) (cover : separated_basis_arithmetic_scheme_condition) (model : intermediate_field_hypothesis) (field : finite_index_of_admissible_degrees) :
    finite_index_univ := fun curve_equation_bounds => field _ (model (cover (exists_bounded_rational_representation curve_equation_bounds)))

theorem height_condition_of_bombieri_lang_bound (h : parameter_fiber_height_bound_condition) : parameter_fiber_height_condition := fun P m k N f hf d ε hε =>
  let ⟨U, hU⟩ := h P m k N f hf ε hε
  let ⟨C, hC⟩ := hU d
  ⟨U, C, hC⟩

end w_arith.V
