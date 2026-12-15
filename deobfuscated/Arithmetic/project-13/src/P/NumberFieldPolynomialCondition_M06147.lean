import P.InvariantFamilyPolynomialBounds_M10859
import P.WeightedNormMulLe_M19410
import P.PlaceHeightPowMul_M46618

section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 NumberField Module AbcStatement_1 w_arith.V.SeparatingFormFamily w_arith.V.ArithmeticReduction
  w_arith.V.local_taylor_congruence
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion MonicPlaneModel)
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData GrowthDualityHypotheses)
open w_arith.exists_symplectic_action_with_shift.DifferentialExactness (InvertibleGeneratorFrames)
open Fintype (card)
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def exists_bounded_small_polynomial : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, Bounded_1 (G (N + E)) τ ∧
    integer_mv_polynomial_size_bound E τ

def bounded_invariant_family_reduction : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ)
    (M g : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g → invariant_family_polynomial_bounds g 𝒜 → Bounded_1 g τ →
    ∃ ℬ, invariant_family_polynomial_bounds (G g) ℬ ∧ TrivialPolynomialReduction 𝒜 M τ ℬ

def number_field_polynomial_condition_4 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.IsIntegralPlanePresentation I → integer_mv_polynomial_size_bound E τ → TrivialPolynomialReduction 𝒜 M τ ℬ →
    invariant_family_estimate_1 ℬ I d e δ C r ρ → invariant_family_estimate_1 𝒜 I d e δ C r ρ
end Covers

open MvPolynomial

def number_field_polynomial_condition_14 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ)
    (𝓜 : ProjectiveImageCriterion γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), projective_ideal_condition 𝓜 I → projective_ideal_condition_1 𝓜 I → projective_coset_condition g 𝓜 →
      ∃ N ≤ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → graded_configuration_bound I c → ∃ ρ :
        WittCoordinateLift p Φ (Pol_101 (AnalyticCoordinateData K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J,
          ((ρ f).coeff j).coeff J ∈ weight_filtration_1 p _ K 1 (N * finrank_adjoin_le_card_of_galois_labels p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : WittCoordinateLift p (Fin s) A) (Θ : WittVector p A)
          (v : WittCoordinateLift p Φ A),
        DifferentialGenericPoint 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : Mat_100 fun _ : Fin s => n, t ≤ finrank_adjoin_le_card_of_galois_labels p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (scale_eq_1 : WittVector p A) (v' : WittCoordinateLift p Φ A),
          DifferentialGenericPoint 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) scale_eq_1 v' ∧ ∀ f,
              MonicPlaneModel n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x =>
                (ε x.1.1).coeff x.1.2) (ρ f)))

end w_arith.V.EffectiveForm_1.FiniteIndexData
