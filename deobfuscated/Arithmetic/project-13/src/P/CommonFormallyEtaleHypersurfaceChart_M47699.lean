import P.FieldValuedPoint_M74411
import P.ValuationPowDegreeLeOfTotalDegreeLe_M23488

section

noncomputable section
namespace w_arith.V
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

def eval_nested_mv_polynomial {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def eval_polynomial_mv_polynomial {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S := a.eval₂ (eval_nested_mv_polynomial c x) Θ

def graded_configuration_bound {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) : Prop :=
  ∀ g ∈ I, aeval c g = 0

def bounded_field_coordinates {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧ eval t H = 0

def place_selection_height {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F,
        Real.log (w (β (b w))))

structure SeparatingFormFamily (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace SeparatingFormFamily
variable {γ σ ν ζ φ : Type} (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ)

def IsIntegralPlanePresentation (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S),
  graded_configuration_bound I c → eval_nested_mv_polynomial c x 𝒜.D ≠ 0 → eval_polynomial_mv_polynomial c x Θ 𝒜.W = 0 →
      eval_polynomial_mv_polynomial c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def CommonFormallyEtaleHypersurfaceChart (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (f : φ)
    (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n) (R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S)
      (Θ β : WittVector p S)
    (Z : WittCoordinateLift p ζ S), let c' := fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g)
    (eval_nested_mv_polynomial c' x 𝒜.D).coeff 0 ≠ 0 → eval_polynomial_mv_polynomial c' x Θ 𝒜.W = 0 →
    (∀ i, eval_nested_mv_polynomial c' x 𝒜.D * Z i = eval_polynomial_mv_polynomial c' x Θ (𝒜.z f i)) → eval_nested_mv_polynomial c' x 𝒜.D * β =
        eval_polynomial_mv_polynomial c' x Θ (𝒜.β f) →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ =
        β.coeff 0 ^ p ^ (n - 1) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ Z R

def lift_compatibility (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p), graded_configuration_bound I c →
    ∃ (m : ℕ) (Q A : Fin m → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n)
        (R : Fin m → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ζ => n)
      (h : MvPolynomial σ (PrimeLocalAnalysis.padic_matrix_set_transform p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ disjoint_average_norm_dist_bounds p _ _ h = ∑ i,
          A i * Q i ∧
      ∀ i, A i ∈ weight_filtration_1 p _ _ 1 k ∧ ∀ f, R i f ∈ weight_filtration_1 p _ _ 1 k ∧ 𝒜.CommonFormallyEtaleHypersurfaceChart p n c f (Q i) (R i f)

end SeparatingFormFamily

def projective_ideal_condition {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), graded_configuration_bound I c →
    IsUnit (eval_nested_mv_polynomial c T 𝓜.dl) → eval_polynomial_mv_polynomial c T Θ 𝓜.W = 0 →
        (∀ f, eval_nested_mv_polynomial c T 𝓜.dl * v f = eval_polynomial_mv_polynomial c T Θ (𝓜.el f)) →
    IsUnit (eval_polynomial_mv_polynomial c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.normalized_coordinate_ratio 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, eval_nested_mv_polynomial c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * eval_nested_mv_polynomial c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * eval_nested_mv_polynomial c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.normalized_coordinate_ratio β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.normalized_coordinate_ratio (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def projective_ideal_condition_1 {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      graded_configuration_bound I c →
    IsUnit (eval_nested_mv_polynomial c T 𝓜.dl) → eval_polynomial_mv_polynomial c T Θ 𝓜.W = 0 →
        (∀ f, eval_nested_mv_polynomial c T 𝓜.dl * v f = eval_polynomial_mv_polynomial c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * eval_nested_mv_polynomial c T 𝓜.dl = 1 ∧
        v e * eval_polynomial_mv_polynomial c T Θ (Polynomial.derivative 𝓜.W) = 1

end w_arith.V
