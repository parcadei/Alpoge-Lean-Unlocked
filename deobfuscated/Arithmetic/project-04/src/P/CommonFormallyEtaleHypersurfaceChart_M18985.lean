module
public import P.CommonFormallyEtaleHypersurfaceChart_M67441
public import P.ExistsScaledComparisonMaps_M41403

@[expose] public section

noncomputable section
namespace w_arith.V.ArithmeticReduction
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 NumberField Module AbcStatement_1 Height
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open w_arith.exists_symplectic_action_with_shift.DifferentialExactness (InvertibleGeneratorFrames)

structure AdmissiblePolynomialFamily (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev Tow_100 (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace AdmissiblePolynomialFamily
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (κ : AdmissiblePolynomialFamily Φ B s)

def tower_1 {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : Tow_100 Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i => v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def local_exponent_sum_sub_correction (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.normalized_coordinate_ratio κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def BoundedAdjointLattice (l c W A : ℕ) : Prop := (∀ i, (κ.e i).natAbs ≤ A) ∧
  ((κ.e = 0 ∧ κ.ε = 0 ∧ κ.N = 0) ∨ (κ.e ≠ 0 ∧ κ.ε = 0 ∧ κ.N = min (l + c + ∑ i, (κ.e i).natAbs) W) ∨
    (κ.ε = 1 ∧ κ.N = W))

def CommonFormallyEtaleHypersurfaceChart (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin s => n) (R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Tow_100 Φ s => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (T : WittCoordinateLift p (Fin s) S) (Θ : WittVector p S) (v : WittCoordinateLift p Φ S)
    (u : Bool → (WittVector p S)ˣ), let c' := fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g)
    IsUnit (eval_nested_mv_polynomial c' T 𝓜.dl) → eval_polynomial_mv_polynomial c' T Θ 𝓜.W = 0 →
    (∀ f, eval_nested_mv_polynomial c' T 𝓜.dl * v f = eval_polynomial_mv_polynomial c' T Θ (𝓜.el f)) →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ T Q =
      (κ.local_exponent_sum_sub_correction 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (κ.tower_1 𝓜 v u) R
end AdmissiblePolynomialFamily

def paired_frame_condition {γ Φ B Λ 𝒜 : Type} {s g ρ : ℕ} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (𝓜 : ProjectiveImageCriterion γ s Φ B) (c : γ → Λ)
    (M : InvertibleGeneratorFrames Λ 𝒜 s g ρ Φ B) : Prop :=
  M.fr = 𝓜.fr ∧ M.root = 𝓜.root ∧ (∀ β, M.exists_scaled_comparison_maps β = M.gen (𝓜.normalized_coordinate_ratio β)) ∧
    ∀ (S : Type) [CommRing S] (τ : Λ →+* S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      IsUnit (eval_nested_mv_polynomial (τ ∘ c) T 𝓜.dl) → eval_polynomial_mv_polynomial (τ ∘ c) T Θ 𝓜.W = 0 →
      (∀ f, eval_nested_mv_polynomial (τ ∘ c) T 𝓜.dl * v f = eval_polynomial_mv_polynomial (τ ∘ c) T Θ (𝓜.el f)) →
      ∃ χ : 𝒜 →+* S, (∀ a, χ (algebraMap Λ 𝒜 a) = τ a) ∧ ∀ f, χ (M.gen f) = v f

def uniform_algebra_model_existence : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B),
  ∃ g ρ : ℕ, ∀ I : Ideal (MvPolynomial γ ℤ), projective_ideal_condition 𝓜 I → ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), graded_configuration_bound I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : InvertibleGeneratorFrames Λ 𝒜 s g ρ Φ B), paired_frame_condition 𝓜 c M

def exists_filtered_etale_chart_at_succ : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  projective_ideal_condition 𝓜 I → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)), graded_configuration_bound I c →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) 𝒜] (g ρ : ℕ)
    (M : InvertibleGeneratorFrames (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) 𝒜 s g ρ Φ B), paired_frame_condition 𝓜 c M →
  ∀ (l m D k : ℕ) (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin s => m + 1) (κ : AdmissiblePolynomialFamily Φ B s),
    M.atlas_exponent_condition p (PrimeLocalAnalysis.padic_matrix_set_transform p) (RingHom.id _) l m (D * p ^ m) (k * p ^ m) Q κ.frame κ.e κ.ε (κ.N * p ^ m) →
    ∃ R, R ∈ weight_filtration_1 p _ _ 1 (D + k : ℕ) ∧ κ.CommonFormallyEtaleHypersurfaceChart 𝓜 l D p (m + 1) c Q R

def nested_polynomial_ratio_representation : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (φ : Type) [Fintype φ] (κ : φ → AdmissiblePolynomialFamily Φ B s)
  (l D : ℕ), ∃ 𝒜 : SeparatingFormFamily γ (Fin s ⊕ Bool) (Tow_100 Φ s) φ,
    (∀ I, projective_ideal_condition 𝓜 I → 𝒜.IsIntegralPlanePresentation I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (f : φ) Q R,
      (κ f).CommonFormallyEtaleHypersurfaceChart 𝓜 l D p n c Q R → 𝒜.CommonFormallyEtaleHypersurfaceChart p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
      eval_nested_mv_polynomial c t 𝓜.dl ≠ 0 → eval_polynomial_mv_polynomial c t ϑ 𝓜.W = 0 → (∀ f, eval_nested_mv_polynomial c t 𝓜.dl * v f = eval_polynomial_mv_polynomial c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      eval_nested_mv_polynomial c x 𝒜.D ≠ 0 ∧ eval_polynomial_mv_polynomial c x ϑ 𝒜.W = 0 ∧
        (∀ f i, eval_polynomial_mv_polynomial c x ϑ (𝒜.z f i) / eval_nested_mv_polynomial c x 𝒜.D = (κ f).tower_1 𝓜 v u i) ∧
        ∀ f, eval_polynomial_mv_polynomial c x ϑ (𝒜.β f) / eval_nested_mv_polynomial c x 𝒜.D = (κ f).local_exponent_sum_sub_correction 𝓜 l D v u

def number_field_absolute_value_condition_76 : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s l c W A : ℕ),
  {κ : AdmissiblePolynomialFamily Φ B s | κ.BoundedAdjointLattice l c W A}.Finite

def etale_chart_absolute_value_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (v : Φ → F)
  (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ),
  (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))).Finite ∧
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w (v (a w))) + ∑ᶠ w : FinitePlace F, Real.posLog (w (v (b w))) ≤
      ∑ f, logHeight₁ (v f)

def finite_place_eq_norm_zpow_of_ne_zero : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
    ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e)

def finite_place_norm_and_log_sum_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ q : FinitePlace F → ℕ,
  (∀ w, (q w).Prime ∧ q w ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ w (q w : F) ≤ (q w : ℝ)⁻¹ ∧
    (∀ q' : ℕ, q'.Prime → q' ≠ q w → w (q' : F) = 1) ∧
    (¬ (q w : ℤ) ∣ discr F → w (q w : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹)) ∧
  ∀ (m : ℕ) (S : Finset (FinitePlace F)), m ≠ 0 → ∑ w ∈ S, -Real.log (w (m : F)) ≤ finrank ℚ F * Real.log m

def placewise_absolute_value_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|)

def absolute_value_condition_44 : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (l D c W A : ℕ) (F : Type) [Field F]
  (w : AbsoluteValue F ℝ) (v : Φ → F) (u : Bool → Fˣ) (β : B) (f : Φ) (j : Bool), (∀ g, v g * v (𝓜.inv g) = 1) →
  (∀ g, w (v g) ≤ w (v f)) → w (u j : F) ≤ 1 →
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) → ∃ κ : AdmissiblePolynomialFamily Φ B s, κ.BoundedAdjointLattice l c W A ∧
    (∀ i, w (κ.tower_1 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u)) ≤
      l * Real.log (w (v (𝓜.normalized_coordinate_ratio β))) + D * Real.log (w (v f)) + W * -Real.log (w (u j : F))) ∧
  ((∀ i, w (v (𝓜.fr β i)) = 1) → ∃ κ : AdmissiblePolynomialFamily Φ B s, κ.BoundedAdjointLattice l c W A ∧ (∀ i, w (κ.tower_1 𝓜 v u i) ≤ 1) ∧
    Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u)) = l * Real.log (w (v (𝓜.normalized_coordinate_ratio β))) + D * Real.log (w (v f))) ∧
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) →
    (∀ i, ∃ e : ℤ, w (v (𝓜.fr β i)) = w (u j : F) ^ e) → ∃ κ : AdmissiblePolynomialFamily Φ B s, κ.BoundedAdjointLattice l c W A ∧
    (∀ i, w (κ.tower_1 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.local_exponent_sum_sub_correction 𝓜 l D v u)) ≤
      l * (Real.log (w (v (𝓜.normalized_coordinate_ratio β))) + -Real.log (w (u j : F))) + (D + c + s) * Real.log (w (v f)))

def nat_cast_and_inv_height_le_log : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), m ≠ 0 →
  ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m

def archimedean_bound_4 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (l D c W A : ℕ), 0 < A →
  ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → AdmissiblePolynomialFamily Φ B s) (b' : FinitePlace F → AdmissiblePolynomialFamily Φ B s),
      (∀ j, ht (u j : F) ≤ 2 * ∑ f, logHeight₁ (v f) + 1) ∧
      (∀ w, (a' w).BoundedAdjointLattice l c W A ∧ ∀ i, w ((a' w).tower_1 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).BoundedAdjointLattice l c W A ∧ ∀ i, w ((b' w).tower_1 𝓜 v u i) ≤ 1) ∧
      l * adelic_height (fun β => (v (𝓜.normalized_coordinate_ratio β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + (1 + Real.log |(discr F : ℝ)|)) ≤
        place_selection_height (fun κ : AdmissiblePolynomialFamily Φ B s => κ.local_exponent_sum_sub_correction 𝓜 l D v u) a' b'

def absolute_value_reduction : Prop := finite_place_norm_and_log_sum_bounds → placewise_absolute_value_bound

def archimedean_bound_of_absolute_value_conditions : Prop :=
  etale_chart_absolute_value_condition → finite_place_eq_norm_zpow_of_ne_zero → placewise_absolute_value_bound → absolute_value_condition_44 → nat_cast_and_inv_height_le_log → archimedean_bound_4

end w_arith.V.ArithmeticReduction
