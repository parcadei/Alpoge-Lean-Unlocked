module
public import P.PairedCoordinateMap_M60257
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

def linear_forms_of_matrix [Fintype ι] (a : Fin d → ι → ℂ) : Fin d → MvPolynomial ι ℂ :=
  fun j => ∑ i, C (a j i) * X i

def coordinate_fiber_2 (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ)
    (s : Fin d → ℂ) : Set (ι → ℂ) :=
  {x | x ∈ zeroLocus ℂ P ∧ ∀ j, eval x (coord j) = s j}

def coordinate_fiber_point_condition (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ)
    (x : ι → ℂ) : Prop :=
  ∃ O ∈ nhds x, Set.InjOn (fun y j => eval y (coord j)) (zeroLocus ℂ P ∩ O)

def coordinate_ideal_condition_3 (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ) : Prop :=
  (∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval coord R ∉ P) ∧
    ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, chart_pair_evaluation E (fun j => eval x (coord j)) (x i) = 0

def exists_bounded_integral_frame_nonvanishing : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ (h : MvPolynomial ι ℂ) (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ) (sep : MvPolynomial ι ℂ)
      (p : ι → ℂ), coordinate_ideal_condition_3 P coord → p ∈ zeroLocus ℂ P →
      (∀ x ∈ coordinate_fiber_2 P coord (fun j => eval p (coord j)), eval x h ≠ 0) →
      Set.InjOn (fun x => eval x sep) (coordinate_fiber_2 P coord (fun j => eval p (coord j))) →
      (∀ᶠ s in nhds (fun j => eval p (coord j)), (coordinate_fiber_2 P coord s).ncard ≤
        (coordinate_fiber_2 P coord (fun j => eval p (coord j))).ncard) →
      ∃ 𝒢 : SeparatingPolynomialData_1 ι d, 𝒢.coord = coord ∧ 𝒢.sep = sep ∧ 𝒢.BoundedIntegralFrame P h ∧
        eval (𝒢.exists_embedding_tensor_retraction p) 𝒢.scaled_ball_mean_le_integral ≠ 0

def measure_regularity_condition_1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ)
    (coord : Fin d → MvPolynomial ι ℂ) (p : ι → ℂ), coordinate_ideal_condition_3 P coord →
    p ∈ zeroLocus ℂ P →
    (∀ x ∈ coordinate_fiber_2 P coord (fun j => eval p (coord j)), coordinate_fiber_point_condition P coord x) →
      ∀ᶠ s in nhds (fun j => eval p (coord j)), (coordinate_fiber_2 P coord s).ncard ≤
        (coordinate_fiber_2 P coord (fun j => eval p (coord j))).ncard

def finrank_le_of_local_zero_locus_chart : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : SeparatingPolynomialData_1 ι d), P.IsPrime → 𝒢.BoundedIntegralFrame P h →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
        Module.finrank ℂ E ≤ d

def polynomial_measure_condition_38 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : SeparatingPolynomialData_1 ι d), P.IsPrime → 𝒢.BoundedIntegralFrame P h →
      ∀ᵐ a : Fin d → ι → ℂ, coordinate_ideal_condition_3 P (linear_forms_of_matrix a)

def ae_coordinate_fiber_zero_unique : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : SeparatingPolynomialData_1 ι d), P.IsPrime → 𝒢.BoundedIntegralFrame P h →
    ∀ (g : MvPolynomial ι ℂ) (p : ι → ℂ), g ∉ P → ∀ᵐ a : Fin d → ι → ℂ,
      ∀ x ∈ coordinate_fiber_2 P (linear_forms_of_matrix a) (fun j => eval p (linear_forms_of_matrix a j)), eval x g = 0 →
        x = p

def haar_polynomial_condition : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : SeparatingPolynomialData_1 ι d), P.IsPrime → 𝒢.BoundedIntegralFrame P h → ∀ p : ι → ℂ,
      ∀ᵐ a : Fin d → ι → ℂ, ∀ q ∈ coordinate_fiber_2 P (linear_forms_of_matrix a) (fun j => eval p (linear_forms_of_matrix a j)),
        q ≠ p → eval (𝒢.exists_embedding_tensor_retraction q) 𝒢.scaled_ball_mean_le_integral ≠ 0 → coordinate_fiber_point_condition P (linear_forms_of_matrix a) q

def haar_evaluation_condition : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
      Module.finrank ℂ E ≤ d →
        ∀ᵐ a : Fin d → ι → ℂ, coordinate_fiber_point_condition P (linear_forms_of_matrix a) (Φ w₀)

def polynomial_measure_condition_2 : Prop :=
  smooth_map_condition_2 → exists_bounded_integral_frame_nonvanishing → measure_regularity_condition_1 →
    finrank_le_of_local_zero_locus_chart → polynomial_measure_condition_38 → ae_coordinate_fiber_zero_unique → haar_polynomial_condition →
    haar_evaluation_condition → exists_bounded_integral_frame_at_point

end w_arith.AbelianHeights_1
