import Mathlib
import P.AdjointGeneratingTriple_M64212

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

private theorem analytic_matrix_of_det_ne_zero_1 {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
    (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) (hc : matrix_analytic_on ℂ c D)
    (dif_105 : ∀ w ∈ D, (c w).det ≠ 0) (a : ℂ → d → ℂ) (u : ℂ) (ha : AnalyticAt ℂ a u)
    (hu : a u ∈ D) :
    matrix_directional_derivative ℂ (fun t => c (a t)) u 1 = (∑ i, deriv (fun t => a t i) u • exists_integral_adjoint_separator c i (a u)) * c (a u) := by
  have hinv : (c (a u))⁻¹ * c (a u) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (dif_105 _ hu))
  have hrhs : (∑ i, deriv (fun t => a t i) u • exists_integral_adjoint_separator c i (a u)) * c (a u)
      = ∑ i, deriv (fun t => a t i) u • matrix_directional_derivative ℂ c (a u) (Pi.single i 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [exists_integral_adjoint_separator, smul_mul_assoc, mul_assoc, hinv, mul_one]
  rw [hrhs]
  have hda : DifferentiableAt ℂ a u := ha.differentiableAt
  have wed_100 : fderiv ℂ a u 1 = ∑ i, deriv (fun t => a t i) u • (Pi.single i 1 : d → ℂ) := by
    rw [fderiv_apply_one_eq_deriv]
    ext k
    rw [deriv_pi (fun i => differentiableAt_pi.1 hda i)]
    simp [Finset.sum_apply, Pi.single_apply]
  ext p q
  have hg : DifferentiableAt ℂ (fun y => c y p q) (a u) := (hc p q (a u) hu).differentiableAt
  have hcomp : (fun y => c (a y) p q) = (fun y => c y p q) ∘ a := rfl
  simp only [matrix_directional_derivative, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hcomp, fderiv_comp u hg hda, ContinuousLinearMap.comp_apply, wed_100, map_sum]
  simp [map_smul]

theorem local_analytic_property : analytic_domain_condition_5 := by
  intro dedekind_valuation double_le_scaled_pow d n _ _ _ _ c D _ hc dif_105
  obtain ⟨h1, h2, h3⟩ := dedekind_valuation ℂ (d → ℂ) D
  have hom : ∀ i, exists_integral_adjoint_separator c i = fun w => matrix_directional_derivative ℂ c w (Pi.single i 1) * (c w)⁻¹ := fun _ => rfl
  have h_loc_7054 : matrix_analytic_on ℂ (fun w => (c w)⁻¹) D := (h3 n c hc).2.2 dif_105
  refine ⟨fun i => ?_, fun w hw i j => ?_, fun a u ha hu => analytic_matrix_of_det_ne_zero_1 c D hc dif_105 a u ha hu⟩
  · rw [hom]
    exact (h1 n n n _ _ (h2 n n c hc (Pi.single i 1)).1 h_loc_7054).1
  · have h_loc_8932 : matrix_analytic_on ℂ c {w} := fun p q x hx => by
      rw [Set.mem_singleton_iff.1 hx]
      exact hc p q w hw
    have key : ∀ k l : d, matrix_directional_derivative ℂ (exists_integral_adjoint_separator c l) w (Pi.single k 1) =
        matrix_directional_derivative ℂ (fun y => matrix_directional_derivative ℂ c y (Pi.single l 1)) w (Pi.single k 1) * (c w)⁻¹ -
          exists_integral_adjoint_separator c l w * exists_integral_adjoint_separator c k w := by
      intro k l
      rw [hom l, (h1 n n n _ _ (h2 n n c hc (Pi.single l 1)).1 h_loc_7054).2 w hw (Pi.single k 1),
        (double_le_scaled_pow ℂ (d → ℂ) n c w (Pi.single k 1) h_loc_8932 (dif_105 w hw)).1]
      simp only [exists_integral_adjoint_separator]
      noncomm_ring
    rw [key i j, key j i, (h2 n n c hc (Pi.single j 1)).2 w hw (Pi.single i 1)]
    noncomm_ring

end SiegelGeometry.holds_for_admissible_forms
