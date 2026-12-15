import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.LeBoundaryMajorant_M46755
import P.CircleAverageRePolynomial_M20843
import P.ExistsSecondOrderTaylorUpperBound_M93819
import P.HyperbolicBoundNonneg_M82663

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open w_arith.Hyperbolic_1.ContinuousMeasureMap w_arith.Hyperbolic_1.CircleIntegrals_1
  w_arith.Hyperbolic_1.ContDiffMap w_arith.Hyperbolic_1.AnalyticExpansion

namespace w_arith.Hyperbolic_1

theorem continuous_measure_principle_2 : initial_hypothesis := by
  intro hL n Ω w h_mem_2487 hw
  refine ⟨fun ht => ⟨hw, fun y v hD => ?_⟩, analytic_condition_of_admissible_weight h_mem_2487⟩
  rcases eq_or_ne v 0 with rfl | wed_100
  · simp [Real.circleAverage_const]
  have hS : ∀ ζ ∈ sphere (0 : ℂ) 1, y + ζ • v ∈ Ω := fun ζ hζ =>
    hD ζ (sphere_subset_closedBall hζ)
  have hcont : Continuous fun ζ : ℂ => y + ζ • v := by fun_prop
  have h_loc_8737 : UpperSemicontinuousOn (fun ζ : ℂ => w (y + ζ • v)) (sphere 0 1) :=
    hw.1.comp (g := fun ζ : ℂ => y + ζ • v) hcont.continuousOn hS
  have hb : ∃ b, ∀ ζ ∈ sphere (0 : ℂ) 1, b ≤ w (y + ζ • v) := by
    have key : ∀ ζ ∈ sphere (0 : ℂ) 1, ∃ b, ∀ᶠ ζ' in 𝓝 ζ, b ≤ w (y + ζ' • v) := by
      intro ζ hζ
      obtain ⟨b, hb⟩ := hw.2 _ (hS ζ hζ)
      exact ⟨b, hcont.continuousAt.eventually hb⟩
    choose! B hB using key
    obtain ⟨t, htS, hcov⟩ := (isCompact_sphere (0 : ℂ) 1).elim_nhds_subcover
      (fun ζ => {ζ' | B ζ ≤ w (y + ζ' • v)}) (fun ζ hζ => hB ζ hζ)
    refine ⟨-∑ ζ ∈ t, |B ζ|, fun ζ hζ => ?_⟩
    obtain ⟨h_loc_4676, h_arg_6853, h_loc_21639⟩ := mem_iUnion₂.1 (hcov hζ)
    have hsum : |B h_loc_4676| ≤ ∑ ζ ∈ t, |B ζ| :=
      Finset.single_le_sum (f := fun ζ => |B ζ|) (fun _ _ => abs_nonneg _) h_arg_6853
    have hle : B h_loc_4676 ≤ w (y + ζ • v) := h_loc_21639
    linarith [neg_abs_le (B h_loc_4676)]
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨h, hh, hgh, h_loc_3284⟩ := exists_continuous_circle_majorant h_loc_8737 hb (δ := δ / 4) (by positivity)
  obtain ⟨P, hP⟩ := exists_polynomial_re_uniform_approx (h := fun ζ => h ζ + δ / 4) (hh.add continuous_const)
    (δ := δ / 4) (by positivity)
  have hle : w y ≤ (P.eval 0).re := polynomial_bound_on_affine_disk hL h_mem_2487 hw ht wed_100 hD P fun ζ hζ => by
    have h1 := hP ζ hζ
    have h2 := hgh ζ hζ
    rw [abs_lt] at h1
    linarith [h1.1]
  have hPc : Continuous fun ζ => (P.eval ζ).re := Complex.continuous_re.comp P.continuous
  have hmono : Real.circleAverage (fun ζ => (P.eval ζ).re) 0 1 ≤
      Real.circleAverage (fun ζ => h ζ + δ / 2) 0 1 := by
    apply Real.circleAverage_mono hPc.continuousOn.circleIntegrable'
      (hh.add continuous_const).continuousOn.circleIntegrable'
    intro ζ hζ
    have h1 := hP ζ (by simpa using hζ)
    rw [abs_lt] at h1
    show (P.eval ζ).re ≤ h ζ + δ / 2
    linarith [h1.2]
  rw [circle_average_re_polynomial] at hmono
  have log_height_add_le_of_finrank_le : Real.circleAverage (fun ζ => h ζ + δ / 2) 0 1 = Real.circleAverage h 0 1 + δ / 2 := by
    rw [Real.circleAverage_fun_add hh.continuousOn.circleIntegrable'
      continuous_const.continuousOn.circleIntegrable', Real.circleAverage_const]
  linarith

end w_arith.Hyperbolic_1
