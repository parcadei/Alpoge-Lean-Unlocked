import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.ExistsChartDenominatorOutsidePrime_M26272
import P.UniformPositiveExtension_M86535
import P.ExistsExtensionOfVanishingCircleIntegr_M43928
import P.PositiveDefiniteBoundaryComparison_M48971
import P.ExistsEndomorphismEventuallyCongruent_M72214
import P.MapPowAndAevalOfMapMulRight_M66830

open Metric Set Complex Real
open scoped Matrix ComplexOrder

namespace w_arith.Hyperbolic_1

theorem analytic_differential_condition_holds_3 : analytic_differential_condition_16 := by
  intro k H hH hpos
  obtain ⟨r, R, hr, hR, G, hG, hGH⟩ :=
    DifferentialIntegration.analytic_differential_condition_16.AnalyticExpansion_2.exists_holomorphic_annulus_extension hH
  have h_lt_1250 : ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (G z)).PosDef := fun z hz => by
    rw [hGH hz]; exact hpos z hz
  obtain ⟨c, hc, R', hR', h_le_5007, q, tan_101, hq, hcon⟩ :=
    DifferentialIntegration.analytic_differential_condition_16.MatrixContinuity_1.uni_108 hr hR hG.continuousOn h_lt_1250
  set ρ : ℝ := (1 + R') / 2 with hρ
  have h_lt_691 : 1 < ρ := by rw [hρ]; linarith
  have h_lt_283 : ρ < R' := by rw [hρ]; linarith
  have h_le_7878 : ρ < R := lt_of_lt_of_le h_lt_283 h_le_5007
  have h_cont_121 : ContinuousOn G (sphere 0 ρ) := hG.continuousOn.mono fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [hz]; linarith, by rw [hz]; exact h_le_7878⟩
  have h_mem_1280 : ∀ z ∈ sphere (0 : ℂ) ρ, ∀ ξ : Fin k → ℂ,
      ∑ i, ‖ξ i - ∑ j, (c : ℂ) * G z i j * ξ j‖ ^ 2 ≤ q ^ 2 * ∑ i, ‖ξ i‖ ^ 2 := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact hcon z (by rw [hz]; linarith) (by rw [hz]; exact h_lt_283)
  have hcol : ∀ j : Fin k, ∃ R₁ : ℝ, 1 < R₁ ∧ ∃ v : ℂ → Fin k → ℂ, DifferentiableOn ℂ v (ball 0 R₁) ∧
      ∀ m : ℕ, (∮ z in C(0, 1), (z ^ (m + 1))⁻¹ •
        (fun i => (c : ℂ) * ∑ l, G z i l * v z l - (Pi.single j (1 : ℂ) : Fin k → ℂ) i)) = 0 := by
    intro j
    choose a ha using fun N => DifferentialIntegration.analytic_differential_condition_16.ContinuousIntegrands.sphere_contraction_bound (by linarith) tan_101 hq h_cont_121 h_mem_1280 (Pi.single j 1) N
    exact DifferentialIntegration.analytic_differential_condition_16.DifferentiableLimit.exists_endomorphism_eventually_congruent hr h_lt_691 h_le_7878 hG _ a (fun N => (ha N).1) (fun N => (ha N).2)
  choose admissible_parameter_pair h_le_7125 v wed_100 hvc using hcol
  obtain ⟨R₁, hR₁, h_le_6744⟩ : ∃ R₁ : ℝ, 1 < R₁ ∧ ∀ j, R₁ ≤ admissible_parameter_pair j := by
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · exact ⟨2, by norm_num, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, -, degree_budget⟩ := Finset.exists_min_image Finset.univ admissible_parameter_pair Finset.univ_nonempty
      exact ⟨admissible_parameter_pair j₀, h_le_7125 j₀, fun j => degree_budget j (Finset.mem_univ j)⟩
  set V : ℂ → Fin k → Fin k → ℂ := fun z i j => v j z i with h_arg_13208
  have h_mem_425 : DifferentiableOn ℂ V (ball 0 R₁) := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    exact differentiableOn_pi.1 ((wed_100 j).mono (ball_subset_ball (h_le_6744 j))) i
  set A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < min R R₁} with hA
  have h_subset_71 : A ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := fun z hz => ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
  have h_loc_752 : A ⊆ ball 0 R₁ := fun z hz => by
    rw [mem_ball_zero_iff]; exact hz.2.trans_le (min_le_right _ _)
  set W : ℂ → Fin k → Fin k → ℂ := fun z i j =>
    (c : ℂ) * ∑ l, G z i l * V z l j - (1 : Matrix (Fin k) (Fin k) ℂ) i j with h_loc_14994
  have h_loc_999 : DifferentiableOn ℂ W A := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    refine (DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun l _ => ?_) _).sub_const _
    exact (differentiableOn_pi.1 (differentiableOn_pi.1 (hG.mono h_subset_71) i) l).mul
      (differentiableOn_pi.1 (differentiableOn_pi.1 (h_mem_425.mono h_loc_752) l) j)
  have hsA : sphere (0 : ℂ) 1 ⊆ A := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [hz]; exact hr, by rw [hz]; exact lt_min hR hR₁⟩
  have eva_108 : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 0 := fun z hz h => by
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz; norm_num at hz
  have ten_101 : ∀ n : ℕ, ContinuousOn (fun z : ℂ => (z ^ (n + 1))⁻¹) (sphere 0 1) := fun n =>
    ((continuous_pow _).continuousOn).inv₀ fun z hz => pow_ne_zero _ (eva_108 z hz)
  have h_integrable_60 : ∀ n : ℕ, CircleIntegrable (fun z => (z ^ (n + 1))⁻¹ • W z) 0 1 := fun n =>
    ((ten_101 n).smul (h_loc_999.continuousOn.mono hsA)).circleIntegrable zero_le_one
  have h_cont_42 : ∀ n : ℕ, (∮ z in C(0, 1), (z ^ (n + 1))⁻¹ • W z) = 0 := by
    intro n
    ext i j
    have h_loc_13294 := congrFun (hvc j n) i
    have hL : ∀ (F : ℂ → Fin k → Fin k → ℂ), CircleIntegrable F 0 1 →
        (∮ z in C(0, 1), F z) i j = ∮ z in C(0, 1), F z i j := by
      intro F hF
      have := ((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => Fin k → ℂ) i)).intervalIntegral_comp_comm
          hF.out
      simpa [circleIntegral] using this.symm
    have h_loc_24748 : ∀ (F : ℂ → Fin k → ℂ), CircleIntegrable F 0 1 →
        (∮ z in C(0, 1), F z) i = ∮ z in C(0, 1), F z i := by
      intro F hF
      have := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).intervalIntegral_comp_comm
          hF.out
      simpa [circleIntegral] using this.symm
    have hci : CircleIntegrable (fun z => (z ^ (n + 1))⁻¹ •
        (fun i => (c : ℂ) * ∑ l, G z i l * v j z l - (Pi.single j (1 : ℂ) : Fin k → ℂ) i)) 0 1 := by
      refine ((ten_101 n).smul ?_).circleIntegrable zero_le_one
      have h_le_1103 : sphere (0 : ℂ) 1 ⊆ ball 0 (admissible_parameter_pair j) := fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff, hz]; exact h_le_7125 j
      refine continuousOn_pi.2 fun i' => ?_
      refine (continuousOn_const.mul (continuousOn_finsetSum _ fun l _ => ?_)).sub continuousOn_const
      exact (continuousOn_pi.1 (continuousOn_pi.1 (hG.continuousOn.mono (hsA.trans h_subset_71)) i') l).mul
        (continuousOn_pi.1 ((wed_100 j).continuousOn.mono h_le_1103) l)
    rw [hL _ (h_integrable_60 n), Pi.zero_apply, Pi.zero_apply]
    rw [h_loc_24748 _ hci, Pi.zero_apply] at h_loc_13294
    rw [← h_loc_13294]
    congr 1
    funext z
    simp only [h_loc_14994, h_arg_13208, Pi.smul_apply, smul_eq_mul, Matrix.one_apply, Pi.single_apply]
  obtain ⟨R₂, hR₂, Y, hY, h_mem_1528, hWY⟩ :=
    DifferentialIntegration.analytic_differential_condition_16.DifferentiableComposition.exists_extension_of_vanishing_circle_integrals (W := W) hr (lt_min hR hR₁) h_loc_999 h_cont_42
  refine DifferentialIntegration.analytic_differential_condition_16.AnalyticHigherDerivative.positive_definite_boundary_comparison (lt_min hR₁ hR₂) hc hpos
    (h_mem_425.mono (ball_subset_ball (min_le_left _ _))) (hY.mono (ball_subset_ball (min_le_right _ _)))
    h_mem_1528 fun z hz => ?_
  ext i j
  have h2 := congrFun (congrFun (hWY z hz) i) j
  simp only [Matrix.of_apply] at h2
  rw [Matrix.add_apply, ← h2]
  simp [h_loc_14994, Matrix.mul_apply, hGH hz, Finset.mul_sum, mul_comm, mul_left_comm]

end w_arith.Hyperbolic_1
