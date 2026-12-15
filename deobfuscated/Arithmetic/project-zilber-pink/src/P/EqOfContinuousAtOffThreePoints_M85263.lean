module

public import P.ExistsLipschitzWeightedSequence_M20616
public import P.IsOpenRightHalfPlane_M69340

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology Set

theorem eq_of_continuous_at_off_three_points {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {s₀ : ℂ}
    (hs₀ : s₀ ∈ U) (hf : ContinuousAt f s₀) (hg : ContinuousAt g s₀)
    (h : ∀ s ∈ U, s ≠ 1 → s ≠ 2 → s ≠ 3 → f s = g s) : f s₀ = g s₀ := by
  have eva_108 : ∀ k : ℂ, ∀ᶠ s in 𝓝[≠] s₀, s ≠ k := by
    intro k
    by_cases hk : s₀ = k
    · subst hk
      filter_upwards [self_mem_nhdsWithin] with s hs using hs
    · exact eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hk)
  have exi_115 : f =ᶠ[𝓝[≠] s₀] g := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds hs₀), eva_108 1, eva_108 2,
      eva_108 3] with s hs h1 h2 h3
    exact h s hs h1 h2 h3
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' exi_115.symm)

theorem exists_differentiable_transform {a : ℕ → ℝ} {α δ ℓ : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) (hδ : 0 < δ)
    (hint : ∀ σ < δ, IntegrableOn
      (fun t => |real_sequence_profile a α t - ℓ| * rexp (σ * t)) (Ioi 0)) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-w) - α / (w - 1) := by
  obtain ⟨L, hL⟩ := exists_lipschitz_weighted_sequence ha ha' hα hα'
  set D := weighted_sequence_sum a α with hD
  set S := real_sequence_profile a α with hS
  have h_loc_17124 : S = translated_weight_sum ![12, -24, 12] ![1, 2, 3] D := rfl
  have h_lt_514 : ∀ k, 0 < (![1, 2, 3] : Fin 3 → ℝ) k := by
    intro k
    fin_cases k <;> norm_num
  obtain ⟨L', hL'⟩ := lipschitz_on_nonneg (a := ![12, -24, 12]) h_lt_514 hL
  rw [← h_loc_17124] at hL'
  have hSc : ContinuousOn S (Ioi 0) := hL'.continuousOn.mono Ioi_subset_Ici_self
  set R : ℂ → ℂ := DifferentiableIntegration_1.complex_transform_1 (fun t => ((S t - ℓ : ℝ) : ℂ)) with hR
  have h_mem_2035 : ∀ σ : ℝ, -δ < σ → IntegrableOn
      (fun t : ℝ => ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * t)) (Ioi 0) := by
    intro σ hσ
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * t))
        (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (Complex.continuous_ofReal.comp_continuousOn (hSc.sub continuousOn_const)).mul
        (by fun_prop)
    refine (hint (-σ) (by linarith)).mono' hmeas (ae_of_all _ fun t => le_of_eq ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2
    simp
  have h_loc_13445 : DifferentiableOn ℂ R {s : ℂ | -δ < s.re} := DifferentiableIntegration_1.differentiable_on_complex_transform_1 h_mem_2035
  set analytic_line_restriction : ℂ → ℂ := fun z => ∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-z * t) with h_le_986
  have h_loc_13049 : ∀ σ : ℝ, 0 < σ →
      IntegrableOn (fun t : ℝ => (D t : ℂ) * Complex.exp (-(σ : ℂ) * t)) (Ioi 0) := by
    intro σ hσ
    have h1 := analytic_function_regularity.integrable_on_mul_exp_neg (analytic_function_regularity.lipschitz_max_zero_extend hL)
      (z := (σ : ℂ)) (by simpa using hσ)
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht' : (0 : ℝ) < t := ht
    simp only [max_eq_left ht'.le]
  have h_diff_26 : DifferentiableOn ℂ analytic_line_restriction {s : ℂ | 0 < s.re} := DifferentiableIntegration_1.differentiable_on_complex_transform_1 h_loc_13049
  have h_loc_3728 : ∀ s : ℂ, 0 < s.re →
      ∫ t in Ioi (0 : ℝ), (S t : ℂ) * Complex.exp (-s * t) = ℓ / s + R s := by
    intro s hs
    have hR1 : IntegrableOn (fun t : ℝ => ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-s * t)) (Ioi 0) :=
      DifferentiableIntegration_1.laplace_integrand_integrable h_mem_2035 (by linarith)
    have hE : IntegrableOn (fun t : ℝ => (ℓ : ℂ) * Complex.exp (-s * t)) (Ioi 0) :=
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0).const_mul _
    have hsplit : ∀ t : ℝ, (S t : ℂ) * Complex.exp (-s * t) =
        ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-s * t) + (ℓ : ℂ) * Complex.exp (-s * t) := by
      intro t
      push_cast
      ring
    have hRs : R s = ∫ t in Ioi (0 : ℝ), ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-s * t) := rfl
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    simp_rw [hsplit]
    rw [integral_add hR1 hE, integral_const_mul,
      integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0, ← hRs]
    field_simp
    simp
    ring
  have h_loc_3471 : ∀ s : ℂ, 0 < s.re → s ≠ 1 → s ≠ 2 → s ≠ 3 →
      analytic_line_restriction s = ((1 - s) * (2 - s) * (3 - s) * (ℓ / s + R s) +
        (12 * analytic_line_restriction 1 * ((2 - s) * (3 - s)) - 24 * analytic_line_restriction 2 * ((1 - s) * (3 - s)) +
          12 * analytic_line_restriction 3 * ((1 - s) * (2 - s)))) / 24 := by
    intro s hs h1 h2 h3
    have hsr : ∀ k, s ≠ ((![1, 2, 3] : Fin 3 → ℝ) k : ℂ) := by
      intro k
      fin_cases k <;> simpa
    have parabolic_lie_automorphism_exp_of_nilpotent_ad := laplace_weighted_transform (a := ![12, -24, 12]) h_lt_514 hL hs hsr
    rw [← h_loc_17124, h_loc_3728 s hs] at parabolic_lie_automorphism_exp_of_nilpotent_ad
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_neg] at parabolic_lie_automorphism_exp_of_nilpotent_ad
    have e1 : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-1 * t)) = analytic_line_restriction 1 := rfl
    have e2 : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-2 * t)) = analytic_line_restriction 2 := rfl
    have spe_100 : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-3 * t)) = analytic_line_restriction 3 := rfl
    have eval_sum_smul_basis : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) = analytic_line_restriction s := rfl
    rw [e1, e2, spe_100, eval_sum_smul_basis] at parabolic_lie_automorphism_exp_of_nilpotent_ad
    have h_loc_21736 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have h2' : (2 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
    have h_loc_24669 : (3 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h3)
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    field_simp
    ring
  set G : ℂ → ℂ := fun s => ((1 - s) * (2 - s) * (3 - s) * (ℓ / s + R s) +
    (12 * analytic_line_restriction 1 * ((2 - s) * (3 - s)) - 24 * analytic_line_restriction 2 * ((1 - s) * (3 - s)) +
      12 * analytic_line_restriction 3 * ((1 - s) * (2 - s)))) / 24 with hG
  have szp_100 : ∀ s : ℂ, 0 < s.re → analytic_line_restriction s = G s := by
    intro s₀ hs₀
    have hs0 : s₀ ≠ 0 := by
      rintro rfl
      simp at hs₀
    have h_loc_22492 : DifferentiableAt ℂ R s₀ :=
      h_loc_13445.differentiableAt ((DifferentiableIntegration_1.is_open_right_half_plane_1 (-δ)).mem_nhds (by simp only [mem_ofPred_eq]; linarith))
    have h_diff_79 : DifferentiableAt ℂ analytic_line_restriction s₀ :=
      h_diff_26.differentiableAt ((DifferentiableIntegration_1.is_open_right_half_plane_1 0).mem_nhds hs₀)
    refine eq_of_continuous_at_off_three_points (DifferentiableIntegration_1.is_open_right_half_plane_1 0) hs₀ h_diff_79.continuousAt
      ?_ (fun s hs h1 h2 h3 => h_loc_3471 s hs h1 h2 h3)
    have hc : ContinuousAt (fun s : ℂ => ℓ / s + R s) s₀ :=
      (continuousAt_const.div continuousAt_id hs0).add h_loc_22492.continuousAt
    simp only [hG]
    fun_prop
  set V : ℂ → ℂ := fun s => ((1 - s) * (2 - s) * (3 - s) * (ℓ + s * R s) +
    s * (12 * analytic_line_restriction 1 * ((2 - s) * (3 - s)) - 24 * analytic_line_restriction 2 * ((1 - s) * (3 - s)) +
      12 * analytic_line_restriction 3 * ((1 - s) * (2 - s)))) / 24 with hV
  have h_mem_425 : DifferentiableOn ℂ V {s : ℂ | -δ < s.re} := by
    intro s hs
    have h_loc_22492 : DifferentiableAt ℂ R s := h_loc_13445.differentiableAt ((DifferentiableIntegration_1.is_open_right_half_plane_1 (-δ)).mem_nhds hs)
    simp only [hV]
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  have h_loc_23983 : ∀ s : ℂ, 0 < s.re → s * analytic_line_restriction s = V s := by
    intro s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    rw [szp_100 s hs]
    simp only [hG, hV]
    field_simp
  refine ⟨fun w => w ^ 2 * V (w - 1) + (w + 1) * α, ?_, ?_⟩
  · intro w hw
    have hw' : w - 1 ∈ {s : ℂ | -δ < s.re} := by
      simp only [mem_ofPred_eq, Complex.sub_re, Complex.one_re] at hw ⊢
      linarith
    have h_diff_46 : DifferentiableAt ℂ V (w - 1) :=
      h_mem_425.differentiableAt ((DifferentiableIntegration_1.is_open_right_half_plane_1 (-δ)).mem_nhds hw')
    have hcomp : DifferentiableAt ℂ (fun w : ℂ => V (w - 1)) w :=
      h_diff_46.comp w (differentiableAt_id.sub_const 1)
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  · intro w hw
    have hs : 0 < (w - 1).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hs0 : w - 1 ≠ 0 := by
      intro h0
      rw [h0] at hs
      simp at hs
    have hw0 : w ≠ 0 := by
      rintro rfl
      norm_num at hw
    have hE := laplace_real_sequence_profile ha ha' (α := α) hs
    rw [sub_add_cancel] at hE
    have hle_121 : analytic_line_restriction (w - 1) = 1 / (w - 1) * ((w ^ 2)⁻¹ *
        ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-w) - α / (w - 1)) := hE
    have h2 := h_loc_23983 (w - 1) hs
    rw [hle_121] at h2
    simp only
    rw [← h2]
    field_simp
    ring

end com_125
