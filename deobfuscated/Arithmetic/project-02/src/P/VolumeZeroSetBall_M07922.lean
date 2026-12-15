import P.EventuallyNeZeroPunctured_M78888

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.DifferentiableMeasureMap
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

private theorem volume_zero_set_ball {η : ℂ → ℂ} {R : ℝ} (hη : DifferentiableOn ℂ η (ball 0 R)) {t₀ : ℂ}
    (h₀ : t₀ ∈ ball (0 : ℂ) R) (eva_108 : η t₀ ≠ 0) : volume {t ∈ ball (0 : ℂ) R | η t = 0} = 0 := by
  refine measure_null_of_locally_null _ fun t ht => ⟨{t}, ?_, measure_singleton t⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (eventually_nhdsWithin_iff.1 (eventually_ne_zero_punctured_2 hη h₀ eva_108 ht.1)), self_mem_nhdsWithin] with s hs hs'
  by_contra h
  exact hs h hs'.2

theorem volume_zero_set_of_frequently_ne_zero {n : ℕ} {O : Set (Space_1 n)} {h : Space_1 n → ℂ} (hO : IsOpen O)
    (hh : DifferentiableOn ℂ h O) (eva_108 : ∀ ξ ∈ O, ∃ᶠ z in 𝓝 ξ, h z ≠ 0) : volume {ξ ∈ O | h ξ = 0} = 0 := by
  have int_109 : MeasurableSet {ξ ∈ O | h ξ = 0} := by
    have ho : IsOpen (O ∩ h ⁻¹' {0}ᶜ) := hh.continuousOn.isOpen_inter_preimage hO isOpen_compl_singleton
    convert hO.measurableSet.diff ho.measurableSet using 1
    ext z
    simp +contextual
  refine measure_null_of_locally_null _ fun ξ hξ => ?_
  obtain ⟨v, ρ, hρ, wed_100⟩ := exists_uniform_nonzero_direction hO hh hξ.1 (eva_108 ξ hξ.1)
  set S := {ξ ∈ O | h ξ = 0} ∩ ball ξ (ρ / 2)
  refine ⟨S, inter_mem_nhdsWithin _ (ball_mem_nhds _ (half_pos hρ)), ?_⟩
  have hS : MeasurableSet S := int_109.inter measurableSet_ball
  set δ := min 1 (ρ / 2 / (‖v‖ + 1))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have key := lintegral_translate_line (measurable_one.indicator hS) v (ball 0 δ)
  have combine_arithmetic_bounds : ∀ z, ∫⁻ t in ball (0 : ℂ) δ, S.indicator (1 : Space_1 n → ℝ≥0∞) (z + t • v) = 0 := by
    intro z
    rw [← nonpos_iff_eq_zero, ← lintegral_zero (μ := volume.restrict (ball (0 : ℂ) δ))]
    refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).2 ?_)
    by_cases hz : z ∈ closedBall ξ ρ
    · have hd : DifferentiableOn ℂ (fun t : ℂ => h (z + t • v)) (ball 0 2) :=
        hh.comp (by fun_prop) fun t ht => (wed_100 z hz).1 t ht
      have h0 := volume_zero_set_ball hd (t₀ := 1) (by simp) ((wed_100 z hz).2 1 (by simp))
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with t ht h_lt_1323
      refine (indicator_of_notMem (fun hm => ht ⟨?_, hm.1.2⟩) _).le
      exact ball_subset_ball ((min_le_left _ _).trans one_le_two) h_lt_1323
    · refine Eventually.of_forall fun t ht => (indicator_of_notMem (fun hm => hz ?_) _).le
      have h1 : ‖t‖ * (‖v‖ + 1) ≤ ρ / 2 :=
        (le_div_iff₀ (by positivity)).1 ((mem_ball_zero_iff.1 ht).le.trans (min_le_right _ _))
      have h2 : dist z (z + t • v) ≤ ρ / 2 := by
        rw [dist_self_add_right, norm_smul]
        nlinarith [norm_nonneg t]
      have h3 := mem_ball.1 hm.2
      rw [mem_closedBall]
      linarith [dist_triangle z (z + t • v) ξ]
  simp only [combine_arithmetic_bounds, lintegral_zero, lintegral_indicator_one hS] at key
  exact (mul_eq_zero.1 key.symm).resolve_left (measure_ball_pos _ _ hδ).ne'

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.DifferentiableMeasureMap
