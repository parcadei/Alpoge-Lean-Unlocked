import P.ConstantZeroLocusEstimate_M89383

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.DifferentiableIntegration
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

open directional_order_condition

variable {X : Type} [TopologicalSpace X] {C : BoundaryClosedFlags X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r ρ : ℝ}

omit [TopologicalSpace X] in
theorem integral_eq_lintegral_fiber_sum (C : BoundaryClosedFlags X 1) (g : X → ℝ≥0∞) :
    C.paired_integrals_eq_diagonal g = ∫⁻ z : ℂ, ∑' x : C.exists_nearby_value_with_bounded_finset (fun _ => z), g x := by
  have h := (volume_preserving_funUnique (Fin 1) ℂ).symm _
  exact (h.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).symm.measurableEmbedding _).symm

theorem fiber_tsum_ae_lt_top (sh : extend_family_off_zero_locus) (hC : C.radial_contraction_condition) (hρ : 0 < ρ) {g : X → ℝ≥0}
    (hg : ContinuousOn g C.Ω) : ∫⁻ z in (polynomial_sublevel_set C.Δ ρ)ᶜ, ∑' x : C.exists_nearby_value_with_bounded_finset (fun _ => z), (g x : ℝ≥0∞) < ⊤ := by
  obtain ⟨c, hc⟩ := constant_zero_locus_estimate sh hC (is_compact_exceptional_region_compl C.Δ ρ)
    (fun z hz => eval_ne_zero_outside_region hρ hz) (NNReal.continuous_coe.comp_continuousOn hg)
  refine lt_of_le_of_lt (setLIntegral_mono' (g := fun _ => (C.finrank_adjoin_le_card_of_galois_labels : ℝ≥0∞) * ENNReal.ofReal c)
    (is_open_exceptional_region C.Δ ρ).measurableSet.compl fun z hz => ?_) ?_
  · obtain ⟨t, ht, τ, -, -, hτ⟩ := exists_local_evaluation_charts sh hC (eval_ne_zero_outside_region hρ hz)
    have hb := hτ _ (mem_ball_self ht)
    rw [sum_eq_sum_of_bijective hb fun x => (g x : ℝ≥0∞)]
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal c) fun i _ => ?_).trans (by simp)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hc z hz _ (hb.mapsTo (mem_univ i))))
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)
      (is_compact_exceptional_region_compl C.Δ ρ).measure_lt_top

theorem meromorphic_chart_fiber_sum (h : C.boundary_chart_condition β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (g : X → ℝ≥0∞) (z : ℂ) :
    (polynomial_sublevel_set C.Δ ρ).indicator (fun z => ∑' x : C.exists_nearby_value_with_bounded_finset (fun _ => z), g x) z =
      ∑ i, ∑' s : ↥(meromorphic_domain (e i) ρ ∩ meromorphic_factor (β i) (e i) ⁻¹' {z}), g (σ i s) := by
  by_cases hz : z ∈ polynomial_sublevel_set C.Δ ρ
  · have hb := meromorphic_fiber_bound h hρ hρr hz
    rw [indicator_of_mem hz, ← (hb.equiv _).tsum_eq fun x => g x,
      ← tsum_fintype (L := SummationFilter.unconditional _), ← ENNReal.tsum_sigma]
    exact (Equiv.subtypeProdEquivSigmaSubtype fun i s => s ∈ meromorphic_domain (e i) ρ ∩ meromorphic_factor (β i) (e i) ⁻¹' {z}).tsum_eq
      fun w => g (σ w.1 w.2)
  · rw [indicator_of_notMem hz]
    refine (Finset.sum_eq_zero fun i _ => ENNReal.tsum_eq_zero.2 fun s => absurd ?_ hz).symm
    rw [← mem_singleton_iff.1 (mem_preimage.1 s.2.2)]
    exact (meromorphic_factor_mem_iff h hρ hρr i (meromorphic_domain_mono _ hρr s.2.1)).2 s.2.1

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.DifferentiableIntegration
