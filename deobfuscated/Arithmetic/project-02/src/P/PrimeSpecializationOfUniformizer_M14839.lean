import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace auxiliary_reduction_condition_holds

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate ContDiff
open Hyperbolic_1 (Space_1 exists_real_invertible_intertwiner directional_derivative drop_nonpos_of_zero_direction)

variable {n : ℕ}

theorem trace_pair_decomposition (v a a' : Space_1 n) : exi_114 v (a + a') = exi_114 v a + exi_114 v a' := by
  simp [exi_114, mul_add, Finset.sum_add_distrib]

theorem trace_nsmul (v a : Space_1 n) (c : ℂ) : exi_114 v (c • a) = conj c * exi_114 v a := by
  simp only [exi_114, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem trace_bound_zero (v : Space_1 n) : exi_114 v 0 = 0 := by simp [exi_114]

theorem pairing_smul_basis (v : Space_1 n) (c : ℂ) (j : Fin n) : exi_114 v (c • drop_nonpos_of_zero_direction j) = v j * conj c := by
  rw [trace_nsmul]
  simp [exi_114, drop_nonpos_of_zero_direction, Pi.single_apply, mul_comm]

theorem intertwiner_congr_1 {f g : Space_1 n → ℂ} {y : Space_1 n} (h : f =ᶠ[𝓝 y] g) (z : Space_1 n) :
    exists_real_invertible_intertwiner f y z = exists_real_invertible_intertwiner g y z := by
  simp only [Hyperbolic_1.exists_real_invertible_intertwiner, h.fderiv_eq]

theorem differential_eq_zero_of_eventually_zero (f : Space_1 n → Space_1 n) (y : Space_1 n) (h : f =ᶠ[𝓝 y] 0) :
    transformed_coordinate_value f y = 0 := by
  unfold transformed_coordinate_value
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk : (fun z => f z k) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := h.mono fun z hz => by simp [hz]
  rw [intertwiner_congr_1 hk]
  simp [Hyperbolic_1.exists_real_invertible_intertwiner]

theorem coordinate_derivative_eq_conj_directional (F : DirectionalDerivativeIdentities) (f : Space_1 n → Space_1 n) (θ : Space_1 n → ℂ) (j : Fin n)
    (y : Space_1 n) (h : f =ᶠ[𝓝 y] fun z => conj (θ z) • drop_nonpos_of_zero_direction j) :
    transformed_coordinate_value f y = conj (directional_derivative θ y (drop_nonpos_of_zero_direction j)) := by
  unfold transformed_coordinate_value
  rw [Finset.sum_eq_single j]
  · have hj : (fun z => f z j) =ᶠ[𝓝 y] fun z => conj (θ z) :=
      h.mono fun z hz => by simp [hz, drop_nonpos_of_zero_direction]
    rw [intertwiner_congr_1 hj]
    exact (F.star n θ y (drop_nonpos_of_zero_direction j)).1
  · intro k _ hk
    have hk' : (fun z => f z k) =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
      h.mono fun z hz => by simp [hz, drop_nonpos_of_zero_direction, hk]
    rw [intertwiner_congr_1 hk']
    simp [Hyperbolic_1.exists_real_invertible_intertwiner]
  · simp

end auxiliary_reduction_condition_holds

namespace auxiliary_reduction_condition_holds

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate ContDiff
open Hyperbolic_1 (Space_1 exists_real_invertible_intertwiner directional_derivative drop_nonpos_of_zero_direction)

theorem prime_specialization_of_uniformizer : auxiliary_reduction_condition := by
  intro arithmetic_analytic_parametrization_base_change finsupp_of_data n Y _ _ C w v M hC hw h_loc_10126 wed_100 hM hest
  have G : C.LocalSectionAxioms := arithmetic_analytic_parametrization_base_change.germ n Y C hC
  have entrywise_finite_place_sum : C.FiberCountingMeasure := arithmetic_analytic_parametrization_base_change.mass n Y C hC
  have OrthogonalTripotentDecomposition : C.DifferentialExactness := arithmetic_analytic_parametrization_base_change.form n Y C hC
  have constraint_indicator_product : DirectionalDerivativeIdentities := arithmetic_analytic_parametrization_base_change.first
  have := hC.borel
  have hvc : ContinuousOn v C.prime_quotient_substitution_relations := (G.smooth (Space_1 n) v wed_100).1
  have hsq : ContinuousOn (fun x => ((Real.sqrt (w x) : ℝ) : ℂ)) C.prime_quotient_substitution_relations :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn hw)
  let S : Submodule ℂ (Y → Space_1 n) :=
    { carrier := {a | C.Smooth_1 a ∧ ∃ K, C.compact_chart_condition K a}
      add_mem' := by
        rintro a a' ⟨ha, K, hK⟩ ⟨ha', K', hK'⟩
        refine ⟨(OrthogonalTripotentDecomposition.linear a a' 1 ha ha').1, K ∪ K', hK.1.union hK'.1,
          union_subset hK.2.1 hK'.2.1, fun x hx hxK => ?_⟩
        simp only [mem_union, not_or] at hxK
        simp [hK.2.2 x hx hxK.1, hK'.2.2 x hx hxK.2]
      zero_mem' := by
        refine ⟨fun x _ => ?_, ∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩
        show ContDiffAt ℝ ∞ (fun _ => (0 : Space_1 n)) _
        exact contDiffAt_const
      smul_mem' := by
        rintro c a ⟨ha, K, hK⟩
        refine ⟨(OrthogonalTripotentDecomposition.linear a a c ha ha).2.1, K, hK.1, hK.2.1, fun x hx hxK => ?_⟩
        simp [hK.2.2 x hx hxK] }
  have h_loc_2313 : ∀ a : S, C.Smooth_1 (a : Y → Space_1 n) ∧ ∃ K, C.compact_chart_condition K (a : Y → Space_1 n) :=
    fun a => a.2
  have h_loc_7251 : ∀ a : S, Integrable (fun x => exi_114 (v x) ((a : Y → Space_1 n) x)) C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := h_loc_2313 a
    have hac : ContinuousOn (a : Y → Space_1 n) C.prime_quotient_substitution_relations := (G.smooth (Space_1 n) _ ha).1
    have hc : ContinuousOn (fun x => exi_114 (v x) ((a : Y → Space_1 n) x)) C.prime_quotient_substitution_relations := by
      unfold exi_114
      refine continuousOn_finsetSum _ fun j _ => ?_
      exact ((continuous_apply j).comp_continuousOn hvc).mul
        (Complex.continuous_conj.comp_continuousOn ((continuous_apply j).comp_continuousOn hac))
    have h_loc_3012 : C.compact_chart_condition K (fun x => exi_114 (v x) ((a : Y → Space_1 n) x)) :=
      ⟨hK.1, hK.2.1, fun x hx hxK => by simp [hK.2.2 x hx hxK, trace_bound_zero]⟩
    exact memLp_one_iff_integrable.1 ((entrywise_finite_place_sum.cont ℂ _ hc).2.1 K 1 h_loc_3012)
  let D : S → Y → ℂ := fun a x => C.exists_monic_division_degree_bound (a : Y → Space_1 n) x * ((Real.sqrt (w x) : ℝ) : ℂ)
  have hD : ∀ a, MemLp (D a) 2 C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := h_loc_2313 a
    obtain ⟨hs, -, h_le_8713⟩ := OrthogonalTripotentDecomposition.exists_monic_division_degree_bound _ ha
    have hc : ContinuousOn (D a) C.prime_quotient_substitution_relations := (G.smooth ℂ _ hs).1.mul hsq
    have h_loc_3012 : C.compact_chart_condition K (D a) :=
      ⟨hK.1, hK.2.1, fun x hx hxK => by simp [D, (h_le_8713 K hK).2.2 x hx hxK]⟩
    exact (entrywise_finite_place_sum.cont ℂ _ hc).2.1 K 2 h_loc_3012
  have log_height_add_le_of_finrank_le : ∀ a a' : S, D (a + a') =ᵐ[C.μ] D a + D a' := by
    intro a a'
    filter_upwards [entrywise_finite_place_sum.ae_mem_relations] with x hx
    simp only [D, Submodule.coe_add, Pi.add_apply]
    rw [((OrthogonalTripotentDecomposition.linear _ _ 1 (h_loc_2313 a).1 (h_loc_2313 a').1).2.2 x hx).1]
    ring
  have aeval_smul_of_homogeneous_2 : ∀ (c : ℂ) (a : S), D (c • a) =ᵐ[C.μ] c • D a := by
    intro c a
    filter_upwards [entrywise_finite_place_sum.ae_mem_relations] with x hx
    simp only [D, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [((OrthogonalTripotentDecomposition.linear _ _ c (h_loc_2313 a).1 (h_loc_2313 a).1).2.2 x hx).2]
    ring
  let Λ : S →ₗ[ℂ] ℂ :=
    { toFun := fun a => conj (∫ x, exi_114 (v x) ((a : Y → Space_1 n) x) ∂C.μ)
      map_add' := fun a a' => by
        simp only [Submodule.coe_add, Pi.add_apply, trace_pair_decomposition]
        rw [integral_add (h_loc_7251 a) (h_loc_7251 a'), map_add]
      map_smul' := fun c a => by
        simp only [Submodule.coe_smul, Pi.smul_apply, trace_nsmul, RingHom.id_apply, smul_eq_mul]
        rw [integral_const_mul, map_mul, Complex.conj_conj] }
  have hbound : ∀ a, ‖Λ a‖ ^ 2 ≤ M * ∫ x, ‖D a x‖ ^ 2 ∂C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := h_loc_2313 a
    have h1 := hest _ K ha hK
    have h2 : ∫ x, ‖C.exists_monic_division_degree_bound (a : Y → Space_1 n) x‖ ^ 2 * w x ∂C.μ = ∫ x, ‖D a x‖ ^ 2 ∂C.μ := by
      refine integral_congr_ae ?_
      filter_upwards [entrywise_finite_place_sum.ae_mem_relations] with x hx
      simp only [D, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (h_loc_10126 x hx).le]
    rw [← h2]
    simpa [Λ] using h1
  obtain ⟨h, h_loc_110, h_le_2099, hΛ⟩ := finsupp_of_data Y S C.μ D Λ M hM hD log_height_add_le_of_finrank_le aeval_smul_of_homogeneous_2 hbound
  have hum :
      AEStronglyMeasurable (fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))) C.μ :=
    ((Complex.continuous_conj.comp_aestronglyMeasurable h_loc_110.aestronglyMeasurable).mul
      (entrywise_finite_place_sum.cont ℂ _ hsq).1).neg
  refine ⟨fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ)), ?_, ?_⟩
  · have hint : Integrable (fun x => ‖h x‖ ^ 2) C.μ := h_loc_110.norm.integrable_sq
    calc ∫⁻ x, ENNReal.ofReal (‖-(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))‖ ^ 2 / w x) ∂C.μ
        = ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ 2) ∂C.μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [entrywise_finite_place_sum.ae_mem_relations] with x hx
          have hx0 := h_loc_10126 x hx
          congr 1
          rw [norm_neg, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow,
            sq_abs, Real.sq_sqrt hx0.le]
          field_simp
      _ = ENNReal.ofReal (∫ x, ‖h x‖ ^ 2 ∂C.μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun x => sq_nonneg ‖h x‖)).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal h_le_2099
  intro O σ hσ
  have h_mem_495 : MeasurableSet O := hσ.1.measurableSet
  have h_loc_2541 : IsOpen (σ '' O) := (G.analytic_family_specialization_1 O σ hσ).1
  refine ⟨?_, fun θ hθ j => ?_⟩
  · intro ξ hξ
    obtain ⟨r, hr, h_mem_2136⟩ := Metric.isOpen_iff.1 hσ.1 ξ hξ
    have h_loc_21923 : ball ξ (r / 2) ⊆ O := (ball_subset_ball (by linarith)).trans h_mem_2136
    have h_loc_17293 : closure (ball ξ (r / 2)) ⊆ C.base :=
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))).trans
        (h_mem_2136.trans hσ.2.1)
    have hBc : IsCompact (closure (ball ξ (r / 2))) := isBounded_ball.isCompact_closure
    have h_ne_zero_707 : C.evaluation_chart_condition (ball ξ (r / 2)) σ :=
      ⟨isOpen_ball, h_loc_21923.trans hσ.2.1, hσ.2.2.1.mono h_loc_21923, fun z hz => hσ.2.2.2 z (h_loc_21923 hz)⟩
    obtain ⟨b, hb⟩ := ((entrywise_finite_place_sum.cont ℂ _ hsq).2.2 _ isOpen_ball hBc h_loc_17293).1
    have projection_intertwines_matrix : MeasurableSet (C.p ⁻¹' ball ξ (r / 2)) :=
      (isOpen_ball.preimage hC.cont).measurableSet
    have hu : MemLp (fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))) 2
        (C.μ.restrict (C.p ⁻¹' ball ξ (r / 2))) := by
      refine MemLp.of_le_mul (c := b) (h_loc_110.restrict _) hum.restrict ?_
      filter_upwards [ae_restrict_mem projection_intertwines_matrix] with x hx
      rw [norm_neg, norm_mul, Complex.norm_conj, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
    have hsub : σ '' ball ξ (r / 2) ⊆ C.p ⁻¹' ball ξ (r / 2) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_preimage, hσ.2.2.2 z (h_loc_21923 hz)]
      exact hz
    have hu' := ((entrywise_finite_place_sum.analytic_family_specialization_1 ℂ _ σ _ h_ne_zero_707).2 2).1 (hu.mono_measure (Measure.restrict_mono hsub le_rfl))
    have : IsFiniteMeasure (volume.restrict (ball ξ (r / 2))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact ⟨ball ξ (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ξ (by linarith)),
      hu'.integrable one_le_two⟩
  · obtain ⟨hθs, h_cont_15, h_mem_1882⟩ := hθ
    let θ' : Space_1 n → Space_1 n := fun z => conj (θ z) • drop_nonpos_of_zero_direction j
    have h_loc_18999 : ContDiff ℝ ∞ θ' := (Complex.conjCLE.contDiff.comp hθs).smul contDiff_const
    have hsupp : Function.support θ' ⊆ Function.support θ := fun z hz h0 => hz (by simp [θ', h0])
    obtain ⟨h_le_2263, h_arg_14663, h_arg_12963⟩ :=
      G.lift (Space_1 n) O σ θ' hσ h_loc_18999 (h_cont_15.mono hsupp) ((closure_mono hsupp).trans h_mem_1882)
    have hmem : C.lift O σ θ' ∈ S := ⟨h_le_2263, tsupport θ', h_arg_14663⟩
    have hpa : ∀ x, exi_114 (v x) (C.lift O σ θ' x) =
        (σ '' O).indicator (fun x => v x j * θ (C.p x)) x := by
      intro x
      by_cases hx : x ∈ σ '' O
      · simp [AuxiliaryPolynomialBounds.lift, hx, θ', pairing_smul_basis]
      · simp [AuxiliaryPolynomialBounds.lift, hx, trace_bound_zero]
    have hL : ∫ x, exi_114 (v x) (C.lift O σ θ' x) ∂C.μ = ∫ ξ in O, v (σ ξ) j * θ ξ := by
      rw [integral_congr_ae (ae_of_all _ hpa), integral_indicator h_loc_2541.measurableSet,
        (entrywise_finite_place_sum.analytic_family_specialization_1 ℂ O σ _ hσ).1]
      exact setIntegral_congr_fun h_mem_495 fun ξ hξ => by simp [hσ.2.2.2 ξ hξ]
    have hR : ∫ x, h x * D ⟨C.lift O σ θ', hmem⟩ x ∂C.μ =
        ∫ ξ in O, h (σ ξ) * (conj (directional_derivative θ ξ (drop_nonpos_of_zero_direction j)) * ((Real.sqrt (w (σ ξ)) : ℝ) : ℂ)) := by
      have hae : (fun x => h x * D ⟨C.lift O σ θ', hmem⟩ x) =ᵐ[C.μ] (σ '' O).indicator
          (fun x => h x * (conj (directional_derivative θ (C.p x) (drop_nonpos_of_zero_direction j)) * ((Real.sqrt (w x) : ℝ) : ℂ))) := by
        filter_upwards [entrywise_finite_place_sum.ae_mem_relations] with x hx
        by_cases h_loc_13692 : x ∈ σ '' O
        · rw [indicator_of_mem h_loc_13692]
          simp only [D, AuxiliaryPolynomialBounds.exists_monic_division_degree_bound]
          rw [coordinate_derivative_eq_conj_directional constraint_indicator_product _ θ j _ ((h_arg_12963 x hx).1 h_loc_13692)]
        · rw [indicator_of_notMem h_loc_13692]
          simp only [D, AuxiliaryPolynomialBounds.exists_monic_division_degree_bound]
          rw [differential_eq_zero_of_eventually_zero _ _ ((h_arg_12963 x hx).2 h_loc_13692)]
          ring
      rw [integral_congr_ae hae, integral_indicator h_loc_2541.measurableSet, (entrywise_finite_place_sum.analytic_family_specialization_1 ℂ O σ _ hσ).1]
      exact setIntegral_congr_fun h_mem_495 fun ξ hξ => by simp only [hσ.2.2.2 ξ hξ]
    have h_analytic_22 := hΛ ⟨C.lift O σ θ', hmem⟩
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk] at h_analytic_22
    rw [hL, hR] at h_analytic_22
    have hc := congrArg conj h_analytic_22
    rw [Complex.conj_conj, ← integral_conj] at hc
    simp only [Function.comp_apply]
    rw [hc, ← integral_neg]
    congr 1
    funext ξ
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring

end auxiliary_reduction_condition_holds

theorem auxiliary_reduction_condition_holds : auxiliary_reduction_condition := by
  exact auxiliary_reduction_condition_holds.prime_specialization_of_uniformizer

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
