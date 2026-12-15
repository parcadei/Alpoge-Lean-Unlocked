import P.ModelLiftingPrinciples_M50454

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Count_1

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace continuity_of_differentiability

variable {X : Type} [TopologicalSpace X] {n : ℕ}

omit [TopologicalSpace X] in
theorem weighted_integral_mono (U : BoundaryClosedFlags X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.paired_integrals_eq_diagonal g ≤ U.paired_integrals_eq_diagonal g' := by
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x.1 x.2.1

omit [TopologicalSpace X] in
theorem paired_integrals_congr (U : BoundaryClosedFlags X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x = g' x) :
    U.paired_integrals_eq_diagonal g = U.paired_integrals_eq_diagonal g' :=
  le_antisymm (weighted_integral_mono U fun x hx => (h x hx).le) (weighted_integral_mono U fun x hx => (h x hx).ge)

theorem differentiable_point_germ_mul_1 (U : BoundaryClosedFlags X n) {f g : X → ℂ} (hf : U.DifferentiablePointGerm f) (hg : U.DifferentiablePointGerm g) : U.DifferentiablePointGerm (f * g) :=
  fun O σ hσ => by
    show DifferentiableOn ℂ (fun y => f (σ y) * g (σ y)) O
    exact (hf O σ hσ).mul (hg O σ hσ)

def H (U : BoundaryClosedFlags X n) : Submodule ℂ (X → ℂ) where
  carrier := {g | U.DifferentiablePointGerm g ∧ ∀ x ∉ U.Ω, g x = 0}
  add_mem' := fun {f g} hf hg => ⟨fun O σ hσ => by
      show DifferentiableOn ℂ (fun y => f (σ y) + g (σ y)) O
      exact (hf.1 O σ hσ).add (hg.1 O σ hσ),
    fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩
  zero_mem' := ⟨fun O σ _ => by
      show DifferentiableOn ℂ (fun _ => (0 : ℂ)) O
      exact differentiableOn_const 0,
    fun _ _ => rfl⟩
  smul_mem' := fun c f hf => ⟨fun O σ hσ => by
      show DifferentiableOn ℂ (fun y => c • f (σ y)) O
      exact (hf.1 O σ hσ).const_smul c,
    fun x hx => by simp [hf.2 x hx]⟩

theorem mem_pullback_iff_1 {U : BoundaryClosedFlags X n} {g : X → ℂ} : g ∈ H U ↔ U.DifferentiablePointGerm g ∧ ∀ x ∉ U.Ω, g x = 0 := Iff.rfl

theorem exponential_norm_product_coercion (z : ℂ) (t : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp t) = ENNReal.ofReal (‖z‖ ^ 2 * Real.exp t) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end continuity_of_differentiability


theorem continuity_of_differentiability : measure_continuity_of_contraction_and_valuation := by
  classical
  have weighted_integral_mono := @w_arith.PolynomialLinearAlgebra_1.Count_1.continuity_of_differentiability.weighted_integral_mono
  have paired_integrals_congr := @w_arith.PolynomialLinearAlgebra_1.Count_1.continuity_of_differentiability.paired_integrals_congr
  have differentiable_point_germ_mul_1 := @w_arith.PolynomialLinearAlgebra_1.Count_1.continuity_of_differentiability.differentiable_point_germ_mul_1
  have mem_pullback_iff_1 := @w_arith.PolynomialLinearAlgebra_1.Count_1.continuity_of_differentiability.mem_pullback_iff_1
  have exponential_norm_product_coercion := w_arith.PolynomialLinearAlgebra_1.Count_1.continuity_of_differentiability.exponential_norm_product_coercion
  unfold measure_continuity_of_contraction_and_valuation midpoint_dimension_inequality
  intro l sat n X _ U φ B hV hφ hB
  obtain ⟨hs, hconn⟩ := hV
  have hBt : U.IsMeromorphicUnitAtCusp B := Submodule.subset_span hB
  obtain ⟨r, W, h_loc_5916, hW⟩ := hB
  have SL := l.analytic_family_specialization_1 n X U hs
  have signed_level_action_growth_bounds := l.mass n X U hs
  have BoundedIntegralSolution := l.module_condition n X U hs
  have h_loc_5892 := l.germ_control_of_bounded_norm n X U hs
  have hcont : ∀ f, U.DifferentiablePointGerm f → ContinuousOn f U.Ω := SL.2.2.2.2.2.1
  have htc : ∀ ψ, U.IsMeromorphicUnitAtCusp ψ → ContinuousOn ψ U.Ω := fun ψ h => (h_loc_5892.2.2.2.2.2.2.2.2 ψ h).1
  have h_loc_3113 : ∀ c : ℝ, U.IsMeromorphicUnitAtCusp (φ + c • B) := fun c =>
    Submodule.add_mem _ hφ (Submodule.smul_mem _ c hBt)
  have hlo_136 : ∀ ψ, U.IsMeromorphicUnitAtCusp ψ → (Submodule.span ℂ (U.exists_spanning_families_of_power_bound ψ) : Set (X → ℂ)) = U.exists_spanning_families_of_power_bound ψ := by
    intro ψ hψ
    exact signed_level_action_growth_bounds.2.1 (fun x => ENNReal.ofReal (Real.exp (-ψ x)))
      (ENNReal.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (htc ψ hψ).neg))
  have h_le_5096 : ∀ x i, ‖W i x‖ ^ 2 ≤ sq_le_sum_norm_pow_sq W x := by
    intro x i
    simp only [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
    exact Finset.single_le_sum (f := fun j => ‖W j x‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have h_loc_8593 : ∀ x ∈ U.Ω, ∃ i, W i x ≠ 0 := by
    intro x hx
    by_contra hc
    push Not at hc
    have := (hW x hx).1
    simp [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate, hc] at this
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ ψ ψ' : X → ℝ, (∀ x ∈ U.Ω, ψ' x = ψ x + B x) → ∀ x ∈ U.Ω,
      Real.exp (-ψ' x) = Real.exp (-ψ x) / sq_le_sum_norm_pow_sq W x := by
    intro ψ ψ' hψ x hx
    rw [← Real.exp_log (hW x hx).1, ← (hW x hx).2, ← Real.exp_sub, hψ x hx]
    congr 1
    ring
  have h_loc_899 : ∀ (ψ ψ' : X → ℝ) (i : Fin r) (f : X → ℂ), (∀ x ∈ U.Ω, ψ' x = ψ x + B x) →
      f ∈ U.exists_spanning_families_of_power_bound ψ → W i * f ∈ U.exists_spanning_families_of_power_bound ψ' := by
    intro ψ ψ' i f hψ hf
    refine ⟨differentiable_point_germ_mul_1 U (h_loc_5916 i).1 hf.1, fun x hx => by simp [hf.2.1 x hx], ?_⟩
    refine lt_of_le_of_lt (weighted_integral_mono U fun x hx => ?_) hf.2.2
    show ‖(W i * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ' x)) ≤
      ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))
    rw [exponential_norm_product_coercion, exponential_norm_product_coercion]
    apply ENNReal.ofReal_le_ofReal
    have hs := (hW x hx).1
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad ψ ψ' hψ x hx, Pi.mul_apply, norm_mul, mul_pow]
    have h1 := h_le_5096 x i
    have h2 : 0 ≤ ‖f x‖ ^ 2 * Real.exp (-ψ x) := by positivity
    calc ‖W i x‖ ^ 2 * ‖f x‖ ^ 2 * (Real.exp (-ψ x) / sq_le_sum_norm_pow_sq W x)
        = ‖W i x‖ ^ 2 / sq_le_sum_norm_pow_sq W x * (‖f x‖ ^ 2 * Real.exp (-ψ x)) := by ring
      _ ≤ 1 * (‖f x‖ ^ 2 * Real.exp (-ψ x)) := by
          gcongr
          rw [div_le_one hs]
          exact h1
      _ = ‖f x‖ ^ 2 * Real.exp (-ψ x) := one_mul _
  have hsum : ∀ (f : Fin r → X → ℂ) (ψ : X → ℝ), (∀ i, ContinuousOn (f i) U.Ω) →
      ContinuousOn ψ U.Ω →
      U.paired_integrals_eq_diagonal (fun x => ∑ i, ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) =
        ∑ i, U.paired_integrals_eq_diagonal (fun x => ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) := by
    intro f ψ hf hψ
    let _ : MeasurableSpace U.Ω := borel U.Ω
    have _ : BorelSpace U.Ω := ⟨rfl⟩
    obtain ⟨μ, -, -, hμ⟩ := signed_level_action_growth_bounds.1.2.2.2
    have hm : ∀ i, Measurable (U.Ω.domRestrict fun x =>
        ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) := by
      intro i
      have h1 : Measurable (U.Ω.domRestrict (f i)) := (hf i).domRestrict.measurable
      have h2 : Measurable (U.Ω.domRestrict ψ) := hψ.domRestrict.measurable
      exact (h1.enorm.pow_const 2).mul
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp h2.neg))
    have hms : Measurable (U.Ω.domRestrict fun x =>
        ∑ i, ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) :=
      Finset.measurable_sum _ fun i _ => hm i
    rw [(hμ _ hms).2]
    simp_rw [fun i => (hμ _ (hm i)).2]
    exact lintegral_finsetSum _ fun i _ => hm i
  obtain ⟨x0, hx0⟩ := hconn.nonempty
  obtain ⟨j, hj⟩ := h_loc_8593 x0 hx0
  have local_valuation_transfer_of_variable_family : ∀ f : X → ℂ, ContinuousOn f U.Ω → (∀ x ∈ U.Ω, W j x * f x = 0) →
      ∀ x ∈ U.Ω, f x = 0 := by
    intro f hf h0 x hx
    have nonvanishing_on_closed_ball_of_frequently := (SL.2.2.2.2.2.2.1 hconn.isPreconnected (W j) (h_loc_5916 j).1 ⟨x0, hx0, hj⟩).1
    exact Set.EqOn.of_subset_closure (f := f) (g := fun _ => (0 : ℂ)) (s := {x ∈ U.Ω | W j x ≠ 0})
      (fun y hy => (mul_eq_zero.1 (h0 y hy.1)).resolve_left hy.2) hf continuousOn_const
      (fun y hy => hy.1) nonvanishing_on_closed_ball_of_frequently hx
  have hinj : ∀ ψ (y : X → ℂ), y ∈ U.exists_spanning_families_of_power_bound ψ → W j * y = 0 → y = 0 := by
    intro ψ y hy h0
    funext x
    by_cases hx : x ∈ U.Ω
    · exact local_valuation_transfer_of_variable_family y (hcont y hy.1) (fun z _ => congrFun h0 z) x hx
    · exact hy.2.1 x hx
  have h_exists_135 : ∀ ψ ψ' : X → ℝ, U.IsMeromorphicUnitAtCusp ψ' → (∀ x ∈ U.Ω, ψ' x = ψ x + B x) →
      ∀ g ∈ w_arith.PolynomialLinearAlgebra_1.Count_1.continuity_of_differentiability.H U,
      (∀ i, ∃ h ∈ U.exists_spanning_families_of_power_bound ψ', W j * h = W i * g) → ∃ u ∈ U.exists_spanning_families_of_power_bound ψ, W j * u = g := by
    intro ψ ψ' hψ' hψ g hg hex
    choose h hh h_loc_13085 using hex
    have h_loc_17032 : ∀ i, ContinuousOn (W i) U.Ω := fun i => hcont _ (h_loc_5916 i).1
    have hch : ∀ i, ContinuousOn (h i) U.Ω := fun i => hcont _ (hh i).1
    have hcomm : ∀ i k, ∀ x ∈ U.Ω, W k x * h i x = W i x * h k x := by
      intro i k
      have := local_valuation_transfer_of_variable_family (fun x => W k x * h i x - W i x * h k x)
        (((h_loc_17032 k).mul (hch i)).sub ((h_loc_17032 i).mul (hch k))) (fun x hx => by
          have e1 := congrFun (h_loc_13085 i) x
          have e2 := congrFun (h_loc_13085 k) x
          simp only [Pi.mul_apply] at e1 e2
          linear_combination (W k x) * e1 - (W i x) * e2)
      intro x hx
      exact sub_eq_zero.1 (this x hx)
    let u : X → ℂ := fun x =>
      if x ∈ U.Ω then (∑ i, (starRingEnd ℂ) (W i x) * h i x) / ((sq_le_sum_norm_pow_sq W x : ℝ) : ℂ) else 0
    have h_loc_18684 : ∀ i, ∀ x ∈ U.Ω, u x * W i x = h i x := by
      intro i x hx
      have hs : ((sq_le_sum_norm_pow_sq W x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hW x hx).1.ne'
      have hsq : ((sq_le_sum_norm_pow_sq W x : ℝ) : ℂ) = ∑ k, (starRingEnd ℂ) (W k x) * W k x := by
        simp only [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate, Complex.conj_mul']
        push_cast
        rfl
      simp only [u, hx, ite_true]
      rw [div_mul_eq_mul_div, div_eq_iff hs, Finset.sum_mul, hsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      linear_combination (-(starRingEnd ℂ) (W k x)) * hcomm i k x hx
    have hbu : W j * u = g := by
      funext x
      by_cases hx : x ∈ U.Ω
      · obtain ⟨i, hi⟩ := h_loc_8593 x hx
        have e := congrFun (h_loc_13085 i) x
        simp only [Pi.mul_apply] at e ⊢
        apply mul_left_cancel₀ hi
        rw [← e, ← h_loc_18684 i x hx]
        ring
      · simp [u, hx, (mem_pullback_iff_1.1 hg).2 x hx]
    have h_loc_23680 : U.DifferentiablePointGerm u := by
      intro O σ hσ ξ hξ
      have hO := hσ.1.mem_nhds hξ
      obtain ⟨i, hi⟩ := h_loc_8593 (σ ξ) (hσ.2.2 ξ hξ).1
      have h_loc_999 := ((h_loc_5916 i).1 O σ hσ).differentiableAt hO
      have h_le_545 := ((hh i).1 O σ hσ).differentiableAt hO
      have exi_115 : ∀ᶠ ζ in 𝓝 ξ, (u ∘ σ) ζ = h i (σ ζ) * (W i (σ ζ))⁻¹ := by
        filter_upwards [hO, h_loc_999.continuousAt.eventually_ne hi] with ζ hζ eva_108
        have hne' : W i (σ ζ) ≠ 0 := eva_108
        show u (σ ζ) = h i (σ ζ) * (W i (σ ζ))⁻¹
        rw [← div_eq_mul_inv, eq_div_iff hne', h_loc_18684 i _ (hσ.2.2 ζ hζ).1]
      exact ((h_le_545.mul (h_loc_999.inv hi)).congr_of_eventuallyEq exi_115).differentiableWithinAt
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x ∈ U.Ω, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)) =
        ∑ i, ‖h i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ' x)) := by
      intro x hx
      simp only [exponential_norm_product_coercion]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
      congr 1
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad ψ ψ' hψ x hx]
      have hs := (hW x hx).1
      have e : ∑ i, ‖h i x‖ ^ 2 = ‖u x‖ ^ 2 * sq_le_sum_norm_pow_sq W x := by
        simp only [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← h_loc_18684 i x hx, norm_mul, mul_pow]
      rw [← Finset.sum_mul, e]
      field_simp
    refine ⟨u, ⟨h_loc_23680, fun x hx => by simp [u, hx], ?_⟩, hbu⟩
    exact ((paired_integrals_congr U exists_ad_nilpotent_eigenvector_of_row_pairings).trans (hsum h ψ' hch (htc ψ' hψ'))).trans_lt
      (ENNReal.sum_lt_top.2 fun i _ => (hh i).2.2)
  obtain ⟨E, h_loc_18443⟩ : ∃ E : ℕ → Submodule ℂ (X → ℂ), ∀ m, E m = LinearMap.range
      (LinearMap.mulLeft ℂ (W j) ∘ₗ (Submodule.span ℂ (U.exists_spanning_families_of_power_bound (φ + ((m : ℝ) - 1) • B))).subtype) :=
    ⟨_, fun _ => rfl⟩
  have h_mem_1426 : ∀ m x, x ∈ E m ↔ ∃ y ∈ U.exists_spanning_families_of_power_bound (φ + ((m : ℝ) - 1) • B), W j * y = x := by
    intro m x
    rw [h_loc_18443, LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y.1, ?_, rfl⟩
      have := y.2
      rwa [← SetLike.mem_coe, hlo_136 _ (h_loc_3113 _)] at this
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, Submodule.subset_span hy⟩, rfl⟩
  obtain ⟨P, e, hP, -, h_loc_2631⟩ := sat (X → ℂ) (Fin r) W (w_arith.PolynomialLinearAlgebra_1.Count_1.continuity_of_differentiability.H U)
    (Submodule.span ℂ (U.exists_spanning_families_of_power_bound φ)) E
    (fun i g hg => mem_pullback_iff_1.2 ⟨differentiable_point_germ_mul_1 U (h_loc_5916 i).1 (mem_pullback_iff_1.1 hg).1,
      fun x hx => by simp [(mem_pullback_iff_1.1 hg).2 x hx]⟩)
    (by
      intro m i g hg
      rw [h_mem_1426] at hg ⊢
      obtain ⟨y, hy, rfl⟩ := hg
      refine ⟨W i * y, h_loc_899 _ _ i y (fun x _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring) hy, by ring⟩)
    (by
      intro m g hg h_le_8422
      rw [h_mem_1426]
      exact h_exists_135 _ (φ + (((m + 1 : ℕ) : ℝ) - 1) • B) (h_loc_3113 _)
        (fun x _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring) g hg
        (fun i => (h_mem_1426 _ _).1 (h_le_8422 i)))
    (Submodule.span_le.2 fun f hf => mem_pullback_iff_1.2 ⟨hf.1, hf.2.1⟩)
    (Module.Finite.iff_fg.1 (BoundedIntegralSolution.2 φ hφ).1)
  obtain ⟨w, hw⟩ : ∃ w : Fin r → ℂ, MvPolynomial.eval w P ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hP (MvPolynomial.funext fun x => by simp [hc x])
  have exists_det_difference_representation := h_loc_2631 w hw
  have hw1 : φ + (((1 : ℕ) : ℝ) - 1) • B = φ := by simp
  have hw0 : φ + (((0 : ℕ) : ℝ) - 1) • B = φ - B := by
    rw [Nat.cast_zero, zero_sub, neg_one_smul, ← sub_eq_add_neg]
  have h_loc_1837 : FiniteDimensional ℂ (Submodule.span ℂ (U.exists_spanning_families_of_power_bound φ)) := (BoundedIntegralSolution.2 φ hφ).1
  have h_finite_23 : FiniteDimensional ℂ (Submodule.span ℂ (U.exists_spanning_families_of_power_bound (φ + B))) :=
    (BoundedIntegralSolution.2 _ (Submodule.add_mem _ hφ hBt)).1
  have h_finite_59 : FiniteDimensional ℂ (Submodule.span ℂ (U.exists_spanning_families_of_power_bound (φ + (((0 : ℕ) : ℝ) - 1) • B))) :=
    (BoundedIntegralSolution.2 _ (h_loc_3113 _)).1
  have h_finite_36 : FiniteDimensional ℂ (E 0) := by
    rw [h_loc_18443 0]; infer_instance
  let b' : X → ℂ := ∑ i, w i • W i
  have h_mem_1548 : ∀ v ∈ Submodule.span ℂ (U.exists_spanning_families_of_power_bound φ), b' * v ∈ Submodule.span ℂ (U.exists_spanning_families_of_power_bound (φ + B)) := by
    intro v wed_100
    rw [← SetLike.mem_coe, hlo_136 _ hφ] at wed_100
    simp only [b', Finset.sum_mul, smul_mul_assoc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (h_loc_899 φ (φ + B) i v (fun x _ => rfl) wed_100))
  let V := Submodule.span ℂ (U.exists_spanning_families_of_power_bound φ)
  let Y := Submodule.span ℂ (U.exists_spanning_families_of_power_bound (φ + B))
  let T : V →ₗ[ℂ] (X → ℂ) ⧸ E 1 := (E 1).mkQ ∘ₗ LinearMap.mulLeft ℂ b' ∘ₗ V.subtype
  let ranked_value_intermediate_field_condition : Y →ₗ[ℂ] (X → ℂ) ⧸ E 1 := (E 1).mkQ ∘ₗ Y.subtype
  have shifted_commutator_sandwich_eq_zero := LinearMap.finrank_range_add_finrank_ker T
  have mul_106 := LinearMap.finrank_range_add_finrank_ker ranked_value_intermediate_field_condition
  have hTY : LinearMap.range T ≤ LinearMap.range ranked_value_intermediate_field_condition := by
    intro z hz
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hz
    exact LinearMap.mem_range.2 ⟨⟨b' * v, h_mem_1548 v.1 v.2⟩, rfl⟩
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : Module.finrank ℂ (LinearMap.range T) ≤ Module.finrank ℂ (LinearMap.range ranked_value_intermediate_field_condition) :=
    LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion hTY)
      (Submodule.inclusion_injective hTY)
  have h_loc_15187 : ∀ v : LinearMap.ker T, ((v : V) : X → ℂ) ∈ E 0 := by
    intro v
    have wed_100 : (Submodule.Quotient.mk (b' * ((v : V) : X → ℂ)) : (X → ℂ) ⧸ E 1) = 0 :=
      LinearMap.mem_ker.1 v.2
    exact exists_det_difference_representation _ (v : V).2 ((Submodule.Quotient.mk_eq_zero _).1 wed_100)
  let eventually_eq_of_equal_invariants : LinearMap.ker T →ₗ[ℂ] E 0 :=
    LinearMap.codRestrict (E 0) (V.subtype ∘ₗ (LinearMap.ker T).subtype) h_loc_15187
  have scaled_product_le_scaled_sq : Module.finrank ℂ (LinearMap.ker T) ≤ Module.finrank ℂ (E 0) :=
    LinearMap.finrank_le_finrank_of_injective (f := eventually_eq_of_equal_invariants) (by
      intro a a' h
      have := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext this))
  have connected_invariant_open_comparison : Module.finrank ℂ (E 0) ≤ Module.finrank ℂ (Submodule.span ℂ (U.exists_spanning_families_of_power_bound (φ - B))) := by
    rw [h_loc_18443 0]
    refine (LinearMap.finrank_range_le _).trans (le_of_eq ?_)
    rw [hw0]
  have h_mem_2129 : ∀ e ∈ E 1, e ∈ Y := by
    intro e he
    obtain ⟨y, hy, rfl⟩ := (h_mem_1426 1 e).1 he
    rw [hw1] at hy
    exact Submodule.subset_span (h_loc_899 φ (φ + B) j y (fun x _ => rfl) hy)
  let derivation_coordinate_eq_sum : E 1 →ₗ[ℂ] LinearMap.ker ranked_value_intermediate_field_condition :=
    LinearMap.codRestrict (LinearMap.ker ranked_value_intermediate_field_condition)
      (LinearMap.codRestrict Y (E 1).subtype (fun e => h_mem_2129 e.1 e.2))
      (fun e => by
        rw [LinearMap.mem_ker]
        exact (Submodule.Quotient.mk_eq_zero _).2 e.2)
  have card_orthogonal_set_le : Module.finrank ℂ (E 1) ≤ Module.finrank ℂ (LinearMap.ker ranked_value_intermediate_field_condition) :=
    LinearMap.finrank_le_finrank_of_injective (f := derivation_coordinate_eq_sum) (by
      intro a a' h
      apply Subtype.ext
      have := congrArg (fun z : LinearMap.ker ranked_value_intermediate_field_condition => ((z : Y) : X → ℂ)) h
      exact this)
  have differential_generating_system_seven : Module.finrank ℂ (E 1) = Module.finrank ℂ V := by
    rw [h_loc_18443 1, LinearMap.finrank_range_of_inj]
    · rw [hw1]
    · intro a a' h
      have hm : ((a - a' : _) : X → ℂ) ∈ U.exists_spanning_families_of_power_bound (φ + (((1 : ℕ) : ℝ) - 1) • B) := by
        have := (a - a').2
        rwa [← SetLike.mem_coe, hlo_136 _ (h_loc_3113 _)] at this
      have h' : W j * ((a - a' : _) : X → ℂ) = 0 := by
        rw [Submodule.coe_sub, mul_sub]
        exact sub_eq_zero.2 h
      exact sub_eq_zero.1 (Subtype.ext (hinj _ _ hm h'))
  show 2 * Module.finrank ℂ V ≤
    Module.finrank ℂ Y + Module.finrank ℂ (Submodule.span ℂ (U.exists_spanning_families_of_power_bound (φ - B)))
  omega

end w_arith.PolynomialLinearAlgebra_1.Count_1
