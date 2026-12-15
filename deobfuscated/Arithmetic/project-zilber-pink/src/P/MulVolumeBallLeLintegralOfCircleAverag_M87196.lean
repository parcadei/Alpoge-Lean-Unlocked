import P.ExistsUniformResidueBound_M07294

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.filtration_degree_additivity
open Metric Filter Topology Set MeasureTheory

theorem specialize_at_vanishing_parameter {α ι : Type} [MeasurableSpace α] [Fintype ι] {μ : Measure α} {F : (ι → ℂ) → α → ℂ} {v : ι → ℂ} {r : ℝ} {b : α → ℝ}
    (hr : 0 < r) (m : ∀ x ∈ ball v r, AEStronglyMeasurable (F x) μ) (hb : Integrable b μ)
    (h : ∀ᵐ a ∂μ, DifferentiableOn ℂ (F · a) (ball v r) ∧ ∀ x ∈ ball v r, ‖F x a‖ ≤ b a) :
    DifferentiableAt ℂ (fun x => ∫ a, F x a ∂μ) v := by
  classical
  have v0 := mem_ball_self (x := v) hr
  obtain ⟨F', d⟩ : ∃ F' : α → (ι → ℂ) →L[ℂ] ℂ, ∀ᵐ a ∂μ, HasFDerivAt (F · a) (F' a) v :=
    ⟨_, h.mono fun a ha => (ha.1.differentiableAt (ball_mem_nhds v hr)).hasFDerivAt⟩
  obtain ⟨c, c1, c2⟩ : ∃ c : ℕ → ℂ, (∀ n, ‖c n‖⁻¹ < r) ∧ Tendsto (fun n => ‖c n‖) atTop atTop := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨fun n => (n + (N + 1) : ℕ), fun n => lt_of_le_of_lt ?_ hN, ?_⟩ <;> simp only [Complex.norm_natCast]
    · rw [one_div]; push_cast; exact inv_anti₀ (by positivity) (le_add_of_nonneg_left n.cast_nonneg)
    · exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat _)
  have m' : ∀ i, AEStronglyMeasurable (fun a => F' a (Pi.single i 1)) μ := fun i =>
    aestronglyMeasurable_of_tendsto_ae atTop (f := fun n a => c n • (F (v + (c n)⁻¹ • Pi.single i 1) a - F v a))
      (fun n => ((m _ (by simpa [norm_smul, Pi.norm_single] using c1 n)).sub (m v v0)).const_smul (c n))
      (d.mono fun a ha => (ha.lim (Pi.single i 1) c2 :))
  have l : ∀ᵐ a ∂μ, ∀ x ∈ ball v r, ‖F x a - F v a‖ ≤ 2 * b a / r * ‖x - v‖ := h.mono fun a ha x hx => (ope_100 ha.1 ha.2 hx :)
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip' (ball_mem_nhds v hr) m (hb.mono' (m v v0) (h.mono fun a ha => ha.2 v v0))
    ?_ l ((hb.const_mul 2).div_const r) d).2.differentiableAt
  refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => (m' i).smul_const
    (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)).congr (Eventually.of_forall fun a => ?_)
  refine ContinuousLinearMap.ext fun x => ?_
  nth_rw 2 [pi_eq_sum_univ' x]
  simp [mul_comm]

namespace GermExpressionBound
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} {S : GermExpressionBound G X e d}
  {j : G → X → ℂ} {w : X → ℝ} [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant]

theorem mul_volume_ball_le_lintegral_of_circle_average (isa_101 : Continuous fun g : G => S.A (g • S.y)) {ω : G → ℝ} (hω : Integrable ω μ)
    (eventually_exists_algebraic_model : ∀ l : ℂ, ‖l‖ = 1 → ∃ r : G, r • S.y = S.y ∧ ∀ x, S.A (r • x) = l • S.A x)
    (exists_uniform_adjoint_residual_bound : ∀ r : G, r • S.y = S.y → ∀ g, ω (r * g) = ω g) {I : Set ℝ} (hI : MeasurableSet I) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1)
    (hρ : ∀ s ∈ I, 0 ≤ s → S.c * s < ρ) {ψ : (Fin e → ℂ) → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 (3 * ρ))) :
    IntegrableOn (fun g => ψ (S.A (g • S.y)) * ω g) {g | S.q S.y (g • S.y) ∈ I} μ ∧
      ∫ g in {g | S.q S.y (g • S.y) ∈ I}, ψ (S.A (g • S.y)) * ω g ∂μ = ψ 0 * ∫ g in {g | S.q S.y (g • S.y) ∈ I}, ω g ∂μ := by
  have image_mem_of_dual_frames : MeasurableSet {g : G | S.q S.y (g • S.y) ∈ I} := S.qc.measurable hI
  have sub : closedBall (0 : Fin e → ℂ) (2 * ρ) ⊆ ball 0 (3 * ρ) := closedBall_subset_ball (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn (hψ.continuousOn.mono sub)
  have mp : ∀ l : ℂ, ‖l‖ ≤ 2 → ∀ g : G, S.q S.y (g • S.y) ∈ I → l • S.A (g • S.y) ∈ closedBall 0 (2 * ρ) := fun l hl g hg => by
    have := hρ _ hg (S.q0 _ _)
    rw [mem_closedBall_zero_iff, norm_smul]
    exact mul_le_mul hl ((S.norm_le_of_local_bound (by linarith)).trans this.le) (norm_nonneg _) zero_le_two
  have ms : ∀ l : ℂ, ‖l‖ ≤ 2 → AEStronglyMeasurable (fun g => ψ (l • S.A (g • S.y)) * ω g)
      (μ.restrict {g | S.q S.y (g • S.y) ∈ I}) := fun l hl => ((hψ.continuousOn.comp (isa_101.const_smul l).continuousOn
    fun g hg => sub (mp l hl g hg)).aestronglyMeasurable image_mem_of_dual_frames).mul hω.ofReal.1.restrict
  have norm_sq_mul_pow_le_sum_of_squares : ∀ l : ℂ, ‖l‖ ≤ 2 → ∀ g : G, S.q S.y (g • S.y) ∈ I → ‖ψ (l • S.A (g • S.y)) * ω g‖ ≤ M * ‖ω g‖ := fun l hl g hg => by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hM _ (mp l hl g hg)) (norm_nonneg _)
  have ib := (hω.norm.const_mul M).restrict (s := {g | S.q S.y (g • S.y) ∈ I})
  refine ⟨by simpa only [one_smul, IntegrableOn] using ib.mono' (ms 1 (by simp)) (ae_restrict_of_forall_mem image_mem_of_dual_frames (norm_sq_mul_pow_le_sum_of_squares 1 (by simp))), ?_⟩
  have D : DifferentiableOn ℂ (fun l : ℂ => ∫ g in {g | S.q S.y (g • S.y) ∈ I}, ψ (l • S.A (g • S.y)) * ω g ∂μ)
      (closedBall 0 1) := fun l hl => by
    have n : ∀ x ∈ ball (fun _ : Unit => l) 1, ‖x ()‖ ≤ 2 := fun x hx => by
      have : ‖x () - l‖ < 1 := (norm_le_pi_norm (x - fun _ => l) ()).trans_lt (mem_ball_iff_norm.1 hx)
      linarith [mem_closedBall_zero_iff.1 hl, norm_sub_norm_le (x ()) l]
    exact ((specialize_at_vanishing_parameter (F := fun x g => ψ (x () • S.A (g • S.y)) * ω g) one_pos (fun x hx => ms _ (n x hx)) ib
      (ae_restrict_of_forall_mem image_mem_of_dual_frames fun g hg => ⟨(hψ.comp (f := fun x : Unit → ℂ => x () • S.A (g • S.y)) (by fun_prop)
        fun x hx => sub (mp _ (n x hx) g hg)).mul_const _, fun x hx => norm_sq_mul_pow_le_sum_of_squares _ (n x hx) g hg⟩)).comp l (f := fun l _ => l)
      (by fun_prop)).differentiableWithinAt
  have := Complex.eqOn_of_eqOn_frontier isBounded_ball (D.diffContOnCl_ball subset_rfl) (diffContOnCl_const
    (c := ∫ g in {g | S.q S.y (g • S.y) ∈ I}, ψ (S.A (g • S.y)) * ω g ∂μ)) (fun l hl => by
      obtain ⟨r, r1, r2⟩ := eventually_exists_algebraic_model l (mem_sphere_zero_iff_norm.1 (frontier_ball_subset_sphere hl))
      simp only [← integral_indicator image_mem_of_dual_frames]
      refine Eq.trans (congrArg _ (funext fun g => ?_)) (integral_mul_left_eq_self _ r)
      have : S.q S.y (r • g • S.y) = S.q S.y (g • S.y) := by rw [← S.real_coordinate r S.y (g • S.y), r1]
      classical
      simp only [indicator_apply, mem_ofPred_eq, mul_smul, r2, exists_uniform_adjoint_residual_bound r r1, this]) (mem_ball_self one_pos)
  simpa only [zero_smul, integral_const_mul, integral_complex_ofReal] using this.symm

theorem WeightedAutomorphyFactor.proj (J : S.WeightedAutomorphyFactor j w) (st : ∀ g, j g⁻¹ S.y = star (j g S.y)) (exists_uniform_theta_exponent : ∀ x, Measurable fun g => j g⁻¹ x)
    (isa_101 : Continuous fun g : G => S.A (g • S.y)) (exists_uniform_bound_of_bounded_displacement : ∀ R, ∃ M, ∀ s z, S.q S.y (s • S.y) ≤ R → ‖j s z‖ ≤ M)
    (eventually_exists_algebraic_model : ∀ l : ℂ, ‖l‖ = 1 → ∃ r : G, r • S.y = S.y ∧ ∀ x, S.A (r • x) = l • S.A x) {k : ℕ} {C ε ρ : ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (h0 : 0 < ρ) (h1 : ρ ≤ 1) (hρ : ∀ s ∈ I, 0 ≤ s → S.c * s < ρ) (field_absolute_value : 0 ∈ I)
    (shifted_commutator_sandwich_eq_zero : Integrable (fun g : G => √(w (g • S.y) ^ k)) μ) (mul_106 : 0 < ∫ g : G, w (g • S.y) ^ k ∂μ)
    (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∫ g : G, √(w (g • S.y) ^ k) ∂μ ≤ C * ∫ g : G, w (g • S.y) ^ k ∂μ)
    (scaled_product_le_scaled_sq : ∫ g in {g | S.q S.y (g • S.y) ∈ I}ᶜ, √(w (g • S.y) ^ k) ∂μ ≤ ε * ∫ g : G, w (g • S.y) ^ k ∂μ)
    {Φ : G → ℂ} (m : Measurable Φ) (b : ∀ g, ‖Φ g‖ ≤ 1) : ∃ u : X → ℂ, (∀ N (p : (Fin N → ℂ) → X) v r R, 0 < r →
      (∀ g, DifferentiableOn ℂ (fun a => j g (p a)) (ball v r)) → (∀ a ∈ ball v r, S.q S.y (p a) ≤ R) →
      DifferentiableAt ℂ (fun a => u (p a)) v) ∧ ∀ h : G, ‖u (h • S.y) / j h S.y ^ k‖ ≤ C ∧
      ((∀ g, Φ (h * g) = Φ g) → ∀ x, u (h • x) = j h x ^ k * u x) ∧ ∀ ψ δ, DifferentiableOn ℂ ψ (ball 0 (3 * ρ)) →
        (∀ g : G, S.q S.y (g • S.y) ∈ I → ‖Φ (h * g) * j g S.y ^ k - ψ (S.A (g • S.y))‖ ≤ δ) →
        ‖u (h • S.y) / j h S.y ^ k - ψ 0‖ ≤ δ + ε * (1 + ‖ψ 0‖) := by
  have coordinate_exponent_2 : w S.y = 1 := le_antisymm (J.wei_121 _).2.1 (by simpa [S.eventually_bounded_family_relation_of_mem_adjoin] using (J.wei_121 S.y).2.2)
  have max_le_norm_shift_add : ∀ g : G, w (g • S.y) = ‖j g S.y‖⁻¹ ^ 2 := fun g => by
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_left ((J.galois_valuation_estimate g S.y).trans coordinate_exponent_2)
  have sq : ∀ g : G, √(w (g • S.y) ^ k) = ‖j g S.y‖⁻¹ ^ k := fun g => by
    rw [max_le_norm_shift_add, ← pow_mul, mul_comm 2, pow_mul, Real.sqrt_sq (by positivity)]
  have mu : ∀ (h g : G) x, j (h * g)⁻¹ (h • x) * j h x = j g⁻¹ x := fun h g x => by rw [← J.mul, mul_inv_rev, inv_mul_cancel_right]
  have exists_bezout_on_zero_locus : ∀ g, ‖j g⁻¹ S.y‖ = ‖j g S.y‖ := fun g => by rw [st, norm_star]
  have differential_subsystem_condition := Integrable.of_integral_ne_zero mul_106.ne'
  have wei_121 : ∀ g : G, 0 ≤ w (g • S.y) ^ k := fun g => pow_nonneg (J.wei_121 _).1.le k
  generalize hW : ∫ g : G, w (g • S.y) ^ k ∂μ = W at mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
  have eventually_zero_of_wronskian_eq_zero : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 mul_106.ne'
  have h_loc_20871 := Complex.norm_of_nonneg mul_106.le
  have T : ∀ h x, ∫ g, Φ g * (j g⁻¹ (h • x))⁻¹ ^ k ∂μ = j h x ^ k * ∫ g, Φ (h * g) * (j g⁻¹ x)⁻¹ ^ k ∂μ := fun h x => by
    rw [← integral_mul_left_eq_self _ h, ← integral_const_mul]
    refine congrArg _ (funext fun g => ?_)
    rw [← mu h g x, mul_left_comm, ← mul_pow, mul_inv_rev _ (j h x), mul_inv_cancel_left₀ (J.eval_ne_zero_iff_eventually h x)]
  refine ⟨fun x => (∫ g, Φ g * (j g⁻¹ x)⁻¹ ^ k ∂μ) * (W : ℂ)⁻¹, fun N p v r R tendsto_inv_pow_at_top_zero p1 p2 => ?_, fun h => ?_⟩
  · obtain ⟨M, hM⟩ := exists_uniform_bound_of_bounded_displacement R
    refine (specialize_at_vanishing_parameter (F := fun a g => Φ g * (j g⁻¹ (p a))⁻¹ ^ k) tendsto_inv_pow_at_top_zero (fun x _ => (m.mul ((exists_uniform_theta_exponent _).inv.pow_const k)).aestronglyMeasurable) (shifted_commutator_sandwich_eq_zero.const_mul ((M * M) ^ k))
      (Eventually.of_forall fun g => ⟨(((p1 _).inv fun _ _ => J.eval_ne_zero_iff_eventually _ _).pow k).const_mul _, fun a ha => ?_⟩)).mul_const _
    obtain ⟨s, e⟩ := S.tr (p a)
    obtain ⟨g, rfl⟩ : ∃ g', g = s * g' := ⟨s⁻¹ * g, by simp⟩
    have l := fun z => hM s z (e ▸ p2 a ha)
    have e1 := congrArg norm (mu s g S.y)
    have n1 := norm_pos_iff.2 (J.eval_ne_zero_iff_eventually s S.y)
    have power_growth_estimate_of_le_pow := norm_pos_iff.2 (J.eval_ne_zero_iff_eventually s (g • S.y))
    have polynomial_bound_by_sixth_power := norm_pos_iff.2 (J.eval_ne_zero_iff_eventually (s * g)⁻¹ (p a))
    rw [norm_mul, exists_bezout_on_zero_locus, e] at e1
    rw [norm_mul, norm_pow, norm_inv, sq, ← mul_pow, J.mul s g, norm_mul, ← e1]
    refine (mul_le_of_le_one_left (by positivity) (b _)).trans (pow_le_pow_left₀ (by positivity) (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (mul_le_mul (l S.y) (l (g • S.y)) power_growth_estimate_of_le_pow.le (n1.le.trans (l _))) (by positivity))) k)
    field_simp
  simp only [T h S.y, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero k (J.eval_ne_zero_iff_eventually h S.y))]
  have exists_extension_matrix_data : ∀ g, ‖Φ (h * g) * (j g⁻¹ S.y)⁻¹ ^ k‖ ≤ √(w (g • S.y) ^ k) := fun g => by
    rw [norm_mul, norm_pow, norm_inv, exists_bezout_on_zero_locus, sq]
    exact mul_le_of_le_one_left (by positivity) (b _)
  refine ⟨?_, fun i x => by simp only [T h x, i, mul_assoc], fun ψ δ p1 p2 => ?_⟩
  · rw [← div_eq_mul_inv, norm_div, h_loc_20871, div_le_iff₀ mul_106]
    exact (norm_integral_le_of_norm_le shifted_commutator_sandwich_eq_zero (Eventually.of_forall exists_extension_matrix_data)).trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have image_mem_of_dual_frames : MeasurableSet {g : G | S.q S.y (g • S.y) ∈ I} := S.qc.measurable hI
  have f1 : Integrable (fun g => Φ (h * g) * (j g⁻¹ S.y)⁻¹ ^ k) μ :=
    shifted_commutator_sandwich_eq_zero.mono' ((m.comp (measurable_const_mul h)).mul ((exists_uniform_theta_exponent S.y).inv.pow_const k)).aestronglyMeasurable
    (Eventually.of_forall exists_extension_matrix_data)
  obtain ⟨a1, a2⟩ := mul_volume_ball_le_lintegral_of_circle_average isa_101 differential_subsystem_condition eventually_exists_algebraic_model (fun r e g => by
    have e' := inv_smul_eq_iff.2 e.symm
    have := J.galois_valuation_estimate r⁻¹ S.y
    rw [e', coordinate_exponent_2, one_mul, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
    rw [max_le_norm_shift_add, max_le_norm_shift_add, ← exists_bezout_on_zero_locus, mul_inv_rev, J.mul, e', norm_mul, this, mul_one, exists_bezout_on_zero_locus]) hI h0 h1 hρ p1
  have d0 : 0 ≤ δ := (norm_nonneg _).trans (p2 1 (by rwa [one_smul, S.eventually_bounded_family_relation_of_mem_adjoin]))
  have a3 := (norm_integral_le_of_norm_le (f := fun g => Φ (h * g) * (j g⁻¹ S.y)⁻¹ ^ k - ψ (S.A (g • S.y)) * (w (g • S.y) ^ k : ℝ))
    (differential_subsystem_condition.const_mul δ).restrict (ae_restrict_of_forall_mem image_mem_of_dual_frames fun g hg => by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (p2 g hg) (wei_121 g))
      have : (j g⁻¹ S.y)⁻¹ = j g S.y * w (g • S.y) := by
        have := J.eval_ne_zero_iff_eventually g S.y
        rw [st, max_le_norm_shift_add, inv_pow, Complex.ofReal_inv, Complex.ofReal_pow, ← Complex.mul_conj', mul_inv, mul_inv_cancel_left₀ this]; rfl
      rw [this, mul_pow, ← mul_assoc, ← Complex.ofReal_pow, ← sub_mul, norm_mul, Complex.norm_of_nonneg (wei_121 g)])).trans
    (setIntegral_le_integral (differential_subsystem_condition.const_mul δ) (Eventually.of_forall fun g => mul_nonneg d0 (wei_121 g)))
  have le_one_sub_inv_mul := (norm_integral_le_of_norm_le shifted_commutator_sandwich_eq_zero.restrict (Eventually.of_forall exists_extension_matrix_data)).trans scaled_product_le_scaled_sq
  have iterate_two_pow_le_ack := (norm_integral_le_of_norm_le (f := fun g : G => w (g • S.y) ^ k) shifted_commutator_sandwich_eq_zero.restrict (Eventually.of_forall fun g => by
    rw [Real.norm_of_nonneg (wei_121 g)]
    exact Real.le_sqrt_self_iff.2 (pow_le_one₀ (J.wei_121 _).1.le (J.wei_121 _).2.1))).trans scaled_product_le_scaled_sq
  have iterate_ack_le_higher_ack := congrArg Complex.ofReal ((integral_add_compl image_mem_of_dual_frames differential_subsystem_condition).trans hW)
  rw [integral_sub f1.restrict a1, a2, integral_const_mul, hW] at a3
  rw [← Complex.norm_real] at iterate_two_pow_le_ack
  have a7 := mul_le_mul_of_nonneg_left iterate_two_pow_le_ack (norm_nonneg (ψ 0))
  rw [← norm_mul] at a7
  rw [← div_eq_mul_inv, div_sub' eventually_zero_of_wronskian_eq_zero, norm_div, h_loc_20871, div_le_iff₀ mul_106]
  refine le_trans (le_of_eq (congrArg _ ?_)) ((norm_add_le_of_le a3 (norm_sub_le_of_le le_one_sub_inv_mul a7)).trans (le_of_eq (by ring)))
  rw [Complex.ofReal_add] at iterate_ack_le_higher_ack
  linear_combination ψ 0 * iterate_ack_le_higher_ack - integral_add_compl image_mem_of_dual_frames f1
end GermExpressionBound
end finite_scale_index.filtration_degree_additivity
