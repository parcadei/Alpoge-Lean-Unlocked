import P.DirectionalValuationData_M17190

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

private theorem eq_zero_of_eval_zero_on_ball {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) (h_loc_13854 : Space_1 n) {ε : ℝ}
    (hε : 0 < ε) (h : ∀ ζ ∈ ball h_loc_13854 ε, MvPolynomial.eval ζ Q = 0) : Q = 0 := by
  set N := Q.totalDegree + 1 with h_loc_22791
  have hN : (0 : ℝ) < N := by positivity
  set δ : ℝ := ε / (2 * N) with h_arg_13908
  have hδ : 0 < δ := by positivity
  have h_le_1458 : (N : ℝ) * δ = ε / 2 := by rw [h_arg_13908]; field_simp
  have prime_measure_eq_3 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset Q
    (fun i => (Finset.range N).image fun k : ℕ => h_loc_13854 i + (k : ℂ) * (δ : ℂ)) (fun i => ?_) (fun x hx => h x ?_)
  · rw [Finset.card_image_of_injective, Finset.card_range]
    · exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree Q i)
    · intro k l exists_compatible_local_transform
      have h_le_1483 : (k : ℂ) * δ = l * δ := add_left_cancel exists_compatible_local_transform
      exact_mod_cast mul_right_cancel₀ prime_measure_eq_3 h_le_1483
  · rw [mem_ball, dist_eq_norm]
    refine (pi_norm_lt_iff hε).2 fun i => ?_
    obtain ⟨k, hk, hxk⟩ := Finset.mem_image.1 (hx i)
    rw [Pi.sub_apply, ← hxk, add_sub_cancel_left, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hk).le
    nlinarith

theorem differentiability_continuity_principle : continuous_transition_condition := by
  intro hl n r X _ U φ W hU hφ hW h_ne_zero_699
  have hS := hU.1
  have h_exists_69 := hl.analytic_family_specialization_1 n X U hS
  have orbit_height := hl.germ_control_of_bounded_norm n X U hS
  have h_loc_5916 : ∀ i, U.is_differentiable_function (W i) := fun i => ((hl.module_condition n X U hS).2 φ hφ).2.2.1 (W i) (Or.inr (hW i))
  have h_loc_16538 : ∀ {m : ℕ} (v : Space_1 m), 0 ≤ exists_bounded_radical_certificate v := fun v => Finset.sum_nonneg fun i _ => by positivity
  obtain ⟨i₀, x₀, hx₀⟩ : ∃ i₀ x₀, W i₀ x₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h_ne_zero_699 (funext fun i => funext fun x => hcon i x)
  have h_mem_323 : x₀ ∈ U.Ω := by
    by_contra hx
    exact hx₀ ((hW i₀).2.1 x₀ hx)
  let q : X → Fin (n + 1) → ℂ := fun x => Fin.cons 1 (U.p x)
  let W' : Fin r × Fin (n + 1) → X → ℂ := fun k x => W k.1 x * q x k.2
  have hq : ∀ j, U.is_differentiable_function fun x => q x j := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact orbit_height.2.2.1 _ _ (orbit_height.1 (MvPolynomial.C 1)) (fun x _ => by simp [q])
    · exact orbit_height.2.2.1 _ _ (orbit_height.1 (MvPolynomial.X j)) (fun x _ => by simp [q])
  have h_loc_24238 : ∀ k, U.is_differentiable_function (W' k) := fun k => (orbit_height.2.1 _ _ (h_loc_5916 k.1) (hq k.2)).2
  have h_loc_6487 : ∀ x, sq_le_sum_norm_pow_sq W' x = sq_le_sum_norm_pow_sq W x * (1 + exists_bounded_radical_certificate (U.p x)) := by
    intro x
    simp only [PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate, W', q, Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum,
      Finset.sum_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_one, one_pow]
  have hind : U.Indep (W' ∘ fun j : Fin n => (i₀, j.succ)) (W' (i₀, 0)) := by
    intro Q hQ
    by_contra hcon
    push Not at hcon
    obtain ⟨O, σ, hσ, h_loc_13692, h_loc_12867, hdiff⟩ := (h_exists_69.2.2.2.2.1 (W i₀)).1 (hW i₀).1 x₀ h_mem_323
    have h_loc_6777 : O ∈ 𝓝 (U.p x₀) := hσ.1.mem_nhds h_loc_13692
    have hcont : ContinuousAt (W i₀ ∘ σ) (U.p x₀) := hdiff.continuousOn.continuousAt h_loc_6777
    have h_mem_138 : ∀ᶠ ζ in 𝓝 (U.p x₀), ζ ∈ O := h_loc_6777
    have eva_108 : ∀ᶠ ζ in 𝓝 (U.p x₀), ζ ∈ O ∧ W i₀ (σ ζ) ≠ 0 :=
      h_mem_138.and (hcont.eventually_ne (by simpa [h_loc_12867] using hx₀))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 eva_108
    apply hQ
    refine eq_zero_of_eval_zero_on_ball Q (U.p x₀) hε fun ζ hζ => ?_
    obtain ⟨h_mem_2122, h_arg_1887⟩ := hball ζ hζ
    have com_102 := hcon (σ ζ) (hσ.2.2 ζ h_mem_2122).1 (by simpa [W', q] using h_arg_1887)
    convert com_102 using 2
    congr 1
    funext j
    simp [W', q, (hσ.2.2 ζ h_mem_2122).2, h_arg_1887]
  obtain ⟨V, J, h, C, hV, hh, hbound⟩ :=
    hl.homogeneous_ideal_dependence n X U (Fin r × Fin (n + 1)) W' (i₀, 0) (fun j => (i₀, j.succ)) hU h_loc_24238 hind
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨g, _, h_loc_21031, _⟩ := hV.2.2.1
    intro x hx
    rw [h_loc_21031] at hx
    exact hx.1
  choose ExtendedAuxiliaryPolynomialBounds h_loc_13343 using fun i => (hW i).2.2
  have h_loc_10296 : ∀ x ∈ U.Ω, sq_le_sum_norm_pow_sq W x ≤ (∑ i, ExtendedAuxiliaryPolynomialBounds i) * Real.exp (φ x) := by
    intro x hx
    rw [Finset.sum_mul]
    show ∑ i, ‖W i x‖ ^ 2 ≤ _
    exact Finset.sum_le_sum fun i _ => h_loc_13343 i x hx
  refine ⟨V, h, C, ⟨⟨J, hV⟩, V.Ω.indicator h, ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx h,
    C * ∑ i, ExtendedAuxiliaryPolynomialBounds i, fun x hx => ?_⟩, ?_⟩, hh, fun x hx => ⟨(hbound x hx).1, h_loc_6487 x ▸ (hbound x hx).2.1⟩⟩
  · refine ((hV.2.2.2.1 h hh).1 O σ hσ).congr fun ξ hξ => ?_
    simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
  · rw [indicator_of_mem hx]
    obtain ⟨hhx, -, height_linear_forms_le⟩ := hbound x hx
    rw [h_loc_6487 x] at height_linear_forms_le
    have hu : 0 < 1 + exists_bounded_radical_certificate (U.p x) := by linarith [h_loc_16538 (U.p x)]
    have ha : 0 < 1 + exists_bounded_radical_certificate (V.p x) := by linarith [h_loc_16538 (V.p x)]
    have h_le_4414 : 0 ≤ sq_le_sum_norm_pow_sq W x := h_loc_16538 _
    have hlhs : 0 < ‖h x‖ ^ 2 * (1 + exists_bounded_radical_certificate (V.p x)) := by positivity
    have hC : 0 ≤ C := by
      by_contra hc
      push Not at hc
      have := mul_nonpos_of_nonpos_of_nonneg hc.le (mul_nonneg h_le_4414 hu.le)
      linarith
    have key : ‖h x‖ ^ 2 * (1 + exists_bounded_radical_certificate (V.p x)) ≤ C * (∑ i, ExtendedAuxiliaryPolynomialBounds i) * (Real.exp (φ x) * (1 + exists_bounded_radical_certificate (U.p x))) := by
      calc ‖h x‖ ^ 2 * (1 + exists_bounded_radical_certificate (V.p x)) ≤ C * (sq_le_sum_norm_pow_sq W x * (1 + exists_bounded_radical_certificate (U.p x))) := height_linear_forms_le
        _ ≤ C * ((∑ i, ExtendedAuxiliaryPolynomialBounds i) * Real.exp (φ x) * (1 + exists_bounded_radical_certificate (U.p x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h_loc_10296 x (hVU hx)) hu.le) hC
        _ = _ := by ring
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp ((φ + U.α - V.α) x) = Real.exp (φ x) * (1 + exists_bounded_radical_certificate (U.p x)) / (1 + exists_bounded_radical_certificate (V.p x)) := by
      simp only [Pi.add_apply, Pi.sub_apply, BoundaryClosedFlags.α, Real.exp_sub, Real.exp_add, Real.exp_log hu, Real.exp_log ha]
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, mul_div_assoc', le_div_iff₀ ha]
    exact key
  · obtain ⟨x, hx⟩ := hV.2.1
    intro heq
    have hx0 := congrFun heq x
    rw [indicator_of_mem hx] at hx0
    exact (hbound x hx).1 hx0

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
