import P.ExistsValuationAdaptedCoordinates_M66415

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace w_arith.PolynomialLinearAlgebra_1.Core
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

private lemma hyperbolic_bound_nonneg {n : ℕ} (ξ : Space_1 n) : 0 ≤ exists_bounded_radical_certificate ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma radical_bound_comparison {n : ℕ} (ξ z : Space_1 n) (h : ‖z - ξ‖ ≤ 1) :
    1 + exists_bounded_radical_certificate z ≤ (2 * n + 2) * (1 + exists_bounded_radical_certificate ξ) := by
  have hi : ∀ i, ‖z i‖ ^ 2 ≤ 2 * ‖ξ i‖ ^ 2 + 2 := by
    intro i
    have h1 : ‖z i - ξ i‖ ≤ 1 := by simpa using (norm_le_pi_norm (z - ξ) i).trans h
    have h2 : ‖z i‖ ≤ ‖ξ i‖ + 1 := by
      calc ‖z i‖ = ‖(z i - ξ i) + ξ i‖ := by rw [sub_add_cancel]
        _ ≤ ‖z i - ξ i‖ + ‖ξ i‖ := norm_add_le _ _
        _ ≤ ‖ξ i‖ + 1 := by linarith
    have h0 : 0 ≤ ‖z i‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖ξ i‖ - 1), mul_le_mul h2 h2 h0 (by positivity)]
  have hs : exists_bounded_radical_certificate z ≤ 2 * exists_bounded_radical_certificate ξ + 2 * n := by
    unfold exists_bounded_radical_certificate
    calc ∑ i, ‖z i‖ ^ 2 ≤ ∑ i, (2 * ‖ξ i‖ ^ 2 + 2) := Finset.sum_le_sum fun i _ => hi i
      _ = 2 * ∑ i, ‖ξ i‖ ^ 2 + 2 * n := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
        ring
  have h0 := hyperbolic_bound_nonneg ξ
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

private lemma volume_complex_ball {n : ℕ} (ξ : Space_1 n) {r : ℝ} (hr : 0 < r) :
    volume (ball ξ r) = ENNReal.ofReal ((Real.pi * r ^ 2) ^ n) := by
  rw [volume_pi_ball ξ hr]
  simp only [Complex.volume_ball, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr.le, mul_comm]
  congr 2
  rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

private lemma chart_ball_of_nonvanishing (l : EquivariantRadialContraction) {n : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X n)
    (hU : U.radial_contraction_condition) (F : X → ℂ) (hF : U.DifferentiablePointGerm F) {x : X} (hx : x ∈ U.Ω) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hΔ : ∀ ζ ∈ ball (U.p x) r, MvPolynomial.eval ζ U.Δ ≠ 0) :
    ENNReal.ofReal (‖F x‖ ^ 2 * (Real.pi * r ^ 2) ^ n) ≤
      ENNReal.ofReal (((2 * n + 2) * (1 + exists_bounded_radical_certificate (U.p x))) ^ (n + 1)) *
        U.paired_integrals_eq_diagonal fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal ((1 + exists_bounded_radical_certificate (U.p z)) ^ (n + 1))⁻¹ := by
  obtain ⟨-, -, h_exists_69, -, -, -, -, -⟩ := l.analytic_family_specialization_1 n X U hU
  obtain ⟨σ, hσ, hbij⟩ := h_exists_69 (ball (U.p x) r) isOpen_ball (convex_ball (U.p x) r) hΔ
  have hxf : x ∈ U.exists_nearby_value_with_bounded_finset (U.p x) := ⟨hx, rfl⟩
  obtain ⟨i, -, hi⟩ := (hbij (U.p x) (mem_ball_self hr)).surjOn hxf
  have hi' : σ i (U.p x) = x := hi
  have hd : DifferentiableOn ℂ (F ∘ σ i) (ball (U.p x) r) := hF _ _ (hσ i)
  have h_cont_63 := ((l.bound_index.analytic_ball_subalgebra n (ball (U.p x) r) isOpen_ball).1 (F ∘ σ i) hd).2 (U.p x) r hr subset_rfl
  simp only [Function.comp_apply, hi'] at h_cont_63
  rw [volume_complex_ball (U.p x) hr, ← ENNReal.ofReal_mul (sq_nonneg _)] at h_cont_63
  refine h_cont_63.trans ?_
  calc ∫⁻ z in ball (U.p x) r, ENNReal.ofReal (‖F (σ i z)‖ ^ 2)
      ≤ ∫⁻ z in ball (U.p x) r, ENNReal.ofReal (((2 * n + 2) * (1 + exists_bounded_radical_certificate (U.p x))) ^ (n + 1)) *
          ∑' y : U.exists_nearby_value_with_bounded_finset z, ‖F y‖ₑ ^ 2 * ENNReal.ofReal ((1 + exists_bounded_radical_certificate (U.p y)) ^ (n + 1))⁻¹ := by
        refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
        have hz' := (hσ i).2.2 z hz
        have hle : (1 + exists_bounded_radical_certificate z) ^ (n + 1) ≤ ((2 * n + 2) * (1 + exists_bounded_radical_certificate (U.p x))) ^ (n + 1) := by
          refine pow_le_pow_left₀ (by linarith [hyperbolic_bound_nonneg z]) (radical_bound_comparison _ _ ?_) _
          rw [← dist_eq_norm]
          exact (mem_ball.1 hz).le.trans hr1
        have hpos : 0 < (1 + exists_bounded_radical_certificate z) ^ (n + 1) := by have := hyperbolic_bound_nonneg z; positivity
        calc ENNReal.ofReal (‖F (σ i z)‖ ^ 2)
            = ENNReal.ofReal ((1 + exists_bounded_radical_certificate z) ^ (n + 1) * (‖F (σ i z)‖ ^ 2 * ((1 + exists_bounded_radical_certificate z) ^ (n + 1))⁻¹)) := by
              congr 1
              field_simp
          _ ≤ ENNReal.ofReal (((2 * n + 2) * (1 + exists_bounded_radical_certificate (U.p x))) ^ (n + 1) *
                (‖F (σ i z)‖ ^ 2 * ((1 + exists_bounded_radical_certificate z) ^ (n + 1))⁻¹)) := by
              gcongr
          _ = ENNReal.ofReal (((2 * n + 2) * (1 + exists_bounded_radical_certificate (U.p x))) ^ (n + 1)) *
                (‖F (σ i z)‖ₑ ^ 2 * ENNReal.ofReal ((1 + exists_bounded_radical_certificate (U.p (σ i z))) ^ (n + 1))⁻¹) := by
              rw [hz'.2, ENNReal.ofReal_mul (by have := hyperbolic_bound_nonneg (U.p x); positivity),
                ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          _ ≤ _ := by
              gcongr
              exact ENNReal.le_tsum (f := fun y : U.exists_nearby_value_with_bounded_finset z =>
                ‖F y‖ₑ ^ 2 * ENNReal.ofReal ((1 + exists_bounded_radical_certificate (U.p y)) ^ (n + 1))⁻¹) ⟨σ i z, hz'.1, hz'.2⟩
    _ = ENNReal.ofReal (((2 * n + 2) * (1 + exists_bounded_radical_certificate (U.p x))) ^ (n + 1)) *
          ∫⁻ z in ball (U.p x) r, ∑' y : U.exists_nearby_value_with_bounded_finset z, ‖F y‖ₑ ^ 2 * ENNReal.ofReal ((1 + exists_bounded_radical_certificate (U.p y)) ^ (n + 1))⁻¹ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        gcongr
        exact setLIntegral_le_lintegral _ _

theorem intermediate_field_continuity_6 : continuous_extension_condition_5 := by
  intro l e h_ne_zero_828 n Δ
  obtain ⟨C, hC⟩ := h_ne_zero_828 n
  obtain ⟨cg, hcg, weight_difference_bound⟩ := e.field_tower_derivation_property_of_uniformity n Δ
  refine ⟨n + 1 + 2 * Δ.totalDegree * n, fun X _ U hU h_arg_5319 x₀ hx₀ => ?_⟩
  subst h_arg_5319
  set D := U.Δ.totalDegree
  have h_ne_zero_829 : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1
  obtain ⟨F, ⟨h_arg_1971, h_loc_18366, h_le_7651⟩, dimension_eq, hF0, -⟩ := hC X U (Fin 1) (fun _ _ => (1 : ℂ)) 0 hU
    (fun _ _ _ _ => differentiableOn_const 1) le_rfl x₀ hx₀ (by simp [sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate])
  have h_loc_23040 : ∀ z, U.vanishing_of_torsion_vanishing (fun (_ : Fin 1) (_ : X) => (1 : ℂ)) 0 (n + 1) z =
      ENNReal.ofReal ((1 + exists_bounded_radical_certificate (U.p z)) ^ (n + 1))⁻¹ := by
    intro z
    simp only [BoundaryClosedFlags.vanishing_of_torsion_vanishing, neg_zero, ENNReal.rpow_zero, one_mul]
  simp only [h_loc_23040] at h_le_7651
  set M := (U.paired_integrals_eq_diagonal fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal ((1 + exists_bounded_radical_certificate (U.p z)) ^ (n + 1))⁻¹).toReal
  have h_loc_19620 : (U.paired_integrals_eq_diagonal fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal ((1 + exists_bounded_radical_certificate (U.p z)) ^ (n + 1))⁻¹) = ENNReal.ofReal M :=
    (ENNReal.ofReal_toReal h_le_7651.ne).symm
  set a : ℂ := (MvPolynomial.eval (U.p x₀) U.Δ ^ n)⁻¹ with ha
  have hP : U.DifferentiablePointGerm fun x => MvPolynomial.eval (U.p x) U.Δ := ((l.germ_control_of_bounded_norm n X U hU).1 U.Δ).1
  have h_loc_17325 : 0 < (Real.pi * cg ^ 2) ^ n := by have := Real.pi_pos; positivity
  refine ⟨fun x => a * MvPolynomial.eval (U.p x) U.Δ ^ n * F x, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro O σ hσ
    exact (((hP O σ hσ).pow n).const_mul a).mul (h_arg_1971 O σ hσ)
  · intro x hx
    simp [h_loc_18366 x hx]
  · refine ⟨‖a‖ ^ 2 * (2 * n + 2) ^ (n + 1) * M / (Real.pi * cg ^ 2) ^ n, fun x hx => ?_⟩
    set A := ‖MvPolynomial.eval (U.p x) U.Δ‖ with hA
    set Y := 1 + exists_bounded_radical_certificate (U.p x) with hY
    have h_ne_zero_861 : 0 < A := norm_pos_iff.2 (h_ne_zero_829 x hx)
    have h_le_6454 : 1 ≤ Y := by linarith [hyperbolic_bound_nonneg (U.p x)]
    have h_loc_5800 : 0 < Y ^ D := by positivity
    obtain ⟨h_arg_2754, h_loc_3796⟩ := weight_difference_bound (U.p x)
    set r := cg * A / Y ^ D
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := (div_le_one h_loc_5800).2 h_arg_2754
    have hball : ∀ ζ ∈ ball (U.p x) r, MvPolynomial.eval ζ U.Δ ≠ 0 := by
      intro ζ hζ h0
      have := h_loc_3796 ζ (ball_subset_closedBall hζ)
      rw [h0, zero_sub, norm_neg] at this
      linarith
    have h_loc_21451 := chart_ball_of_nonvanishing l U hU F h_arg_1971 hx hr0 hr1 hball
    rw [h_loc_19620, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h_loc_21451
    have h_loc_12364 : r * Y ^ D = cg * A := div_mul_cancel₀ _ h_loc_5800.ne'
    have hlo_102 : A ^ (2 * n) * (Real.pi * cg ^ 2) ^ n = (Real.pi * r ^ 2) ^ n * Y ^ (2 * D * n) := by
      calc A ^ (2 * n) * (Real.pi * cg ^ 2) ^ n = (Real.pi * (cg * A) ^ 2) ^ n := by ring
        _ = (Real.pi * (r * Y ^ D) ^ 2) ^ n := by rw [h_loc_12364]
        _ = _ := by ring
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp ((((n + 1 + 2 * D * n : ℕ) : ℝ) • U.α) x) = Y ^ (n + 1 + 2 * D * n) := by
      rw [Pi.smul_apply, smul_eq_mul, BoundaryClosedFlags.α, mul_comm, ← Real.rpow_def_of_pos (by linarith), Real.rpow_natCast]
    rw [← hY] at h_loc_21451
    beta_reduce
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, div_mul_eq_mul_div, le_div_iff₀ h_loc_17325]
    have hnorm : ‖a * MvPolynomial.eval (U.p x) U.Δ ^ n * F x‖ ^ 2 = ‖a‖ ^ 2 * A ^ (2 * n) * ‖F x‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, ← hA]
      ring
    rw [hnorm]
    calc ‖a‖ ^ 2 * A ^ (2 * n) * ‖F x‖ ^ 2 * (Real.pi * cg ^ 2) ^ n
        = ‖a‖ ^ 2 * Y ^ (2 * D * n) * (‖F x‖ ^ 2 * (Real.pi * r ^ 2) ^ n) := by
          rw [show ‖a‖ ^ 2 * A ^ (2 * n) * ‖F x‖ ^ 2 * (Real.pi * cg ^ 2) ^ n =
            ‖a‖ ^ 2 * ‖F x‖ ^ 2 * (A ^ (2 * n) * (Real.pi * cg ^ 2) ^ n) by ring, hlo_102]
          ring
      _ ≤ ‖a‖ ^ 2 * Y ^ (2 * D * n) * (((2 * n + 2) * Y) ^ (n + 1) * M) := by gcongr
      _ = _ := by
          rw [mul_pow, pow_add Y (n + 1) (2 * D * n)]
          ring
  · have h := h_ne_zero_829 x₀ hx₀
    simp only [ha]
    rw [dimension_eq, mul_one, inv_mul_cancel₀ (pow_ne_zero _ h)]
  · intro x hx eva_108
    simp [hF0 x hx eva_108]

end w_arith.PolynomialLinearAlgebra_1.Core
