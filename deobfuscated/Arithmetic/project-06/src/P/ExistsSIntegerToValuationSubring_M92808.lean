module

public import P.MemHeckeRepresentativesIff_M82155
public import P.QParameterIdentity_M26652
public import P.NatDegreeUpperHalfPlanePolynomial_M28899
public import P.HasFourierExpansion_M21290
public import P.TenVariableDegreeInduction_M52973
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

open UpperHalfPlane Polynomial ModularForm Function.Periodic Metric

open scoped MatrixGroups Real Nat

noncomputable section

namespace PolynomialMinor

private lemma exists_normalized_j_series : ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (ball 0 1) ∧ J 0 = 1 ∧
    ∀ τ : ℍ, qParam 1 τ * upper_half_plane_value_2 τ = J (qParam 1 τ) := by
  obtain ⟨c, hc0, -, hc⟩ := q_parameter_identity
  set p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ (c n : ℂ) with hp
  have hr : 1 ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have h_loc_24420 : (0 : ℝ) < r := by positivity
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = -Real.log r / (2 * π) := ⟨_, rfl⟩
    have hy0 : 0 < y := hy ▸ div_pos (neg_pos.2 (Real.log_neg h_loc_24420 hr1)) (by positivity)
    let τ : ℍ := ⟨(y : ℂ) * Complex.I, by rw [Complex.mul_I_im, Complex.ofReal_re]; exact hy0⟩
    have hq : ‖qParam 1 (τ : ℂ)‖ = r := by
      have has_fderiv_at_im_of_has_deriv_at : (τ : ℂ).im = y := by
        change ((y : ℂ) * Complex.I).im = y
        rw [Complex.mul_I_im, Complex.ofReal_re]
      rw [norm_qParam, has_fderiv_at_im_of_has_deriv_at, hy]
      have : -2 * π * (-Real.log r / (2 * π)) / 1 = Real.log r := by
        field_simp
      rw [this, Real.exp_log h_loc_24420]
    refine p.le_radius_of_tendsto (l := 0) ?_
    simpa [p, norm_mul, norm_pow, hq] using (hc τ).summable.tendsto_atTop_zero.norm
  have hsum : ∀ z, p.sum z = ∑' n, (c n : ℂ) * z ^ n := fun z ↦ by
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  refine ⟨p.sum, ?_, ?_, fun τ ↦ ?_⟩
  · have hball : ball (0 : ℂ) 1 = eball 0 1 := by
      simpa using (Metric.eball_coe (x := (0 : ℂ)) (ε := 1)).symm
    rw [hball]
    exact (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).differentiableOn.mono
      (eball_subset_eball hr)
  · change FormalMultilinearSeries.ofScalarsSum _ 0 = 1
    simp [hc0]
  · rw [hsum, (hc τ).tsum_eq]

private def triple_weight (x : ℕ × ℕ × ℕ) : ℂ :=
  Complex.exp (((2 * π * x.2.1 / x.2.2 : ℝ) : ℂ) * Complex.I)

private lemma hecke_phase_norm_one (x : ℕ × ℕ × ℕ) : ‖triple_weight x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private def relative_function_degree (m : ℕ) (x : ℕ × ℕ × ℕ) : ℕ := max m (x.1 ^ 2)

private def exists_s_integer_to_valuation_subring (J : ℂ → ℂ) (m : ℕ) (x : ℕ × ℕ × ℕ) (t : ℂ) : ℂ :=
  t ^ (relative_function_degree m x - m) * J (t ^ m) -
    (triple_weight x)⁻¹ * t ^ (relative_function_degree m x - x.1 ^ 2) * J (triple_weight x * t ^ (x.1 ^ 2))

private lemma q_param_one_eq_pow {m : ℕ} (hm : 0 < m) (τ : ℍ) :
    qParam 1 (τ : ℂ) = qParam m τ ^ m := by
  rw [qParam, qParam, ← Complex.exp_nat_mul]
  congr 1
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

private lemma q_param_hecke_action {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ hecke_representatives m) (τ : ℍ) :
    qParam 1 (hecke_action x τ : ℂ) = triple_weight x * qParam m τ ^ (x.1 ^ 2) := by
  obtain ⟨eventually_det_norm_controls_sum, hm0, -⟩ := mem_hecke_representatives_iff.1 hx
  have ha : (x.1 : ℂ) ≠ 0 := by
    rintro h
    exact hm0 (by rw [← eventually_det_norm_controls_sum, Nat.cast_eq_zero.1 h, zero_mul])
  have hd : (x.2.2 : ℂ) ≠ 0 := by
    rintro h
    exact hm0 (by rw [← eventually_det_norm_controls_sum, Nat.cast_eq_zero.1 h, mul_zero])
  rw [coe_hecke_action hx, triple_weight, qParam, qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [← eventually_det_norm_controls_sum]
  push_cast
  field_simp
  ring

private lemma hecke_factor_q_param {J : ℂ → ℂ} (blo_104 : ∀ τ : ℍ, qParam 1 τ * upper_half_plane_value_2 τ = J (qParam 1 τ))
    {m : ℕ} (hm : 0 < m) {x : ℕ × ℕ × ℕ} (hx : x ∈ hecke_representatives m) (τ : ℍ) :
    exists_s_integer_to_valuation_subring J m x (qParam m τ) =
      qParam m τ ^ relative_function_degree m x * (upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action x τ)) := by
  have hw : triple_weight x ≠ 0 := Complex.exp_ne_zero _
  have h1 : qParam m τ ^ (relative_function_degree m x - m) * qParam m τ ^ m = qParam m τ ^ relative_function_degree m x :=
    pow_sub_mul_pow _ (le_max_left _ _)
  have h2 : qParam m τ ^ (relative_function_degree m x - x.1 ^ 2) * qParam m τ ^ (x.1 ^ 2) =
      qParam m τ ^ relative_function_degree m x :=
    pow_sub_mul_pow _ (le_max_right _ _)
  rw [exists_s_integer_to_valuation_subring, ← q_param_one_eq_pow hm τ, ← q_param_hecke_action hx τ, ← blo_104 τ,
    ← blo_104 (hecke_action x τ), q_param_one_eq_pow hm τ, q_param_hecke_action hx τ]
  calc _ = (qParam m τ ^ (relative_function_degree m x - m) * qParam m τ ^ m) * upper_half_plane_value_2 τ -
        ((triple_weight x)⁻¹ * triple_weight x) *
          (qParam m τ ^ (relative_function_degree m x - x.1 ^ 2) * qParam m τ ^ (x.1 ^ 2)) *
            upper_half_plane_value_2 (hecke_action x τ) := by ring
    _ = _ := by rw [h1, h2, inv_mul_cancel₀ hw]; ring

private lemma differentiable_hecke_factor {J : ℂ → ℂ} (blo_104 : DifferentiableOn ℂ J (ball 0 1))
    {m : ℕ} (hm : 0 < m) {x : ℕ × ℕ × ℕ} (hx : x ∈ hecke_representatives m) :
    DifferentiableOn ℂ (exists_s_integer_to_valuation_subring J m x) (ball 0 1) := by
  obtain ⟨eventually_det_norm_controls_sum, hm0, -⟩ := mem_hecke_representatives_iff.1 hx
  have ha : x.1 ^ 2 ≠ 0 := pow_ne_zero _ fun h ↦ hm0 (by rw [← eventually_det_norm_controls_sum, h, zero_mul])
  have h1 : Set.MapsTo (fun t : ℂ ↦ t ^ m) (ball 0 1) (ball 0 1) := fun t ht ↦ by
    simp only [mem_ball, dist_zero_right, norm_pow] at ht ⊢
    exact pow_lt_one₀ (norm_nonneg _) ht hm.ne'
  have h2 : Set.MapsTo (fun t : ℂ ↦ triple_weight x * t ^ (x.1 ^ 2)) (ball 0 1) (ball 0 1) :=
    fun t ht ↦ by
      simp only [mem_ball, dist_zero_right, norm_mul, norm_pow, hecke_phase_norm_one, one_mul] at ht ⊢
      exact pow_lt_one₀ (norm_nonneg _) ht ha
  have hp : ∀ n : ℕ, DifferentiableOn ℂ (fun t : ℂ ↦ t ^ n) (ball 0 1) := fun n ↦
    (differentiable_pow n).differentiableOn
  exact ((hp _).mul (blo_104.comp (hp m) h1)).sub
    (((differentiableOn_const _).mul (hp _)).mul
      (blo_104.comp ((differentiableOn_const _).mul (hp _)) h2))

private lemma norm_hecke_factor_zero {J : ℂ → ℂ} (h_loc_16021 : J 0 = 1) {m : ℕ} (hsq : ¬IsSquare m)
    {x : ℕ × ℕ × ℕ} (hx : x ∈ hecke_representatives m) : ‖exists_s_integer_to_valuation_subring J m x 0‖ = 1 := by
  obtain ⟨eventually_det_norm_controls_sum, hm0, -⟩ := mem_hecke_representatives_iff.1 hx
  have ha : x.1 ^ 2 ≠ 0 := pow_ne_zero _ fun h ↦ hm0 (by rw [← eventually_det_norm_controls_sum, h, zero_mul])
  have eva_108 : x.1 ^ 2 ≠ m := fun h ↦ hsq ⟨x.1, by rw [← h, sq]⟩
  rcases lt_or_gt_of_ne eva_108 with h | h
  · have he : relative_function_degree m x = m := max_eq_left h.le
    simp [exists_s_integer_to_valuation_subring, he, h_loc_16021, zero_pow (Nat.sub_ne_zero_of_lt h), zero_pow ha, zero_pow hm0]
  · have he : relative_function_degree m x = x.1 ^ 2 := max_eq_right h.le
    simp [exists_s_integer_to_valuation_subring, he, h_loc_16021, zero_pow (Nat.sub_ne_zero_of_lt h), zero_pow ha, zero_pow hm0,
      hecke_phase_norm_one]

private lemma dvd_sum_hecke_degrees (m : ℕ) : m ∣ ∑ x ∈ hecke_representatives m, relative_function_degree m x := by
  have hdisj : (m.divisorsAntidiagonal : Set (ℕ × ℕ)).PairwiseDisjoint
      fun ad ↦ (Finset.range ad.2).image fun b ↦ (ad.1, b, ad.2) := by
    intro ad _ add_lt_of_lt_1 _ eva_108
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b', -, h⟩ := Finset.mem_image.1 hx'
    simp only [Prod.mk.injEq] at h
    exact eva_108 (Prod.ext h.1 h.2.2).symm
  rw [hecke_representatives, Finset.sum_biUnion hdisj]
  refine Finset.dvd_sum fun ad eventually_det_norm_controls_sum ↦ ?_
  rw [Finset.sum_image fun b _ c _ h ↦ by simpa using h]
  simp only [relative_function_degree, Finset.sum_const, Finset.card_range, smul_eq_mul]
  obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.1 eventually_det_norm_controls_sum
  rcases le_total m (ad.1 ^ 2) with h | h
  · rw [max_eq_right h]
    exact ⟨ad.1, by rw [← hmul]; ring⟩
  · rw [max_eq_left h]
    exact dvd_mul_left _ _

theorem hecke_difference_product_meromorphic {m : ℕ} (hm : 0 < m) (hsq : ¬IsSquare m) :
    ∃ a : ℕ, ∃ c : ℕ → ℂ, ‖c 0‖ = 1 ∧ has_fourier_expansion_1 1 a c
      fun τ ↦ ∏ x ∈ hecke_representatives m, (upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action x τ)) := by
  obtain ⟨J, h_loc_12285, h_loc_16021, blo_104⟩ := exists_normalized_j_series
  have : NeZero m := ⟨hm.ne'⟩
  set f : ℍ → ℂ := fun τ ↦ ∏ x ∈ hecke_representatives m, (upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action x τ))
    with hf
  let G : ℂ → ℂ := fun t ↦ ∏ x ∈ hecke_representatives m, exists_s_integer_to_valuation_subring J m x t
  let E := ∑ x ∈ hecke_representatives m, relative_function_degree m x
  have h_loc_19712 : DifferentiableOn ℂ G (ball 0 1) :=
    DifferentiableOn.fun_finsetProd fun x hx ↦ differentiable_hecke_factor h_loc_12285 hm hx
  have hGf : ∀ τ : ℍ, G (qParam m τ) = qParam m τ ^ E * f τ := by
    intro τ
    simp only [G, f, E, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x hx ↦ hecke_factor_q_param blo_104 hm hx τ
  let e : ℕ → ℂ := fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n G 0
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : has_fourier_expansion_1 m E e f := by
    intro τ
    have hT : qParam m τ ∈ ball (0 : ℂ) 1 := by
      simpa using UpperHalfPlane.norm_qParam_lt_one m τ
    rw [← hGf]
    convert Complex.hasSum_taylorSeries_on_ball h_loc_19712 hT using 1
    ext n
    simp only [e, sub_zero, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have hper : ∀ τ, f (ModularGroup.T • τ) = f τ := by
    have h : ∀ σ, f σ = (upper_half_plane_polynomial m σ).eval (upper_half_plane_value_2 σ) := fun σ ↦ by
      simp [f, upper_half_plane_polynomial, Polynomial.eval_prod]
    intro τ
    rw [h, h, upper_half_plane_polynomial_invariant, modular_value_smul]
  have hE : E % m = 0 := Nat.mod_eq_zero_of_dvd (dvd_sum_hecke_degrees m)
  refine ⟨E / m, fun n ↦ e (m * n + E % m), ?_, parabolic_lie_automorphism_exp_of_nilpotent_ad.ten_variable_degree_induction hm hper⟩
  simp only [hE, mul_zero, add_zero, e, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    iteratedDeriv_zero, G, norm_prod]
  exact Finset.prod_eq_one fun x hx ↦ norm_hecke_factor_zero h_loc_16021 hsq hx

end PolynomialMinor
