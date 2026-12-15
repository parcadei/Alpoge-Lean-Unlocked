import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w_arith.Hyperbolic_1

variable {n : ℕ}

private lemma hyperbolic_bound_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma norm_coordinate_le_one_add_bound (ξ : Space_1 n) (j : Fin n) : ‖ξ j‖ ≤ 1 + exists_bounded_radical_certificate ξ := by
  have h : ‖ξ j‖ ^ 2 ≤ exists_bounded_radical_certificate ξ :=
    Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [sq_nonneg (‖ξ j‖ - 1)]

private lemma exists_boundary_eval_norm_le (P : MvPolynomial (Fin n) ℂ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ξ : Space_1 n, ‖MvPolynomial.eval ξ P‖ ≤ c * (1 + exists_bounded_radical_certificate ξ) ^ P.totalDegree := by
  refine ⟨∑ d ∈ P.support, ‖P.coeff d‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  have h1 : 1 ≤ 1 + exists_bounded_radical_certificate ξ := le_add_of_nonneg_right (hyperbolic_bound_nonneg ξ)
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  gcongr
  calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ ≤ ∏ i ∈ d.support, (1 + exists_bounded_radical_certificate ξ) ^ d i :=
        by
          gcongr with i
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_coordinate_le_one_add_bound ξ i) _
    _ = (1 + exists_bounded_radical_certificate ξ) ^ (∑ i ∈ d.support, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + exists_bounded_radical_certificate ξ) ^ P.totalDegree := pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)

private lemma eval_nested_polynomial_smul (c : ℂ) (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : Space_1 n × ℂ) :
    eval_nested_mv_polynomial (c • S) p = c * eval_nested_mv_polynomial S p := by
  have : c • S = Polynomial.C (MvPolynomial.C c) * S := by
    ext1 d
    rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul, MvPolynomial.smul_eq_C_mul]
  rw [this, eval_nested_mv_polynomial, eval_nested_mv_polynomial, Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.eval_C]

private lemma eval_nested_polynomial_sum_smul {k : ℕ} (c : Fin k → ℂ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ))
    (p : Space_1 n × ℂ) : eval_nested_mv_polynomial (∑ i, c i • S i) p = ∑ i, c i * eval_nested_mv_polynomial (S i) p := by
  rw [eval_nested_mv_polynomial, Polynomial.eval₂_finsetSum]
  exact Finset.sum_congr rfl fun i _ => eval_nested_polynomial_smul (c i) (S i) p

private lemma tangent_minor_radical_certificate (Z : SeparatingFormFamily n) {N e : ℕ}
    {X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)} (hX : X 0 = Polynomial.C (Z.scaled_ball_mean_le_integral ^ e))
    {p : Space_1 n × ℂ} (hp : p ∈ Z.homogeneous_system_of_integral_extension) : 1 ≤ exists_bounded_radical_certificate (Z.tangent_minor_cross_identity X e p) := by
  have h0 : Z.tangent_minor_cross_identity X e p 0 = 1 := by
    rw [SeparatingFormFamily.tangent_minor_cross_identity, hX, eval_nested_mv_polynomial, Polynomial.eval₂_C, map_pow]
    exact div_self (pow_ne_zero _ hp.2)
  have := Finset.single_le_sum (f := fun i => ‖Z.tangent_minor_cross_identity X e p i‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ 0)
  simpa [exists_bounded_radical_certificate, h0] using this

theorem analytic_measure_estimate_4 : auxiliary_hypothesis_1 := by
  intro h_arg_5123 h_arg_10365 h_arg_11423 n N e b Z X w a A hn ha h_loc_24386 hw h_le_4465 C
  obtain ⟨a₀, ha₀⟩ := h_arg_5123 n Z w hn hw
  obtain ⟨τ, hτ, exi_115⟩ := ha₀ C
  obtain ⟨e₀, he₀⟩ := h_arg_11423 n Z
  obtain ⟨E, E', hE⟩ := h_arg_10365 n N e a₀ Z X h_loc_24386
  obtain ⟨c, -, hc⟩ := exists_boundary_eval_norm_le (Z.scaled_ball_mean_le_integral ^ e₀)
  set D := (Z.scaled_ball_mean_le_integral ^ e₀).totalDegree
  refine ⟨τ, hτ, E' + 2 * D, ?_⟩
  filter_upwards [exi_115] with m hm
  obtain ⟨k, h, hk, hh, hind⟩ := hm
  set j := ⌈(m : ℝ) * (a + τ)⌉₊
  have key : ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) ℂ), S.natDegree < Z.eqn.natDegree ∧
      (∀ p ∈ Z.homogeneous_system_of_integral_extension, eval_nested_mv_polynomial S p =
        MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral ^ e₀ * (MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral ^ E * h i p)) ∧
      ∃ B : ℝ, ∀ p ∈ Z.homogeneous_system_of_integral_extension, ‖eval_nested_mv_polynomial S p‖ ^ 2 * exists_bounded_radical_certificate (Z.tangent_minor_cross_identity X e p) ^ (b * m) ≤
        B * (1 + exists_bounded_radical_certificate p.1) ^ (j + (E' + 2 * D)) := by
    intro i
    obtain ⟨h_loc_23680, hsq⟩ := hh i
    obtain ⟨B, hB⟩ := hE (h i) (fun p => m * w p + τ * m * Real.log (1 + exists_bounded_radical_certificate p.1)) (b * m) j
      (m * A) h_loc_23680 hsq (fun p hp => by
        have hL : 0 ≤ Real.log (1 + exists_bounded_radical_certificate p.1) := Real.log_nonneg (by linarith [hyperbolic_bound_nonneg p.1])
        have h1 := mul_le_mul_of_nonneg_left (h_le_4465 p hp) (Nat.cast_nonneg (α := ℝ) m)
        have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil ((m : ℝ) * (a + τ))) hL
        push_cast
        nlinarith [h1, h2])
    have hDE : Z.complex_kernel_condition fun p => MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral ^ E * h i p := by
      intro U t ht
      exact (((AnalyticOnNhd.eval_mvPolynomial Z.scaled_ball_mean_le_integral).differentiableOn.mono (subset_univ U)).pow
        E).mul (h_loc_23680 U t ht)
    obtain ⟨S, h_mem_2329, hS⟩ := he₀ _ hDE ⟨max B 0 + 1, j + E', fun p hp => by
      have hR : 1 ≤ exists_bounded_radical_certificate (Z.tangent_minor_cross_identity X e p) ^ (b * m) := one_le_pow₀ (tangent_minor_radical_certificate Z h_loc_24386 hp)
      have hP : 1 ≤ (1 + exists_bounded_radical_certificate p.1) ^ (j + E') :=
        one_le_pow₀ (le_add_of_nonneg_right (hyperbolic_bound_nonneg p.1))
      have h_loc_19980 := hB p hp
      set x := ‖MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral ^ E * h i p‖
      have hx : x ^ 2 ≤ max B 0 * (1 + exists_bounded_radical_certificate p.1) ^ (j + E') := by
        calc x ^ 2 ≤ x ^ 2 * exists_bounded_radical_certificate (Z.tangent_minor_cross_identity X e p) ^ (b * m) := le_mul_of_one_le_right (sq_nonneg _) hR
          _ ≤ B * (1 + exists_bounded_radical_certificate p.1) ^ (j + E') := h_loc_19980
          _ ≤ max B 0 * (1 + exists_bounded_radical_certificate p.1) ^ (j + E') :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      nlinarith [sq_nonneg (x - 1)]⟩
    refine ⟨S, h_mem_2329, hS, c ^ 2 * max B 0, fun p hp => ?_⟩
    have h_loc_19980 := hB p hp
    have hcp := hc p.1
    rw [map_pow] at hcp
    have hR : 0 ≤ exists_bounded_radical_certificate (Z.tangent_minor_cross_identity X e p) ^ (b * m) := pow_nonneg (hyperbolic_bound_nonneg _) _
    have hQ : 0 ≤ (1 + exists_bounded_radical_certificate p.1) := by linarith [hyperbolic_bound_nonneg p.1]
    rw [hS p hp, norm_mul, mul_pow, mul_assoc]
    calc ‖MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral ^ e₀‖ ^ 2 *
          (‖MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral ^ E * h i p‖ ^ 2 * exists_bounded_radical_certificate (Z.tangent_minor_cross_identity X e p) ^ (b * m))
        ≤ (c * (1 + exists_bounded_radical_certificate p.1) ^ D) ^ 2 * (max B 0 * (1 + exists_bounded_radical_certificate p.1) ^ (j + E')) := by
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hcp 2)
            (h_loc_19980.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (by positivity) (by positivity)
      _ = c ^ 2 * max B 0 * (1 + exists_bounded_radical_certificate p.1) ^ (j + (E' + 2 * D)) := by ring
  choose S h_mem_2329 h_arg_3262 h_arg_4577 using key
  refine ⟨k, S, hk, ?_, fun i => ⟨h_mem_2329 i, h_arg_4577 i⟩⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have house_zero_2 : ∀ p ∈ Z.homogeneous_system_of_integral_extension, ∑ i, g i * h i p = 0 := by
    intro p hp
    have h0 := congrArg (fun T => eval_nested_mv_polynomial T p) hg
    simp only [eval_nested_polynomial_sum_smul] at h0
    have hz : eval_nested_mv_polynomial (0 : Polynomial (MvPolynomial (Fin n) ℂ)) p = 0 := by
      simp [eval_nested_mv_polynomial]
    rw [hz] at h0
    have hΔ : MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral ^ e₀ * MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral ^ E ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp.2) (pow_ne_zero _ hp.2)
    have : MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral ^ e₀ * MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral ^ E *
        ∑ i, g i * h i p = 0 := by
      rw [Finset.mul_sum, ← h0]
      exact Finset.sum_congr rfl fun i _ => by rw [h_arg_3262 i p hp]; ring
    exact (mul_eq_zero.mp this).resolve_left hΔ
  intro i
  exact congrFun (hind g house_zero_2) i

end w_arith.Hyperbolic_1
