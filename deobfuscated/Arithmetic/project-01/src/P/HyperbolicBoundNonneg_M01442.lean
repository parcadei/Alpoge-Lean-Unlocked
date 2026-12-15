import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.KobayashiChainSmulRight_M89908
import P.ExistsDifferentiableFactor_M79346

noncomputable section

open Metric Set Filter Topology

namespace w_arith.Hyperbolic_1.Log_1

open ContinuousDerivative_1 MeromorphicFunction_1

variable {N M : ℕ}

private theorem eval_smul_of_homogeneous_ternary {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d)
    (c : ℂ) (x : Space_1 N) : MvPolynomial.eval (c • x) p = c ^ d * MvPolynomial.eval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : (m.sum fun _ k => k) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.1 hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul, ← hd, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  ring

private theorem differentiable_mv_polynomial_eval (p : MvPolynomial (Fin N) ℂ) :
    Differentiable ℂ fun x : Space_1 N => MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (differentiable_apply i)

private theorem gauge_pos_of_ne_zero {x : Space_1 N} (hx : x ≠ 0) : 0 < exists_bounded_radical_certificate x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private theorem quadratic_value_smul_eq_sq_mul (c : ℂ) (v : Space_1 N) : exists_bounded_radical_certificate (c • v) = ‖c‖ ^ 2 * exists_bounded_radical_certificate v := by
  simp [exists_bounded_radical_certificate, mul_pow, Finset.mul_sum]

private theorem hyperbolic_bound_nonneg (v : Space_1 N) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private def weight_sequence_bounds (ρ : ℝ) (y x : Space_1 N) : ℝ :=
  ρ * ‖star y ⬝ᵥ x‖ ^ 2 - exists_bounded_radical_certificate ((exists_bounded_radical_certificate y : ℂ) • x - (star y ⬝ᵥ x) • y)

private theorem continuous_weight_sequence (ρ : ℝ) (y : Space_1 N) : Continuous (weight_sequence_bounds ρ y) := by
  show Continuous fun x => weight_sequence_bounds ρ y x
  simp only [weight_sequence_bounds, exists_bounded_radical_certificate, dotProduct]
  fun_prop

private theorem weight_bounds_smul (ρ : ℝ) (y x : Space_1 N) (c : ℂ) :
    weight_sequence_bounds ρ y (c • x) = ‖c‖ ^ 2 * weight_sequence_bounds ρ y x := by
  have h1 : (exists_bounded_radical_certificate y : ℂ) • (c • x) - (star y ⬝ᵥ (c • x)) • y =
      c • ((exists_bounded_radical_certificate y : ℂ) • x - (star y ⬝ᵥ x) • y) := by
    rw [dotProduct_smul, smul_eq_mul, smul_sub, smul_comm c (exists_bounded_radical_certificate y : ℂ) x, mul_smul]
  rw [weight_sequence_bounds, weight_sequence_bounds, h1, quadratic_value_smul_eq_sq_mul, dotProduct_smul, smul_eq_mul, norm_mul]
  ring

private theorem weight_bounds_smul_self (ρ : ℝ) (y : Space_1 N) (c : ℂ) :
    weight_sequence_bounds ρ y (c • y) = ρ * ‖c‖ ^ 2 * exists_bounded_radical_certificate y ^ 2 := by
  have h_loc_7969 : star y ⬝ᵥ y = (exists_bounded_radical_certificate y : ℂ) := by
    simp [dotProduct, exists_bounded_radical_certificate, Complex.conj_mul']
  have h0 : (exists_bounded_radical_certificate y : ℂ) • (c • y) - (star y ⬝ᵥ (c • y)) • y = 0 := by
    rw [dotProduct_smul, h_loc_7969, smul_smul, smul_eq_mul, mul_comm c, sub_self]
  rw [weight_sequence_bounds, h0, dotProduct_smul, h_loc_7969, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hyperbolic_bound_nonneg y)]
  simp [exists_bounded_radical_certificate]
  ring

private theorem weight_sequence_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') (y x : Space_1 N) : weight_sequence_bounds ρ y x ≤ weight_sequence_bounds ρ' y x := by
  unfold weight_sequence_bounds
  gcongr

private theorem radical_bound_add_le (u v : Space_1 N) : exists_bounded_radical_certificate (u + v) ≤ 2 * exists_bounded_radical_certificate u + 2 * exists_bounded_radical_certificate v := by
  unfold exists_bounded_radical_certificate
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := norm_add_le (u i) (v i)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖u i‖ - ‖v i‖), norm_nonneg (u i), norm_nonneg (v i), norm_nonneg (u i + v i)]

private theorem radical_le_dim_mul_norm_sq (v : Space_1 N) : exists_bounded_radical_certificate v ≤ N * ‖v‖ ^ 2 := by
  unfold exists_bounded_radical_certificate
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by gcongr; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private theorem norm_le_sqrt_energy (v : Space_1 N) : ‖v‖ ≤ Real.sqrt (exists_bounded_radical_certificate v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)

private theorem normalized_vector_bound {y x : Space_1 N} (hy : 0 < exists_bounded_radical_certificate y) {ρ : ℝ} (hρ : ρ ≤ exists_bounded_radical_certificate y / 4)
    (hx : 0 < weight_sequence_bounds ρ y x) : star y ⬝ᵥ x ≠ 0 ∧ exists_bounded_radical_certificate ((star y ⬝ᵥ x)⁻¹ • x) ≤ 3 / exists_bounded_radical_certificate y ∧
      1 / (4 * exists_bounded_radical_certificate y) ≤ exists_bounded_radical_certificate ((star y ⬝ᵥ x)⁻¹ • x) := by
  unfold weight_sequence_bounds at hx
  set l := star y ⬝ᵥ x with h_arg_66
  have hl : l ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    nlinarith [hyperbolic_bound_nonneg ((exists_bounded_radical_certificate y : ℂ) • x - (0 : ℂ) • y)]
  set Z := l⁻¹ • x
  set W := (exists_bounded_radical_certificate y : ℂ) • Z - y
  have hW : (exists_bounded_radical_certificate y : ℂ) • x - l • y = l • W := by
    ext i
    simp only [W, Z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  have exc_100 : 0 < ‖l‖ ^ 2 := by positivity
  have h_lt_1233 : exists_bounded_radical_certificate W < ρ := by
    rw [hW, quadratic_value_smul_eq_sq_mul] at hx
    nlinarith
  have h_loc_6305 : exists_bounded_radical_certificate ((exists_bounded_radical_certificate y : ℂ) • Z) = exists_bounded_radical_certificate y ^ 2 * exists_bounded_radical_certificate Z := by
    rw [quadratic_value_smul_eq_sq_mul, Complex.norm_real, Real.norm_of_nonneg hy.le]
  have height_linear_forms_le := radical_bound_add_le W y
  have hlo := radical_bound_add_le ((exists_bounded_radical_certificate y : ℂ) • Z) (-W)
  rw [show W + y = (exists_bounded_radical_certificate y : ℂ) • Z by simp [W], h_loc_6305] at height_linear_forms_le
  rw [show (exists_bounded_radical_certificate y : ℂ) • Z + -W = y by simp [W], h_loc_6305,
    show exists_bounded_radical_certificate (-W) = exists_bounded_radical_certificate W by simpa using quadratic_value_smul_eq_sq_mul (-1) W] at hlo
  have h0 := hyperbolic_bound_nonneg W
  refine ⟨hl, ?_, ?_⟩
  · rw [le_div_iff₀ hy]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

private theorem fiber_integral_of_positive_weights (hG : PrimeFamilyEstimates) {y : Space_1 N} (hy : y ≠ 0) {ρ : ℝ}
    (hρ : ρ ≤ exists_bounded_radical_certificate y / 4) : ∃ K : ℝ, ∀ (X : ℂ → Space_1 N) (s : ℝ), 0 < s → DifferentiableOn ℂ X (ball 0 s) →
      (∀ z ∈ ball (0 : ℂ) s, 0 < weight_sequence_bounds ρ y (X z)) → measurable_fiber_integral_sum (X 0) (deriv X 0) ≤ K / s ^ 2 := by
  have hny : 0 < exists_bounded_radical_certificate y := gauge_pos_of_ne_zero hy
  refine ⟨48 * N, fun X s hs hX h_mem_156 => ?_⟩
  set l : Space_1 N → ℂ := fun x => star y ⬝ᵥ x with h_arg_66
  have h_diff_61 : Differentiable ℂ l := by
    simp only [h_arg_66, dotProduct]
    fun_prop
  set Z : ℂ → Space_1 N := fun z => (l (X z))⁻¹ • X z with h_arg_7554
  have hb := fun z hz => normalized_vector_bound hny hρ (h_mem_156 z hz)
  have h0s : (0 : ℂ) ∈ ball (0 : ℂ) s := mem_ball_self hs
  have h_diff_62 : DifferentiableOn ℂ (fun z => l (X z)) (ball 0 s) := h_diff_61.comp_differentiableOn hX
  have h_diff_52 : DifferentiableOn ℂ Z (ball 0 s) :=
    (h_diff_62.inv fun z hz => (hb z hz).1).smul hX
  have h_diff : DifferentiableAt ℂ Z 0 := h_diff_52.differentiableAt (isOpen_ball.mem_nhds h0s)
  have hlo_200 : DifferentiableAt ℂ (fun z => l (X z)) 0 := h_diff_62.differentiableAt (isOpen_ball.mem_nhds h0s)
  have heq : (fun z => l (X z) • Z z) =ᶠ[𝓝 0] X := by
    filter_upwards [isOpen_ball.mem_nhds h0s] with z hz
    simp only [Z]
    rw [smul_smul, mul_inv_cancel₀ (show l (X z) ≠ 0 from (hb z hz).1), one_smul]
  have has_deriv_at_radial_eval : deriv X 0 = l (X 0) • deriv Z 0 + deriv (fun z => l (X z)) 0 • Z 0 :=
    ((hlo_200.hasDerivAt.smul h_diff.hasDerivAt).congr_of_eventuallyEq heq.symm).deriv
  have h_loc_24386 : X 0 = l (X 0) • Z 0 := heq.eq_of_nhds.symm
  obtain ⟨hl, h_le_5444, h_arg_8921⟩ := hb 0 h0s
  have h_lt_305 : 0 < exists_bounded_radical_certificate (Z 0) := lt_of_lt_of_le (by positivity) h_arg_8921
  have hZne : Z 0 ≠ 0 := fun h => by simp [h, exists_bounded_radical_certificate] at h_lt_305
  obtain ⟨-, -, h_le_7658, hinv⟩ := ((hG N 0).2 (Z 0) hZne).2 (deriv Z 0)
  have hf : measurable_fiber_integral_sum (X 0) (deriv X 0) = measurable_fiber_integral_sum (Z 0) (deriv Z 0) := by
    have h1 := hinv (l (X 0)) (deriv (fun z => l (X z)) 0) hl
    rw [← h_loc_24386, ← has_deriv_at_radial_eval] at h1
    exact h1
  set T := Real.sqrt (3 / exists_bounded_radical_certificate y)
  have det_eq_weight_two_minor : 0 < s / 2 := half_pos hs
  have h_loc_19099 : closedBall (0 : ℂ) (s / 2) ⊆ ball 0 s := closedBall_subset_ball (half_lt_self hs)
  have nonvanishing_on_closed_ball_of_frequently : closure (ball (0 : ℂ) (s / 2)) ⊆ ball 0 s := by rwa [closure_ball _ det_eq_weight_two_minor.ne']
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le det_eq_weight_two_minor (h_diff_52.mono nonvanishing_on_closed_ball_of_frequently).diffContOnCl
    (C := T) fun z hz => (norm_le_sqrt_energy _).trans (Real.sqrt_le_sqrt
      (hb z (h_loc_19099 (sphere_subset_closedBall hz))).2.1)
  have polynomial_relation_iff : T ^ 2 = 3 / exists_bounded_radical_certificate y := Real.sq_sqrt (by positivity)
  have has_deriv_at_linear_mul_difference : ‖deriv Z 0‖ ^ 2 ≤ (T / (s / 2)) ^ 2 := by gcongr
  have hN := radical_le_dim_mul_norm_sq (deriv Z 0)
  have hfd := h_le_7658
  rw [hf]
  calc measurable_fiber_integral_sum (Z 0) (deriv Z 0) ≤ exists_bounded_radical_certificate (deriv Z 0) / exists_bounded_radical_certificate (Z 0) := hfd
    _ ≤ exists_bounded_radical_certificate (deriv Z 0) * (4 * exists_bounded_radical_certificate y) := by
        rw [div_le_iff₀ h_lt_305]
        have := hyperbolic_bound_nonneg (deriv Z 0)
        rw [div_le_iff₀ (by positivity)] at h_arg_8921
        nlinarith
    _ ≤ N * (T / (s / 2)) ^ 2 * (4 * exists_bounded_radical_certificate y) := by
        gcongr
        exact hN.trans (by gcongr)
    _ = 48 * N / s ^ 2 := by
        rw [div_pow, polynomial_relation_iff]
        field_simp
        ring

private theorem eq_zero_of_energy_eq_zero {x : Space_1 N} (hx : exists_bounded_radical_certificate x = 0) : x = 0 := by
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 hx i (Finset.mem_univ _)
  simpa using h

private theorem exists_normalized_smul_1 (intermediate_field_matrix_2 : analytic_section_differentiability_condition) {n : ℕ} {C : Cone N n} {x : Space_1 N} (hx : x ∈ C.homogeneous_system_of_integral_extension) :
    ∃ s : ℂ, s ≠ 0 ∧ s⁻¹ • x ∈ C.homogeneous_system_of_integral_extension ∧ exists_bounded_radical_certificate (s⁻¹ • x) = 1 ∧ x = s • (s⁻¹ • x) := by
  have hpos := gauge_pos_of_ne_zero hx.1
  have hs : (Real.sqrt (exists_bounded_radical_certificate x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hpos)
  refine ⟨Real.sqrt (exists_bounded_radical_certificate x), hs, (((intermediate_field_matrix_2 N n C).2.2 x hx).1 _ (inv_ne_zero hs)).1, ?_, ?_⟩
  · rw [quadratic_value_smul_eq_sq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

private theorem cone_scalar_invariance_criterion (intermediate_field_matrix_2 : analytic_section_differentiability_condition) {n : ℕ} {C : Cone N n} {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension)
    {Q : Space_1 N → Prop} (hQ : IsClosed {x | Q x}) (hQs : ∀ x ∈ C.homogeneous_system_of_integral_extension, ∀ c : ℂ, c ≠ 0 → Q (c • x) → Q x)
    (h_ne_zero_775 : ∀ c : ℂ, c ≠ 0 → ¬ Q (c • y)) : ∃ ρ > 0, ∀ x ∈ C.homogeneous_system_of_integral_extension, 0 ≤ weight_sequence_bounds ρ y x → ¬ Q x := by
  set Z := {x ∈ C.homogeneous_system_of_integral_extension | exists_bounded_radical_certificate x = 1} ∩ {x | Q x} with h_arg_7554
  have int_109 : IsCompact Z := (intermediate_field_matrix_2 N n C).1.inter_right hQ
  set g : Space_1 N → ℝ := fun x => exists_bounded_radical_certificate ((exists_bounded_radical_certificate y : ℂ) • x - (star y ⬝ᵥ x) • y) with h_arg_11927
  set f : Space_1 N → ℝ := fun x => ‖star y ⬝ᵥ x‖ ^ 2 with h_arg_5757
  have h_loc_7995 : ∀ ρ x, weight_sequence_bounds ρ y x = ρ * f x - g x := fun ρ x => rfl
  have mem_bot_of_is_algebraic : Continuous g := by
    have h1 := continuous_weight_sequence 0 y
    have : g = fun x => - weight_sequence_bounds 0 y x := by funext x; simp [h_loc_7995, f]
    rw [this]; exact h1.neg
  have hfc : Continuous f := by
    have h1 := (continuous_weight_sequence 1 y).add mem_bot_of_is_algebraic
    have : f = fun x => weight_sequence_bounds 1 y x + g x := by funext x; simp [h_loc_7995]
    rw [this]; exact h1
  have h_lt_599 : ∀ x ∈ Z, 0 < g x := by
    rintro x ⟨⟨hx, hx1⟩, hQx⟩
    rcases (show (0 : ℝ) ≤ g x from Finset.sum_nonneg fun _ _ => by positivity).lt_or_eq with h | h
    · exact h
    exfalso
    have h0 := eq_zero_of_energy_eq_zero h.symm
    have hny : (exists_bounded_radical_certificate y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (gauge_pos_of_ne_zero hy.1).ne'
    have hxy : x = ((exists_bounded_radical_certificate y : ℂ)⁻¹ * (star y ⬝ᵥ x)) • y := by
      rw [mul_smul, ← sub_eq_zero.1 h0, smul_smul, inv_mul_cancel₀ hny, one_smul]
    have hc : (exists_bounded_radical_certificate y : ℂ)⁻¹ * (star y ⬝ᵥ x) ≠ 0 := by
      intro hc
      rw [hc, zero_smul] at hxy
      rw [hxy] at hx1
      simp [exists_bounded_radical_certificate] at hx1
    exact h_ne_zero_775 _ hc (hxy ▸ hQx)
  obtain ⟨ρ, hρ, h_loc_1613⟩ : ∃ ρ > 0, ∀ x ∈ Z, weight_sequence_bounds ρ y x < 0 := by
    rcases Z.eq_empty_or_nonempty with hE | eva_108
    · exact ⟨1, one_pos, by simp [hE]⟩
    obtain ⟨summand_witt_lift, hxm, stable_subspace_of_commuting_span⟩ := int_109.exists_isMinOn eva_108 mem_bot_of_is_algebraic.continuousOn
    obtain ⟨xM, h_loc_19113, hmax⟩ := int_109.exists_isMaxOn eva_108 hfc.continuousOn
    have hm := h_lt_599 summand_witt_lift hxm
    have hB : 0 ≤ f xM := by positivity
    refine ⟨g summand_witt_lift / (f xM + 1), by positivity, fun x hx => ?_⟩
    rw [h_loc_7995]
    have h1 : f x ≤ f xM := hmax hx
    have h2 : g summand_witt_lift ≤ g x := stable_subspace_of_commuting_span hx
    have h3 : g summand_witt_lift / (f xM + 1) * f x ≤ g summand_witt_lift / (f xM + 1) * f xM := by gcongr
    have h4 : g summand_witt_lift / (f xM + 1) * f xM < g summand_witt_lift := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨ρ, hρ, fun x hx hw hQx => ?_⟩
  obtain ⟨s, hs, hx1, hn1, hxs⟩ := exists_normalized_smul_1 intermediate_field_matrix_2 hx
  have h_loc_3705 : Q (s⁻¹ • x) := hQs _ hx1 s hs (hxs ▸ hQx)
  have hw1 := h_loc_1613 _ ⟨⟨hx1, hn1⟩, h_loc_3705⟩
  rw [hxs, weight_bounds_smul] at hw
  have : 0 < ‖s‖ ^ 2 := by positivity
  nlinarith

private theorem differentiable_homogeneous_map_estimate (intermediate_field_matrix_2 : analytic_section_differentiability_condition) {n : ℕ} {C : Cone N n} {S Δ : Set (Space_1 M)}
    (h_mem_2445 : ∀ p ∈ S, ∀ c : ℂ, c ≠ 0 → c • p ∈ S) (h_loc_1195 : height_exceptional_set_condition S Δ) {A : Space_1 N → Space_1 M} {d : ℕ}
    (hA : Differentiable ℂ A) (hAs : ∀ (c : ℂ) x, A (c • x) = c ^ d • A x) {U : Set (Space_1 N)}
    (hU : IsOpen U) (h_le_13 : ∀ x ∈ C.homogeneous_system_of_integral_extension ∩ U, A x ∈ S) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (hyU : y ∈ U)
    (h_arg_13632 : A y ∉ Δ) {ρ : ℝ} (hρ : 0 < ρ) (h_mem_156 : ∀ x ∈ C.homogeneous_system_of_integral_extension, 0 ≤ weight_sequence_bounds ρ y x → x ∈ U)
    (hinj : ∀ x ∈ C.homogeneous_system_of_integral_extension, x ∈ U → ∀ c : ℂ, A x = c • A y → ∃ μ : ℂ, μ ≠ 0 ∧ x = μ • y) :
    ∃ δ > 0, ∀ x ∈ C.homogeneous_system_of_integral_extension, weight_sequence_bounds ρ y x = 0 → ∀ c : ℂ, c ≠ 0 → ∀ L, ProjectiveKobayashiChain S L (A y) (c • A x) → δ ≤ L := by
  by_contra hcon
  simp only [not_exists, not_and, not_forall, not_le] at hcon
  set K := {x ∈ C.homogeneous_system_of_integral_extension | exists_bounded_radical_certificate x = 1} ∩ {x | weight_sequence_bounds ρ y x = 0} with h_loc_10744
  have hK : IsCompact K := (intermediate_field_matrix_2 N n C).1.inter_right (isClosed_eq (continuous_weight_sequence ρ y) continuous_const)
  have hseq : ∀ k : ℕ, ∃ u ∈ K, ∃ L < 1 / ((k : ℝ) + 1), ProjectiveKobayashiChain S L (A y) (A u) := by
    intro k
    obtain ⟨x, hx, hw, c, hc, L, hL, h_le_7039⟩ := hcon (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨s, hs, hx1, hn1, hxs⟩ := exists_normalized_smul_1 intermediate_field_matrix_2 hx
    refine ⟨s⁻¹ • x, ⟨⟨hx1, hn1⟩, ?_⟩, L, h_le_7039, ?_⟩
    · show weight_sequence_bounds ρ y (s⁻¹ • x) = 0
      rw [weight_bounds_smul, hw, mul_zero]
    · have h2 := kobayashi_chain_smul_right hL (inv_ne_zero (mul_ne_zero hc (pow_ne_zero d hs)))
      have e1 : (c * s ^ d)⁻¹ * c * s ^ d = 1 := by
        rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hc (pow_ne_zero d hs))]
      rwa [hxs, hAs, smul_smul, smul_smul, e1, one_smul] at h2
  choose u hu L hL hch using hseq
  obtain ⟨xs, hxs, φ, hφ, hlim⟩ := hK.tendsto_subseq hu
  have h_mem_2183 : xs ∈ C.homogeneous_system_of_integral_extension := hxs.1.1
  have h_mem_47 : xs ∈ U := h_mem_156 xs h_mem_2183 (le_of_eq hxs.2.symm)
  have h_loc_6373 : Filter.Tendsto (u ∘ φ) Filter.atTop (𝓝[C.homogeneous_system_of_integral_extension] xs) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Filter.Eventually.of_forall fun k => (hu (φ k)).1.1⟩
  have house_zero_2 : ∀ ε > 0, ∃ L < ε, ProjectiveKobayashiChain S L (A y) (A xs) := by
    intro ε hε
    have exi_115 := h_loc_6373.eventually (homogeneous_differentiable_map_open_set intermediate_field_matrix_2 h_mem_2445 hA hAs hU h_le_13 h_mem_2183 h_mem_47 (half_pos hε))
    have h_loc_18716 : ∀ᶠ k in Filter.atTop, 1 / ((φ k : ℝ) + 1) < ε / 2 := by
      obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (half_pos hε)
      refine Filter.eventually_atTop.2 ⟨k₀, fun k hk => lt_of_le_of_lt ?_ hk₀⟩
      have : (k₀ : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ.id_le k)
      gcongr
    obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ := (exi_115.and h_loc_18716).exists
    obtain ⟨L', hL', h_loc_9530⟩ := (val_151 1 one_ne_zero).2
    rw [one_smul] at h_loc_9530
    exact ⟨L (φ k) + L', by linarith [hL (φ k)], kobayashi_chain_trans (hch (φ k)) h_loc_9530⟩
  rcases h_loc_1195 (A y) (h_le_13 y ⟨hy, hyU⟩) (A xs) (h_le_13 xs ⟨h_mem_2183, h_mem_47⟩) house_zero_2 with ⟨c, hc⟩ | ⟨h_mem_1263, -⟩
  · obtain ⟨μ, hμ, h_le_4022⟩ := hinj xs h_mem_2183 h_mem_47 c hc
    have h1 : weight_sequence_bounds ρ y xs = 0 := hxs.2
    rw [h_le_4022, weight_bounds_smul_self] at h1
    have hny := gauge_pos_of_ne_zero hy.1
    have : 0 < ρ * ‖μ‖ ^ 2 * exists_bounded_radical_certificate y ^ 2 := by positivity
    linarith
  · exact h_arg_13632 h_mem_1263

private theorem exists_small_log_ratio {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ε < 1 ∧ ∀ s : ℝ, 0 ≤ s → s < ε → Real.log ((1 + s) / (1 - s)) < δ := by
  have hc : ContinuousAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) 0 := by
    refine ContinuousAt.log ?_ (by norm_num)
    exact (continuous_const.add continuous_id).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt (by norm_num)
  obtain ⟨ε₀, hε₀, hε⟩ := Metric.continuousAt_iff.1 hc δ hδ
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun s hs0 hs => ?_⟩
  have h1 := hε (x := s) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; exact hs.trans_le (min_le_left _ _))
  simp only [add_zero, sub_zero, div_one, Real.log_one, Real.dist_eq] at h1
  exact (le_abs_self _).trans_lt h1

private theorem smul_mem_parity_reduction (intermediate_field_matrix_2 : analytic_section_differentiability_condition) {n : ℕ} (C : Pair N n) {x : Space_1 N} (hx : x ∈ C.paired_bounds_of_parity_reduction)
    {c : ℂ} (hc : c ≠ 0) : c • x ∈ C.paired_bounds_of_parity_reduction := by
  have hcx : c • x ∈ C.homogeneous_system_of_integral_extension := (((intermediate_field_matrix_2 N n C.toCone).2.2 x hx.1).1 c hc).1
  refine ⟨hcx, ((C.fibre _ hcx).2.2.2.2).1 fun V hV => ?_⟩
  have hVx : C.HomogeneousOppositeMap x V := by
    have := (((intermediate_field_matrix_2 N n C.toCone).2.2 (c • x) hcx).1 c⁻¹ (inv_ne_zero hc)).2 V hV
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  obtain ⟨c', hc'⟩ := ((C.fibre x hx.1).2.2.2.2).2 hx.2 V hVx
  refine ⟨(c ^ C.e)⁻¹ • c', ?_⟩
  rw [← hc']
  funext l
  simp only [coordinate_representation_binop, Pi.smul_apply, smul_eq_mul, eval_smul_of_homogeneous_ternary (C.degrees.1 _ l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hce : c ^ C.e ≠ 0 := pow_ne_zero _ hc
  field_simp

theorem projective_chain_condition_holds : projective_chain_condition := by
  intro hG intermediate_field_matrix_2 N n M e e' C S Δ a₀ b h hS0 h_mem_2445 h_loc_1195 he hb ha hloc hab y hy hhy h_arg_13632
  set A : Space_1 N → Space_1 M := fun x i => MvPolynomial.eval x (a₀ i) with h_arg_14139
  set B : Space_1 M → Space_1 N := fun q l => MvPolynomial.eval q (b l) with h_arg_4920
  have valuation_test_element : Differentiable ℂ A := differentiable_pi.2 fun i => differentiable_mv_polynomial_eval (a₀ i)
  have hAs : ∀ (c : ℂ) x, A (c • x) = c ^ e' • A x := fun c x => funext fun i => by
    simp [A, eval_smul_of_homogeneous_ternary (ha i)]
  have hBs : ∀ (c : ℂ) q, B (c • q) = c ^ e • B q := fun c q => funext fun l => by
    simp [B, eval_smul_of_homogeneous_ternary (hb l)]
  have hBA : ∀ x ∈ C.homogeneous_system_of_integral_extension, B (A x) = MvPolynomial.eval x h • x := fun x hx => funext fun l => by
    simpa [B, A] using hab x hx l
  have hB0 : B 0 = 0 := by
    have := hBs 0 0
    rwa [zero_smul, zero_pow he.ne', zero_smul] at this
  have h_mem_2259 : ∀ x ∈ C.paired_bounds_of_parity_reduction, A x ∈ insert 0 S := by
    intro x hx
    obtain ⟨a, haS, hrel⟩ := hloc x hx
    by_cases h0 : A x = 0
    · exact Or.inl h0
    refine Or.inr (mem_of_proportional hS0 h_mem_2445 haS h0 fun i j => ?_)
    simpa [A] using hrel x hx.1 i j
  set U : Set (Space_1 N) := {x | MvPolynomial.eval x h ≠ 0} ∩ {x | ∃ l, MvPolynomial.eval x (C.transform_ideal_list_2 l) ≠ 0}
    with h_arg_1752
  have hU : IsOpen U := by
    refine (isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const).inter ?_
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun l => isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have h_le_13 : ∀ x ∈ C.homogeneous_system_of_integral_extension ∩ U, A x ∈ S := by
    rintro x ⟨hx, hxU⟩
    rcases h_mem_2259 x ⟨hx, hxU.2⟩ with h0 | h0
    · exfalso
      have h1 := hBA x hx
      rw [show A x = 0 from h0, hB0] at h1
      exact smul_ne_zero hxU.1 hx.1 h1.symm
    · exact h0
  have h_mem_1423 : ∀ x ∈ C.homogeneous_system_of_integral_extension, ∀ c : ℂ, c ≠ 0 → c • x ∈ C.homogeneous_system_of_integral_extension := fun x hx c hc =>
    (((intermediate_field_matrix_2 N n C.toCone).2.2 x hx).1 c hc).1
  have hUs : ∀ x ∈ C.homogeneous_system_of_integral_extension, ∀ c : ℂ, c ≠ 0 → x ∈ U → c • x ∈ U := by
    intro x hx c hc hxU
    refine ⟨fun hcx => ?_, (smul_mem_parity_reduction intermediate_field_matrix_2 C ⟨hx, hxU.2⟩ hc).2⟩
    have h1 := hBA (c • x) (h_mem_1423 x hx c hc)
    rw [hAs, hBs, hBA x hx] at h1
    have h2 : MvPolynomial.eval (c • x) h = 0 := hcx
    rw [h2, zero_smul, smul_smul] at h1
    exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hc)) hxU.1) hx.1 h1
  have hyU : y ∈ U := ⟨hhy, hy.2⟩
  obtain ⟨ρ₁, h_le_7006, h_arg_3072⟩ := cone_scalar_invariance_criterion intermediate_field_matrix_2 hy.1 (Q := fun x => x ∉ U) hU.isClosed_compl
    (fun x hx c hc hQ hxU => hQ (hUs x hx c hc hxU))
    (fun c hc hQ => hQ (hUs y hy.1 c hc hyU))
  have hny : 0 < exists_bounded_radical_certificate y := gauge_pos_of_ne_zero hy.1.1
  set ρ := min ρ₁ (exists_bounded_radical_certificate y / 4) with h_loc_19799
  have h_lt_505 : 0 < ρ := lt_min h_le_7006 (by positivity)
  have h_mem_156 : ∀ x ∈ C.homogeneous_system_of_integral_extension, 0 ≤ weight_sequence_bounds ρ y x → x ∈ U := fun x hx hw =>
    not_not.1 (h_arg_3072 x hx (hw.trans (weight_sequence_mono (min_le_left _ _) y x)))
  have hinj : ∀ x ∈ C.homogeneous_system_of_integral_extension, x ∈ U → ∀ c : ℂ, A x = c • A y → ∃ μ : ℂ, μ ≠ 0 ∧ x = μ • y := by
    intro x hx hxU c hc
    have h1 := hBA x hx
    rw [hc, hBs, hBA y hy.1, smul_smul] at h1
    refine ⟨(MvPolynomial.eval x h)⁻¹ * (c ^ e * MvPolynomial.eval y h), ?_, ?_⟩
    · rintro h0
      apply hx.1
      have h3 : c ^ e * MvPolynomial.eval y h = 0 :=
        (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hxU.1)
      have h2 : MvPolynomial.eval x h • x = 0 := by
        rw [← h1, h3, zero_smul]
      exact (smul_eq_zero.1 h2).resolve_left hxU.1
    · rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ hxU.1, one_smul]
  obtain ⟨δ, hδ, h_loc_4882⟩ := differentiable_homogeneous_map_estimate intermediate_field_matrix_2 h_mem_2445 h_loc_1195 valuation_test_element hAs hU h_le_13 hy.1 hyU h_arg_13632 h_lt_505 h_mem_156 hinj
  obtain ⟨ε, hε0, congruent_one_pow, h_arg_3265⟩ := exists_small_log_ratio (half_pos hδ)
  obtain ⟨K, hK⟩ := fiber_integral_of_positive_weights hG hy.1.1 (min_le_right _ _)
  refine ⟨K / (ε / 2) ^ 2, ?_⟩
  have hwy : 0 < weight_sequence_bounds ρ y y := by
    have h1 := weight_bounds_smul_self ρ y 1
    rw [one_smul, norm_one] at h1
    rw [h1]
    positivity
  have h_lt_42 : ∀ᶠ x in 𝓝 y, 0 < weight_sequence_bounds ρ y x :=
    (continuous_weight_sequence ρ y).continuousAt.eventually (lt_mem_nhds hwy)
  have h_loc_17698 := homogeneous_differentiable_map_open_set intermediate_field_matrix_2 h_mem_2445 valuation_test_element hAs hU h_le_13 hy.1 hyU (half_pos hδ)
  rw [eventually_nhdsWithin_iff] at h_loc_17698
  filter_upwards [h_lt_42, h_loc_17698] with x hx1 hx2
  intro X hX h_loc_24386
  have h_mem_775 : x ∈ C.homogeneous_system_of_integral_extension := h_loc_24386 ▸ (hX.2 0 (mem_ball_self one_pos)).1
  set F : ℂ → Space_1 M := fun z => A (X z) with h_loc_13165
  have hF : DifferentiableOn ℂ F (ball 0 1) := valuation_test_element.comp_differentiableOn hX.1
  have h_mem_2241 : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S := fun z hz => h_mem_2259 _ (hX.2 z hz)
  have h_mem_1669 : ∀ z ∈ ball (0 : ℂ) 1, ∃ E : ℂ → Space_1 M, ContinuousAt E z ∧ E z ∈ S ∧
      ∀ᶠ ζ in 𝓝 z, ∀ i j, E ζ i * F ζ j = E ζ j * F ζ i := by
    intro z hz
    obtain ⟨a, haS, hrel⟩ := hloc (X z) (hX.2 z hz)
    have eventually_det_norm_controls_sum : Differentiable ℂ fun x : Space_1 N => fun i => MvPolynomial.eval x (a i) :=
      differentiable_pi.2 fun i => differentiable_mv_polynomial_eval (a i)
    refine ⟨fun ζ i => MvPolynomial.eval (X ζ) (a i),
      eventually_det_norm_controls_sum.continuous.continuousAt.comp (hX.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)), haS, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
    intro i j
    simpa [F, A] using hrel (X ζ) (hX.2 ζ hζ).1 i j
  have h_mem_2387 : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ U → F z ≠ 0 := fun z hz h_loc_11508 h0 =>
    hS0 (h0 ▸ h_le_13 (X z) ⟨(hX.2 z hz).1, h_loc_11508⟩)
  have hxU : x ∈ U := h_mem_156 x h_mem_775 hx1.le
  have hF0 : F 0 ≠ 0 := h_mem_2387 0 (mem_ball_self one_pos) (h_loc_24386 ▸ hxU)
  obtain ⟨G, h_loc_19712, h_le_6322, h_loc_23403⟩ := exists_differentiable_factor hS0 h_mem_2445 hF h_mem_2241 h_mem_1669 hF0 (r := 1 / 2) (by norm_num)
  have h_lt_963 : ε / 2 < 1 / 2 := by linarith
  have combine_arithmetic_bounds : ∀ z ∈ ball (0 : ℂ) (ε / 2), 0 < weight_sequence_bounds ρ y (X z) := by
    intro z hz
    by_contra hle'
    have hle := not_lt.1 hle'
    have coordinate_height_bound_one : ∀ t ∈ Icc (0 : ℝ) 1, ((t : ℂ) • z) ∈ ball (0 : ℂ) (ε / 2) := by
      intro t ht
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; exact ht.2
        _ < ε / 2 := by rw [one_mul]; exact hz
    have hsub : ball (0 : ℂ) (ε / 2) ⊆ ball 0 1 := ball_subset_ball (by linarith)
    have hcont : ContinuousOn (fun t : ℝ => weight_sequence_bounds ρ y (X ((t : ℂ) • z))) (Icc 0 1) := by
      refine (continuous_weight_sequence ρ y).comp_continuousOn ?_
      refine (hX.1.continuousOn.mono hsub).comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) • z).continuousOn
        (fun t ht => coordinate_height_bound_one t ht)
    have h_loc_5964 : (0 : ℝ) ∈ Icc (weight_sequence_bounds ρ y (X (((1 : ℝ) : ℂ) • z))) (weight_sequence_bounds ρ y (X (((0 : ℝ) : ℂ) • z))) := by
      refine ⟨by simpa using hle, ?_⟩
      simpa [h_loc_24386] using hx1.le
    obtain ⟨t, ht, hwt⟩ := intermediate_value_Icc' zero_le_one hcont h_loc_5964
    set w : ℂ := (t : ℂ) • z with h_arg_5646
    have hw : w ∈ ball (0 : ℂ) (ε / 2) := coordinate_height_bound_one t ht
    have hw1 : w ∈ ball (0 : ℂ) 1 := hsub hw
    have h_mem_1231 : X w ∈ C.homogeneous_system_of_integral_extension := (hX.2 w hw1).1
    have h_mem_1579 : X w ∈ U := h_mem_156 _ h_mem_1231 (le_of_eq hwt.symm)
    obtain ⟨bounded_weighted_family_estimate, h_loc_8932, h_loc_2234⟩ := h_loc_23403 w (ball_subset_ball h_lt_963.le hw) (h_mem_2387 w hw1 h_mem_1579)
    obtain ⟨c0, hc0, hne_106⟩ := h_loc_23403 0 (mem_ball_self (by norm_num)) hF0
    obtain ⟨L₁, hL₁, hch₁⟩ := (hx2 h_mem_775 c0 hc0).1
    have is_unit_of_matrix_base_change : ∀ z' ∈ ball (0 : ℂ) 1, (1 / 2 : ℂ) * z' ∈ ball (0 : ℂ) (1 / 2) := by
      intro z' hz'
      rw [mem_ball_zero_iff] at hz' ⊢
      rw [norm_mul]
      norm_num
      linarith
    have hD : DifferentiableOn ℂ (fun z' => G ((1 / 2 : ℂ) * z')) (ball 0 1) :=
      h_loc_19712.comp (by fun_prop) is_unit_of_matrix_base_change
    have h_mem_2232 : ∀ z' ∈ ball (0 : ℂ) 1, G ((1 / 2 : ℂ) * z') ∈ S := fun z' hz' => h_le_6322 _ (is_unit_of_matrix_base_change z' hz')
    have exists_norm_reduction : ‖(2 : ℂ) * w‖ < ε := by
      rw [mem_ball_zero_iff] at hw
      rw [norm_mul]
      norm_num
      linarith
    have hch₂ := kobayashi_chain_of_disc (fun z' => G ((1 / 2 : ℂ) * z')) hD h_mem_2232 (a := 2 * w) (c := 1)
      (exists_norm_reduction.trans congruent_one_pow) one_ne_zero
    have hD0 : G ((1 / 2 : ℂ) * 0) = c0 • A x := by
      rw [mul_zero, hne_106]
      simp [F, h_loc_24386]
    have h_loc_21159 : (1 : ℂ) • G ((1 / 2 : ℂ) * (2 * w)) = bounded_weighted_family_estimate • A (X w) := by
      rw [one_smul, show (1 / 2 : ℂ) * (2 * w) = w by ring, h_loc_2234]
    rw [hD0, h_loc_21159] at hch₂
    have hch := kobayashi_chain_trans hch₁ hch₂
    have hei_109 := h_loc_4882 (X w) h_mem_1231 hwt bounded_weighted_family_estimate h_loc_8932 _ hch
    have exh_100 := h_arg_3265 ‖(2 : ℂ) * w‖ (norm_nonneg _) exists_norm_reduction
    linarith
  have hXs : DifferentiableOn ℂ X (ball 0 (ε / 2)) := hX.1.mono (ball_subset_ball (by linarith))
  have := hK X (ε / 2) (by positivity) hXs combine_arithmetic_bounds
  rwa [h_loc_24386] at this

end w_arith.Hyperbolic_1.Log_1
