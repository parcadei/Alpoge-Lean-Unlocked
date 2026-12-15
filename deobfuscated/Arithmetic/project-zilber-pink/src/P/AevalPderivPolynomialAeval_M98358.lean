import Mathlib
import P.ExistsColumnChoiceForDetProduct_M10184

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K

open Set ContinuousLinearMap

namespace complex_sequence_estimate

section
variable {X Y : Type} {C : ScaledLaurentMonomialData X} {D : ScaledLaurentMonomialData Y} {d e : ℕ} {f g : X → ℂ}

theorem pull (φ : Y → X) (h1 : MapsTo φ D.U C.U) (h2 : ∀ g ∈ C.G, (fun y => g (φ y)) ∈ D.G) {f : X → ℝ}
    (h : GeneratedDegreeBound C d f) : GeneratedDegreeBound D d fun y => f (φ y) := by
  induction h with
  | const c => exact .const c
  | gen h => exact .gen (h2 _ h)
  | add _ _ h h' => exact h.add h'
  | mul _ _ h h' => exact h.mul h'
  | mono h _ h' => exact h'.mono h
  | congr h _ h' => exact h'.congr fun y hy => h _ (h1 hy)

theorem exists_spanning_families_of_power_bound (r : X → ℂ) {f : X → ℝ} (h : GeneratedDegreeBound C d f) : GeneratedDegreeBound (C.exists_spanning_families_of_power_bound r) d f :=
  pull (C := C) (D := C.exists_spanning_families_of_power_bound r) id (fun _ h => h) (fun _ h => .inr (.inr h)) h

theorem ext {f : X → ℝ} (h : GeneratedDegreeBound C d f) : GeneratedDegreeBound (C.ext ℂ) d fun p => f p.1 :=
  pull (C := C) (D := C.ext ℂ) Prod.fst (fun _ h => h.1) (fun g h => .inl ⟨g, h, rfl⟩) h

theorem differential_order_of_spanning_family (r : X → ℂ) (h : differential_order_condition_1 C d f) : differential_order_condition_1 (C.exists_spanning_families_of_power_bound r) d f := fun l => exists_spanning_families_of_power_bound r (h l)
theorem exists_valuation_residue_factorization (h : differential_order_condition_1 C d f) : differential_order_condition_1 (C.ext ℂ) d fun p => f p.1 := fun l => ext (h l)
theorem differential_order_snd_1 : differential_order_condition_1 (C.ext ℂ) 1 fun p => p.2 := fun l => .gen (.inr ⟨l, rfl⟩)
theorem mono (h : differential_order_condition_1 C d f) (h' : d ≤ e := by norm_num) : differential_order_condition_1 C e f := fun l => (h l).mono h'
theorem algebraic_relation_of_cofinite_specializations (c : ℂ) : differential_order_condition_1 C d fun _ => c := fun _ => (GeneratedDegreeBound.const _).mono d.zero_le
theorem valuation_minor_bound (h : differential_order_condition_1 C d f) (h' : ∀ x ∈ C.U, g x = f x) : differential_order_condition_1 C d g :=
  fun l => (h l).congr fun x hx => congrArg l (h' x hx)
theorem add (h : differential_order_condition_1 C d f) (h' : differential_order_condition_1 C d g) : differential_order_condition_1 C d fun x => f x + g x :=
  fun l => ((h l).add (h' l)).congr fun _ _ => map_add l _ _
theorem coeff_mul_sub_extremes_mem (h : differential_order_condition_1 C d f) (c : ℂ) : differential_order_condition_1 C d fun x => c * f x := fun l => h (l.comp (mul ℝ ℂ c))

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem mul_generator_pow (shifted_commutator_sandwich_eq_zero : coordinate_field) (h : differential_order_condition_1 C d f) (h' : differential_order_condition_1 C e g) : differential_order_condition_1 C (d + e) fun x => f x * g x :=
  (shifted_commutator_sandwich_eq_zero X C).2.2.2.2.2.2 d e f g h h'
theorem self (shifted_commutator_sandwich_eq_zero : coordinate_field) (r : X → ℂ) : differential_order_condition_1 (C.exists_spanning_families_of_power_bound r) 1 r :=
  ((shifted_commutator_sandwich_eq_zero X _).2.2.2.1 1 r).2 ⟨.gen (.inl rfl), .gen (.inr (.inl rfl))⟩

end

variable {D : ScaledLaurentMonomialData ℂ} {r r' : ℂ → ℂ}

theorem bijective_smul_differential_pow {L : ℂ →L[ℝ] ℂ} {w : ℂ} (hw : w ≠ 0) (h : ∀ e, L e = w * e) : Function.Bijective L :=
  (funext h : ⇑L = _) ▸ mulLeft_bijective₀ w hw

theorem smooth_transition_chain_rule {U : Set ℂ} (hU : IsOpen U) (h : ∀ z ∈ U, HasDerivAt r (r' z) z) : ContDiffOn ℝ 1 r U :=
  (DifferentiableOn.contDiffOn (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
    hU).restrict_scalars ℝ

theorem aev_100 (shifted_commutator_sandwich_eq_zero : coordinate_field) (hs : ∀ z ∈ D.U, complex_normalization_constant * complex_transform z ≠ 0) (hN : ControlledMovingFrame D 10 complex_real_linear_map) (h : differential_order_condition_1 D 2 r)
    (h' : DifferentiableOn ℂ r D.U) : ∃ r', differential_order_condition_1 D 12 r' ∧ ∀ z ∈ D.U, HasDerivAt r (complex_normalization_constant * complex_transform z * r' z) z :=
  have h1 := fun z hz => h'.hasDerivAt (hN.smooth.1.mem_nhds (x := z) hz)
  ⟨fun z => (complex_normalization_constant * complex_transform z)⁻¹ * deriv r z, fun l => ((shifted_commutator_sandwich_eq_zero ℂ D).2.1 10 complex_real_linear_map 2 _ hN (h l) 1).congr fun z hz => by
    rw [show fderiv ℝ (fun x => l (r x)) z = _ from (l.hasFDerivAt.comp z (h1 z hz).complexToReal_fderiv).fderiv]
    simp [complex_real_linear_map, mul_comm], fun z hz => (h1 z hz).congr_deriv (mul_inv_cancel_left₀ (hs z hz) _).symm⟩

theorem controlled_moving_frame_of_spanning_family (mul_106 : smooth_map_condition_1) (hs : ∀ z ∈ D.U, complex_normalization_constant * complex_transform z ≠ 0) (hN : ControlledMovingFrame D 20 complex_real_linear_map)
    (h : ∀ z ∈ D.U, HasDerivAt r (complex_normalization_constant * complex_transform z * r' z) z) (h' : differential_order_condition_1 (D.exists_spanning_families_of_power_bound r) 20 r') : ControlledMovingFrame (D.exists_spanning_families_of_power_bound r) 20 complex_real_linear_map :=
  (mul_106.1 ℂ D 20 complex_real_linear_map).2.1 r hN (smooth_transition_chain_rule hN.smooth.1 h) fun e => valuation_minor_bound (coeff_mul_sub_extremes_mem h' e) fun z hz => by
    have := hs z hz
    rw [(h z hz).complexToReal_fderiv.fderiv]
    change _ * (_ * e) = _
    generalize complex_normalization_constant * complex_transform z = w at *
    field_simp

theorem con_101 (dot_product_ad_eq : controlled_differential_factorization_prod_map) (mul_ad_eq_zero_of_weights : smooth_map_condition_1) (differential_generating_system_2 : scalar_condition_1) (hs : ∀ z ∈ D.U, complex_normalization_constant * complex_transform z ≠ 0) (hN : ControlledMovingFrame D 20 complex_real_linear_map)
    (hr : ContDiffOn ℝ 1 r D.U) {g : ℂ × ℂ → ℝ} (hg : GeneratedDegreeBound (D.ext ℂ) 2 g) {c μ A B : ℂ × ℂ → ℂ}
    (hc : ContDiffOn ℝ 1 c {p | p.1 ∈ D.U ∧ 0 < g p}) (hA : differential_order_condition_1 (D.ext ℂ) 30 A) (hB : differential_order_condition_1 (D.ext ℂ) 30 B)
    {k : ℕ} (hk : k ≤ 30) {G : Fin k → ℂ × ℂ → ℝ} (hG : ∀ i, GeneratedDegreeBound (D.ext ℂ) 2 (G i))
    (H : ∀ p : ℂ × ℂ, p.1 ∈ D.U → 0 < g p → μ p ≠ 0 ∧ B p ≠ 0 ∧ (∀ i, |G i p| ≤ 1) ∧ ∃ c' μ' : ℂ × ℂ →L[ℝ] ℂ,
      HasFDerivAt c c' p ∧ HasFDerivAt μ μ' p ∧ ∀ ζ, c' ζ = μ p * (A p * (complex_normalization_constant * complex_transform p.1) * ζ.1 + B p * ζ.2) ∧
        |(μ' ζ / μ p).im| ≤ ∑ i, |fderiv ℝ (G i) p ζ|) (h0 : ∀ z ∈ D.U, 0 < g (z, r z) ∧ c (z, r z) = 0)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {C : ScaledLaurentMonomialData X}
    {ξ : X → X →L[ℝ] X} {b : ℕ → ℕ} (hC : ControlledMovingFrame C 30 ξ) (h : Monotone b ∧ differential_valuation_family_bound (C.witt_filtration_finset_prod D) b) :
    (Monotone fun M => 1 * (M + 30) ^ 4 * b ((M + 30) ^ 11)) ∧
      differential_valuation_family_bound (C.witt_filtration_finset_prod (D.exists_spanning_families_of_power_bound r)) fun M => 1 * (M + 30) ^ 4 * b ((M + 30) ^ 11) := by
  have h1 := (dot_product_ad_eq ℂ ℂ D 20 complex_real_linear_map (by norm_num) hN).2.1
  have h2 := (mul_ad_eq_zero_of_weights.1 _ _ _ _).2.2 2 g h1.smooth hg ((mul_ad_eq_zero_of_weights.1 _ _ _ _).1 30 (by norm_num)
    ((dot_product_ad_eq _ ℂ _ 20 _ (by norm_num) h1).1 2 g hg).1)
  rw [show {x | x ∈ (D.ext ℂ).U ∧ 0 < g x} = {p | p.1 ∈ D.U ∧ 0 < g p} by simp [ScaledLaurentMonomialData.ext]] at h2
  have h3 : ∀ {d f}, GeneratedDegreeBound (D.ext ℂ) d f → GeneratedDegreeBound ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).exists_column_choice_for_det_product g).G⟩ d f :=
    pull (C := D.ext ℂ) (D := ⟨_, ((D.ext ℂ).exists_column_choice_for_det_product g).G⟩) id (fun _ h => ⟨And.left h, trivial⟩) fun _ h => .inr h
  choose h4 h5 abv_100 c' μ' h7 h_loc_9582 h_loc_102 using H
  refine ⟨fun M N e => Nat.mul_le_mul (by gcongr) (h.1 (by gcongr)), differential_generating_system_2 X C D 1 b ξ _ r g c le_rfl h.1 hC
    hN.smooth hr hg h2 ⟨hc, μ, fun p => (A p * (complex_normalization_constant * complex_transform p.1)) • fst ℝ ℂ ℂ + B p • snd ℝ ℂ ℂ, k, G, hk,
      fun p hp => (h_loc_9582 p hp.1 hp.2).differentiableAt.differentiableWithinAt,
      fun p hp => ⟨h4 p hp.1 hp.2, fun ζ => (h7 p hp.1 hp.2).fderiv ▸ (h_loc_102 p hp.1 hp.2 ζ).1⟩,
      fun e => valuation_minor_bound (fun l => h3 (add (coeff_mul_sub_extremes_mem hA e.1) (coeff_mul_sub_extremes_mem hB e.2) l)) fun p hp => ?_,
      fun i => ⟨h3 ((hG i).mono (by norm_num)), fun p hp => (abv_100 p hp.1 hp.2 i).trans_eq Nat.cast_one.symm⟩,
      fun p hp ζ => (h_loc_9582 p hp.1 hp.2).fderiv ▸ (h_loc_102 p hp.1 hp.2 ζ).2⟩ (fun z hz => ⟨(h0 z hz).1, (h0 z hz).2,
      bijective_smul_differential_pow (mul_ne_zero (h4 (z, _) hz (h0 z hz).1) (h5 (z, _) hz (h0 z hz).1)) fun e => ?_⟩) h.2⟩
  · change _ * (_ * e.1) + _ * e.2 = _
    rw [mul_assoc, mul_inv_cancel_left₀ (hs _ hp.1), mul_comm, mul_comm (B p)]
  · rw [show fderiv ℝ (fun y => c (z, y)) _ = _ from ((h7 (z, _) hz (h0 z hz).1).comp _
      (hasFDerivAt_prodMk_right z (r z))).fderiv]
    simp [(h_loc_102 _ _ _ _).1, mul_assoc]

theorem up {N x k : ℕ} (hN : 100 ≤ N) (h : x ≤ N ^ (k + 1)) : x ^ 11 + 100 ≤ N ^ ((k + 1) * 11 + 1) := by
  have h1 := Nat.pow_le_pow_left h 11
  have h2 := Nat.le_self_pow (n := (k + 1) * 11) (by omega) N
  rw [← pow_mul] at h1
  rw [pow_succ N]
  nlinarith

theorem pairing_bound_of_geometric_decay {κ s L L' T' y q e e' w : ℂ} (hκ : ‖κ‖ ≤ 1) (h0 : κ * s ≠ 0) (hL : ‖L‖ ≤ 1 / 4) (hy : ‖y‖ ≤ 1)
    (hq : 1 / 2 ≤ ‖q‖) : |((κ * s * (-(2 * q) / (q ^ 2) ^ 2 * -(κ * (L * e' + y * (L' * e) - T' * e))) +
      (q ^ 2)⁻¹ * (κ * (s * w * e))) / (κ * s * (q ^ 2)⁻¹)).im| ≤
      |e'.re| + (|e'.im| + (|(w * e).im| + 4 * (‖L'‖ + ‖T'‖) * ‖e‖)) := by
  have h1 : q ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2 := left_ne_zero_of_mul h0
  have h3 := right_ne_zero_of_mul h0
  have h4 := norm_mul_le_of_le hκ (norm_sub_le_of_le (norm_add_le_of_le (norm_mul_le_of_le hL (le_refl ‖e'‖))
    (norm_mul_le_of_le hy (norm_mul_le L' e))) (norm_mul_le T' e))
  generalize κ * (L * e' + y * (L' * e) - T' * e) = x at h4
  have h5 : ‖2 * x / q‖ ≤ 4 * ‖x‖ := by
    rw [norm_div, norm_mul, div_le_iff₀ (by linarith), Complex.norm_ofNat]
    nlinarith [norm_nonneg x]
  rw [show _ / (κ * s * (q ^ 2)⁻¹) = w * e + 2 * x / q by field_simp; ring, Complex.add_im]
  linarith [abs_add_le (w * e).im (2 * x / q).im, Complex.abs_im_le_norm (2 * x / q),
    Complex.norm_le_abs_re_add_abs_im e']

end complex_sequence_estimate

open complex_sequence_estimate

theorem complex_sequence_estimate_of_scalar : complex_block_matrix → coordinate_field → smooth_action_condition_2 → differential_order_extension_from_graph → controlled_differential_factorization_prod_map → smooth_map_condition_1 → scalar_condition_1 → complex_sequence_estimate := by
  rintro ⟨eventually_eq_of_equal_invariants, -⟩ shifted_commutator_sandwich_eq_zero - analytic_growth_bound_of_local_estimates dot_product_ad_eq mul_ad_eq_zero_of_weights differential_generating_system_2 D ⟨hU, hB, hN, p2, projection_eq_of_bracket_eq_zero, frame_residual, lam, h_loc_24045, a, g, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, d1, d2, hg, H⟩
  replace eventually_eq_of_equal_invariants := fun z hz => eventually_eq_of_equal_invariants z (hU hz)
  have t0 : complex_normalization_constant ≠ 0 := Complex.two_pi_I_ne_zero
  have hs := fun z hz => mul_ne_zero t0 (eventually_eq_of_equal_invariants z hz).1
  have hO := hN.smooth.1
  have analytic_at_of_local_condition := fun z hz => left_ne_zero_of_mul_eq_one (H z hz).1
  obtain ⟨Y, AnalyticPolynomials_1, DedekindArithmetic_10⟩ := aev_100 shifted_commutator_sandwich_eq_zero hs hN bracket_quadratic_form_le d1
  obtain ⟨Λ, h_loc_22879, h_arg_12267⟩ := aev_100 shifted_commutator_sandwich_eq_zero hs hN definable_formula_exists_arrays d2
  obtain ⟨Λ', h_arg_13777, h_arg_7352⟩ := aev_100 shifted_commutator_sandwich_eq_zero hs hN eva_104 ((d2.inv analytic_at_of_local_condition).congr fun z hz => eq_inv_of_mul_eq_one_right (H z hz).1)
  have paired_coordinate_locus_1 := fun z hz => (eventually_eq_of_equal_invariants z hz).2.2.2.2.1
  have has_prescribed_valuation_weights_1 := fun z hz => (eventually_eq_of_equal_invariants z hz).2.2.2.2.2.2.2.1
  obtain ⟨r, hr⟩ : ∃ r, r = fun z => (commute_or_bounded_common_multiple z - frame_residual z) * h_loc_24045 z := ⟨_, rfl⟩
  have tendsto_inv_pow_at_top_zero : ∀ z ∈ D.U, commute_or_bounded_common_multiple z = frame_residual z + lam z * r z := fun z hz => by
    rw [hr, mul_left_comm, (H z hz).1]; ring
  have r1 := mul_generator_pow shifted_commutator_sandwich_eq_zero (differential_order_of_spanning_family r definable_formula_exists_arrays) (self shifted_commutator_sandwich_eq_zero r)
  have r2 : differential_order_condition_1 (D.exists_spanning_families_of_power_bound r) 3 commute_or_bounded_common_multiple := valuation_minor_bound (add (mono (differential_order_of_spanning_family r bracket_quadratic_form_le)) r1) tendsto_inv_pow_at_top_zero
  have add_le_mul_add_div : ∀ z ∈ D.U, HasDerivAt r (complex_normalization_constant * complex_transform z * ((-1 / 12 * (commute_or_bounded_common_multiple z * commute_or_bounded_common_multiple z + prod_ratio_le_of_pointwise_le z) + -1 * Y z) * h_loc_24045 z +
      lam z * r z * Λ' z)) z := fun z hz => (hr ▸ ((has_prescribed_valuation_weights_1 z hz).fun_sub (DedekindArithmetic_10 z hz)).fun_mul (h_arg_7352 z hz) :
    HasDerivAt r _ z).congr_deriv (by rw [sub_eq_of_eq_add' (tendsto_inv_pow_at_top_zero z hz)]; ring)
  have mul_vec_eq_zero_of_det_ne_zero : ∀ z ∈ D.U, HasDerivAt (fun z => (complex_transform z)⁻¹) (complex_normalization_constant * complex_transform z * (-1 / 6 * ((complex_transform z)⁻¹ * commute_or_bounded_common_multiple z))) z :=
    fun z hz => ((paired_coordinate_locus_1 z hz).fun_inv (eventually_eq_of_equal_invariants z hz).1).congr_deriv (by have := (eventually_eq_of_equal_invariants z hz).1; field_simp)
  have is_compatible_lie_extension := (mul_ad_eq_zero_of_weights.1 _ _ _ _).1 20 (by norm_num) hN
  have exists_symplectic_action_with_shift := controlled_moving_frame_of_spanning_family mul_ad_eq_zero_of_weights hs is_compatible_lie_extension add_le_mul_add_div (mono (add (mono (mul_generator_pow shifted_commutator_sandwich_eq_zero (add (mono (coeff_mul_sub_extremes_mem (add (mul_generator_pow shifted_commutator_sandwich_eq_zero r2 r2)
    (mono (differential_order_of_spanning_family r p2))) _)) (coeff_mul_sub_extremes_mem (differential_order_of_spanning_family r AnalyticPolynomials_1) _)) (differential_order_of_spanning_family r eva_104))) (mul_generator_pow shifted_commutator_sandwich_eq_zero r1 (differential_order_of_spanning_family r h_arg_13777))))
  have N2 := controlled_moving_frame_of_spanning_family mul_ad_eq_zero_of_weights (D := D.exists_spanning_families_of_power_bound r) hs exists_symplectic_action_with_shift mul_vec_eq_zero_of_det_ne_zero (mono (coeff_mul_sub_extremes_mem (mul_generator_pow shifted_commutator_sandwich_eq_zero (self shifted_commutator_sandwich_eq_zero _) (differential_order_of_spanning_family _ r2)) _))
  have integral_block_form := controlled_moving_frame_of_spanning_family mul_ad_eq_zero_of_weights (D := (D.exists_spanning_families_of_power_bound r).exists_spanning_families_of_power_bound fun z => (complex_transform z)⁻¹) (r := id) (r' := fun z => complex_normalization_constant⁻¹ * (complex_transform z)⁻¹) hs N2
    (fun z hz => (hasDerivAt_id z).congr_deriv (by rw [← mul_inv, mul_inv_cancel₀ (hs z hz)]))
    (mono (coeff_mul_sub_extremes_mem (differential_order_of_spanning_family _ (self shifted_commutator_sandwich_eq_zero _)) _))
  have determinant_product_equations_of_pos := self shifted_commutator_sandwich_eq_zero (C := ((D.exists_spanning_families_of_power_bound r).exists_spanning_families_of_power_bound fun z => (complex_transform z)⁻¹).exists_spanning_families_of_power_bound id) complex_transform
  have det_102 := mul_generator_pow shifted_commutator_sandwich_eq_zero determinant_product_equations_of_pos (differential_order_of_spanning_family _ (differential_order_of_spanning_family _ (differential_order_of_spanning_family _ r2)))
  have dominates_ackermann_of_graded_generators := differential_order_of_spanning_family id (self shifted_commutator_sandwich_eq_zero (C := D.exists_spanning_families_of_power_bound r) fun z => (complex_transform z)⁻¹)
  have inv_seven_mem_valuation_subring := mul_generator_pow shifted_commutator_sandwich_eq_zero dominates_ackermann_of_graded_generators (mul_generator_pow shifted_commutator_sandwich_eq_zero dominates_ackermann_of_graded_generators dominates_ackermann_of_graded_generators)
  have extend_with_witnesses : ∀ i (p : ℂ × ℂ), p.1 ∈ D.U → ∀ ζ, fderiv ℝ (fun p : ℂ × ℂ => g i p.1) p ζ = fderiv ℝ (g i) p.1 ζ.1 :=
    fun i p hp ζ => DFunLike.congr_fun (((((shifted_commutator_sandwich_eq_zero ℂ D).1 hN.smooth ℝ 2 _ (((shifted_commutator_sandwich_eq_zero ℂ D).2.2.2.2.1 2 _).2
      (hg i))).differentiableOn one_ne_zero).hasFDerivAt (hO.mem_nhds hp)).comp p hasFDerivAt_fst).fderiv ζ
  have F : ∀ {f : ℂ → ℂ} {w} {p : ℂ × ℂ}, HasDerivAt f w p.1 → HasFDerivAt (fun p : ℂ × ℂ => f p.1)
    (w • fst ℝ ℂ ℂ) p := fun h => h.comp_hasFDerivAt _ hasFDerivAt_fst
  have cf : ∀ {f f' : ℂ → ℂ} {G : ℂ × ℂ → Prop}, (∀ z ∈ D.U, HasDerivAt f (f' z) z) →
      ContDiffOn ℝ 1 (fun p : ℂ × ℂ => f p.1) {p | p.1 ∈ D.U ∧ G p} :=
    fun h => (smooth_transition_chain_rule hO h).comp contDiffOn_fst fun _ h => h.1
  have logarithmic_error_bound_1 : ∀ z ∈ D.U, complex_normalization_constant * complex_transform z * (complex_transform z * commute_or_bounded_common_multiple z / 6) = complex_transform z * (complex_normalization_constant * component_mul_projection_apply z / 6) := fun z hz => by
    rw [commute_or_bounded_common_multiple, mul_div_cancel₀ _ (eventually_eq_of_equal_invariants z hz).1]; ring
  refine ⟨(((D.exists_spanning_families_of_power_bound r).exists_spanning_families_of_power_bound fun z => (complex_transform z)⁻¹).exists_spanning_families_of_power_bound id).exists_spanning_families_of_power_bound complex_transform, rfl, (mul_ad_eq_zero_of_weights.1 _ _ _ _).1 30 (by norm_num) (controlled_moving_frame_of_spanning_family mul_ad_eq_zero_of_weights
      hs integral_block_form paired_coordinate_locus_1 (mono (valuation_minor_bound (coeff_mul_sub_extremes_mem det_102 6⁻¹) fun _ _ => div_eq_inv_mul _ _))), mono (differential_order_of_spanning_family _ (self shifted_commutator_sandwich_eq_zero _)),
    mono (valuation_minor_bound det_102 fun z hz => (mul_div_cancel₀ _ (eventually_eq_of_equal_invariants z hz).1).symm),
    mono (valuation_minor_bound (mul_generator_pow shifted_commutator_sandwich_eq_zero (mul_generator_pow shifted_commutator_sandwich_eq_zero determinant_product_equations_of_pos determinant_product_equations_of_pos) (differential_order_of_spanning_family _ (differential_order_of_spanning_family _ (differential_order_of_spanning_family _ (differential_order_of_spanning_family _ p2))))) fun z hz => by
      have := (eventually_eq_of_equal_invariants z hz).1; rw [prod_ratio_le_of_pointwise_le]; field_simp),
    mono (valuation_minor_bound (mul_generator_pow shifted_commutator_sandwich_eq_zero (mul_generator_pow shifted_commutator_sandwich_eq_zero determinant_product_equations_of_pos (mul_generator_pow shifted_commutator_sandwich_eq_zero determinant_product_equations_of_pos determinant_product_equations_of_pos)) (differential_order_of_spanning_family _ (differential_order_of_spanning_family _ (differential_order_of_spanning_family _ (differential_order_of_spanning_family _ projection_eq_of_bracket_eq_zero))))) fun z hz => by
      have := (eventually_eq_of_equal_invariants z hz).1; rw [lift_compatibility_of_intertwining]; field_simp),
    valuation_minor_bound (differential_order_of_spanning_family _ (mul_generator_pow shifted_commutator_sandwich_eq_zero inv_seven_mem_valuation_subring inv_seven_mem_valuation_subring)) fun z hz => by rw [← (eventually_eq_of_equal_invariants z hz).2.1]; ring, fun X _ _ _ C ξ b hb hC hK => ?_⟩
  have hκ : ‖complex_normalization_constant / 12‖ ≤ 1 := by
    simp [complex_normalization_constant, abs_of_pos Real.pi_pos]
    linarith [Real.pi_le_four]
  have n1 : ∀ {y : ℂ}, 0 < 1 + -1 * (y.re * y.re + y.im * y.im) ↔ ‖y‖ < 1 := fun {y} => by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ← sq_lt_one_iff₀ (norm_nonneg y)]
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  have hq : ∀ p : ℂ × ℂ, p.1 ∈ D.U → ‖p.2‖ < 1 → 1 / 2 ≤ ‖1 - complex_normalization_constant / 12 * ((p.1 - a) * complex_transform p.1 * lam p.1 * p.2 -
      (p.1 - a) * complex_transform p.1 * (commute_or_bounded_common_multiple p.1 - frame_residual p.1))‖ := fun p h1 h2 => by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [sub_eq_of_eq_add' (tendsto_inv_pow_at_top_zero _ h1), ← mul_assoc, ← mul_sub, norm_one, hr]
    linarith [norm_mul_le_of_le hκ (norm_mul_le_of_le (H _ h1).2.2.2.1 (norm_sub_le_of_le h2.le (H _ h1).2.1.le))]
  have hq' := fun p h1 h2 => norm_pos_iff.1 (one_half_pos.trans_le (hq p h1 h2))
  have L2 := fun z hz => (((hasDerivAt_id' z).sub_const a).fun_mul (paired_coordinate_locus_1 z hz)).fun_mul (h_arg_12267 z hz)
  have adjoint_translation_formula := fun z hz => (((hasDerivAt_id' z).sub_const a).fun_mul (paired_coordinate_locus_1 z hz)).fun_mul
    ((has_prescribed_valuation_weights_1 z hz).fun_sub (DedekindArithmetic_10 z hz))
  have y2 := add (mono (exists_valuation_residue_factorization bracket_quadratic_form_le)) (mul_generator_pow shifted_commutator_sandwich_eq_zero (exists_valuation_residue_factorization definable_formula_exists_arrays) differential_order_snd_1)
  have K1 := con_101 dot_product_ad_eq mul_ad_eq_zero_of_weights differential_generating_system_2 hs is_compatible_lie_extension (smooth_transition_chain_rule hO add_le_mul_add_div) (g := fun p => 1 + -1 * (p.2.re * p.2.re + p.2.im * p.2.im))
    (((GeneratedDegreeBound.const 1).mono zero_le_two).add ((GeneratedDegreeBound.const _).mul (((differential_order_snd_1 Complex.reCLM).mul
      (differential_order_snd_1 Complex.reCLM)).add ((differential_order_snd_1 Complex.imCLM).mul (differential_order_snd_1 Complex.imCLM)))))
    (μ := fun p => complex_normalization_constant / 12 * complex_transform p.1 * ((1 - complex_normalization_constant / 12 * ((p.1 - a) * complex_transform p.1 * lam p.1 * p.2 -
      (p.1 - a) * complex_transform p.1 * (commute_or_bounded_common_multiple p.1 - frame_residual p.1))) ^ 2)⁻¹)
    ((((contDiffOn_const (c := complex_normalization_constant / 12)).mul (cf paired_coordinate_locus_1)).mul (((cf DedekindArithmetic_10).add ((cf h_arg_12267).mul contDiffOn_snd)).sub
      (cf has_prescribed_valuation_weights_1))).mul ((contDiffOn_const.sub (contDiffOn_const.mul (((cf L2).mul contDiffOn_snd).sub
        (cf adjoint_translation_formula)))).inv fun p hp => hq' p hp.1 (n1.1 hp.2)))
    (add (add (mono (exists_valuation_residue_factorization AnalyticPolynomials_1)) (mono (mul_generator_pow shifted_commutator_sandwich_eq_zero (exists_valuation_residue_factorization h_loc_22879) differential_order_snd_1)))
      (mono (coeff_mul_sub_extremes_mem (add (mul_generator_pow shifted_commutator_sandwich_eq_zero y2 y2) (mono (exists_valuation_residue_factorization p2))) 12⁻¹))) (mono (exists_valuation_residue_factorization definable_formula_exists_arrays)) (k := 5) (by norm_num)
    (G := Fin.cons (Complex.reCLM.comp (snd ℝ ℂ ℂ)) (Fin.cons (Complex.imCLM.comp (snd ℝ ℂ ℂ)) fun i p => g i p.1))
    (Fin.cases (mono differential_order_snd_1 one_le_two Complex.reCLM) (Fin.cases (mono differential_order_snd_1 one_le_two Complex.imCLM)
      fun i => ext (hg i)))
    (fun p h1 h2 => by
      have h3 := n1.1 h2
      have h4 := hq' p h1 h3
      have h5 := mul_ne_zero (div_ne_zero t0 (by norm_num : (12 : ℂ) ≠ 0)) (eventually_eq_of_equal_invariants _ h1).1
      have abv_100 := ((((F (L2 _ h1)).fun_mul hasFDerivAt_snd).fun_sub (F (adjoint_translation_formula _ h1))).const_mul (complex_normalization_constant / 12)).const_sub 1
      have h7 := (F (paired_coordinate_locus_1 _ h1)).const_mul (complex_normalization_constant / 12)
      have h_loc_9582 := (hasDerivAt_inv h4).comp_hasFDerivAt p abv_100
      have h_loc_102 := (HasDerivAt.fun_inv (c := fun x => x ^ 2) (hasDerivAt_pow 2 _)
        (pow_ne_zero 2 h4)).comp_hasFDerivAt p abv_100
      have hlo_156 := (h7.fun_mul (((F (DedekindArithmetic_10 _ h1)).fun_add ((F (h_arg_12267 _ h1)).fun_mul hasFDerivAt_snd)).fun_sub
        (F (has_prescribed_valuation_weights_1 _ h1)))).fun_mul h_loc_9582
      refine ⟨mul_ne_zero h5 (inv_ne_zero (pow_ne_zero 2 h4)), analytic_at_of_local_condition _ h1, Fin.cases
        ((Complex.abs_re_le_norm _).trans h3.le) (Fin.cases ((Complex.abs_im_le_norm _).trans h3.le)
          (H _ h1).2.2.1), _, _, hlo_156, (h7.fun_mul h_loc_102 :), fun ζ => ⟨?_, ?_⟩⟩
      · simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, coe_fst', coe_snd',
          Function.comp_apply]
        generalize hQ : (1 : ℂ) - complex_normalization_constant / 12 * _ = Q at h4
        rw [show Q⁻¹ = Q * (Q ^ 2)⁻¹ by field_simp]
        generalize (Q ^ 2)⁻¹ = W
        rw [← hQ]
        ring
      · rw [← (L2 _ h1).deriv, ← (adjoint_translation_formula _ h1).deriv, logarithmic_error_bound_1 _ h1, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, extend_with_witnesses _ p h1, ContinuousLinearMap.fderiv, Nat.add_one_sub_one,
          pow_one, Nat.cast_ofNat]
        exact (pairing_bound_of_geometric_decay hκ h5 (H _ h1).2.2.2.1 h3.le (hq p h1 h3)).trans
          (add_le_add_right (add_le_add_right ((H _ h1).2.2.2.2 ζ.1) _) _))
    (fun z hz => ⟨n1.2 (hr ▸ (H z hz).2.1), by simp only [← tendsto_inv_pow_at_top_zero z hz, sub_self, mul_zero, zero_mul]⟩) hC
    ⟨fun _ _ h => hb (Nat.add_le_add_right h 100), hB X C b hC.smooth hb hK⟩
  have K2 := con_101 dot_product_ad_eq mul_ad_eq_zero_of_weights differential_generating_system_2 (D := D.exists_spanning_families_of_power_bound r) hs exists_symplectic_action_with_shift (smooth_transition_chain_rule hO mul_vec_eq_zero_of_det_ne_zero) ((GeneratedDegreeBound.const 1).mono zero_le_two)
    (μ := fun p => complex_transform p.1) ((contDiffOn_snd.mul (cf paired_coordinate_locus_1)).sub (contDiffOn_const (c := 1)))
    (mono (coeff_mul_sub_extremes_mem (mul_generator_pow shifted_commutator_sandwich_eq_zero differential_order_snd_1 (exists_valuation_residue_factorization r2)) 6⁻¹)) (algebraic_relation_of_cofinite_specializations 1) (by norm_num) (fun i => ext (exists_spanning_families_of_power_bound r (hg i)))
    (fun p h1 _ => ⟨(eventually_eq_of_equal_invariants _ h1).1, one_ne_zero, (H _ h1).2.2.1, _, _,
      (hasFDerivAt_snd.fun_mul (F (paired_coordinate_locus_1 _ h1))).sub_const 1, F (paired_coordinate_locus_1 _ h1), fun ζ => ⟨by simp; ring, by
        simp only [extend_with_witnesses _ p h1, logarithmic_error_bound_1 _ h1, smul_apply, smul_eq_mul, mul_assoc (complex_transform _), mul_div_cancel_left₀ _ (eventually_eq_of_equal_invariants _ h1).1]
        exact (le_add_of_nonneg_right (by positivity)).trans ((H _ h1).2.2.2.2 ζ.1)⟩⟩)
    (fun z hz => ⟨one_pos, sub_eq_zero.2 (inv_mul_cancel₀ (eventually_eq_of_equal_invariants z hz).1)⟩) hC K1
  have prime_level_subgroup_1 := con_101 dot_product_ad_eq mul_ad_eq_zero_of_weights differential_generating_system_2 (D := (D.exists_spanning_families_of_power_bound r).exists_spanning_families_of_power_bound fun z => (complex_transform z)⁻¹) hs N2 contDiffOn_id
    ((GeneratedDegreeBound.const 1).mono zero_le_two) (μ := fun _ => 1) (contDiffOn_snd.sub contDiffOn_fst)
    (mono (coeff_mul_sub_extremes_mem (exists_valuation_residue_factorization (self shifted_commutator_sandwich_eq_zero _)) (-complex_normalization_constant⁻¹))) (algebraic_relation_of_cofinite_specializations 1) (G := Fin.elim0) (Nat.zero_le _) (fun i => i.elim0)
    (fun p h1 _ => ⟨one_ne_zero, one_ne_zero, fun i => i.elim0, _, _, hasFDerivAt_snd.fun_sub hasFDerivAt_fst,
      hasFDerivAt_const _ _, fun ζ => ⟨by
        rw [neg_mul, neg_mul, ← mul_inv, inv_mul_cancel₀ (hs _ h1)]; simp [neg_add_eq_sub], by simp⟩⟩)
    (fun z _ => ⟨one_pos, sub_self z⟩) hC K2
  have intermediate_field_analyticity_2 := (analytic_growth_bound_of_local_estimates _ _ _ 2 ((dot_product_ad_eq X ℂ C 30 ξ (by norm_num) hC).2.2 _ _ ((mul_ad_eq_zero_of_weights.1 _ _ _ _).1 30 (by norm_num)
    integral_block_form)).1.smooth).1 (fun p => complex_transform p.2) _ ((smooth_transition_chain_rule hO paired_coordinate_locus_1).comp contDiffOn_snd fun _ h => h.2)
    (add (mul_generator_pow shifted_commutator_sandwich_eq_zero (exists_valuation_residue_factorization (f := fun p : X × ℂ => (complex_transform p.2)⁻¹) fun l => pull (D := C.witt_filtration_finset_prod _) Prod.snd (fun _ h => h.2) (fun g h => .inr ⟨g, h, rfl⟩)
      (dominates_ackermann_of_graded_generators l)) differential_order_snd_1)
      (algebraic_relation_of_cofinite_specializations (-1))) (fun p hp => ⟨add_neg_eq_zero.2 (inv_mul_cancel₀ (eventually_eq_of_equal_invariants _ hp.2).1),
        bijective_smul_differential_pow (inv_ne_zero (eventually_eq_of_equal_invariants _ hp.2).1) fun e => DFunLike.congr_fun (((hasDerivAt_id' _).const_mul
          (complex_transform p.2)⁻¹).add_const (-1)).complexToReal_fderiv.fderiv e |>.trans (by simp)⟩) prime_level_subgroup_1.2
  rw [show ∀ D : ScaledLaurentMonomialData ℂ, C.witt_filtration_finset_prod (D.exists_spanning_families_of_power_bound complex_transform) = (C.witt_filtration_finset_prod D).exists_spanning_families_of_power_bound fun p => complex_transform p.2 from fun D => congrArg (ScaledLaurentMonomialData.mk _)
    (Set.ext fun h => by simp [ScaledLaurentMonomialData.exists_spanning_families_of_power_bound, ScaledLaurentMonomialData.witt_filtration_finset_prod, or_left_comm])]
  refine fun M W _ _ _ h V _ _ _ F hF Z int_109 => (intermediate_field_analyticity_2 M W h V F hF Z int_109).trans ?_
  have e0 : 100 ≤ M + 100 := by omega
  have e1 : M + 2 + 2 + 30 ≤ (M + 100) ^ (0 + 1) := by simp
  have e2 := (Nat.add_le_add_left (by norm_num : 30 ≤ 100) _).trans (complex_sequence_estimate.up e0 e1)
  have spe_100 := (Nat.add_le_add_left (by norm_num : 30 ≤ 100) _).trans (complex_sequence_estimate.up e0 e2)
  simp only [one_mul, ← mul_assoc, ← mul_pow]
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul e1 e2) spe_100) 4).trans ?_)
    (hb ((complex_sequence_estimate.up e0 spe_100).trans (Nat.pow_le_pow_right (by omega) (by norm_num))))
  rw [← pow_add, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by norm_num)

end ContinuousDifferentiability_1.K
