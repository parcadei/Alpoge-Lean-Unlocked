import Mathlib
import P.FgAdjoinAndIsTranscendenceBasis_M08204

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K

open Metric Set Module

noncomputable section

namespace mutual_dependence_and_separation_1

section h_arg_9709
variable {C : ScaledLaurentMonomialData ℂ}

theorem jacobian_common_zero (hC : Smooth_1 C) {d : ℕ} {f : ℂ → ℝ} (hf : GeneratedDegreeBound C d f) : ContDiffOn ℝ 1 f C.U := by
  induction hf with
  | const c => exact contDiffOn_const
  | gen hg => exact hC.2 _ hg
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | mono _ _ ih => exact ih
  | congr h _ ih => exact ih.congr h

theorem differentiable_at_of_generated_degree_bound (hC : Smooth_1 C) {d : ℕ} {f : ℂ → ℝ} (hf : GeneratedDegreeBound C d f) {x : ℂ} (hx : x ∈ C.U) :
    DifferentiableAt ℝ f x :=
  ((jacobian_common_zero hC hf).contDiffAt (hC.1.mem_nhds hx)).differentiableAt one_ne_zero

theorem valuation_comparison_of_linear_forms {α : ℕ} (hC : Smooth_1 C)
    (hfr : ∀ g ∈ C.G, ∀ e : ℂ, GeneratedDegreeBound C α (fun x => fderiv ℝ g x (complex_real_linear_map x e))) {d : ℕ} {f : ℂ → ℝ}
    (hf : GeneratedDegreeBound C d f) (e : ℂ) : GeneratedDegreeBound C (d + α) (fun x => fderiv ℝ f x (complex_real_linear_map x e)) := by
  induction hf with
  | const c => exact map_sub_sum_zsmul (fun x => by simp) (algebraic_relation_of_cofinite_specializations _ 0)
  | gen hg => exact (hfr _ hg e).mono (by omega)
  | add h1 h2 ih1 ih2 =>
    refine (ih1.add ih2).congr fun x hx => ?_
    rw [fderiv_fun_add (differentiable_at_of_generated_degree_bound hC h1 hx) (differentiable_at_of_generated_degree_bound hC h2 hx)]
    rfl
  | @mul d' e' f g h1 h2 ih1 ih2 =>
    have a1 := (h1.mul ih2).mono (show d' + (e' + α) ≤ d' + e' + α by omega)
    have a2 := (h2.mul ih1).mono (show e' + (d' + α) ≤ d' + e' + α by omega)
    refine (a1.add a2).congr fun x hx => ?_
    rw [fderiv_fun_mul (differentiable_at_of_generated_degree_bound hC h1 hx) (differentiable_at_of_generated_degree_bound hC h2 hx)]
    simp
  | mono h _ ih => exact ih.mono (by omega)
  | @congr d' f g h _ ih =>
    refine ih.congr fun x hx => ?_
    have : g =ᶠ[nhds x] f := Filter.eventually_of_mem (hC.1.mem_nhds hx) h
    rw [this.fderiv_eq]

end h_arg_9709

def determinant_product_equations (D : ScaledLaurentMonomialData ℂ) : Prop :=
  ∃ (frame_residual lam h_loc_24045 : ℂ → ℂ) (a : ℂ) (g : Fin 3 → ℂ → ℝ), differential_order_condition_1 D 2 frame_residual ∧ differential_order_condition_1 D 2 lam ∧ differential_order_condition_1 D 2 h_loc_24045 ∧
    DifferentiableOn ℂ frame_residual D.U ∧ DifferentiableOn ℂ lam D.U ∧ (∀ i, GeneratedDegreeBound D 2 (g i)) ∧
    ∀ z ∈ D.U, lam z * h_loc_24045 z = 1 ∧ ‖(commute_or_bounded_common_multiple z - frame_residual z) * h_loc_24045 z‖ < 1 ∧ (∀ i, |g i z| ≤ 1) ∧
      ‖(z - a) * complex_transform z * lam z‖ ≤ 1 / 4 ∧ ∀ e : ℂ, |(complex_normalization_constant * component_mul_projection_apply z / 6 * e).im| +
        4 * (‖deriv (fun w => (w - a) * complex_transform w * lam w) z‖ +
          ‖deriv (fun w => (w - a) * complex_transform w * (commute_or_bounded_common_multiple w - frame_residual w)) z‖) * ‖e‖ ≤ ∑ i, |fderiv ℝ (g i) z e|

theorem real_or_imag_derivative_ne_zero {f : ℂ → ℂ} {f' z ζ : ℂ} (h : HasDerivAt f f' z) (h1 : f' ≠ 0) (h2 : ζ ≠ 0) :
    fderiv ℝ (fun w => (f w).re) z ζ ≠ 0 ∨ fderiv ℝ (fun w => (f w).im) z ζ ≠ 0 := by
  rw [homogeneous_relation_of_graded_vanishing h, fderiv_im_apply h]
  by_contra k
  push Not at k
  exact mul_ne_zero h1 h2 (Complex.ext k.1 k.2)

theorem differential_family_estimate (h0 : complex_block_matrix) (hd : smooth_map_condition_1) {D : ScaledLaurentMonomialData ℂ} {n : ℕ} (hD : FermionicVacuumRelations D n) (hn : n ≤ 90) {h nn : ℂ → ℝ}
    (normalized_coordinate_ratio : GeneratedDegreeBound D 2 h) (exists_factorial_unit_bound : GeneratedDegreeBound D 2 nn) (pos : ∀ z ∈ D.U, 0 < h z) (exists_finite_order_perturbation : ∀ z, 0 ≤ nn z)
    (exists_finite_valuation_cover_2 : ∀ R : ℝ, IsCompact {z | z ∈ D.U ∧ nn z + (h z)⁻¹ ≤ R}) (ex : determinant_product_equations D) :
    ∃ D', projections_preserve_neg_eigenspace D' ∧ D'.U = D.U := by
  let D' : ScaledLaurentMonomialData ℂ := ⟨D.U, insert (fun z => (h z)⁻¹) D.G⟩
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, GeneratedDegreeBound D d f → GeneratedDegreeBound D' d f :=
    fun hf => up (C := D) (D := D') subset_rfl (subset_insert _ _) hf
  have u0 : ∀ {d : ℕ} {f : ℂ → ℝ}, GeneratedDegreeBound (differential_family_on D.U) d f → GeneratedDegreeBound D' d f :=
    fun hf => u (up (C := differential_family_on D.U) (D := D) subset_rfl hD.gen hf)
  have gi : GeneratedDegreeBound D' 1 (fun z => (h z)⁻¹) := GeneratedDegreeBound.gen (mem_insert _ _)
  have cont_diff_at_smul_fderiv_apply : Smooth_1 D' := by
    refine ⟨hD.smooth.1, ?_⟩
    rintro g (rfl | hg)
    · exact (jacobian_common_zero hD.smooth normalized_coordinate_ratio).inv fun z hz => (pos z hz).ne'
    · exact hD.smooth.2 g hg
  have first_factor_relation_of_product := complex_normalization_constant_ne_zero
  refine ⟨D', ⟨hD.sub, ?_, ⟨cont_diff_at_smul_fderiv_apply, ?_, ?_, ?_, ?_⟩, fun l => u0 (ana_101 _ l), fun l => u0 (projection_eq_of_bracket_eq_zero _ l), ?_⟩, rfl⟩
  · have b := (hd.2.2 D n 2 hD.smooth hD.base).2.2 h normalized_coordinate_ratio fun z hz => (pos z hz).ne'
    exact (hd.2.2 D' _ 0 cont_diff_at_smul_fderiv_apply b).1 100 (by omega)
  · intro z hz
    have : (complex_normalization_constant * complex_transform z)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero first_factor_relation_of_product (h0.1 z (hD.sub hz)).1)
    exact (Equiv.mulLeft₀ _ this).bijective
  · rintro g (rfl | hg) e
    · have a := u (valuation_comparison_of_linear_forms hD.smooth hD.fr normalized_coordinate_ratio e)
      refine (((coeff_mul_sub_extremes_mem (-1) (gi.mul gi)).mul a).mono (by norm_num)).congr fun z hz => ?_
      have k := (hasDerivAt_inv (pos z hz).ne').comp_hasFDerivAt z (differentiable_at_of_generated_degree_bound hD.smooth normalized_coordinate_ratio hz).hasFDerivAt
      have k' : fderiv ℝ (fun z => (h z)⁻¹) z = _ := k.fderiv
      rw [k']
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    · exact (u (hD.fr g hg e)).mono (by norm_num)
  · refine ⟨fun z => nn z + (h z)⁻¹, ((u exists_factorial_unit_bound).add (gi.mono (by norm_num))).mono (by norm_num), ?_, exists_finite_valuation_cover_2⟩
    exact fun z hz => add_nonneg (exists_finite_order_perturbation z) (inv_pos.2 (pos z hz)).le
  · intro z hz ζ hζ
    obtain ⟨s0, -, differential_system_splitting, -, -, e2, spe_100, -⟩ := h0.1 z (hD.sub hz)
    have mem : ∀ g ∈ (differential_family_on D.U).G, g ∈ D'.G := fun g hg => mem_insert_of_mem _ (hD.gen hg)
    by_cases k : lift_compatibility_of_intertwining z = 0
    · have mul_106 : prod_ratio_le_of_pointwise_le z ≠ 0 := by
        intro mul_106
        rw [k, mul_106] at differential_system_splitting
        norm_num at differential_system_splitting
      rcases real_or_imag_derivative_ne_zero spe_100 (by simp [first_factor_relation_of_product, s0, mul_106]) hζ with a | a
      exacts [⟨_, mem _ (by simp [differential_family_on]), a⟩, ⟨_, mem _ (by simp [differential_family_on]), a⟩]
    · rcases real_or_imag_derivative_ne_zero e2 (by simp [first_factor_relation_of_product, s0, k]) hζ with a | a
      exacts [⟨_, mem _ (by simp [differential_family_on]), a⟩, ⟨_, mem _ (by simp [differential_family_on]), a⟩]
  · obtain ⟨frame_residual, lam, h_loc_24045, a, g, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩ := ex
    exact ⟨frame_residual, lam, h_loc_24045, a, g, fun l => u (a1 l), fun l => u (a2 l), fun l => u (a3 l), le_one_sub_inv_mul, iterate_two_pow_le_ack,
      fun i => u (iterate_ack_le_higher_ack i), a7⟩

theorem exists_finite_valuation_cover_2 {O K : Set ℂ} {h nn : ℂ → ℝ} (hK : IsClosed K) (h_loc_10103 : O ⊆ K) (hh : ContinuousOn h K)
    (hn : ContinuousOn nn K) (hb : ∀ z ∈ K, 0 < h z → z ∈ O)
    (norm_sq_mul_pow_le_sum_of_squares : ∀ R : ℝ, Bornology.IsBounded {z | z ∈ K ∧ nn z ≤ R}) (R : ℝ) :
    IsCompact {z | z ∈ {z | z ∈ O ∧ 0 < h z} ∧ nn z + (h z)⁻¹ ≤ R} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((norm_sq_mul_pow_le_sum_of_squares R).subset ?_)
  · have c1 := hh.preimage_isClosed_of_isClosed hK (isClosed_Ici (a := (0 : ℝ)))
    have c2 := (((continuousOn_const (c := R)).sub hn).mul hh).preimage_isClosed_of_isClosed hK
      (isClosed_Ici (a := (1 : ℝ)))
    convert c1.inter c2 using 1
    ext z
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ici, Pi.mul_apply, Pi.sub_apply]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      refine ⟨⟨h_loc_10103 a, b.le⟩, h_loc_10103 a, ?_⟩
      have := mul_le_mul_of_nonneg_right (show (h z)⁻¹ ≤ R - nn z by linarith) b.le
      rwa [inv_mul_cancel₀ b.ne'] at this
    · rintro ⟨⟨a, b⟩, -, c⟩
      have b' : 0 < h z := by
        rcases b.eq_or_lt with k | k
        · rw [← k] at c; norm_num at c
        · exact k
      refine ⟨⟨hb z a b', b'⟩, ?_⟩
      have : (h z)⁻¹ ≤ R - nn z := by
        rw [inv_eq_one_div, div_le_iff₀ b']; exact c
      linarith
  · rintro z ⟨⟨a, b⟩, c⟩
    exact ⟨h_loc_10103 a, by linarith [inv_pos.2 b]⟩

theorem exists_finite_valuation_neighborhood {O : Set ℂ} {h : ℂ → ℝ} (hO : IsOpen O) (hh : ContinuousOn h O) :
    IsOpen {z | z ∈ O ∧ 0 < h z} := hh.isOpen_inter_preimage hO isOpen_Ioi

theorem norm_q_param_1 (z : ℂ) : ‖EllipticFunctionArithmetic.eval_product_coeff_relation z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [EllipticFunctionArithmetic.eval_product_coeff_relation, Complex.norm_exp]
  simp

theorem norm_mul_entry_le {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a * b‖ ≤ A * B := by
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

theorem norm_add_le_of_ultrametric {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a + b‖ ≤ A + B :=
  (norm_add_le a b).trans (add_le_add ha hb)

theorem norm_le_one_add_of_sub {a : ℂ} {A : ℝ} (ha : ‖a - 1‖ ≤ A) : ‖a‖ ≤ 1 + A := by
  have := norm_add_le (a - 1) 1
  simp only [sub_add_cancel, norm_one] at this
  linarith

theorem one_sub_le_norm_1 {a : ℂ} {A : ℝ} (ha : ‖a - 1‖ ≤ A) : 1 - A ≤ ‖a‖ := by
  have := norm_sub_norm_le (1 : ℂ) a
  rw [norm_sub_rev, norm_one] at this
  linarith

end mutual_dependence_and_separation_1

end

end ContinuousDifferentiability_1.K
