import Mathlib
import P.ExistsColumnChoiceForDetProduct_M10184

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K

open Metric Set Module

noncomputable section

namespace mutual_dependence_and_separation_1

section basic
variable {X : Type} {C : ScaledLaurentMonomialData X}

theorem algebraic_relation_of_cofinite_specializations (d : ℕ) (c : ℝ) : GeneratedDegreeBound C d (fun _ => c) := (GeneratedDegreeBound.const c).mono (Nat.zero_le d)

theorem map_sub_sum_zsmul {d : ℕ} {f g : X → ℝ} (h : ∀ x, g x = f x) (hf : GeneratedDegreeBound C d f) : GeneratedDegreeBound C d g :=
  hf.congr (fun x _ => h x)

theorem coeff_mul_sub_extremes_mem {d : ℕ} {f : X → ℝ} (c : ℝ) (hf : GeneratedDegreeBound C d f) : GeneratedDegreeBound C d (fun x => c * f x) :=
  ((GeneratedDegreeBound.const c).mul hf).mono (by omega)

theorem fg_adjoin_and_is_transcendence_basis {d : ℕ} {f g : X → ℝ} (hf : GeneratedDegreeBound C d f) (hg : GeneratedDegreeBound C d g) : GeneratedDegreeBound C d (fun x => f x - g x) :=
  map_sub_sum_zsmul (fun x => by ring) (hf.add (coeff_mul_sub_extremes_mem (-1) hg))

theorem differential_order_iff_re_im {d : ℕ} {f : X → ℂ} :
    differential_order_condition_1 C d f ↔ GeneratedDegreeBound C d (fun x => (f x).re) ∧ GeneratedDegreeBound C d (fun x => (f x).im) := by
  refine ⟨fun h => ⟨h Complex.reCLM, h Complex.imCLM⟩, fun h l => ?_⟩
  refine map_sub_sum_zsmul (fun x => ?_) ((coeff_mul_sub_extremes_mem (l 1) h.1).add (coeff_mul_sub_extremes_mem (l Complex.I) h.2))
  have e : f x = (f x).re • (1 : ℂ) + (f x).im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem phi_algebra_map_mul {d e : ℕ} {f g : X → ℂ} (hf : differential_order_condition_1 C d f) (hg : differential_order_condition_1 C e g) :
    differential_order_condition_1 C (d + e) (fun x => f x * g x) := by
  rw [differential_order_iff_re_im] at *
  exact ⟨map_sub_sum_zsmul (fun x => Complex.mul_re _ _) (fg_adjoin_and_is_transcendence_basis (hf.1.mul hg.1) (hf.2.mul hg.2)),
    map_sub_sum_zsmul (fun x => Complex.mul_im _ _) ((hf.1.mul hg.2).add (hf.2.mul hg.1))⟩

theorem differential_order_const (d : ℕ) (c : ℂ) : differential_order_condition_1 C d (fun _ => c) := fun l => algebraic_relation_of_cofinite_specializations d (l c)

theorem differential_order_sub {d : ℕ} {f g : X → ℂ} (hf : differential_order_condition_1 C d f) (hg : differential_order_condition_1 C d g) :
    differential_order_condition_1 C d (fun x => f x - g x) := fun l => map_sub_sum_zsmul (fun x => by simp) (fg_adjoin_and_is_transcendence_basis (hf l) (hg l))

theorem differential_order_mono {d e : ℕ} {f : X → ℂ} (h : d ≤ e) (hf : differential_order_condition_1 C d f) : differential_order_condition_1 C e f :=
  fun l => (hf l).mono h

theorem differential_order_congr {d : ℕ} {f g : X → ℂ} (h : ∀ x, g x = f x) (hf : differential_order_condition_1 C d f) : differential_order_condition_1 C d g :=
  fun l => map_sub_sum_zsmul (fun x => by rw [h x]) (hf l)

theorem up {D : ScaledLaurentMonomialData X} (hU : D.U ⊆ C.U) (hG : C.G ⊆ D.G) {d : ℕ} {f : X → ℝ} (hf : GeneratedDegreeBound C d f) :
    GeneratedDegreeBound D d f := by
  induction hf with
  | const c => exact GeneratedDegreeBound.const c
  | gen hg => exact GeneratedDegreeBound.gen (hG hg)
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | mono h _ ih => exact ih.mono h
  | congr h _ ih => exact ih.congr fun x hx => h x (hU hx)

theorem differentiable_complex_extension {f : X → ℂ} (h1 : (fun x => (f x).re) ∈ C.G) (h2 : (fun x => (f x).im) ∈ C.G) :
    differential_order_condition_1 (C.ext ℂ) 1 (fun p => f p.1) :=
  differential_order_iff_re_im.2 ⟨GeneratedDegreeBound.gen (Or.inl ⟨_, h1, rfl⟩), GeneratedDegreeBound.gen (Or.inl ⟨_, h2, rfl⟩)⟩

theorem differential_order_snd : differential_order_condition_1 (C.ext ℂ) 1 (fun p => p.2) := fun l => GeneratedDegreeBound.gen (Or.inr ⟨l, rfl⟩)

end basic

theorem twisted_real_part_cosine_bound {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasFDerivAt (fun w => (f w).re) (Complex.reCLM.comp (f' • (1 : ℂ →L[ℝ] ℂ))) z :=
  Complex.reCLM.hasFDerivAt.comp z h.complexToReal_fderiv

theorem has_fderiv_at_im_of_has_deriv_at {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasFDerivAt (fun w => (f w).im) (Complex.imCLM.comp (f' • (1 : ℂ →L[ℝ] ℂ))) z :=
  Complex.imCLM.hasFDerivAt.comp z h.complexToReal_fderiv

theorem homogeneous_relation_of_graded_vanishing {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w).re) z e = (f' * e).re := by
  rw [(twisted_real_part_cosine_bound h).fderiv]; rfl

theorem fderiv_im_apply {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w).im) z e = (f' * e).im := by
  rw [(has_fderiv_at_im_of_has_deriv_at h).fderiv]; rfl

theorem norm_normalization_constant_eq_two_pi : ‖complex_normalization_constant‖ = 2 * Real.pi := by
  simp [complex_normalization_constant, abs_of_pos Real.pi_pos]

theorem six_le_normalization_norm : 6 ≤ ‖complex_normalization_constant‖ := by rw [norm_normalization_constant_eq_two_pi]; linarith [Real.pi_gt_three]

theorem norm_normalization_constant_le_seven : ‖complex_normalization_constant‖ ≤ 7 := by rw [norm_normalization_constant_eq_two_pi]; linarith [Real.pi_lt_d2]

theorem complex_normalization_constant_ne_zero : complex_normalization_constant ≠ 0 := norm_pos_iff.1 (by linarith [six_le_normalization_norm])

theorem cont_diff_on_of_holomorphic {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 f U := (hf.contDiffOn hU).restrict_scalars ℝ

theorem cont_diff_on_real_part {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 (fun z => (f z).re) U := Complex.reCLM.contDiff.comp_contDiffOn (cont_diff_on_of_holomorphic hU hf)

theorem cont_diff_on_imaginary_part {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 (fun z => (f z).im) U := Complex.imCLM.contDiff.comp_contDiffOn (cont_diff_on_of_holomorphic hU hf)

theorem derivative_components_generated {D : ScaledLaurentMonomialData ℂ} {α : ℕ} {f F : ℂ → ℂ}
    (hs : ∀ z ∈ D.U, complex_transform z ≠ 0 ∧ HasDerivAt f (complex_normalization_constant * complex_transform z * F z) z) (hF : differential_order_condition_1 D α F) (e : ℂ) :
    GeneratedDegreeBound D α (fun z => fderiv ℝ (fun w => (f w).re) z (complex_real_linear_map z e)) ∧
      GeneratedDegreeBound D α (fun z => fderiv ℝ (fun w => (f w).im) z (complex_real_linear_map z e)) := by
  have h := differential_order_iff_re_im.1 (phi_algebra_map_mul hF (differential_order_const 0 e))
  have k : ∀ z ∈ D.U, complex_normalization_constant * complex_transform z * F z * complex_real_linear_map z e = F z * e := by
    intro z hz
    have := (hs z hz).1
    have := complex_normalization_constant_ne_zero
    simp only [complex_real_linear_map, ContinuousLinearMap.mul_apply']
    field_simp
  exact ⟨h.1.congr fun z hz => by rw [homogeneous_relation_of_graded_vanishing (hs z hz).2, k z hz],
    h.2.congr fun z hz => by rw [fderiv_im_apply (hs z hz).2, k z hz]⟩

def differential_family_on (U : Set ℂ) : ScaledLaurentMonomialData ℂ :=
  ⟨U, {fun z => (lift_compatibility_of_intertwining z).re, fun z => (lift_compatibility_of_intertwining z).im, fun z => (prod_ratio_le_of_pointwise_le z).re, fun z => (prod_ratio_le_of_pointwise_le z).im}⟩

structure FermionicVacuumRelations (D : ScaledLaurentMonomialData ℂ) (n : ℕ) : Prop where
  sub : D.U ⊆ EllipticFunctionArithmetic.matrix_point_compatibility
  smooth : Smooth_1 D
  base : Base D n
  fr : ∀ g ∈ D.G, ∀ e, GeneratedDegreeBound D 3 (fun z => fderiv ℝ g z (complex_real_linear_map z e))
  gen : (differential_family_on D.U).G ⊆ D.G

theorem ana_101 (U : Set ℂ) : differential_order_condition_1 (differential_family_on U) 1 prod_ratio_le_of_pointwise_le :=
  differential_order_iff_re_im.2 ⟨GeneratedDegreeBound.gen (by simp [differential_family_on]), GeneratedDegreeBound.gen (by simp [differential_family_on])⟩

theorem projection_eq_of_bracket_eq_zero (U : Set ℂ) : differential_order_condition_1 (differential_family_on U) 1 lift_compatibility_of_intertwining :=
  differential_order_iff_re_im.2 ⟨GeneratedDegreeBound.gen (by simp [differential_family_on]), GeneratedDegreeBound.gen (by simp [differential_family_on])⟩

theorem vacuum_relations_of_nonvanishing (h0 : complex_block_matrix) (hd : smooth_map_condition_1) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ EllipticFunctionArithmetic.matrix_point_compatibility)
    (h : (InjOn prod_ratio_le_of_pointwise_le U ∧ ∀ z ∈ U, lift_compatibility_of_intertwining z ≠ 0) ∨ (InjOn lift_compatibility_of_intertwining U ∧ ∀ z ∈ U, prod_ratio_le_of_pointwise_le z ≠ 0)) : FermionicVacuumRelations (differential_family_on U) 5 := by
  have s0 : ∀ z ∈ U, complex_transform z ≠ 0 := fun z hz => (h0.1 z (hs hz)).1
  have differential_system_splitting : ∀ z ∈ U, prod_ratio_le_of_pointwise_le z ^ 3 - lift_compatibility_of_intertwining z ^ 2 = 1728 := fun z hz => (h0.1 z (hs hz)).2.2.1
  have e2 : ∀ z ∈ U, HasDerivAt prod_ratio_le_of_pointwise_le (complex_normalization_constant * complex_transform z * (-lift_compatibility_of_intertwining z / 3)) z :=
    fun z hz => (h0.1 z (hs hz)).2.2.2.2.2.1
  have spe_100 : ∀ z ∈ U, HasDerivAt lift_compatibility_of_intertwining (complex_normalization_constant * complex_transform z * (-prod_ratio_le_of_pointwise_le z ^ 2 / 2)) z :=
    fun z hz => (h0.1 z (hs hz)).2.2.2.2.2.2.1
  have d2 : DifferentiableOn ℂ prod_ratio_le_of_pointwise_le U := fun z hz => (e2 z hz).differentiableAt.differentiableWithinAt
  have d3 : DifferentiableOn ℂ lift_compatibility_of_intertwining U := fun z hz => (spe_100 z hz).differentiableAt.differentiableWithinAt
  have first_factor_relation_of_product := complex_normalization_constant_ne_zero
  refine ⟨hs, ⟨hU, ?_⟩, ?_, ?_, subset_rfl⟩
  · rintro g (rfl | rfl | rfl | rfl)
    exacts [cont_diff_on_real_part hU d3, cont_diff_on_imaginary_part hU d3, cont_diff_on_real_part hU d2, cont_diff_on_imaginary_part hU d2]
  · rcases h with ⟨hi, hn⟩ | ⟨hi, hn⟩
    · have exi_122 := hd.2.1 U prod_ratio_le_of_pointwise_le hU d2 hi fun z hz => by
        rw [(e2 z hz).deriv]; simp [first_factor_relation_of_product, s0 z hz, hn z hz]
      have cont_diff_at_smul_fderiv_apply : Smooth_1 (⟨U, {fun z => (prod_ratio_le_of_pointwise_le z).re, fun z => (prod_ratio_le_of_pointwise_le z).im}⟩ : ScaledLaurentMonomialData ℂ) :=
        ⟨hU, by rintro g (rfl | rfl); exacts [cont_diff_on_real_part hU d2, cont_diff_on_imaginary_part hU d2]⟩
      have x1 := differentiable_complex_extension (C := ⟨U, {fun z => (prod_ratio_le_of_pointwise_le z).re, fun z => (prod_ratio_le_of_pointwise_le z).im}⟩) (f := prod_ratio_le_of_pointwise_le) (by simp) (by simp)
      exact (hd.2.2 _ 0 3 cont_diff_at_smul_fderiv_apply exi_122).2.1 lift_compatibility_of_intertwining (fun p => prod_ratio_le_of_pointwise_le p.1 * prod_ratio_le_of_pointwise_le p.1 * prod_ratio_le_of_pointwise_le p.1 - p.2 * p.2 - 1728) (cont_diff_on_of_holomorphic hU d3)
        (differential_order_sub (differential_order_sub (phi_algebra_map_mul (phi_algebra_map_mul x1 x1) x1) (differential_order_mono (by norm_num) (phi_algebra_map_mul differential_order_snd differential_order_snd))) (differential_order_const 3 _))
        fun z hz => ⟨by linear_combination differential_system_splitting z hz, -(1 * lift_compatibility_of_intertwining z + lift_compatibility_of_intertwining z * 1),
          by simpa [← two_mul] using hn z hz,
          (((hasDerivAt_id' (lift_compatibility_of_intertwining z)).fun_mul (hasDerivAt_id' (lift_compatibility_of_intertwining z))).const_sub
            (prod_ratio_le_of_pointwise_le z * prod_ratio_le_of_pointwise_le z * prod_ratio_le_of_pointwise_le z)).sub_const 1728⟩
    · have exi_122 := hd.2.1 U lift_compatibility_of_intertwining hU d3 hi fun z hz => by
        rw [(spe_100 z hz).deriv]; simp [first_factor_relation_of_product, s0 z hz, hn z hz]
      have cont_diff_at_smul_fderiv_apply : Smooth_1 (⟨U, {fun z => (lift_compatibility_of_intertwining z).re, fun z => (lift_compatibility_of_intertwining z).im}⟩ : ScaledLaurentMonomialData ℂ) :=
        ⟨hU, by rintro g (rfl | rfl); exacts [cont_diff_on_real_part hU d3, cont_diff_on_imaginary_part hU d3]⟩
      have x1 := differentiable_complex_extension (C := ⟨U, {fun z => (lift_compatibility_of_intertwining z).re, fun z => (lift_compatibility_of_intertwining z).im}⟩) (f := lift_compatibility_of_intertwining) (by simp) (by simp)
      have evr_100 := (hd.2.2 _ 0 3 cont_diff_at_smul_fderiv_apply exi_122).2.1 prod_ratio_le_of_pointwise_le (fun p => p.2 ^ 3 - lift_compatibility_of_intertwining p.1 * lift_compatibility_of_intertwining p.1 - 1728) (cont_diff_on_of_holomorphic hU d2)
        (differential_order_sub (differential_order_sub (differential_order_congr (fun p => by ring) (phi_algebra_map_mul (phi_algebra_map_mul differential_order_snd differential_order_snd) differential_order_snd))
          (differential_order_mono (by norm_num) (phi_algebra_map_mul x1 x1))) (differential_order_const 3 _))
        fun z hz => ⟨by linear_combination differential_system_splitting z hz, ((3 : ℕ) : ℂ) * prod_ratio_le_of_pointwise_le z ^ (3 - 1),
          by simpa using hn z hz, ((hasDerivAt_pow 3 (prod_ratio_le_of_pointwise_le z)).sub_const (lift_compatibility_of_intertwining z * lift_compatibility_of_intertwining z)).sub_const 1728⟩
      have : differential_family_on U = (⟨U, {fun z => (lift_compatibility_of_intertwining z).re, fun z => (lift_compatibility_of_intertwining z).im}⟩ : ScaledLaurentMonomialData ℂ).exists_spanning_families_of_power_bound prod_ratio_le_of_pointwise_le := by
        simp only [differential_family_on, ScaledLaurentMonomialData.exists_spanning_families_of_power_bound]
        congr 1
        ext g
        simp only [mem_insert_iff, mem_singleton_iff]
        tauto
      rw [this]
      exact evr_100
  · have a2 := derivative_components_generated (D := differential_family_on U) (α := 3) (fun z hz => ⟨s0 z hz, e2 z hz⟩)
      (differential_order_congr (fun z => by ring) (differential_order_mono (by norm_num) (phi_algebra_map_mul (projection_eq_of_bracket_eq_zero U) (differential_order_const 0 (-1 / 3)))))
    have a3 := derivative_components_generated (D := differential_family_on U) (α := 3) (fun z hz => ⟨s0 z hz, spe_100 z hz⟩)
      (differential_order_congr (fun z => by ring) (differential_order_mono (by norm_num) (phi_algebra_map_mul (phi_algebra_map_mul (ana_101 U) (ana_101 U)) (differential_order_const 0 (-1 / 2)))))
    rintro g (rfl | rfl | rfl | rfl) e
    exacts [(a3 e).1, (a3 e).2, (a2 e).1, (a2 e).2]

end mutual_dependence_and_separation_1

end

end ContinuousDifferentiability_1.K
