import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.DifferentiableAtFderivOfContDiff_M17390
import P.HermitianPotentialPos_M46212
import P.ContDiffRadicalCertificate_M51161

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1

open SmoothNorm HermitianPositivity MatrixNormEstimates

private theorem quadratic_coeff_abs_le {k : ℕ} (M : Fin k → Fin k → ℂ) (l : Space_1 k) :
    |exists_hermitian_quadratic_potential (Matrix.of M) l| ≤ (k : ℝ) ^ 2 * ‖l‖ ^ 2 * ‖M‖ := by
  unfold exists_hermitian_quadratic_potential
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [dotProduct, mulVec, Matrix.of_apply, Pi.star_apply]
  calc ‖∑ i, star (l i) * ∑ j, M i j * l j‖ ≤ ∑ _i : Fin k, ∑ _j : Fin k, ‖l‖ * (‖M‖ * ‖l‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_star, ← Finset.mul_sum]
        gcongr
        · exact norm_le_pi_norm l i
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul]
          gcongr
          · exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
          · exact norm_le_pi_norm l j
    _ = (k : ℝ) ^ 2 * ‖l‖ ^ 2 * ‖M‖ := by simp [Finset.sum_const, Finset.card_univ]; ring

private theorem norm_sq_le_coordinate_bound {k : ℕ} (W : Space_1 k) : ‖W‖ ^ 2 ≤ exists_bounded_radical_certificate W := by
  have h0 : 0 ≤ exists_bounded_radical_certificate W := Finset.sum_nonneg fun i _ => by positivity
  have h : ‖W‖ ≤ Real.sqrt (exists_bounded_radical_certificate W) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖W i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  calc ‖W‖ ^ 2 ≤ Real.sqrt (exists_bounded_radical_certificate W) ^ 2 := by gcongr
    _ = exists_bounded_radical_certificate W := Real.sq_sqrt h0

private theorem exists_pos_lower_bound_on_compact_1 {α : Type*} [TopologicalSpace α] {K : Set α} {f : α → ℝ} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) : ∃ m > 0, ∀ x ∈ K, m ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | eva_108
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x₀, hx₀, stable_subspace_of_commuting_span⟩ := hK.exists_isMinOn eva_108 hf
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx => stable_subspace_of_commuting_span hx⟩

private theorem exists_coordinate_norm_sq_bound {N : ℕ} {S : Set (Space_1 N)} (hS : IsCompact S) :
    ∃ D ≥ 0, ∀ s ∈ S, exists_bounded_radical_certificate s ≤ D := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (cont_diff_radical_certificate (n := 0)).continuous.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun s hs => ((le_abs_self _).trans (hC s hs)).trans (le_max_left _ _)⟩

private theorem star_dot_self_eq_1 {k : ℕ} (x : Space_1 k) : star x ⬝ᵥ x = (exists_bounded_radical_certificate x : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', exists_bounded_radical_certificate]
  push_cast
  rfl

private theorem analytic_at_dot_product {k : ℕ} (w : Space_1 k) {f : ℂ → Space_1 k} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun t => star w ⬝ᵥ f t) z := by
  simp only [dotProduct]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul (((ContinuousLinearMap.proj i : Space_1 k →L[ℂ] ℂ).analyticAt _).comp hf)

private theorem has_deriv_at_dot_product_1 {k : ℕ} (w : Space_1 k) {f : ℂ → Space_1 k} {f' : Space_1 k} {z : ℂ}
    (hf : HasDerivAt f f' z) : HasDerivAt (fun t => star w ⬝ᵥ f t) (star w ⬝ᵥ f') z := by
  simp only [dotProduct]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 hf i).const_mul _

private def matrix_real_functional {k : ℕ} (l : Space_1 k) : (Fin k → Fin k → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => exists_hermitian_quadratic_potential (Matrix.of M) l
      map_add' := fun M M' => by
        simp only [exists_hermitian_quadratic_potential]
        rw [show Matrix.of (M + M') = Matrix.of M + Matrix.of M' from rfl, Matrix.add_mulVec, dotProduct_add,
          Complex.add_re]
      map_smul' := fun r M => by
        simp only [exists_hermitian_quadratic_potential, RingHom.id_apply]
        rw [show Matrix.of (r • M) = r • Matrix.of M from rfl]
        rw [Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul] }

private theorem quadratic_functional_apply {k : ℕ} (l : Space_1 k) (M : Fin k → Fin k → ℂ) :
    matrix_real_functional l M = exists_hermitian_quadratic_potential (Matrix.of M) l := rfl

private theorem quadratic_functional_norm_le {k : ℕ} (l : Space_1 k) :
    ‖matrix_real_functional l‖ ≤ (k : ℝ) ^ 2 * ‖l‖ ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun M => by
    rw [Real.norm_eq_abs, quadratic_functional_apply]; exact quadratic_coeff_abs_le M l

private theorem uniform_positive_definite_bound_on_compact (hL : matrix_analyticity_hypothesis) {N R : ℕ} {c : Space_1 N → Fin R → Fin R → ℂ}
    {S : Set (Space_1 N)} (hc : ContDiffOn ℝ ∞ c {0}ᶜ) (hS : IsCompact S) (h0 : (0 : Space_1 N) ∉ S)
    (hpos : ∀ y ∈ S, (Matrix.of (c y)).PosDef) :
    ∃ M ≥ 0, ∀ s ∈ S, ∀ l : Space_1 R, l ≠ 0 →
      ContDiffAt ℝ 2 (fun y => Real.log (exists_hermitian_quadratic_potential (Matrix.of (c y))⁻¹ l)) s ∧
      ∀ W, mem_weight_subgroup_of_block_diagonal (fun y => Real.log (exists_hermitian_quadratic_potential (Matrix.of (c y))⁻¹ l)) s W ≤ M * exists_bounded_radical_certificate W := by
  classical
  let U : Set (Space_1 N) := {0}ᶜ ∩ (fun y => (Matrix.of (c y)).det) ⁻¹' {0}ᶜ
  have hU : IsOpen U :=
    (cont_diff_on_det hc).continuousOn.isOpen_inter_preimage isOpen_compl_singleton isOpen_compl_singleton
  have hSU : S ⊆ U := fun y hy => ⟨fun h => h0 (h ▸ hy), (hpos y hy).det_pos.ne'⟩
  let Gen_100 : Space_1 N → Fin R → Fin R → ℂ := fun y i j => (Matrix.of (c y))⁻¹ i j
  have hD : ContDiffOn ℝ ∞ Gen_100 U := cont_diff_on_matrix_inverse (hc.mono fun y hy => hy.1) fun y hy => hy.2
  have h_mem_428 : ∀ y ∈ U, ContDiffAt ℝ ∞ Gen_100 y := fun y hy => hD.contDiffAt (hU.mem_nhds hy)
  have analytic_norm_bound_eq : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ Gen_100) y) U :=
    (hD.fderiv_of_isOpen hU (m := 1) (by norm_cast)).continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (analytic_norm_bound_eq.mono hSU)
  have hcont : ContinuousOn (fun p : Space_1 N × Space_1 R => exists_hermitian_quadratic_potential (Matrix.of (Gen_100 p.1)) p.2)
      (S ×ˢ sphere (0 : Space_1 R) 1) := fun p hp =>
    (cont_diff_at_of_coordinates (n := 0) (((h_mem_428 p.1 (hSU hp.1)).of_le (by norm_cast)).comp p
      contDiffAt_fst) contDiffAt_snd).continuousAt.continuousWithinAt
  obtain ⟨m, hm, h_le_4818⟩ := exists_pos_lower_bound_on_compact_1 (hS.prod (isCompact_sphere 0 1)) hcont fun p hp =>
    hermitian_potential_pos (hpos p.1 hp.1).inv (by
      intro h; have := hp.2; rw [mem_sphere_zero_iff_norm, h, norm_zero] at this; exact zero_ne_one this)
  have hei_109 : ∀ s ∈ S, ∀ l : Space_1 R, l ≠ 0 → m * ‖l‖ ^ 2 ≤ exists_hermitian_quadratic_potential (Matrix.of (Gen_100 s)) l := by
    intro s hs l hl
    have hn : 0 < ‖l‖ := norm_pos_iff.2 hl
    have hu : ((‖l‖⁻¹ : ℝ) : ℂ) • l ∈ sphere (0 : Space_1 R) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
    have hl' : l = ((‖l‖ : ℝ) : ℂ) • ((‖l‖⁻¹ : ℝ) : ℂ) • l := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
    have := h_le_4818 (s, _) ⟨hs, hu⟩
    rw [hl', hermitian_potential_smul_2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, ← hl']
    rw [mul_comm m]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  refine ⟨(R : ℝ) ^ 2 * max B 0 / m, by positivity, fun s hs l hl => ?_⟩
  let p : Space_1 N → ℝ := fun y => matrix_real_functional l (Gen_100 y)
  have hDs : ContDiffAt ℝ 2 Gen_100 s := (h_mem_428 s (hSU hs)).of_le (by norm_cast)
  have hp2 : ContDiffAt ℝ 2 p s := (matrix_real_functional l).contDiff.contDiffAt.comp s hDs
  have hps : 0 < p s := hermitian_potential_pos (hpos s hs).inv hl
  have exh_100 : ContDiffAt ℝ 2 Real.log (p s) := Real.contDiffAt_log.2 hps.ne'
  refine ⟨exh_100.comp s hp2, fun W => ?_⟩
  have complex_function_pairing := hL.2.2.1 (Space_1 N) Real.log p s W hp2 exh_100
  have h2 : deriv (deriv Real.log) (p s) = -((p s) ^ 2)⁻¹ := by
    rw [Real.deriv_log']; exact deriv_inv
  show mem_weight_subgroup_of_block_diagonal (Real.log ∘ p) s W ≤ _
  rw [complex_function_pairing, Real.deriv_log, h2]
  have h_loc_9611 : mem_weight_subgroup_of_block_diagonal p s W ≤ (R : ℝ) ^ 2 * ‖l‖ ^ 2 * max B 0 * ‖W‖ ^ 2 := by
    refine (le_abs_self _).trans ((abs_second_derivative_comp_le (matrix_real_functional l) hDs W).trans ?_)
    gcongr
    · exact quadratic_functional_norm_le l
    · exact (hB s hs).trans (le_max_left _ _)
  have hnl : 0 < ‖l‖ := norm_pos_iff.2 hl
  have h_loc_3292 : m * ‖l‖ ^ 2 ≤ p s := hei_109 s hs l hl
  have hW := norm_sq_le_coordinate_bound W
  have hneg : -((p s) ^ 2)⁻¹ * ‖exists_real_invertible_intertwiner (fun z => (p z : ℂ)) s W‖ ^ 2 ≤ 0 := by
    have : 0 ≤ ((p s) ^ 2)⁻¹ * ‖exists_real_invertible_intertwiner (fun z => (p z : ℂ)) s W‖ ^ 2 := by positivity
    linarith
  have key : (p s)⁻¹ * mem_weight_subgroup_of_block_diagonal p s W ≤ (R : ℝ) ^ 2 * max B 0 / m * ‖W‖ ^ 2 := by
    rw [inv_mul_le_iff₀ hps]
    refine h_loc_9611.trans ?_
    have : (R : ℝ) ^ 2 * ‖l‖ ^ 2 * max B 0 * ‖W‖ ^ 2 = (m * ‖l‖ ^ 2) * ((R : ℝ) ^ 2 * max B 0 / m * ‖W‖ ^ 2) := by
      field_simp
    rw [this]
    gcongr
  have first_period_eq : 0 ≤ (R : ℝ) ^ 2 * max B 0 / m := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hW first_period_eq]

private theorem homogeneous_matrix_compact_estimate (hL : matrix_analyticity_hypothesis) (hG : PrimeFamilyEstimates) {N R : ℕ}
    {c : Space_1 N → Fin R → Fin R → ℂ} {S : Set (Space_1 N)} (hc : ContDiffOn ℝ ∞ c {0}ᶜ)
    (hhom : ∀ (a : ℂ) y, a ≠ 0 → c (a • y) = c y) (hS : IsCompact S) (h0 : (0 : Space_1 N) ∉ S)
    (hpos : ∀ y ∈ S, (Matrix.of (c y)).PosDef) (norm_pairing_le_of_orthogonal : ∀ y, (Matrix.of (c y)).IsHermitian) :
    ∃ b ≥ 0, ∀ (X : ℂ → Space_1 N) (η : ℂ → Space_1 R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → (∃ a : ℂ, a • X z ∈ S) →
        -b * measurable_fiber_integral_sum (X z) (deriv X z) ≤ mem_weight_subgroup_of_block_diagonal (fun t => Real.log (exists_hermitian_quadratic_potential (Matrix.of (c (X t))) (η t))) z 1 := by
  classical
  obtain ⟨M, first_period_eq, hM⟩ := uniform_positive_definite_bound_on_compact hL hc hS h0 hpos
  obtain ⟨auxiliary_matrix_minor, h_loc_1485, h_loc_21879⟩ := exists_coordinate_norm_sq_bound hS
  refine ⟨M * auxiliary_matrix_minor, mul_nonneg first_period_eq h_loc_1485, fun X η z hX hη h_ne_zero_955 ⟨a, ha⟩ => ?_⟩
  have ha0 : a ≠ 0 := by rintro rfl; exact h0 (by simpa using ha)
  have hx₀ : X z ≠ 0 := by intro h; exact h0 (by simpa [h] using ha)
  have hcs : c (a • X z) = c (X z) := hhom a (X z) ha0
  have hnpos : 0 < exists_bounded_radical_certificate (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx₀
    exact Finset.sum_pos' (fun i _ => by positivity) ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 (by simpa using hi)) 2⟩
  have hnx : (exists_bounded_radical_certificate (X z) : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  set κ : ℂ := star (X z) ⬝ᵥ deriv X z / (exists_bounded_radical_certificate (X z) : ℂ) with hκ
  let φ : ℂ → ℂ := fun t => star (X z) ⬝ᵥ X t / (exists_bounded_radical_certificate (X z) : ℂ)
  have h_loc_21117 : φ z = 1 := by simp only [φ, star_dot_self_eq_1]; exact div_self hnx
  have hφ : AnalyticAt ℂ φ z := (analytic_at_dot_product _ hX).div analyticAt_const hnx
  let Y : ℂ → Space_1 N := fun t => (a / φ t) • X t
  have hY : AnalyticAt ℂ Y z := (analyticAt_const.div hφ (by rw [h_loc_21117]; exact one_ne_zero)).smul hX
  have h_loc_12204 : Y z = a • X z := by simp only [Y, h_loc_21117, div_one]
  have h_diff_31 : HasDerivAt φ κ z := (has_deriv_at_dot_product_1 _ hX.differentiableAt.hasDerivAt).div_const _
  have entry_bound_and_exists_pullback : HasDerivAt (fun t => a / φ t) (-(a * κ)) z := by
    have := (h_diff_31.inv (by rw [h_loc_21117]; exact one_ne_zero)).const_mul a
    simp only [div_eq_mul_inv]
    convert this using 1
    rw [h_loc_21117]; ring
  have h_le_8416 : deriv Y z = a • (deriv X z - κ • X z) := by
    refine (entry_bound_and_exists_pullback.smul hX.differentiableAt.hasDerivAt).deriv.trans ?_
    rw [h_loc_21117, div_one, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
  have h_loc_2534 : exists_bounded_radical_certificate (deriv Y z) = exists_bounded_radical_certificate (a • X z) * measurable_fiber_integral_sum (X z) (deriv X z) := by
    rw [h_le_8416]; exact fiber_pairing_scaling_identity hx₀ _ a
  set s := a • X z with hs
  set C₀ := Matrix.of (c s) with h_arg_622
  have hC₀ : C₀.PosDef := hpos s ha
  set ℓ := C₀ *ᵥ η z with h_arg_12439
  set q₀ := exists_hermitian_quadratic_potential C₀ (η z) with h_arg_14788
  have hq₀ : 0 < q₀ := hermitian_potential_pos hC₀ h_ne_zero_955
  have h_loc_12391 : star ℓ ⬝ᵥ η z = (q₀ : ℂ) := hermitian_dot_eq_quadratic_form hC₀.isHermitian _
  have hℓ : ℓ ≠ 0 := by
    intro h
    have h' := h_loc_12391
    rw [h, star_zero, zero_dotProduct] at h'
    exact hq₀.ne' (by exact_mod_cast h'.symm)
  have h_loc_13231 : exists_hermitian_quadratic_potential C₀⁻¹ ℓ = q₀ := inverse_quadratic_form_mul_vec hC₀ _
  obtain ⟨hK2, h_le_1590⟩ := hM s ha ℓ hℓ
  set K : Space_1 N → ℝ := fun y => Real.log (exists_hermitian_quadratic_potential (Matrix.of (c y))⁻¹ ℓ) with hK
  let L : ℂ → Space_1 1 := fun t _ => star ℓ ⬝ᵥ η t
  have h_loc_9938 : ∀ t, exists_bounded_radical_certificate (L t) = ‖star ℓ ⬝ᵥ η t‖ ^ 2 := fun t => by simp [exists_bounded_radical_certificate, L]
  have h_analytic_59 : AnalyticAt ℂ (fun t => star ℓ ⬝ᵥ η t) z := analytic_at_dot_product _ hη
  have h_mem_1355 : AnalyticAt ℂ L z := analyticAt_pi_iff.2 fun _ => h_analytic_59
  have h_loc_23182 : L z ≠ 0 := by
    intro h
    have := congrFun h 0
    simp only [L, h_loc_12391, Pi.zero_apply] at this
    exact hq₀.ne' (by exact_mod_cast this)
  have h_ne_zero_890 : exists_bounded_radical_certificate (L z) ≠ 0 := by rw [h_loc_9938, h_loc_12391]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 (by exact_mod_cast hq₀.ne'))
  have hX2 : ContDiffAt ℝ 2 X z := hX.contDiffAt.restrict_scalars ℝ
  have h_loc_13417 : ContDiffAt ℝ 2 η z := hη.contDiffAt.restrict_scalars ℝ
  have h_le_5311 : ContDiffAt ℝ 2 Y z := hY.contDiffAt.restrict_scalars ℝ
  have hL2 : ContDiffAt ℝ 2 L z := h_mem_1355.contDiffAt.restrict_scalars ℝ
  have h_subset_83 : ContDiffAt ℝ 2 (fun t => c (X t)) z :=
    ((hc.contDiffAt (isOpen_compl_singleton.mem_nhds hx₀)).of_le (by norm_cast)).comp z hX2
  have rat_norm_inv_two_le_one := cont_diff_at_of_coordinates h_subset_83 h_loc_13417
  have h_loc_19454 : exists_hermitian_quadratic_potential (Matrix.of (c (X z))) (η z) = q₀ := by rw [h_arg_14788, h_arg_622, hcs]
  have hu2 : ContDiffAt ℝ 2 (fun t => Real.log (exists_hermitian_quadratic_potential (Matrix.of (c (X t))) (η t))) z :=
    (Real.contDiffAt_log.2 (by rw [h_loc_19454]; exact hq₀.ne')).comp z rat_norm_inv_two_le_one
  have h_loc_18986 : ContDiffAt ℝ 2 (fun w : Space_1 1 => Real.log (exists_bounded_radical_certificate w)) (L z) :=
    (Real.contDiffAt_log.2 h_ne_zero_890).comp _ cont_diff_radical_certificate.contDiffAt
  have hv₁ : ContDiffAt ℝ 2 (fun t => Real.log (exists_bounded_radical_certificate (L t))) z := h_loc_18986.comp z hL2
  have h_loc_9893 : ContDiffAt ℝ 2 K (Y z) := by rw [h_loc_12204]; exact hK2
  have h_loc_7328 : ContDiffAt ℝ 2 (fun t => K (Y t)) z := h_loc_9893.comp z h_le_5311
  have h_loc_23608 : mem_weight_subgroup_of_block_diagonal (fun t => Real.log (exists_bounded_radical_certificate (L t))) z 1 = 0 := by
    have h := hL.2.1 ℂ (Space_1 1) (fun w => Real.log (exists_bounded_radical_certificate w)) L z 1 h_loc_18986 h_mem_1355
    rw [show (fun t => Real.log (exists_bounded_radical_certificate (L t))) = (fun w : Space_1 1 => Real.log (exists_bounded_radical_certificate w)) ∘ L from rfl, h,
      (((hG 1 0).2 (L z) h_loc_23182).2 _).1, fiber_pairing_zero_in_dimension_one]
  have h_loc_9208 : mem_weight_subgroup_of_block_diagonal (fun t => K (Y t)) z 1 = mem_weight_subgroup_of_block_diagonal K s (deriv Y z) := by
    have h := hL.2.1 ℂ (Space_1 N) K Y z 1 h_loc_9893 hY
    rw [show (fun t => K (Y t)) = K ∘ Y from rfl, h, h_loc_12204, fderiv_apply_one_eq_deriv]
  have hsub := weight_subgroup_sub hv₁ h_loc_7328 1
  beta_reduce at hsub
  have hPs : ∀ᶠ y in 𝓝 s, (Matrix.of (c y)).PosDef :=
    eventually_pos_def_of_hermitian (hc.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds
      (fun h => h0 (h ▸ ha)))) norm_pairing_le_of_orthogonal hC₀
  have h_loc_17860 : Tendsto Y (𝓝 z) (𝓝 s) := h_loc_12204 ▸ hY.continuousAt
  have h_ne_zero_1164 : ∀ᶠ t in 𝓝 z, φ t ≠ 0 := hφ.continuousAt.eventually_ne (by rw [h_loc_21117]; exact one_ne_zero)
  have h_ne_zero_1276 : ∀ᶠ t in 𝓝 z, star ℓ ⬝ᵥ η t ≠ 0 :=
    h_analytic_59.continuousAt.eventually_ne (by rw [h_loc_12391]; exact_mod_cast hq₀.ne')
  have hle : ∀ᶠ t in 𝓝 z, Real.log (exists_bounded_radical_certificate (L t)) - K (Y t) ≤
      Real.log (exists_hermitian_quadratic_potential (Matrix.of (c (X t))) (η t)) := by
    filter_upwards [h_loc_17860.eventually hPs, h_ne_zero_1164, h_ne_zero_1276] with t h_loc_11712 hφt hdt
    have hct : c (X t) = c (Y t) := (hhom (a / φ t) (X t) (div_ne_zero ha0 hφt)).symm
    have h_loc_23119 := hermitian_cauchy_schwarz h_loc_11712 ℓ (η t)
    have h_mem_2162 : 0 < exists_hermitian_quadratic_potential (Matrix.of (c (Y t)))⁻¹ ℓ := hermitian_potential_pos h_loc_11712.inv hℓ
    have hn : 0 < ‖star ℓ ⬝ᵥ η t‖ ^ 2 := by have := norm_pos_iff.2 hdt; positivity
    simp only [hK]
    rw [hct, h_loc_9938, ← Real.log_div hn.ne' h_mem_2162.ne']
    exact Real.log_le_log (div_pos hn h_mem_2162) ((div_le_iff₀ h_mem_2162).2 h_loc_23119)
  have heq : Real.log (exists_bounded_radical_certificate (L z)) - K (Y z) = Real.log (exists_hermitian_quadratic_potential (Matrix.of (c (X z))) (η z)) := by
    simp only [hK]
    rw [h_loc_9938, h_loc_12391, h_loc_12204, ← h_arg_622, h_loc_13231, h_loc_19454, Complex.norm_real, Real.norm_of_nonneg hq₀.le,
      Real.log_pow]
    push_cast; ring
  have hcmp := second_derivative_comparison hu2 (hv₁.sub h_loc_7328) hle heq 1
  have h_loc_17407 : 0 ≤ measurable_fiber_integral_sum (X z) (deriv X z) := (((hG N 0).2 (X z) hx₀).2 _).2.1
  have h_loc_15195 : exists_bounded_radical_certificate s ≤ auxiliary_matrix_minor := h_loc_21879 s ha
  have hKW := h_le_1590 (deriv Y z)
  rw [hsub, h_loc_23608, h_loc_9208] at hcmp
  rw [h_loc_2534] at hKW
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_loc_15195 first_period_eq) h_loc_17407]

theorem hermitian_potential_estimate : stability_condition_1 := by
  unfold stability_condition_1 analytic_derivative_condition_65
  intro hL hG N R c S hc hhom hS h0 hpos
  have hij : ∀ i j, ContDiffOn ℝ ∞ (fun y => c y i j) {0}ᶜ := fun i j =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hc i) j
  obtain ⟨b, hb, h_le_7290⟩ := homogeneous_matrix_compact_estimate (c := fun y i j => (c y i j + star (c y j i)) / 2)
    hL hG (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ((hij i j).add (Complex.conjCLE.contDiff.comp_contDiffOn (hij j i))).div_const 2)
    (fun a y ha => by simp only [hhom a y ha]) hS h0
    (fun y hy => by
      convert hpos y hy using 2
      ext i j
      have := (hpos y hy).isHermitian.apply i j
      simp only [Matrix.of_apply] at this ⊢
      rw [this]; ring)
    (fun y => Matrix.IsHermitian.ext fun i j => by
      simp only [Matrix.of_apply, star_div₀, star_add, star_star, star_ofNat]; ring)
  refine ⟨b, hb, fun X η z hX hη h_ne_zero_955 h_loc_9068 => ?_⟩
  have hq : ∀ t, exists_hermitian_quadratic_potential (Matrix.of fun i j => (c (X t) i j + star (c (X t) j i)) / 2) (η t) =
      exists_hermitian_quadratic_potential (Matrix.of (c (X t))) (η t) := fun t => quadratic_form_hermitian_part _ _
  simpa only [hq] using h_le_7290 X η z hX hη h_ne_zero_955 h_loc_9068

end w_arith.Hyperbolic_1
