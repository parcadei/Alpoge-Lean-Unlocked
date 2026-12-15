import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.IntertwinerErrorBound_M66906
import P.DirectionalDerivativesCommute_M58735
import P.MixedDirectionalDerivativeFormula_M37752

noncomputable section

open MeasureTheory Complex ComplexConjugate
open scoped ContDiff
open w_arith.Hyperbolic_1.CompactSupportIntegration w_arith.Hyperbolic_1.ComplexSmoothness w_arith.Hyperbolic_1.FiniteCoordinateDerivatives

namespace w_arith.Hyperbolic_1

variable {n : ℕ}

private theorem cont_diff_intertwiner {g : Space_1 n → ℂ} (hg : ContDiff ℝ ∞ g) (u : Space_1 n) :
    ContDiff ℝ ∞ (fun z => exists_real_invertible_intertwiner g z u) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  unfold exists_real_invertible_intertwiner
  exact ((h.clm_apply contDiff_const).sub (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2

private theorem smooth_directional_derivative {g : Space_1 n → ℂ} (hg : ContDiff ℝ ∞ g) (u : Space_1 n) :
    ContDiff ℝ ∞ (fun z => directional_derivative g z u) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  unfold directional_derivative
  exact ((h.clm_apply contDiff_const).add (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2

private theorem fderiv_eq_zero_outside_tsupport {g : Space_1 n → ℂ} {y : Space_1 n} (hy : y ∉ tsupport g) :
    fderiv ℝ g y = 0 := by
  by_contra h
  exact hy (support_fderiv_subset ℝ h)

private theorem directional_eval_eq_zero_off_tsupport {g : Space_1 n → ℂ} {y : Space_1 n} (hy : y ∉ tsupport g) (u : Space_1 n) :
    exists_real_invertible_intertwiner g y u = 0 := by
  simp [exists_real_invertible_intertwiner, fderiv_eq_zero_outside_tsupport hy]

private theorem directional_derivative_zero_off_support {g : Space_1 n → ℂ} {y : Space_1 n} (hy : y ∉ tsupport g) (u : Space_1 n) :
    directional_derivative g y u = 0 := by
  simp [directional_derivative, fderiv_eq_zero_outside_tsupport hy]

private theorem compact_support_directional_deriv {g : Space_1 n → ℂ} (hg : HasCompactSupport g) (u : Space_1 n) :
    HasCompactSupport (fun z => directional_derivative g z u) :=
  HasCompactSupport.intro hg fun _ hy => directional_derivative_zero_off_support hy u

private theorem integrable_of_compact_support {f : Space_1 n → ℂ} {K : Set (Space_1 n)} (hK : IsCompact K)
    (hf : Continuous f) (h : ∀ y ∉ K, f y = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h)

private theorem integral_intertwiner_difference {φ : Space_1 n → ℝ} {A B : Space_1 n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hA : ContDiff ℝ ∞ A) (h_loc_13737 : HasCompactSupport A) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (u v : Space_1 n) :
    ∫ y, (exists_real_invertible_intertwiner A y u - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y u * A y) *
        conj (exists_real_invertible_intertwiner B y v - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y v * B y) * (Real.exp (-φ y) : ℂ) =
      (∫ y, A y * conj (B y) * conj (directional_derivative (fun z => exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z v) y u) *
          (Real.exp (-φ y) : ℂ)) +
        ∫ y, directional_derivative A y v * conj (directional_derivative B y u) * (Real.exp (-φ y) : ℂ) := by
  have hφc : ContDiff ℝ ∞ (fun z => (φ z : ℂ)) := ofRealCLM.contDiff.comp hφ
  have hW : Continuous fun y => (Real.exp (-φ y) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have hG : ContDiff ℝ ∞ (fun z => exists_real_invertible_intertwiner B z v - exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z v * B z) :=
    (cont_diff_intertwiner hB v).sub ((cont_diff_intertwiner hφc v).mul hB)
  have hC := smooth_directional_derivative hB u
  have h_ne_zero_861 := hA.continuous
  have hB0 := hB.continuous
  have analytic_geometry := hC.continuous
  have integral_finset := (cont_diff_intertwiner hC v).continuous
  have hQ := (smooth_directional_derivative (cont_diff_intertwiner hφc v) u).continuous
  have hP := (cont_diff_intertwiner hφc v).continuous
  have hD := (smooth_directional_derivative hA v).continuous
  rw [intertwiner_error_bound hφ hA h_loc_13737 hG u]
  have h3 := intertwiner_error_bound hφ hC (compact_support_directional_deriv hBc u) hA v
  have key : ∀ y, A y * conj (directional_derivative (fun z => exists_real_invertible_intertwiner B z v - exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z v * B z) y u) *
      (Real.exp (-φ y) : ℂ) =
      conj ((exists_real_invertible_intertwiner (fun z => directional_derivative B z u) y v - exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) y v * directional_derivative B y u) * conj (A y) *
        (Real.exp (-φ y) : ℂ)) -
      A y * conj (B y) * conj (directional_derivative (fun z => exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z v) y u) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [directional_derivatives_commute_2 hφ hB y v u]
    simp only [map_sub, map_mul, conj_conj, conj_ofReal]
    ring
  simp_rw [key]
  have ist_101 : Integrable fun y => conj ((exists_real_invertible_intertwiner (fun z => directional_derivative B z u) y v - exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) y v *
      directional_derivative B y u) * conj (A y) * (Real.exp (-φ y) : ℂ)) :=
    integrable_of_compact_support h_loc_13737 (by fun_prop) fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  have ite_101 : Integrable fun y => A y * conj (B y) *
      conj (directional_derivative (fun z => exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z v) y u) * (Real.exp (-φ y) : ℂ) :=
    integrable_of_compact_support h_loc_13737 (by fun_prop) fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  rw [integral_sub ist_101 ite_101, integral_conj, h3, map_neg, ← integral_conj]
  have e : ∀ y, conj (directional_derivative B y u * conj (directional_derivative A y v) * (Real.exp (-φ y) : ℂ)) =
      directional_derivative A y v * conj (directional_derivative B y u) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp only [map_mul, conj_conj, conj_ofReal]
    ring
  simp_rw [e]
  ring

private theorem integral_double_sum {f : Fin n → Fin n → Space_1 n → ℂ} (hf : ∀ j k, Integrable (f j k)) :
    ∫ y, ∑ j, ∑ k, f j k y = ∑ j, ∑ k, ∫ y, f j k y := by
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hf j k]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun k _ => hf j k

private theorem skew_norm_sq_eq (p : Fin n → Fin n → ℂ) :
    (((∑ j, ∑ k, ‖p k j - p j k‖ ^ 2) / 2 : ℝ) : ℂ) =
      ∑ j, ∑ k, p j k * conj (p j k) - ∑ j, ∑ k, p j k * conj (p k j) := by
  have e : ∀ j k, ((‖p k j - p j k‖ ^ 2 : ℝ) : ℂ) = p k j * conj (p k j) + p j k * conj (p j k) -
      p k j * conj (p j k) - p j k * conj (p k j) := by
    intro j k
    rw [ofReal_pow, ← mul_conj', map_sub]
    ring
  simp only [ofReal_div, ofReal_sum, e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j k => p k j * conj (p k j)),
    Finset.sum_comm (f := fun j k => p k j * conj (p j k))]
  push_cast
  ring

private theorem mixed_directional_derivative_identity {φ : Space_1 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : Space_1 n) :
    (mem_weight_subgroup_of_block_diagonal φ y a : ℂ) = ∑ j, ∑ k, a j * conj (a k) *
      conj (directional_derivative (fun z => exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z (drop_nonpos_of_zero_direction k)) y (drop_nonpos_of_zero_direction j)) := by
  have h := congrArg conj (mixed_directional_derivative_formula hφ y a)
  rw [conj_ofReal] at h
  rw [h]
  simp only [map_sum, map_mul, conj_conj]

theorem real_exponential_condition : analytic_derivative_condition_19 := by
  intro n φ α hφ hα
  have hs : ∀ j, ContDiff ℝ ∞ (α j) := fun j => (hα j).1
  have hc : ∀ j, HasCompactSupport (α j) := fun j => (hα j).2.1
  have hφc : ContDiff ℝ ∞ (fun z => (φ z : ℂ)) := ofRealCLM.contDiff.comp hφ
  have hK : IsCompact (⋃ j, tsupport (α j)) := isCompact_iUnion fun j => hc j
  have h0 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j, y ∉ tsupport (α j) :=
    fun y hy j h => hy (Set.mem_iUnion.2 ⟨j, h⟩)
  have z0 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j, α j y = 0 :=
    fun y hy j => image_eq_zero_of_notMem_tsupport (h0 y hy j)
  have map_zeta_ratio_inv_action : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j u, exists_real_invertible_intertwiner (α j) y u = 0 := fun y hy j => directional_eval_eq_zero_off_tsupport (h0 y hy j)
  have determinant_product_equations_of_fintype : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j u, directional_derivative (α j) y u = 0 := fun y hy j => directional_derivative_zero_off_support (h0 y hy j)
  have cα : ∀ j, Continuous (α j) := fun j => (hs j).continuous
  have c1 : ∀ j u, Continuous fun y => exists_real_invertible_intertwiner (α j) y u := fun j u => (cont_diff_intertwiner (hs j) u).continuous
  have c2 : ∀ j u, Continuous fun y => directional_derivative (α j) y u := fun j u => (smooth_directional_derivative (hs j) u).continuous
  have curve_point_vanishing_of_fiber_hypotheses : ∀ u, Continuous fun y => exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y u := fun u => (cont_diff_intertwiner hφc u).continuous
  have integer_ring_criterion_of_saturation : ∀ u v, Continuous fun y => directional_derivative (fun z => exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z u) y v :=
    fun u v => (smooth_directional_derivative (cont_diff_intertwiner hφc u) v).continuous
  have bounded_projection_weight : Continuous fun y => (Real.exp (-φ y) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have integrable_on_of_compact_support : ∀ f : Space_1 n → ℂ, Continuous f → (∀ y ∉ ⋃ j, tsupport (α j), f y = 0) → Integrable f :=
    fun f hf h => integrable_of_compact_support hK hf h
  have hN : 0 ≤ ∫ y, (∑ j, ∑ k, ‖directional_derivative (α j) y (drop_nonpos_of_zero_direction k)‖ ^ 2) * Real.exp (-φ y) :=
    integral_nonneg fun y => mul_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      sq_nonneg _) (Real.exp_pos _).le
  suffices h : (∫ y, (‖∑ j, (exists_real_invertible_intertwiner (α j) y (drop_nonpos_of_zero_direction j) - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j) * α j y)‖ ^ 2 +
      (∑ j, ∑ k, ‖directional_derivative (α k) y (drop_nonpos_of_zero_direction j) - directional_derivative (α j) y (drop_nonpos_of_zero_direction k)‖ ^ 2) / 2) * Real.exp (-φ y)) =
      (∫ y, mem_weight_subgroup_of_block_diagonal φ y (fun j => α j y) * Real.exp (-φ y)) +
        ∫ y, (∑ j, ∑ k, ‖directional_derivative (α j) y (drop_nonpos_of_zero_direction k)‖ ^ 2) * Real.exp (-φ y) by
    rw [h]
    linarith

  apply ofReal_injective
  rw [ofReal_add, ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_complex_ofReal]
  have pt : ∀ y, (((‖(∑ j, (exists_real_invertible_intertwiner (α j) y (drop_nonpos_of_zero_direction j) - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j) * α j y))‖ ^ 2 +
      (∑ j, ∑ k, ‖directional_derivative (α k) y (drop_nonpos_of_zero_direction j) - directional_derivative (α j) y (drop_nonpos_of_zero_direction k)‖ ^ 2) / 2) * Real.exp (-φ y) : ℝ) : ℂ) =
      (∑ j, (exists_real_invertible_intertwiner (α j) y (drop_nonpos_of_zero_direction j) - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j) * α j y)) * conj (∑ j, (exists_real_invertible_intertwiner (α j) y (drop_nonpos_of_zero_direction j) - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j) * α j y)) * (Real.exp (-φ y) : ℂ) +
        (∑ j, ∑ k, directional_derivative (α j) y (drop_nonpos_of_zero_direction k) * conj (directional_derivative (α j) y (drop_nonpos_of_zero_direction k))) * (Real.exp (-φ y) : ℂ) -
        (∑ j, ∑ k, directional_derivative (α j) y (drop_nonpos_of_zero_direction k) * conj (directional_derivative (α k) y (drop_nonpos_of_zero_direction j))) * (Real.exp (-φ y) : ℂ) := by
    intro y
    have e := skew_norm_sq_eq (fun j k => directional_derivative (α j) y (drop_nonpos_of_zero_direction k))
    rw [ofReal_mul, ofReal_add, e, ofReal_pow, ← mul_conj']
    ring
  have residue_comparison_coordinate_transform : ∀ y, (((∑ j, ∑ k, ‖directional_derivative (α j) y (drop_nonpos_of_zero_direction k)‖ ^ 2) * Real.exp (-φ y) : ℝ) : ℂ) =
      (∑ j, ∑ k, directional_derivative (α j) y (drop_nonpos_of_zero_direction k) * conj (directional_derivative (α j) y (drop_nonpos_of_zero_direction k))) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp only [ofReal_mul, ofReal_sum, ofReal_pow, mul_conj']
  have local_property_of_uniform_presentations : ∀ y, ((mem_weight_subgroup_of_block_diagonal φ y (fun j => α j y) * Real.exp (-φ y) : ℝ) : ℂ) =
      ∑ j, ∑ k, α j y * conj (α k y) *
        conj (directional_derivative (fun z => exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z (drop_nonpos_of_zero_direction k)) y (drop_nonpos_of_zero_direction j)) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [ofReal_mul, mixed_directional_derivative_identity hφ]
    simp only [Finset.sum_mul]
  simp_rw [pt, residue_comparison_coordinate_transform, local_property_of_uniform_presentations]
  have h_loc_19458 : Integrable fun y => (∑ j, (exists_real_invertible_intertwiner (α j) y (drop_nonpos_of_zero_direction j) - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j) * α j y)) * conj (∑ j, (exists_real_invertible_intertwiner (α j) y (drop_nonpos_of_zero_direction j) - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j) * α j y)) * (Real.exp (-φ y) : ℂ) :=
    integrable_on_of_compact_support _ (by fun_prop) fun y hy => by simp [z0 y hy, map_zeta_ratio_inv_action y hy]
  have iN : Integrable fun y => (∑ j, ∑ k, directional_derivative (α j) y (drop_nonpos_of_zero_direction k) * conj (directional_derivative (α j) y (drop_nonpos_of_zero_direction k))) * (Real.exp (-φ y) : ℂ) :=
    integrable_on_of_compact_support _ (by fun_prop) fun y hy => by simp [determinant_product_equations_of_fintype y hy]
  have iM : Integrable fun y => (∑ j, ∑ k, directional_derivative (α j) y (drop_nonpos_of_zero_direction k) * conj (directional_derivative (α k) y (drop_nonpos_of_zero_direction j))) * (Real.exp (-φ y) : ℂ) :=
    integrable_on_of_compact_support _ (by fun_prop) fun y hy => by simp [determinant_product_equations_of_fintype y hy]
  have h_integrable_7 : Integrable fun y => (∑ j, (exists_real_invertible_intertwiner (α j) y (drop_nonpos_of_zero_direction j) - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j) * α j y)) * conj (∑ j, (exists_real_invertible_intertwiner (α j) y (drop_nonpos_of_zero_direction j) - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j) * α j y)) * (Real.exp (-φ y) : ℂ) +
      (∑ j, ∑ k, directional_derivative (α j) y (drop_nonpos_of_zero_direction k) * conj (directional_derivative (α j) y (drop_nonpos_of_zero_direction k))) * (Real.exp (-φ y) : ℂ) := h_loc_19458.add iN
  rw [integral_sub h_integrable_7 iM, integral_add h_loc_19458 iN]
  have finite_configuration_data : ∀ j k, Integrable fun y => (exists_real_invertible_intertwiner (α j) y (drop_nonpos_of_zero_direction j) - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j) * α j y) * conj (exists_real_invertible_intertwiner (α k) y (drop_nonpos_of_zero_direction k) - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction k) * α k y) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integrable_on_of_compact_support _ (by fun_prop) fun y hy => by simp [z0 y hy, map_zeta_ratio_inv_action y hy]
  have ist_101 : ∀ j k, Integrable fun y => α j y * conj (α k y) *
      conj (directional_derivative (fun z => exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z (drop_nonpos_of_zero_direction k)) y (drop_nonpos_of_zero_direction j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integrable_on_of_compact_support _ (by fun_prop) fun y hy => by simp [z0 y hy]
  have ite_101 : ∀ j k, Integrable fun y => directional_derivative (α j) y (drop_nonpos_of_zero_direction k) * conj (directional_derivative (α k) y (drop_nonpos_of_zero_direction j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integrable_on_of_compact_support _ (by fun_prop) fun y hy => by simp [determinant_product_equations_of_fintype y hy]
  have e1 : ∀ y, (∑ j, (exists_real_invertible_intertwiner (α j) y (drop_nonpos_of_zero_direction j) - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j) * α j y)) * conj (∑ j, (exists_real_invertible_intertwiner (α j) y (drop_nonpos_of_zero_direction j) - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j) * α j y)) * (Real.exp (-φ y) : ℂ) = ∑ j, ∑ k, (exists_real_invertible_intertwiner (α j) y (drop_nonpos_of_zero_direction j) - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j) * α j y) * conj (exists_real_invertible_intertwiner (α k) y (drop_nonpos_of_zero_direction k) - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction k) * α k y) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
  have e2 : ∀ y, (∑ j, ∑ k, directional_derivative (α j) y (drop_nonpos_of_zero_direction k) * conj (directional_derivative (α k) y (drop_nonpos_of_zero_direction j))) * (Real.exp (-φ y) : ℂ) =
      ∑ j, ∑ k, directional_derivative (α j) y (drop_nonpos_of_zero_direction k) * conj (directional_derivative (α k) y (drop_nonpos_of_zero_direction j)) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp_rw [Finset.sum_mul]
  simp_rw [e1, e2]
  rw [integral_double_sum finite_configuration_data, integral_double_sum ist_101, integral_double_sum ite_101]
  have hp : ∀ j k, ∫ y, (exists_real_invertible_intertwiner (α j) y (drop_nonpos_of_zero_direction j) - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j) * α j y) * conj (exists_real_invertible_intertwiner (α k) y (drop_nonpos_of_zero_direction k) - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction k) * α k y) * (Real.exp (-φ y) : ℂ) =
      (∫ y, α j y * conj (α k y) *
        conj (directional_derivative (fun z => exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z (drop_nonpos_of_zero_direction k)) y (drop_nonpos_of_zero_direction j)) * (Real.exp (-φ y) : ℂ)) +
      ∫ y, directional_derivative (α j) y (drop_nonpos_of_zero_direction k) * conj (directional_derivative (α k) y (drop_nonpos_of_zero_direction j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integral_intertwiner_difference hφ (hs j) (hc j) (hs k) (hc k) (drop_nonpos_of_zero_direction j) (drop_nonpos_of_zero_direction k)
  simp only [hp, Finset.sum_add_distrib]
  ring

end w_arith.Hyperbolic_1
