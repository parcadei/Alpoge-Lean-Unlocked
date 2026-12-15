import P.TransferDerivationBounds_M03130
import P.ExistsUniformValuationBoundOfIsAlgebra_M86628

noncomputable section
namespace w_arith.ValueGroupArithmetic.MatrixValuation_4
open w_arith.PolyValuations

variable {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)

def BoundedTranscendenceData (f f' : F) (r : Γ) : Prop := w (δ f - f') ≤ r

variable {w δ}

theorem homogeneous_linear_eval_zero (ap : WeightedFiberEstimate 2 w δ) : δ 0 = 0 := by
  have a := ap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, Valuation.map_zero] at a
  exact (Valuation.zero_iff w).1 (le_antisymm a zero_le')

theorem bounded_data_derivative (f : F) (r : Γ) : BoundedTranscendenceData w δ f (δ f) r := by
  simp only [BoundedTranscendenceData, sub_self, Valuation.map_zero]; exact zero_le'

theorem bounded_transcendence_mono {f f' : F} {r r' : Γ} (h : BoundedTranscendenceData w δ f f' r) (hr : r ≤ r') : BoundedTranscendenceData w δ f f' r' := h.trans hr

theorem bounded_transcendence_add (ap : WeightedFiberEstimate 2 w δ) {f g f' g' : F} {r : Γ} (h1 : BoundedTranscendenceData w δ f f' r) (h2 : BoundedTranscendenceData w δ g g' r)
    (hf : w 2 * w f ≤ r) (hg : w 2 * w g ≤ r) : BoundedTranscendenceData w δ (f + g) (f' + g') r := by
  have a := ap.add f g
  rw [Nat.cast_ofNat] at a
  have e : δ (f + g) - (f' + g') = (δ (f + g) - δ f - δ g) + (δ f - f') + (δ g - g') := by ring
  unfold BoundedTranscendenceData; rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (a.trans ?_) h1)) h2)
  rcases le_total (w f) (w g) with h | h
  · rw [max_eq_right h]; exact hg
  · rw [max_eq_left h]; exact hf

theorem bounded_transcendence_mul (ap : WeightedFiberEstimate 2 w δ) {f g f' g' : F} {r1 r2 r : Γ} (h1 : BoundedTranscendenceData w δ f f' r1) (h2 : BoundedTranscendenceData w δ g g' r2)
    (h : w 2 * (w f * w g) ≤ r) (hf : w f * r2 ≤ r) (hg : w g * r1 ≤ r) :
    BoundedTranscendenceData w δ (f * g) (f * g' + g * f') r := by
  have a := ap.mul f g
  rw [Nat.cast_ofNat] at a
  have e : δ (f * g) - (f * g' + g * f') =
      (δ (f * g) - f * δ g - g * δ f) + f * (δ g - g') + g * (δ f - f') := by ring
  unfold BoundedTranscendenceData; rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (a.trans h) ?_)) ?_)
  · rw [w.map_mul]; exact (mul_le_mul_right h2 _).trans hf
  · rw [w.map_mul]; exact (mul_le_mul_right h1 _).trans hg

theorem bounded_transcendence_neg (ap : WeightedFiberEstimate 2 w δ) {f f' : F} {r : Γ} (h1 : BoundedTranscendenceData w δ f f' r) (hf : w 2 * w f ≤ r) :
    BoundedTranscendenceData w δ (-f) (-f') r := by
  have a := ap.add f (-f)
  rw [Nat.cast_ofNat, add_neg_cancel, homogeneous_linear_eval_zero ap, Valuation.map_neg, max_self] at a
  have e : δ (-f) - -f' = -(0 - δ f - δ (-f)) - (δ f - f') := by ring
  unfold BoundedTranscendenceData; rw [e]
  refine (w.map_sub _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]; exact a.trans hf

theorem bounded_transcendence_sub (ap : WeightedFiberEstimate 2 w δ) {f g f' g' : F} {r : Γ} (h1 : BoundedTranscendenceData w δ f f' r) (h2 : BoundedTranscendenceData w δ g g' r)
    (hf : w 2 * w f ≤ r) (hg : w 2 * w g ≤ r) : BoundedTranscendenceData w δ (f - g) (f' - g') r := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact bounded_transcendence_add ap h1 (bounded_transcendence_neg ap h2 hg) hf (by rwa [Valuation.map_neg])

theorem det_transform_identity {f g f' g' : F} {r : Γ} (h : BoundedTranscendenceData w δ f f' r) (e : f = g) (e' : f' = g') : BoundedTranscendenceData w δ g g' r := by
  subst e e'; exact h

section absolute_value_extension_estimate
variable {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1)
include hε hμ

theorem mu_sq_le_self : μ ^ 2 ≤ μ := by rw [sq]; exact mul_le_of_le_one_right' hμ
theorem mu_sq_le_one : μ ^ 2 ≤ 1 := (mu_sq_le_self hε hμ).trans hμ
theorem exists_transcendental_valuation_parameter : w 2 ≤ μ := hε.trans (mu_sq_le_self hε hμ)

theorem fourth_power_difference_estimate (ap : WeightedFiberEstimate 2 w δ) {x b : F} (hx : w x ≤ 1) (hb : w b ≤ 1) (hxb : w (x - b) ≤ μ) :
    w (x ^ 4 - b ^ 4) ≤ μ ^ 2 ∧
      BoundedTranscendenceData w δ (x ^ 4 - b ^ 4) (4 * x ^ 3 * δ x - 4 * b ^ 3 * δ b) (w 2 * μ ^ 2) := by
  have f1 := exists_transcendental_valuation_parameter hε hμ
  have f2 := mu_sq_le_self hε hμ
  have e1 : ∀ y : F, w y ≤ 1 → w 2 * w y ≤ w 2 := fun y hy => mul_le_of_le_one_right' hy
  have h_le_507 : w (x + b) ≤ μ := by
    rw [show x + b = (x - b) + 2 * b by ring]
    refine (w.map_add _ _).trans (max_le hxb ?_)
    rw [w.map_mul]; exact (mul_le_of_le_one_right' hb).trans f1
  have h_le_4823 : w (x * x + b * b) ≤ μ ^ 2 := by
    rw [show x * x + b * b = (x - b) * (x - b) + 2 * (x * b) by ring]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [w.map_mul, sq]; exact mul_le_mul' hxb hxb
    · rw [w.map_mul, w.map_mul]; exact (mul_le_of_le_one_right' (mul_le_one' hx hb)).trans hε
  have bQ : w ((x + b) * (x * x + b * b)) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_mul' h_le_507 h_le_4823).trans (mul_le_of_le_one_left' hμ)
  have transform_root_certificate : w ((x - b) * ((x + b) * (x * x + b * b))) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_mul' hxb bQ).trans (mul_le_of_le_one_left' hμ)
  have ex : x ^ 4 - b ^ 4 = (x - b) * ((x + b) * (x * x + b * b)) := by ring
  refine ⟨ex ▸ transform_root_certificate, ?_⟩
  have d1 : BoundedTranscendenceData w δ (x - b) (δ x - δ b) (w 2) :=
    bounded_transcendence_sub ap (bounded_data_derivative _ _) (bounded_data_derivative _ _) (e1 _ hx) (e1 _ hb)
  have d2 : BoundedTranscendenceData w δ (x + b) (δ x + δ b) (w 2) :=
    bounded_transcendence_add ap (bounded_data_derivative _ _) (bounded_data_derivative _ _) (e1 _ hx) (e1 _ hb)
  have exists_dual_derivation_basis_1 : ∀ y : F, w y ≤ 1 → BoundedTranscendenceData w δ (y * y) (y * δ y + y * δ y) (w 2) := fun y hy =>
    bounded_transcendence_mul ap (bounded_data_derivative _ 0) (bounded_data_derivative _ 0) (mul_le_of_le_one_right' (mul_le_one' hy hy))
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have analytic_complexity_bound : BoundedTranscendenceData w δ (x * x + b * b) ((x * δ x + x * δ x) + (b * δ b + b * δ b)) (w 2) :=
    bounded_transcendence_add ap (exists_dual_derivation_basis_1 x hx) (exists_dual_derivation_basis_1 b hb) (e1 _ (by rw [w.map_mul]; exact mul_le_one' hx hx))
      (e1 _ (by rw [w.map_mul]; exact mul_le_one' hb hb))
  have valuation_bound_of_zero_free_polydisc := bounded_transcendence_mul ap d2 analytic_complexity_bound (r := w 2 * μ)
    (mul_le_mul_right ((mul_le_mul' h_le_507 (h_le_4823.trans (mu_sq_le_one hε hμ))).trans (mul_one μ).le) _)
    (by rw [mul_comm]; exact mul_le_mul_right h_le_507 _)
    (by rw [mul_comm]; exact mul_le_mul_right (h_le_4823.trans f2) _)
  have derivation_six_eq_zero := bounded_transcendence_mul ap d1 valuation_bound_of_zero_free_polydisc (r := w 2 * μ ^ 2)
    (mul_le_mul_right (by rw [← w.map_mul]; exact transform_root_certificate) _)
    ((mul_le_mul_left hxb _).trans (by rw [sq, mul_left_comm]))
    (by rw [mul_comm]; exact mul_le_mul_right bQ _)
  exact det_transform_identity derivation_six_eq_zero ex.symm (by ring)
end absolute_value_extension_estimate

theorem fiber_weight_le_two (ap : WeightedFiberEstimate 2 w δ) : w (δ 1) ≤ w 2 := by
  have a := ap.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, Valuation.map_one] at a
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at a

section core
variable {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1)
include hε hμ

theorem bounded_transcendence_combine_1 (ap : WeightedFiberEstimate 2 w δ) (h_le_6587 : (2 : F) ≠ 0) {b P P' bounded_bilinear_relation_complexity h_arg_4020 : F} (hb : w b ≤ 1)
    (transform_root_certificate : w P ≤ μ ^ 2) (h_loc_15367 : w P' ≤ μ ^ 2) (hP : BoundedTranscendenceData w δ P bounded_bilinear_relation_complexity (w 2 * μ ^ 2))
    (hP' : BoundedTranscendenceData w δ P' h_arg_4020 (w 2 * μ ^ 2)) (key : (P - P') * (P - P') + 2 * ((P - P' - 1) * P' + P * b ^ 4) = 0) :
    w ((P - P') * (bounded_bilinear_relation_complexity - h_arg_4020) + ((P - P' - 1) * h_arg_4020 + P' * ((bounded_bilinear_relation_complexity - h_arg_4020) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * bounded_bilinear_relation_complexity)) +
      ((P - P' - 1) * P' + P * b ^ 4)) ≤ w 2 * μ ^ 2 := by
  have one := mu_sq_le_one hε hμ
  have e1 : ∀ {y : F}, w y ≤ μ ^ 2 → w 2 * w y ≤ w 2 * μ ^ 2 := fun h => mul_le_mul_right h _
  have h_le_7613 : w 2 * μ ^ 2 ≤ w 2 := mul_le_of_le_one_right' one
  have deriv_adjoint_exponential : BoundedTranscendenceData w δ (P - P') (bounded_bilinear_relation_complexity - h_arg_4020) (w 2 * μ ^ 2) := bounded_transcendence_sub ap hP hP' (e1 transform_root_certificate) (e1 h_loc_15367)
  have relation_factorial_bound : w (P - P') ≤ μ ^ 2 := (w.map_sub _ _).trans (max_le transform_root_certificate h_loc_15367)
  have h_loc_24621 : BoundedTranscendenceData w δ (P - P' - 1) ((bounded_bilinear_relation_complexity - h_arg_4020) - δ 1) (w 2) :=
    bounded_transcendence_sub ap (bounded_transcendence_mono deriv_adjoint_exponential h_le_7613) (bounded_data_derivative 1 _) (mul_le_of_le_one_right' (relation_factorial_bound.trans one))
      (by rw [Valuation.map_one, mul_one])
  have h_le_1553 : w (P - P' - 1) ≤ 1 := (w.map_sub _ _).trans (max_le (relation_factorial_bound.trans one) w.map_one.le)
  have dA : BoundedTranscendenceData w δ ((P - P' - 1) * P') ((P - P' - 1) * h_arg_4020 + P' * ((bounded_bilinear_relation_complexity - h_arg_4020) - δ 1)) (w 2 * μ ^ 2) :=
    bounded_transcendence_mul ap h_loc_24621 hP' (mul_le_mul_right ((mul_le_of_le_one_left' h_le_1553).trans h_loc_15367) _)
      (mul_le_of_le_one_left' h_le_1553) (by rw [mul_comm]; exact e1 h_loc_15367)
  have exists_dual_derivation_basis_1 : BoundedTranscendenceData w δ (b * b) (b * δ b + b * δ b) (w 2) :=
    bounded_transcendence_mul ap (bounded_data_derivative _ 0) (bounded_data_derivative _ 0) (mul_le_of_le_one_right' (mul_le_one' hb hb))
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have map_polynomial_family_comp : w (b * b) ≤ 1 := by rw [w.map_mul]; exact mul_le_one' hb hb
  have determinant_product_equations_of_pos := bounded_transcendence_mul ap exists_dual_derivation_basis_1 exists_dual_derivation_basis_1 (mul_le_of_le_one_right' (mul_le_one' map_polynomial_family_comp map_polynomial_family_comp))
    (mul_le_of_le_one_left' map_polynomial_family_comp) (mul_le_of_le_one_left' map_polynomial_family_comp)
  have analytic_complexity_bound : BoundedTranscendenceData w δ (b ^ 4) (4 * b ^ 3 * δ b) (w 2) := det_transform_identity determinant_product_equations_of_pos (by ring) (by ring)
  have h_le_7559 : w (b ^ 4) ≤ 1 := by rw [Valuation.map_pow]; exact pow_le_one' hb 4
  have h_le_1636 : BoundedTranscendenceData w δ (P * b ^ 4) (P * (4 * b ^ 3 * δ b) + b ^ 4 * bounded_bilinear_relation_complexity) (w 2 * μ ^ 2) :=
    bounded_transcendence_mul ap hP analytic_complexity_bound (mul_le_mul_right ((mul_le_of_le_one_right' h_le_7559).trans transform_root_certificate) _)
      (by rw [mul_comm]; exact e1 transform_root_certificate) (mul_le_of_le_one_left' h_le_7559)
  have extend_rational_matrix_algebra : w ((P - P' - 1) * P') ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_of_le_one_left' h_le_1553).trans h_loc_15367
  have add_le_of_power_bounds : w (P * b ^ 4) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_of_le_one_right' h_le_7559).trans transform_root_certificate
  have bounded_relation_complexity_comp := bounded_transcendence_add ap dA h_le_1636 (e1 extend_rational_matrix_algebra) (e1 add_le_of_power_bounds)
  have bG : w ((P - P' - 1) * P' + P * b ^ 4) ≤ μ ^ 2 := (w.map_add _ _).trans (max_le extend_rational_matrix_algebra add_le_of_power_bounds)
  have h_loc_1060 : (P - P') * (P - P') = -(2 * ((P - P' - 1) * P' + P * b ^ 4)) := by linear_combination key
  have h_loc_19318 : w ((P - P') * (P - P')) = w 2 * w ((P - P' - 1) * P' + P * b ^ 4) := by
    rw [h_loc_1060, Valuation.map_neg, w.map_mul]
  have h_loc_3720 : BoundedTranscendenceData w δ ((P - P') * (P - P')) ((P - P') * δ (P - P') + (P - P') * δ (P - P'))
      (w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) :=
    bounded_transcendence_mul ap (bounded_data_derivative _ 0) (bounded_data_derivative _ 0) (by rw [← w.map_mul, h_loc_19318])
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have d2 : BoundedTranscendenceData w δ 2 2 (w 2 * w 2) := by have := ap.prime; rw [Nat.cast_ofNat] at this; exact this
  have h_loc_21167 := bounded_transcendence_mul ap d2 (bounded_data_derivative ((P - P' - 1) * P' + P * b ^ 4) 0)
    (r := w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) le_rfl
    (by rw [mul_zero]; exact zero_le') (le_of_eq (by rw [mul_comm, mul_assoc]))
  have weighted_characteristic_integral := bounded_transcendence_add ap h_loc_3720 h_loc_21167 (le_of_eq (by rw [h_loc_19318])) (le_of_eq (by rw [w.map_mul]))
  unfold BoundedTranscendenceData at weighted_characteristic_integral
  rw [key, homogeneous_linear_eval_zero ap, zero_sub, Valuation.map_neg] at weighted_characteristic_integral
  have hc : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_le_6587
  have hY : w ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) ≤
      w 2 * μ ^ 2 := by
    have e : (P - P') * δ (P - P') + (P - P') * δ (P - P') +
        (2 * δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4) * 2) =
        2 * ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) := by ring
    rw [e, w.map_mul] at weighted_characteristic_integral
    calc _ = (w 2)⁻¹ * (w 2 * _) := (inv_mul_cancel_left₀ hc _).symm
      _ ≤ (w 2)⁻¹ * (w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) := mul_le_mul_right weighted_characteristic_integral _
      _ = w 2 * w ((P - P' - 1) * P' + P * b ^ 4) := inv_mul_cancel_left₀ hc _
      _ ≤ w 2 * μ ^ 2 := e1 bG
  have e : (P - P') * (bounded_bilinear_relation_complexity - h_arg_4020) + ((P - P' - 1) * h_arg_4020 + P' * ((bounded_bilinear_relation_complexity - h_arg_4020) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * bounded_bilinear_relation_complexity)) +
      ((P - P' - 1) * P' + P * b ^ 4) =
      ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) -
      (P - P') * (δ (P - P') - (bounded_bilinear_relation_complexity - h_arg_4020)) -
      (δ ((P - P' - 1) * P' + P * b ^ 4) - ((P - P' - 1) * h_arg_4020 + P' * ((bounded_bilinear_relation_complexity - h_arg_4020) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * bounded_bilinear_relation_complexity))) := by
    ring
  rw [e]
  refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le hY ?_)) bounded_relation_complexity_comp)
  rw [w.map_mul]; exact (mul_le_of_le_one_left' (relation_factorial_bound.trans one)).trans deriv_adjoint_exponential
end core

theorem transport_pow_eq_half_pow (q : ℝ) (n m : ℕ) (h : q * n = m) : w_arith.ValueGroupArithmetic.arithmetic_function_family_of_intertwining q ^ n = (1 / 2) ^ m := by
  rw [w_arith.ValueGroupArithmetic.arithmetic_function_family_of_intertwining, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]
theorem real_value_pos_1 (q : ℝ) : 0 < w_arith.ValueGroupArithmetic.arithmetic_function_family_of_intertwining q := Real.rpow_pos_of_pos two_pos _

section star
open w_arith.ValueGroupArithmetic w_arith.ValueGroupArithmetic.EquivariantDomainFamily
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F

theorem normalized_eighth_power_estimate (ap : WeightedFiberEstimate 2 w δ) (h_le_6587 : (2 : F) ≠ 0) {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1) {a : Fin 4 → F}
    (eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (one : a 3 = 1) (ne : ∀ i, a i ≠ 0) (le : ∀ i, w (a i) ≤ 1)
    (h1 : w (is_term_sum a) ≤ μ) (h_loc_21736 : w (valuation_parameter_2 a) ≤ μ) : w (eval_product_coeff_relation a ^ 2 / 2 - transfer_derivation_bounds δ a) ≤ w 2 * μ ^ 2 := by
  have differential_control_of_integrality : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by rw [one] at eq; simpa using eq
  obtain ⟨transform_root_certificate, bounded_bilinear_relation_complexity⟩ := fourth_power_difference_estimate hε hμ ap (le 0) (le 1) h_loc_21736
  obtain ⟨h_loc_15367, h_arg_4020⟩ := fourth_power_difference_estimate hε hμ ap (le 2) w.map_one.le h1
  have core := bounded_transcendence_combine_1 hε hμ ap h_le_6587 (le 1) transform_root_certificate h_loc_15367 bounded_bilinear_relation_complexity h_arg_4020 (by linear_combination differential_control_of_integrality)
  have hh' : transfer_derivation_bounds δ a = 4 * (a 0 ^ 7 * δ (a 0) + 1 ^ 7 * δ 1 - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) := by
    have n0 := ne 0; have n1 := ne 1; have power_growth_estimate_of_le_pow := ne 2
    simp only [EquivariantDomainFamily.transfer_derivation_bounds, EquivariantDomainFamily.f670928, one]
    field_simp
  have h_loc_14385 : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h_le_6587
  set P := a 0 ^ 4 - a 1 ^ 4
  set P' := a 2 ^ 4 - 1 ^ 4
  have e : eval_product_coeff_relation a ^ 2 / 2 - transfer_derivation_bounds δ a = -(((P - P') * ((4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)) -
      (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1)) + ((P - P' - 1) * (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1) +
      P' * (((4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)) - (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1)) - δ 1) +
      (P * (4 * a 1 ^ 3 * δ (a 1)) + a 1 ^ 4 * (4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)))) +
      ((P - P' - 1) * P' + P * a 1 ^ 4)) - 3 * δ 1 * P') := by
    rw [hh', eval_product_coeff_relation]
    simp only [P, P']
    linear_combination (2 : F)⁻¹ * differential_control_of_integrality - ((a 0 ^ 4 - a 1 ^ 4 - (a 2 ^ 4 - 1 ^ 4) - 1) * (a 2 ^ 4 - 1 ^ 4) +
      (a 0 ^ 4 - a 1 ^ 4) * a 1 ^ 4) * h_loc_14385
  rw [e, Valuation.map_neg]
  refine (w.map_sub _ _).trans (max_le core ?_)
  have analytic_tensor_entry : w (3 : F) ≤ 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num]
    exact (w.map_add _ _).trans (max_le w.map_one.le ((hε.trans (mu_sq_le_one hε hμ))))
  rw [w.map_mul, w.map_mul]
  calc w 3 * w (δ 1) * w P' ≤ 1 * w 2 * μ ^ 2 := mul_le_mul' (mul_le_mul' analytic_tensor_entry (fiber_weight_le_two ap)) h_loc_15367
    _ = w 2 * μ ^ 2 := by rw [one_mul]

theorem norm_comparison_of_scale {D : Derivation K F F} {a : Fin 4 → F} {la : K} (S : DirectionalValuationData 2 K F D) (hw : S.wei_121 ∈ ValuationIntegralityCriterion K (a 1))
    (hs : ResidueDerivationData D a la) (h2 : ‖(2 : K)‖ = 1 / 2)
    {μ : ℝ} (hμ : arithmetic_function_family_of_intertwining (1 / 4) ≤ μ) (hμ1 : μ ≤ 1) (h1 : Le K (a 1) (is_term_sum a) μ) (h_loc_21736 : Le K (a 1) (valuation_parameter_2 a) μ)
    (c : K) (hc : μ ≤ ‖c‖) :
    S.wei_121 (eval_product_coeff_relation a ^ 2 / 2 - transfer_derivation_bounds S.δ0 a) ≤ S.wei_121 (ι (2 * c ^ 2)) := by
  have nm := hw.1
  have ite_101 : ι 2 = (2 : F) := map_ofNat ι 2
  have h_le_6587 : (2 : F) ≠ 0 := by
    rw [← ite_101]; exact (map_ne_zero ι).2 (fun h => by rw [h, norm_zero] at h2; norm_num at h2)
  have le : ∀ i, S.wei_121 (a i) ≤ 1 := fun i => by
    have := (hs.le i i).1 _ hw 1 (by rw [norm_one])
    rwa [map_one, Valuation.map_one] at this
  have exists_affine_fourth_power_repr : (1 / 2 : ℝ) ≤ μ ^ 4 := by
    have := pow_le_pow_left₀ (real_value_pos_1 _).le hμ 4
    rwa [transport_pow_eq_half_pow _ 4 1 (by norm_num), pow_one] at this
  have m0 : 0 ≤ μ := (real_value_pos_1 _).le.trans hμ
  rcases le_or_gt ‖c‖ 1 with c1 | c1
  ·
    have h_le_7828 : S.wei_121 (ι c) ≤ 1 := by
      have := (nm c 1).2 (by rw [norm_one]; exact c1); rwa [map_one, Valuation.map_one] at this
    have h_le_7079 : S.wei_121 2 ≤ S.wei_121 (ι c) ^ 2 := by
      rw [← ite_101, ← Valuation.map_pow, ← map_pow]
      refine (nm 2 (c ^ 2)).2 ?_
      rw [h2, norm_pow]
      have : ‖c‖ ^ 4 ≤ ‖c‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) c1 (by norm_num)
      have : μ ^ 4 ≤ ‖c‖ ^ 4 := pow_le_pow_left₀ m0 hc 4
      linarith
    have := normalized_eighth_power_estimate S.mul_vec_projection h_le_6587 h_le_7079 h_le_7828 hs.exists_local_modular_solution.eq hs.one hs.exists_local_modular_solution.ne le (h1 _ hw c hc) (h_loc_21736 _ hw c hc)
    rwa [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow, ite_101]
  ·
    have h_le_6258 : S.wei_121 2 ≤ 1 ^ 2 := by
      rw [one_pow, ← ite_101]
      have := (nm 2 1).2 (by rw [h2, norm_one]; norm_num)
      rwa [map_one, Valuation.map_one] at this
    have s1 : S.wei_121 (is_term_sum a) ≤ 1 := (S.wei_121.map_sub _ _).trans (max_le (le 2) S.wei_121.map_one.le)
    have s1' : S.wei_121 (valuation_parameter_2 a) ≤ 1 := (S.wei_121.map_sub _ _).trans (max_le (le 0) (le 1))
    have := normalized_eighth_power_estimate S.mul_vec_projection h_le_6587 h_le_6258 le_rfl hs.exists_local_modular_solution.eq hs.one hs.exists_local_modular_solution.ne le s1 s1'
    refine this.trans ?_
    rw [one_pow, mul_one, map_mul, Valuation.map_mul, ite_101]
    refine le_mul_of_one_le_right' ?_
    rw [map_pow, Valuation.map_pow]
    refine one_le_pow_of_one_le' ?_ 2
    have := (nm 1 c).2 (by rw [norm_one]; exact c1.le)
    rwa [map_one, Valuation.map_one] at this
end star

section local_valuation_transfer_of_variable_family
open w_arith.ValueGroupArithmetic w_arith.ValueGroupArithmetic.EquivariantDomainFamily
variable {K : Type} [NormedField K] [Algebra K F]

theorem derivation_minor_expansion_first (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    EquivariantDomainFamily.m768693 D δ a 3 = 4 * a 3 * (-D (a 0) * δ (a 1) * a 2 + D (a 0) * δ (a 2) * a 1 + D (a 1) * δ (a 0) * a 2 -
      D (a 1) * δ (a 2) * a 0 - D (a 2) * δ (a 0) * a 1 + D (a 2) * δ (a 1) * a 0) := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2
  show a 0 * a 1 * a 2 * a 3 * (4 * EquivariantDomainFamily.exists_uniform_witnesses D δ a 0 2 1 2) = _
  simp only [EquivariantDomainFamily.exists_uniform_witnesses, EquivariantDomainFamily.f670928, EquivariantDomainFamily.det_linear_evaluations_eq_det_mul_det]
  field_simp
  ring

theorem derivation_minor_expansion_last (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    EquivariantDomainFamily.m768693 D δ a 1 = -4 * a 1 * (-D (a 0) * δ (a 2) * a 3 + D (a 0) * δ (a 3) * a 2 + D (a 2) * δ (a 0) * a 3 -
      D (a 2) * δ (a 3) * a 0 - D (a 3) * δ (a 0) * a 2 + D (a 3) * δ (a 2) * a 0) := by
  have h0 := n 0; have h2 := n 2; have h3 := n 3
  show a 0 * a 1 * a 2 * a 3 * (4 * EquivariantDomainFamily.exists_uniform_witnesses D δ a 2 3 0 3) = _
  simp only [EquivariantDomainFamily.exists_uniform_witnesses, EquivariantDomainFamily.f670928, EquivariantDomainFamily.det_linear_evaluations_eq_det_mul_det]
  field_simp
  ring

theorem block_entry_formulas (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    EquivariantDomainFamily.transfer_derivation_bounds δ a = 4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
  simp only [EquivariantDomainFamily.transfer_derivation_bounds, EquivariantDomainFamily.f670928]
  field_simp

theorem weighted_deriv_difference {D : Derivation K F F} {a : Fin 4 → F} (hs : ExtValProp.Com_101 D a) (δ : F → F) :
    EquivariantDomainFamily.transfer_derivation_bounds δ a * exi_101 D a 2 0 = a 1 ^ 7 * EquivariantDomainFamily.m768693 D δ a 3 / a 3 - a 3 ^ 7 * EquivariantDomainFamily.m768693 D δ a 1 / a 1 := by
  have n := hs.ne
  have h1 := n 1; have h3 := n 3
  by_cases c2 : (2 : F) = 0
  · have integer_ring_criterion_of_saturation : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, c2, mul_zero]
    rw [derivation_minor_expansion_first D δ n, derivation_minor_expansion_last D δ    n, block_entry_formulas δ n, integer_ring_criterion_of_saturation]; simp
  have derivation_eighth_power_sum := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one] at derivation_eighth_power_sum
  have polynomial_criterion_of_valuation_bounds : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero c2 c2) c2
  have S : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ polynomial_criterion_of_valuation_bounds; linear_combination derivation_eighth_power_sum
  rw [div_sub_div _ _ h3 h1, eq_div_iff (mul_ne_zero h3 h1), derivation_minor_expansion_first D δ n, derivation_minor_expansion_last D δ n, block_entry_formulas δ n, exi_101]
  linear_combination (4 * a 1 * a 3 * (D (a 0) * δ (a 2) - D (a 2) * δ (a 0))) * hs.eq +
    (4 * a 1 * a 3 * (δ (a 0) * a 2 - δ (a 2) * a 0)) * S
end local_valuation_transfer_of_variable_family

section indexed_entry_product
open w_arith.ValueGroupArithmetic w_arith.ValueGroupArithmetic.EquivariantDomainFamily
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F

theorem differential_coordinate_expansion (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) (i : Fin 4) :
    EquivariantDomainFamily.m768693 D δ a i = 4 * a i * ![
      δ (a 1) * exi_101 D a 2 3 + δ (a 2) * exi_101 D a 3 1 + δ (a 3) * exi_101 D a 1 2,
      δ (a 0) * exi_101 D a 2 3 + δ (a 2) * exi_101 D a 3 0 + δ (a 3) * exi_101 D a 0 2,
      δ (a 0) * exi_101 D a 3 1 + δ (a 1) * exi_101 D a 0 3 + δ (a 3) * exi_101 D a 1 0,
      δ (a 0) * exi_101 D a 2 1 + δ (a 1) * exi_101 D a 0 2 + δ (a 2) * exi_101 D a 1 0] i := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
  fin_cases i
  · show a 0 * a 1 * a 2 * a 3 * (4 * EquivariantDomainFamily.exists_uniform_witnesses D δ a 2 3 1 3) = _
    simp only [EquivariantDomainFamily.exists_uniform_witnesses, EquivariantDomainFamily.f670928, EquivariantDomainFamily.det_linear_evaluations_eq_det_mul_det, exi_101]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * EquivariantDomainFamily.exists_uniform_witnesses D δ a 2 3 0 3) = _
    simp only [EquivariantDomainFamily.exists_uniform_witnesses, EquivariantDomainFamily.f670928, EquivariantDomainFamily.det_linear_evaluations_eq_det_mul_det, exi_101]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * EquivariantDomainFamily.exists_uniform_witnesses D δ a 0 1 1 3) = _
    simp only [EquivariantDomainFamily.exists_uniform_witnesses, EquivariantDomainFamily.f670928, EquivariantDomainFamily.det_linear_evaluations_eq_det_mul_det, exi_101]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * EquivariantDomainFamily.exists_uniform_witnesses D δ a 0 2 1 2) = _
    simp only [EquivariantDomainFamily.exists_uniform_witnesses, EquivariantDomainFamily.f670928, EquivariantDomainFamily.det_linear_evaluations_eq_det_mul_det, exi_101]; field_simp; simp; ring

theorem valuation_linear_combination_le {x e1 e2 spe_100 p1 p2 projection_eq_of_bracket_eq_zero : F} {r s : Γ} (hx : w x ≤ 1) (h1 : w e1 ≤ r) (h2 : w e2 ≤ r) (h3 : w spe_100 ≤ r)
    (bracket_quadratic_form_le : w p1 ≤ s) (definable_formula_exists_arrays : w p2 ≤ s) (eva_104 : w projection_eq_of_bracket_eq_zero ≤ s) :
    w (4 * x * (e1 * p1 + e2 * p2 + spe_100 * projection_eq_of_bracket_eq_zero)) ≤ w 4 * (r * s) := by
  have t : ∀ {e p : F}, w e ≤ r → w p ≤ s → w (e * p) ≤ r * s := fun he hp => by
    rw [w.map_mul]; exact mul_le_mul' he hp
  rw [w.map_mul, w.map_mul]
  refine mul_le_mul' (mul_le_of_le_one_right' hx) ?_
  exact (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (t h1 bracket_quadratic_form_le) (t h2 definable_formula_exists_arrays))) (t h3 eva_104))

theorem deriv_eq_sum_of_weighted_sum {D : Derivation K F F} {a : Fin 4 → F} (eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (c2 : (2 : F) ≠ 0) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have derivation_eighth_power_sum := congrArg D eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one] at derivation_eighth_power_sum
  have polynomial_criterion_of_valuation_bounds : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero c2 c2) c2
  apply mul_left_cancel₀ polynomial_criterion_of_valuation_bounds; linear_combination derivation_eighth_power_sum

variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem residue_coordinate_le_one (S : DirectionalValuationData 2 K F D) (hw : S.wei_121 ∈ ValuationIntegralityCriterion K (a 1)) (hs : ResidueDerivationData D a la) (i : Fin 4) :
    S.wei_121 (a i) ≤ 1 := by
  have := (hs.le i i).1 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this

theorem residue_entry_eq_scaled_transpose (hs : ResidueDerivationData D a la) (i j : Fin 4) : exi_101 D a i j = ι la * exists_coordinate_slice_degree_lt_three D a la j i := by
  have : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  rw [exists_coordinate_slice_degree_lt_three]; field_simp

theorem pair_valuation_le_scalar (S : DirectionalValuationData 2 K F D) (hw : S.wei_121 ∈ ValuationIntegralityCriterion K (a 1)) (hs : ResidueDerivationData D a la) (i j : Fin 4) :
    S.wei_121 (exi_101 D a i j) ≤ S.wei_121 (ι la) := by
  rw [residue_entry_eq_scaled_transpose hs, S.wei_121.map_mul]
  refine mul_le_of_le_one_right' ?_
  have := (hs.le j i).2 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this

theorem transfer_derivation_bound (S : DirectionalValuationData 2 K F D) (hw : S.wei_121 ∈ ValuationIntegralityCriterion K (a 1)) (hs : ResidueDerivationData D a la) (d : S.Dir) :
    S.wei_121 (EquivariantDomainFamily.transfer_derivation_bounds (S.δ d) a - EquivariantDomainFamily.transfer_derivation_bounds S.δ0 a) ≤ S.wei_121 (ι 8) := by
  have n := hs.exists_local_modular_solution.ne
  rw [block_entry_formulas _ n, block_entry_formulas _ n, map_ofNat]
  by_cases c2 : (2 : F) = 0
  · have integer_ring_criterion_of_saturation : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, c2, mul_zero]
    rw [integer_ring_criterion_of_saturation]; simp
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have HeightGrowthBounds := deriv_eq_sum_of_weighted_sum (D := D) hs.exists_local_modular_solution.eq c2
  set E : Fin 4 → F := fun k => S.δ d (a k) - S.δ0 (a k) - φ * D (a k)
  have e : 4 * (a 0 ^ 7 * S.δ d (a 0) + a 3 ^ 7 * S.δ d (a 3) - a 1 ^ 7 * S.δ d (a 1) - a 2 ^ 7 * S.δ d (a 2)) -
      4 * (a 0 ^ 7 * S.δ0 (a 0) + a 3 ^ 7 * S.δ0 (a 3) - a 1 ^ 7 * S.δ0 (a 1) - a 2 ^ 7 * S.δ0 (a 2)) =
      4 * (a 0 ^ 7 * E 0 + a 3 ^ 7 * E 3 - a 1 ^ 7 * E 1 - a 2 ^ 7 * E 2) := by
    simp only [E]; linear_combination (4 * φ) * HeightGrowthBounds
  rw [e]
  have le := residue_coordinate_le_one S hw hs
  have t : ∀ k, S.wei_121 (a k ^ 7 * E k) ≤ S.wei_121 2 := fun k => by
    rw [S.wei_121.map_mul, Valuation.map_pow]
    calc S.wei_121 (a k) ^ 7 * S.wei_121 (E k) ≤ 1 * S.wei_121 2 :=
          mul_le_mul' (pow_le_one' (le k) 7) ((hφ _).trans (mul_le_of_le_one_right' (le k)))
      _ = S.wei_121 2 := one_mul _
  rw [show (8 : F) = 4 * 2 by norm_num, S.wei_121.map_mul, S.wei_121.map_mul]
  refine mul_le_mul_right ?_ _
  exact (S.wei_121.map_sub _ _).trans (max_le ((S.wei_121.map_sub _ _).trans (max_le ((S.wei_121.map_add _ _).trans
    (max_le (t 0) (t 3))) (t 1))) (t 2))

theorem indexed_derivation_bound (S : DirectionalValuationData 2 K F D) (hw : S.wei_121 ∈ ValuationIntegralityCriterion K (a 1)) (hs : ResidueDerivationData D a la) (d : S.Dir) (i : Fin 4) :
    S.wei_121 (EquivariantDomainFamily.m768693 D (S.δ d) a i - EquivariantDomainFamily.m768693 D S.δ0 a i) ≤ S.wei_121 (ι (8 * la)) := by
  have n := hs.exists_local_modular_solution.ne
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have le := residue_coordinate_le_one S hw hs
  have hE : ∀ k, S.wei_121 (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.wei_121 2 := fun k =>
    (hφ _).trans (mul_le_of_le_one_right' (le k))
  have P := pair_valuation_le_scalar S hw hs
  rw [differential_coordinate_expansion D _ n, differential_coordinate_expansion D _ n, map_mul, map_ofNat, show (8 : F) = 4 * 2 by norm_num, S.wei_121.map_mul,
    S.wei_121.map_mul]
  fin_cases i
  · have e : 4 * a 0 * (S.δ d (a 1) * exi_101 D a 2 3 + S.δ d (a 2) * exi_101 D a 3 1 + S.δ d (a 3) * exi_101 D a 1 2) -
        4 * a 0 * (S.δ0 (a 1) * exi_101 D a 2 3 + S.δ0 (a 2) * exi_101 D a 3 1 + S.δ0 (a 3) * exi_101 D a 1 2) =
        4 * a 0 * ((S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * exi_101 D a 2 3 +
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * exi_101 D a 3 1 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * exi_101 D a 1 2) := by
      simp only [exi_101]; ring
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; rw [e]
    exact (valuation_linear_combination_le (le 0) (hE 1) (hE 2) (hE 3) (P 2 3) (P 3 1) (P 1 2)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 1 * (S.δ d (a 0) * exi_101 D a 2 3 + S.δ d (a 2) * exi_101 D a 3 0 + S.δ d (a 3) * exi_101 D a 0 2) -
        4 * a 1 * (S.δ0 (a 0) * exi_101 D a 2 3 + S.δ0 (a 2) * exi_101 D a 3 0 + S.δ0 (a 3) * exi_101 D a 0 2) =
        4 * a 1 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * exi_101 D a 2 3 +
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * exi_101 D a 3 0 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * exi_101 D a 0 2) := by
      simp only [exi_101]; ring
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]; rw [e]
    exact (valuation_linear_combination_le (le 1) (hE 0) (hE 2) (hE 3) (P 2 3) (P 3 0) (P 0 2)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 2 * (S.δ d (a 0) * exi_101 D a 3 1 + S.δ d (a 1) * exi_101 D a 0 3 + S.δ d (a 3) * exi_101 D a 1 0) -
        4 * a 2 * (S.δ0 (a 0) * exi_101 D a 3 1 + S.δ0 (a 1) * exi_101 D a 0 3 + S.δ0 (a 3) * exi_101 D a 1 0) =
        4 * a 2 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * exi_101 D a 3 1 +
          (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * exi_101 D a 0 3 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * exi_101 D a 1 0) := by
      simp only [exi_101]; ring
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; rw [e]
    exact (valuation_linear_combination_le (le 2) (hE 0) (hE 1) (hE 3) (P 3 1) (P 0 3) (P 1 0)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 3 * (S.δ d (a 0) * exi_101 D a 2 1 + S.δ d (a 1) * exi_101 D a 0 2 + S.δ d (a 2) * exi_101 D a 1 0) -
        4 * a 3 * (S.δ0 (a 0) * exi_101 D a 2 1 + S.δ0 (a 1) * exi_101 D a 0 2 + S.δ0 (a 2) * exi_101 D a 1 0) =
        4 * a 3 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * exi_101 D a 2 1 +
          (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * exi_101 D a 0 2 + (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * exi_101 D a 1 0) := by
      simp only [exi_101]; ring
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; rw [e]
    exact (valuation_linear_combination_le (le 3) (hE 0) (hE 1) (hE 2) (P 2 1) (P 0 2) (P 1 0)).trans (le_of_eq (mul_assoc _ _ _).symm)
end indexed_entry_product

section ring
open w_arith.ValueGroupArithmetic w_arith.ValueGroupArithmetic.EquivariantDomainFamily w_arith.BaseValGeom
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem derivation_data_mem_subring (R : Subalgebra K F) (δ : F → F) (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R)
    (ha : ∀ i, a i ∈ R ∧ (a i)⁻¹ ∈ R) (i : Fin 4) : EquivariantDomainFamily.m768693 D δ a i ∈ R ∧ EquivariantDomainFamily.transfer_derivation_bounds δ a ∈ R := by
  have hep : ∀ i, EquivariantDomainFamily.f670928 δ a i ∈ R := fun i => by
    rw [EquivariantDomainFamily.f670928, div_eq_mul_inv]; exact R.mul_mem (hR _ (ha i).1).2 (ha i).2
  have hdl : ∀ i, EquivariantDomainFamily.det_linear_evaluations_eq_det_mul_det D a i ∈ R := fun i => by
    rw [EquivariantDomainFamily.det_linear_evaluations_eq_det_mul_det, div_eq_mul_inv]; exact R.mul_mem (hR _ (ha i).1).1 (ha i).2
  have hb : ∀ i j k l, EquivariantDomainFamily.exists_uniform_witnesses D δ a i j k l ∈ R := fun i j k l =>
    R.sub_mem (R.mul_mem (R.sub_mem (hep i) (hep j)) (R.sub_mem (hdl k) (hdl l)))
      (R.mul_mem (R.sub_mem (hep k) (hep l)) (R.sub_mem (hdl i) (hdl j)))
  have h4 : (4 : F) ∈ R := by have := R.algebraMap_mem (4 : K); rwa [map_ofNat] at this
  have hX : a 0 * a 1 * a 2 * a 3 ∈ R :=
    R.mul_mem (R.mul_mem (R.mul_mem (ha 0).1 (ha 1).1) (ha 2).1) (ha 3).1
  refine ⟨R.mul_mem hX (R.mul_mem h4 ?_), ?_⟩
  · fin_cases i
    · exact hb 2 3 1 3
    · exact hb 2 3 0 3
    · exact hb 0 1 1 3
    · exact hb 0 2 1 2
  · have t : ∀ k, a k ^ 8 * EquivariantDomainFamily.f670928 δ a k ∈ R := fun k => R.mul_mem (R.pow_mem (ha k).1 8) (hep k)
    exact R.mul_mem h4 (R.sub_mem (R.sub_mem (R.add_mem (t 0) (t 3)) (t 1)) (t 2))

theorem coordinate_mem_of_residue_derivation (h : ResidueDerivationData D a la) (i : Fin 4) : a i ∈ IsFiniteOrbitCover K (a 1) 1 := fun u hu => by
  have := h.exists_residue_vector_of_nonzero u hu 3 1 (by decide)
  rw [h.one, Valuation.map_one] at this
  rw [pow_one, this]; exact Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ i)

theorem quadratic_slice_mem_orbit_cover (h : ResidueDerivationData D a la) (i j : Fin 4) : exists_coordinate_slice_degree_lt_three D a la i j ∈ IsFiniteOrbitCover K (a 1) 2 := IsFiniteOrbitCover.hol_100 (fun u hu => by
  obtain ⟨m, m0, hm⟩ : ∃ m, m ≠ 0 ∧ u m = max 1 (u (a 1)) := by
    rcases le_total (u (a 1)) 1 with b | b
    · exact ⟨1, one_ne_zero, by simp [max_eq_left b]⟩
    · exact ⟨a 1, h.exists_local_modular_solution.ne 1, (max_eq_right b).symm⟩
  have b : ∀ i, u (a i / m) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (u.ne_zero_iff.2 m0)), hm]; simpa using coordinate_mem_of_residue_derivation h i u hu
  have e : exi_101 D a j i = m ^ 2 * (a j / m * D (a i / m) - a i / m * D (a j / m)) := by
    obtain ⟨f, hf⟩ : ∃ f, a i = m * f := ⟨a i / m, by field_simp⟩
    obtain ⟨g, hg⟩ : ∃ g, a j = m * g := ⟨a j / m, by field_simp⟩
    rw [exi_101, hf, hg, mul_div_cancel_left₀ _ m0, mul_div_cancel_left₀ _ m0]
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  rw [e, map_mul, map_pow, hm]
  refine mul_le_of_le_one_right' (u.map_sub_le ?_ ?_) <;> rw [map_mul] <;>
    exact mul_le_one' (b _) (h.flow.reg u hu _ (b _))) la

theorem normalized_derivation_bound (hs : ResidueDerivationData D a la) (δ : F → F) (u : Valuation F Γ) (hu : Place_1 K u) (hδ : ∀ g, u (δ g) ≤ u g) :
    u (EquivariantDomainFamily.m768693 D δ a 3) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 ∧
      u (EquivariantDomainFamily.m768693 D δ a 1 / a 1) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 := by
  have n := hs.exists_local_modular_solution.ne
  have transform_germ_index : ∀ k, u (a k) ≤ max 1 (u (a 1)) := fun k => by simpa using coordinate_mem_of_residue_derivation hs k u hu
  have dyadic_weighted_fiber_estimate : ∀ k, u (δ (a k)) ≤ max 1 (u (a 1)) := fun k => (hδ _).trans (transform_germ_index k)
  have up : ∀ i j, u (exi_101 D a i j) ≤ u (ι la) * max 1 (u (a 1)) ^ 2 := fun i j => by
    rw [residue_entry_eq_scaled_transpose hs, u.map_mul]; exact mul_le_mul_right (quadratic_slice_mem_orbit_cover hs j i u hu) _
  have u4 : u 4 ≤ 1 := by
    have := IsFiniteOrbitCover.c (K := K) (t := a 1) (4 : K) u hu; rwa [map_ofNat, pow_zero] at this
  have fin : u 4 * (max 1 (u (a 1)) * (u (ι la) * max 1 (u (a 1)) ^ 2)) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 := by
    refine (mul_le_of_le_one_left' u4).trans (le_of_eq ?_)
    rw [mul_left_comm, ← pow_succ']
  constructor
  · have ad_cube_apply_eq_ad_apply : EquivariantDomainFamily.m768693 D δ a 3 = 4 * a 3 * (δ (a 0) * exi_101 D a 2 1 + δ (a 1) * exi_101 D a 0 2 + δ (a 2) * exi_101 D a 1 0) :=
      differential_coordinate_expansion D δ n 3
    rw [ad_cube_apply_eq_ad_apply]
    refine (valuation_linear_combination_le (by rw [hs.one, u.map_one]) (dyadic_weighted_fiber_estimate 0) (dyadic_weighted_fiber_estimate 1) (dyadic_weighted_fiber_estimate 2) (up 2 1) (up 0 2) (up 1 0)).trans fin
  · have m1 : EquivariantDomainFamily.m768693 D δ a 1 = 4 * a 1 * (δ (a 0) * exi_101 D a 2 3 + δ (a 2) * exi_101 D a 3 0 + δ (a 3) * exi_101 D a 0 2) :=
      differential_coordinate_expansion D δ n 1
    have e : EquivariantDomainFamily.m768693 D δ a 1 / a 1 = 4 * 1 * (δ (a 0) * exi_101 D a 2 3 + δ (a 2) * exi_101 D a 3 0 + δ (a 3) * exi_101 D a 0 2) := by
      rw [m1, eq_comm, eq_div_iff (n 1)]; ring
    rw [e]
    exact (valuation_linear_combination_le u.map_one.le (dyadic_weighted_fiber_estimate 0) (dyadic_weighted_fiber_estimate 2) (dyadic_weighted_fiber_estimate 3) (up 2 3) (up 3 0) (up 0 2)).trans fin
end ring

section lastc
open w_arith.ValueGroupArithmetic w_arith.ValueGroupArithmetic.EquivariantDomainFamily
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem valuation_strict_mono_on_constants {w : Valuation F Γ} (nm : LocalBasisConditions K w) {c c' : K} (h : ‖c‖ < ‖c'‖) : w (ι c) < w (ι c') :=
  (lt_iff_lt_of_le_iff_le (nm c' c)).2 h

theorem positive_and_scaled_bounds [IsAlgClosed K] (S : DirectionalValuationData 2 K F D) (hw : S.wei_121 ∈ ValuationIntegralityCriterion K (a 1)) (h2 : ‖(2 : K)‖ = 1 / 2)
    {μ : ℝ} (m0 : 0 ≤ μ) {g : F} (hg : Le K (a 1) g μ) : ∃ c : K, S.wei_121 g ≤ S.wei_121 (ι c) ∧ ‖c‖ ≤ μ := by
  obtain ⟨c, hc⟩ := S.scale g
  refine ⟨c, hc.le, ?_⟩
  by_contra b
  rw [not_le] at b
  have c0 : 0 < ‖c‖ := m0.trans_lt b
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := cubic_ne_zero_on_polydisc h2 ((div_lt_one c0).2 b)
  have := hg _ hw (u * c) (by rw [norm_mul]; exact (div_le_iff₀ c0).1 u1)
  rw [hc] at this
  have := (hw.1 _ _).1 this
  rw [norm_mul] at this
  nlinarith [norm_nonneg u]

theorem exists_independent_subfamily_span_eq (c1 c2 : K) : ∃ c : K, ‖c1‖ ≤ ‖c‖ ∧ ‖c2‖ ≤ ‖c‖ ∧ (c = c1 ∨ c = c2) := by
  rcases le_total ‖c1‖ ‖c2‖ with h | h
  · exact ⟨c2, h, le_rfl, Or.inr rfl⟩
  · exact ⟨c1, le_rfl, h, Or.inl rfl⟩

theorem valuation_specialization [IsAlgClosed K] (S : DirectionalValuationData 2 K F D) (hw : S.wei_121 ∈ ValuationIntegralityCriterion K (a 1)) (hs : ResidueDerivationData D a la)
    (h2 : ‖(2 : K)‖ = 1 / 2) {μ : ℝ} (hμ : arithmetic_function_family_of_intertwining (1 / 4) ≤ μ) (hμ1 : μ ≤ 1) (h1 : Le K (a 1) (is_term_sum a) μ)
    (h_loc_21736 : Le K (a 1) (valuation_parameter_2 a) μ) {κ π : K} (hκ : ‖2 * κ‖ * μ ^ 2 < ‖π‖) (hπ : π ≠ 0) (frame_residual mixed_anticommutator_eq_scaled_delta : F) :
    S.wei_121 ((ι κ * eval_product_coeff_relation a ^ 2 * exists_coordinate_slice_degree_lt_three D a la 0 2 / 2 - a 1 ^ 7 * frame_residual - mixed_anticommutator_eq_scaled_delta) / ι π -
      a 1 ^ 7 * ((ι κ * EquivariantDomainFamily.m768693 D S.δ0 a 3 / ι la - frame_residual) / ι π) -
      (-(ι κ * EquivariantDomainFamily.m768693 D S.δ0 a 1) / (a 1 * ι la) - mixed_anticommutator_eq_scaled_delta) / ι π) < 1 := by
  have nm := hw.1
  have n := hs.exists_local_modular_solution.ne
  have hla : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  have hpi : ι π ≠ 0 := (map_ne_zero _).2 hπ
  have m0 : 0 ≤ μ := (real_value_pos_1 _).le.trans hμ
  have local_valuation_transfer_of_variable_family := weighted_deriv_difference hs.exists_local_modular_solution S.δ0
  have h_loc_15317 : EquivariantDomainFamily.transfer_derivation_bounds S.δ0 a * exists_coordinate_slice_degree_lt_three D a la 0 2 =
      a 1 ^ 7 * EquivariantDomainFamily.m768693 D S.δ0 a 3 / ι la - EquivariantDomainFamily.m768693 D S.δ0 a 1 / (a 1 * ι la) := by
    calc EquivariantDomainFamily.transfer_derivation_bounds S.δ0 a * exists_coordinate_slice_degree_lt_three D a la 0 2 = EquivariantDomainFamily.transfer_derivation_bounds S.δ0 a * exi_101 D a 2 0 / ι la := by rw [exists_coordinate_slice_degree_lt_three, mul_div_assoc]
      _ = (a 1 ^ 7 * EquivariantDomainFamily.m768693 D S.δ0 a 3 / a 3 - a 3 ^ 7 * EquivariantDomainFamily.m768693 D S.δ0 a 1 / a 1)           / ι la := by rw [local_valuation_transfer_of_variable_family]
      _ = _ := by rw [hs.one]; ring
  have e : (ι κ * eval_product_coeff_relation a ^ 2 * exists_coordinate_slice_degree_lt_three D a la 0 2 / 2 - a 1 ^ 7 * frame_residual - mixed_anticommutator_eq_scaled_delta) / ι π -
      a 1 ^ 7 * ((ι κ * EquivariantDomainFamily.m768693 D S.δ0 a 3 / ι la - frame_residual) / ι π) -
      (-(ι κ * EquivariantDomainFamily.m768693 D S.δ0 a 1) / (a 1 * ι la) - mixed_anticommutator_eq_scaled_delta) / ι π =
      ι κ * exists_coordinate_slice_degree_lt_three D a la 0 2 * (eval_product_coeff_relation a ^ 2 / 2 - EquivariantDomainFamily.transfer_derivation_bounds S.δ0 a) / ι π := by
    linear_combination (ι κ / ι π) * h_loc_15317
  rw [e]
  obtain ⟨c1, s1, n1⟩ := positive_and_scaled_bounds S hw h2 m0 h1
  obtain ⟨c2, s2, power_growth_estimate_of_le_pow⟩ := positive_and_scaled_bounds S hw h2 m0 h_loc_21736
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, hc3⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (by norm_num : 0 < 4)
  have polynomial_bound_by_sixth_power : ‖curve_point_vanishing_of_fiber_hypotheses‖ ^ 4 = 1 / 2 := by rw [← norm_pow, hc3, h2]
  obtain ⟨integer_ring_criterion_of_saturation, l1, exists_square_decomposition_of_quartic, parameter_product_le_1⟩ := exists_independent_subfamily_span_eq c1 c2
  obtain ⟨c, exi_119, exists_affine_fourth_power_repr, o⟩ := exists_independent_subfamily_span_eq integer_ring_criterion_of_saturation curve_point_vanishing_of_fiber_hypotheses
  have period_growth : ‖c‖ ≤ μ := by
    rcases o with rfl | rfl
    · rcases parameter_product_le_1 with rfl | rfl <;> assumption
    · have : arithmetic_function_family_of_intertwining (1 / 4) = ‖c‖ := by
        refine (pow_left_inj₀ (real_value_pos_1 _).le (norm_nonneg _) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
        rw [transport_pow_eq_half_pow _ 4 1 (by norm_num), polynomial_bound_by_sixth_power, pow_one]
      exact this ▸ hμ
  have h_loc_7735 : ‖c‖ ≤ 1 := period_growth.trans hμ1
  have tez_100 : S.wei_121 (ι c) ≤ 1 := by
    have := (nm c 1).2 (by rw [norm_one]; exact h_loc_7735); rwa [map_one, Valuation.map_one] at this
  have ite_101 : ι 2 = (2 : F) := map_ofNat ι 2
  have h_le_6587 : (2 : F) ≠ 0 := by
    rw [← ite_101]; exact (map_ne_zero ι).2 (fun h => by rw [h, norm_zero] at h2; norm_num at h2)
  have h_le_7079 : S.wei_121 2 ≤ S.wei_121 (ι c) ^ 2 := by
    rw [← ite_101, ← Valuation.map_pow, ← map_pow]
    refine (nm 2 (c ^ 2)).2 ?_
    rw [h2, norm_pow, ← polynomial_bound_by_sixth_power]
    have a1 : ‖curve_point_vanishing_of_fiber_hypotheses‖ ^ 4 ≤ ‖c‖ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) exists_affine_fourth_power_repr 4
    have a2 : ‖c‖ ^ 4 ≤ ‖c‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) h_loc_7735 (by norm_num)
    linarith
  have uniform_bound_self_adjoint_integral_matrix : S.wei_121 (is_term_sum a) ≤ S.wei_121 (ι c) := s1.trans ((nm _ _).2 (l1.trans exi_119))
  have exists_subst_hom_preserving_constant : S.wei_121 (valuation_parameter_2 a) ≤ S.wei_121 (ι c) := s2.trans ((nm _ _).2 (exists_square_decomposition_of_quartic.trans exi_119))
  have H := normalized_eighth_power_estimate S.mul_vec_projection h_le_6587 h_le_7079 tez_100 hs.exists_local_modular_solution.eq hs.one n (residue_coordinate_le_one S hw hs) uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant
  have bracket_quadratic_form_le : S.wei_121 (exists_coordinate_slice_degree_lt_three D a la 0 2) ≤ 1 := by
    have := (hs.le 0 2).2 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this
  have lt : S.wei_121 (ι (κ * (2 * c ^ 2))) < S.wei_121 (ι π) := by
    refine valuation_strict_mono_on_constants nm (lt_of_le_of_lt ?_ hκ)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, ← mul_assoc, mul_comm ‖κ‖]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) period_growth 2)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((S.wei_121.ne_zero_iff).2 hpi))]
  refine lt_of_le_of_lt ?_ lt
  rw [S.wei_121.map_mul, S.wei_121.map_mul, map_mul, S.wei_121.map_mul, map_mul, map_pow, S.wei_121.map_mul, S.wei_121.map_pow, ite_101]
  exact mul_le_mul' (mul_le_of_le_one_right' bracket_quadratic_form_le) H
end lastc

section h_arg_5135
open w_arith.ValueGroupArithmetic w_arith.ValueGroupArithmetic.EquivariantDomainFamily
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem directional_minor_difference_bound (S : DirectionalValuationData 2 K F D) (hs : ResidueDerivationData D a la) (W : Γ) (hW : 1 ≤ W) (ha : ∀ i, S.wei_121 (a i) ≤ W)
    (hp : ∀ i j, S.wei_121 (exists_coordinate_slice_degree_lt_three D a la i j) ≤ W ^ 2) (d : S.Dir) :
    S.wei_121 (EquivariantDomainFamily.m768693 D (S.δ d) a 3 - EquivariantDomainFamily.m768693 D S.δ0 a 3) ≤ S.wei_121 (ι (8 * la)) * W ^ 3 ∧
      S.wei_121 (EquivariantDomainFamily.m768693 D (S.δ d) a 1 / a 1 - EquivariantDomainFamily.m768693 D S.δ0 a 1 / a 1) ≤ S.wei_121 (ι (8 * la)) * W ^ 3 := by
  have n := hs.exists_local_modular_solution.ne
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hE : ∀ k, S.wei_121 (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.wei_121 2 * W := fun k =>
    (hφ _).trans (mul_le_mul_right (ha k) _)
  have P : ∀ i j, S.wei_121 (exi_101 D a i j) ≤ S.wei_121 (ι la) * W ^ 2 := fun i j => by
    rw [residue_entry_eq_scaled_transpose hs, S.wei_121.map_mul]; exact mul_le_mul_right (hp j i) _
  have fin : S.wei_121 4 * (S.wei_121 2 * W * (S.wei_121 (ι la) * W ^ 2)) = S.wei_121 (ι (8 * la)) * W ^ 3 := by
    rw [map_mul ι, map_ofNat ι 8, show (8 : F) = 4 * 2 by norm_num, S.wei_121.map_mul, S.wei_121.map_mul, pow_succ' W 2]
    ac_rfl
  constructor
  · have h_loc_5059 : EquivariantDomainFamily.m768693 D (S.δ d) a 3 = 4 * a 3 * (S.δ d (a 0) * exi_101 D a 2 1 + S.δ d (a 1) * exi_101 D a 0 2 +
        S.δ d (a 2) * exi_101 D a 1 0) := differential_coordinate_expansion D _ n 3
    have h_loc_8183 : EquivariantDomainFamily.m768693 D S.δ0 a 3 = 4 * a 3 * (S.δ0 (a 0) * exi_101 D a 2 1 + S.δ0 (a 1) * exi_101 D a 0 2 +
        S.δ0 (a 2) * exi_101 D a 1 0) := differential_coordinate_expansion D _ n 3
    have e : EquivariantDomainFamily.m768693 D (S.δ d) a 3 - EquivariantDomainFamily.m768693 D S.δ0 a 3 = 4 * a 3 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * exi_101 D a 2 1 +
        (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * exi_101 D a 0 2 + (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * exi_101 D a 1 0) := by
      rw [h_loc_5059, h_loc_8183]; simp only [exi_101]; ring
    rw [e, ← fin]
    exact valuation_linear_combination_le (by rw [hs.one, Valuation.map_one]) (hE 0) (hE 1) (hE 2) (P 2 1) (P 0 2) (P 1 0)
  · have analytic_independence_condition_4 : EquivariantDomainFamily.m768693 D (S.δ d) a 1 = 4 * a 1 * (S.δ d (a 0) * exi_101 D a 2 3 + S.δ d (a 2) * exi_101 D a 3 0 +
        S.δ d (a 3) * exi_101 D a 0 2) := differential_coordinate_expansion D _ n 1
    have exponent_condition : EquivariantDomainFamily.m768693 D S.δ0 a 1 = 4 * a 1 * (S.δ0 (a 0) * exi_101 D a 2 3 + S.δ0 (a 2) * exi_101 D a 3 0 +
        S.δ0 (a 3) * exi_101 D a 0 2) := differential_coordinate_expansion D _ n 1
    have e : EquivariantDomainFamily.m768693 D (S.δ d) a 1 / a 1 - EquivariantDomainFamily.m768693 D S.δ0 a 1 / a 1 = 4 * 1 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * exi_101 D a 2 3 +
        (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * exi_101 D a 3 0 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * exi_101 D a 0 2) := by
      rw [analytic_independence_condition_4, exponent_condition, ← sub_div, div_eq_iff (n 1)]; simp only [exi_101]; ring
    rw [e, ← fin]
    exact valuation_linear_combination_le S.wei_121.map_one.le (hE 0) (hE 2) (hE 3) (P 2 3) (P 3 0) (P 0 2)
end h_arg_5135

end w_arith.ValueGroupArithmetic.MatrixValuation_4
