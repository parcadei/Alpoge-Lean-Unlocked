module

public import P.RationalBoxApproximation_M51188
import P.UniformizationPair_M18328
import P.EntropyLeOfSparseCoordinates_M78051
import P.ExUpEqIntCast_M50771

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.endpoint_order_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis

variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : endpoint_order_condition Pl h_arg_11590 σ)

section PrescribedLocalFactors

variable {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem evaluate_linear_data_zero_or_one {v : ℤ} (wed_100 : 0 ≤ v) (X : Box q) (π : Pl) (h : v * q (e.lo π) ≤ q (e.up π)) :
    e.evaluate_linear_data v X π = 0 ∨ e.evaluate_linear_data v X π = 1 := by
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : ((X (e.up π)).val : ℤ) < q (e.up π) := by exact_mod_cast ZMod.val_lt _
  have h2 : ((X (e.lo π)).val : ℤ) < q (e.lo π) := by exact_mod_cast ZMod.val_lt _
  have h3 : v * ((X (e.lo π)).val : ℤ) ≤ q (e.up π) := le_trans (mul_le_mul_of_nonneg_left h2.le wed_100) h
  have form_nonneg_of_mem : 0 ≤ ((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ) :=
    add_nonneg (by positivity) (mul_nonneg wed_100 (by positivity))
  have has_matrix_derivative_at_ratio := Int.ediv_nonneg form_nonneg_of_mem hU.le
  have has_deriv_at_linear_mul_difference : (((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ)) / (q (e.up π) : ℤ) < 2 :=
    Int.ediv_lt_of_lt_mul hU (by linarith)
  unfold evaluate_linear_data
  omega

theorem cast_box_place_label {v : ℤ} (wed_100 : 0 ≤ v) (X : Box q) (π : Pl) (h : v * q (e.lo π) ≤ q (e.up π)) :
    ((e.box_place_label v X π : ℕ) : ℤ) = e.evaluate_linear_data v X π := by
  rcases e.evaluate_linear_data_zero_or_one wed_100 X π h with h' | h' <;> simp [box_place_label, h']

theorem extension_bijective {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q) (wi : ℤ) :
    Function.Bijective (e.ex (q := q) a wi) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨FiniteResidues.coordinate_extension_injective_1 e ha wi, FiniteResidues.card_transformed_box e ha⟩

private theorem lifted_modulus_apply (a : ℕ) (π : Pl) : e.skew_adjoint_of_hermitian_contraction a q (e.up π) = a * q (e.up π) := by
  simp [skew_adjoint_of_hermitian_contraction, endpoint_order_condition.up]

private theorem contraction_lower_endpoint (a : ℕ) (π : Pl) : e.skew_adjoint_of_hermitian_contraction a q (e.lo π) = q (e.lo π) / a := by
  simp [skew_adjoint_of_hermitian_contraction, endpoint_order_condition.lo]

private theorem ex_up_eq_int_cast (a : ℕ) (wi : ℤ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) :
    e.ex a wi X' (e.up π) = ((e.box_place_weight a wi X' π : ℤ) : ZMod (q (e.up π))) := by
  simp [ex, endpoint_order_condition.up]

private theorem extension_apply_lower (a : ℕ) (wi : ℤ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) :
    e.ex a wi X' (e.lo π) = ((e.box_place_index a X' π : ℕ) : ZMod (q (e.lo π))) := by
  simp [ex, endpoint_order_condition.lo]

private theorem box_place_index_lt {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q) (X' : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) :
    e.box_place_index a X' π < q (e.lo π) := by
  have h_loc_21736 : (X' (e.lo π)).val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (e.contraction_lower_endpoint a π)
  unfold box_place_index
  have h2 : (X' (e.up π)).val % a < a := Nat.mod_lt _ (by have := ha.1; omega)
  have h3 : a * ((X' (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left _ h_loc_21736
  have h4 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
  rw [Nat.mul_add, mul_one] at h3
  omega

private theorem box_place_weight_lt {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] {wi : ℤ} (hw : 0 ≤ wi) (X' : Box (e.skew_adjoint_of_hermitian_contraction a q))
    (π : Pl) : e.box_place_weight a wi X' π < q (e.up π) := by
  have hL : (X' (e.up π)).val < a * q (e.up π) := lt_of_lt_of_eq (ZMod.val_lt _) (e.lifted_modulus_apply a π)
  have h_le_3234 : (X' (e.up π)).val / a < q (e.up π) := Nat.div_lt_of_lt_mul hL
  have h_loc_24557 : (((X' (e.up π)).val / a : ℕ) : ℤ) < q (e.up π) := by exact_mod_cast h_le_3234
  have h0 : (0 : ℤ) ≤ wi * (e.box_place_index a X' π : ℤ) := mul_nonneg hw (by positivity)
  unfold box_place_weight
  have : (0 : ℤ) ≤ ((X' (e.lo π)).val : ℤ) := by positivity
  linarith

private theorem box_place_weight_neg_div {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q) (wi : ℤ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a q))
    (π : Pl) : e.box_place_weight_1 a wi X' π = -(e.box_place_weight a wi X' π / q (e.up π)) := by
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have harnack_imaginary_part : (0 : ℤ) < a := by exact_mod_cast ha.1
  have hlo : ((e.ex a wi X' (e.lo π)).val : ℤ) = e.box_place_index a X' π := by
    rw [e.extension_apply_lower, ZMod.val_natCast_of_lt (e.box_place_index_lt ha X' π)]
  have height_linear_forms_le : ((e.ex a wi X' (e.up π)).val : ℤ) = e.box_place_weight a wi X' π % q (e.up π) := by
    rw [e.ex_up_eq_int_cast, ZMod.val_intCast]
  have hL : ((X' (e.up π)).val : ℤ) =
      a * (((X' (e.up π)).val / a : ℕ) : ℤ) + (((X' (e.up π)).val % a : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod _ _).symm
  unfold box_place_weight_1
  rw [hlo, height_linear_forms_le]
  have hnum : (a : ℤ) * (e.box_place_weight a wi X' π % q (e.up π) + wi * e.box_place_index a X' π) + e.box_place_index a X' π -
      ((X' (e.up π)).val : ℤ) = ((a : ℤ) * q (e.up π)) * (-(e.box_place_weight a wi X' π / q (e.up π))) := by
    rw [Int.emod_def, hL]
    simp only [box_place_weight, box_place_index]
    push_cast
    ring
  rw [hnum, Int.mul_ediv_cancel_left _ (mul_pos harnack_imaginary_part hU).ne']

theorem box_place_weight_bounds {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q) {wi : ℤ} (hw : 0 ≤ wi)
    (X' : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) (hwq : wi * q (e.lo π) ≤ q (e.up π)) (hq : q (e.lo π) ≤ q (e.up π)) :
    0 ≤ e.box_place_weight_1 a wi X' π ∧ e.box_place_weight_1 a wi X' π ≤ 2 := by
  rw [e.box_place_weight_neg_div ha wi X' π]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hy1 := e.box_place_weight_lt hw X' π
  have hx : (X' (e.lo π)).val < q (e.lo π) :=
    lt_of_lt_of_le (lt_of_lt_of_eq (ZMod.val_lt _) (e.contraction_lower_endpoint a π)) (Nat.div_le_self _ _)
  have hei_109 := e.box_place_index_lt ha X' π
  have hx' : ((X' (e.lo π)).val : ℤ) < q (e.up π) := by
    have h0 := lt_of_lt_of_le hx hq
    exact_mod_cast h0
  have hwl : wi * (e.box_place_index a X' π : ℤ) ≤ q (e.up π) :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hei_109.le) hw) hwq
  have hy2 : -(2 * (q (e.up π) : ℤ)) < e.box_place_weight a wi X' π := by
    unfold box_place_weight
    have : (0 : ℤ) ≤ (((X' (e.up π)).val / a : ℕ) : ℤ) := by positivity
    linarith
  set y := e.box_place_weight a wi X' π
  have hr0 : 0 ≤ y % (q (e.up π) : ℤ) := Int.emod_nonneg _ hU.ne'
  have hr1 : y % (q (e.up π) : ℤ) < q (e.up π) := Int.emod_lt_of_pos _ hU
  rw [Int.emod_def] at hr0 hr1
  set d := y / (q (e.up π) : ℤ)
  constructor
  · by_contra h
    have h1 : 1 ≤ d := by omega
    nlinarith
  · by_contra h
    have h1 : d ≤ -3 := by omega
    nlinarith

theorem cast_box_place_color {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q) {wi : ℤ} (hw : 0 ≤ wi)
    (X' : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) (hwq : wi * q (e.lo π) ≤ q (e.up π)) (hq : q (e.lo π) ≤ q (e.up π)) :
    ((e.box_place_color a wi X' π : ℕ) : ℤ) = e.box_place_weight_1 a wi X' π := by
  have h := e.box_place_weight_bounds ha hw X' π hwq hq
  have : e.box_place_weight_1 a wi X' π = 0 ∨ e.box_place_weight_1 a wi X' π = 1 ∨ e.box_place_weight_1 a wi X' π = 2 := by omega
  rcases this with h' | h' | h' <;> simp [box_place_color, h']

private theorem frame_matrix_congr {A B : characteristic_locus → Prop} (h : ∀ o, A o ↔ B o) : thi_100 A = thi_100 B := by
  rw [show A = B from funext fun o => propext (h o)]

theorem nonzero_evaluation_mass_le {v : ℤ} {Hn J : ℝ} (wed_100 : 0 ≤ v) (h_mem_40 : (v : ℝ) ≤ Hn) (blo_104 : 1 ≤ J) (X : characteristic_locus → Box q)
    (hX : siegel_uniformization_1 X) (π : Pl) (hq : Hn * J * q (e.lo π) ≤ q (e.up π)) :
    thi_100 (fun o => e.evaluate_linear_data v (X o) π ≠ 0) ≤ 2 / J := by
  have eva_108 : e.up π ≠ e.lo π := by simp [endpoint_order_condition.up, endpoint_order_condition.lo]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h_loc_21870 : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg wed_100
  have hiff : ∀ o, e.evaluate_linear_data v (X o) π ≠ 0 ↔ q (e.up π) ≤ (X o (e.up π)).val + v.toNat * (X o (e.lo π)).val := by
    intro o
    have hnum : ((X o (e.up π)).val : ℤ) + v * ((X o (e.lo π)).val : ℤ) =
        (((X o (e.up π)).val + v.toNat * (X o (e.lo π)).val : ℕ) : ℤ) := by push_cast; rw [h_loc_21870]
    unfold evaluate_linear_data
    rw [hnum]
    constructor
    · intro h_ne_zero_207
      by_contra hlt
      rw [not_le] at hlt
      exact h_ne_zero_207 (Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hlt))
    · intro has_independent_restrictions h0
      have h1 := Int.ediv_le_ediv hU (show ((q (e.up π) : ℕ) : ℤ) ≤
        (((X o (e.up π)).val + v.toNat * (X o (e.lo π)).val : ℕ) : ℤ) by exact_mod_cast has_independent_restrictions)
      rw [Int.ediv_self hU.ne', h0] at h1
      omega
  have hcg : (fun o => e.evaluate_linear_data v (X o) π ≠ 0) =
      (fun o => q (e.up π) ≤ (X o (e.up π)).val + v.toNat * (X o (e.lo π)).val) :=
    funext fun o => propext (hiff o)
  rw [hcg]
  refine (ModularAverages_1.carry_probability_le (fun o => X o (e.up π)) (fun o => X o (e.lo π))
    (ModularAverages_1.uniformization_pair_1 X hX eva_108) (fun b => v.toNat * b.val) (G := v.toNat * q (e.lo π))
    (fun b => Nat.mul_le_mul_left _ (ZMod.val_lt b).le)).trans ?_
  have h_loc_306 : ((v.toNat : ℕ) : ℝ) = (v : ℝ) := by exact_mod_cast h_loc_21870
  have h_loc_16021 : (0 : ℝ) < J := by linarith
  have hU' : (0 : ℝ) < q (e.up π) := by exact_mod_cast hU
  rw [div_le_div_iff₀ hU' h_loc_16021]
  push_cast
  rw [h_loc_306]
  have hlo : (0 : ℝ) ≤ q (e.lo π) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h_mem_40 (mul_nonneg hlo h_loc_16021.le)]

theorem box_family_measure_bound {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q) (polynomial_differentiation : a ≤ 2) {wi : ℤ}
    {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (hle_101 : 1 ≤ Hn) (blo_104 : 1 ≤ J) (X' : characteristic_locus → Box (e.skew_adjoint_of_hermitian_contraction a q))
    (hX : siegel_uniformization_1 X') (π : Pl) (hq : Hn * J * q (e.lo π) ≤ q (e.up π)) :
    thi_100 (fun o => e.box_place_weight_1 a wi (X' o) π ≠ 0) ≤ 2 / J := by
  have eva_108 : e.up π ≠ e.lo π := by simp [endpoint_order_condition.up, endpoint_order_condition.lo]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have ha0 : 0 < a := ha.1
  have hwn : ((wi.toNat : ℕ) : ℤ) = wi := Int.toNat_of_nonneg hw
  set w' := wi.toNat
  have hP : ∀ o, e.box_place_weight_1 a wi (X' o) π ≠ 0 →
      (X' o (e.up π)).val < ((X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a)) * a := by
    intro o h
    rw [e.box_place_weight_neg_div ha wi (X' o) π] at h
    have hy1 := e.box_place_weight_lt hw (X' o) π
    have hneg : e.box_place_weight a wi (X' o) π < 0 := by
      by_contra has_independent_restrictions
      rw [not_lt] at has_independent_restrictions
      exact h (by rw [Int.ediv_eq_zero_of_lt has_independent_restrictions hy1, neg_zero])
    have hei_109 : e.box_place_index a (X' o) π ≤ a * (X' o (e.lo π)).val + a := by
      unfold box_place_index
      have := Nat.mod_lt (X' o (e.up π)).val ha0
      omega
    have h_loc_3292 : wi * (e.box_place_index a (X' o) π : ℤ) ≤ wi * ((a * (X' o (e.lo π)).val + a : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hei_109) hw
    unfold box_place_weight at hneg
    have height_ratio_le : (X' o (e.up π)).val / a < (X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a) := by
      have : ((((X' o (e.up π)).val / a : ℕ) : ℤ)) <
          (((X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a) : ℕ) : ℤ) := by
        push_cast
        rw [hwn]
        push_cast at h_loc_3292 hneg ⊢
        linarith
      exact_mod_cast this
    exact (Nat.div_lt_iff_lt_mul ha0).1 height_ratio_le
  have hg : ∀ x : ZMod (e.skew_adjoint_of_hermitian_contraction a q (e.lo π)),
      (x.val + w' * (a * x.val + a)) * a ≤ (q (e.lo π) + w' * q (e.lo π)) * a := by
    intro x
    have h1 : x.val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (e.contraction_lower_endpoint a π)
    have h2 : a * (x.val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left _ h1
    have h3 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
    have h4 : x.val ≤ q (e.lo π) := le_trans h1.le (Nat.div_le_self _ _)
    rw [Nat.mul_add, mul_one] at h2
    apply Nat.mul_le_mul_right
    exact Nat.add_le_add h4 (Nat.mul_le_mul_left _ (by omega))
  refine (ModularAverages_1.variable_residue_cutoff_bound (fun o => X' o (e.up π)) (fun o => X' o (e.lo π))
    (ModularAverages_1.uniformization_pair_1 X' hX eva_108) _ hg hP).trans ?_
  rw [e.lifted_modulus_apply a π]
  have hwr : ((w' : ℕ) : ℝ) = (wi : ℝ) := by exact_mod_cast hwn
  have h_loc_16021 : (0 : ℝ) < J := by linarith
  have hU' : (0 : ℝ) < q (e.up π) := by exact_mod_cast hU
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha0
  have haU : (0 : ℝ) < ((a * q (e.up π) : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) < (a : ℝ) * q (e.up π) := mul_pos (by linarith) hU'
    exact_mod_cast h0
  rw [div_le_div_iff₀ haU h_loc_16021]
  push_cast
  rw [hwr]
  have hlo : (0 : ℝ) ≤ q (e.lo π) := Nat.cast_nonneg _
  have h1 : (1 + (wi : ℝ)) * ((q (e.lo π) : ℝ) * J) ≤ 2 * Hn * ((q (e.lo π) : ℝ) * J) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hlo h_loc_16021.le)
  have h2 : (1 + (wi : ℝ)) * ((q (e.lo π) : ℝ) * J) ≤ 2 * (q (e.up π) : ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ a)]

theorem box_entropy_le {v : ℤ} {Hn J : ℝ} (wed_100 : 0 ≤ v) (h_mem_40 : (v : ℝ) ≤ Hn) (blo_104 : 4 ≤ J) (X : characteristic_locus → Box q)
    (hX : siegel_uniformization_1 X) (hq : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) :
    H (fun o => e.box_place_label v (X o)) ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  refine LocalFiltrationCounts.entropy_le_of_sparse_coordinates (c := 1) (by norm_num) (fun o => e.box_place_label v (X o)) (hX.1.comp (e.box_place_label v)) blo_104
    fun π => ?_
  rw [frame_matrix_congr (fun o => show e.box_place_label v (X o) π ≠ 0 ↔ e.evaluate_linear_data v (X o) π ≠ 0 by
    unfold box_place_label; split_ifs with h <;> simp [h])]
  exact e.nonzero_evaluation_mass_le wed_100 h_mem_40 hJ1 X hX π (hq π)

theorem transformed_box_estimate {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q) (polynomial_differentiation : a ≤ 2) {wi : ℤ}
    {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (hle_101 : 1 ≤ Hn) (blo_104 : 4 ≤ J) (X' : characteristic_locus → Box (e.skew_adjoint_of_hermitian_contraction a q))
    (hX : siegel_uniformization_1 X') (hq : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) :
    H (fun o => e.box_place_color a wi (X' o)) ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  refine LocalFiltrationCounts.entropy_le_of_sparse_coordinates (c := 2) le_rfl (fun o => e.box_place_color a wi (X' o)) (hX.1.comp (e.box_place_color a wi)) blo_104
    fun π => ?_
  rw [frame_matrix_congr (fun o => show e.box_place_color a wi (X' o) π ≠ 0 ↔ e.box_place_weight_1 a wi (X' o) π ≠ 0 by
    unfold box_place_color; split_ifs <;> simp_all)]
  exact e.box_family_measure_bound ha polynomial_differentiation hw hwH hle_101 hJ1 X' hX π (hq π)

end PrescribedLocalFactors

section Action

variable {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem polynomial_coordinates_add (v : ℤ) (B : Box Q) (D : Box q) (α : σ) (hα : ¬ e.torus_realization_condition α) :
    e.finite_polynomial_system_estimate v (combine_residue_families_1 B D) α = combine_residue_families_1 (e.finite_polynomial_system_estimate v B) (e.finite_polynomial_system_estimate v D) α := by
  simp only [e.box_update_apply_of_inactive v _ α hα, combine_residue_families_1]

theorem upper_place_add_formula (v : ℤ) (B : Box Q) (D : Box q) (π : Pl)
    (hlo : (B (e.lo π)).val + (D (e.lo π)).val < Q (e.lo π)) :
    e.finite_polynomial_system_estimate v (combine_residue_families_1 B D) (e.up π) =
      e.finite_polynomial_system_estimate v B (e.up π) + (((e.finite_polynomial_system_estimate v D (e.up π)).val : ℕ) : ZMod (Q (e.up π))) +
        ((((q (e.up π) : ℤ) * e.evaluate_linear_data v D π : ℤ)) : ZMod (Q (e.up π))) := by
  rw [e.system_estimate_up, e.system_estimate_up, e.system_estimate_up]
  simp only [combine_residue_families_1]
  have h_le_7121 : (D (e.lo π)).val < Q (e.lo π) := by omega
  have com_102 : (B (e.lo π) + (((D (e.lo π)).val : ℕ) : ZMod (Q (e.lo π)))).val =
      (B (e.lo π)).val + (D (e.lo π)).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast_of_lt h_le_7121]
    omega
  rw [com_102]
  set z : ℤ := ((D (e.up π)).val : ℤ) + v * ((D (e.lo π)).val : ℤ) with hz
  have h_loc_20222 : D (e.up π) + (((v * ((D (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) = ((z : ℤ) : ZMod (q (e.up π))) := by
    rw [hz]; push_cast; rw [ZMod.natCast_zmod_val]
  have h_mem_1210 : e.evaluate_linear_data v D π = z / (q (e.up π) : ℤ) := rfl
  rw [h_loc_20222, h_mem_1210]
  have hv' : (((((z : ℤ) : ZMod (q (e.up π))).val : ℕ)) : ZMod (Q (e.up π))) = ((z % (q (e.up π) : ℤ) : ℤ) : ZMod (Q (e.up π))) := by
    rw [← ZMod.val_intCast]; push_cast; rfl
  rw [hv']
  have key : ((z % (q (e.up π) : ℤ) + (q (e.up π) : ℤ) * (z / (q (e.up π) : ℤ)) : ℤ) : ZMod (Q (e.up π))) = ((z : ℤ) : ZMod (Q (e.up π))) := by
    rw [Int.emod_def]; ring_nf
  rw [hz] at key
  push_cast at key ⊢
  linear_combination -key

def box_coordinate_difference (a : ℕ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a Q)) (D : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) : ℤ :=
  ((((X' (e.up π)).val % a + (D (e.up π)).val % a) / a : ℕ) : ℤ)

theorem upper_place_label_bound {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (h_loc_11852 : e.AuxiliarySizeBounds a Q)
    (haq : e.AuxiliarySizeBounds a q) (wi : ℤ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a Q)) (D : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl)
    (height_linear_forms_le : (X' (e.up π)).val + (D (e.up π)).val < e.skew_adjoint_of_hermitian_contraction a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.skew_adjoint_of_hermitian_contraction a Q (e.lo π)) :
    e.ex a wi (combine_residue_families_1 X' D) (e.lo π) =
      e.ex a wi X' (e.lo π) + ((((e.box_place_index a D π : ℕ) : ℤ) - a * e.box_coordinate_difference a X' D π : ℤ) : ZMod (Q (e.lo π))) := by
  rw [FiniteResidues.extension_apply_lower, FiniteResidues.extension_apply_lower, ← Int.cast_natCast (e.box_place_index a (combine_residue_families_1 X' D) π),
    FiniteResidues.residue_shift_no_wrap e X' D π height_linear_forms_le hlo]
  unfold box_coordinate_difference
  push_cast
  ring

theorem upper_place_color_bound {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (h_loc_11852 : e.AuxiliarySizeBounds a Q)
    (haq : e.AuxiliarySizeBounds a q) (wi : ℤ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a Q)) (D : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl)
    (height_linear_forms_le : (X' (e.up π)).val + (D (e.up π)).val < e.skew_adjoint_of_hermitian_contraction a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.skew_adjoint_of_hermitian_contraction a Q (e.lo π)) :
    e.ex a wi (combine_residue_families_1 X' D) (e.up π) =
      e.ex a wi X' (e.up π) + ((e.box_place_weight a wi D π + e.box_coordinate_difference a X' D π * (1 + wi * a) : ℤ) : ZMod (Q (e.up π))) := by
  have ha0 : 0 < a := h_loc_11852.1
  have hd := congrArg (Nat.cast : ℕ → ℤ) (FiniteResidues.add_div_eq_div_add_carry (X' (e.up π)).val (D (e.up π)).val a ha0)
  push_cast at hd
  rw [FiniteResidues.ex_up_eq_int_cast, FiniteResidues.ex_up_eq_int_cast]
  have hU : e.box_place_weight a wi (combine_residue_families_1 X' D) π =
      e.box_place_weight a wi X' π + (e.box_place_weight a wi D π + e.box_coordinate_difference a X' D π * (1 + wi * a)) := by
    simp only [box_place_weight, FiniteResidues.residue_shift_no_wrap e X' D π height_linear_forms_le hlo, FiniteResidues.val_combine_of_lt X' D _ height_linear_forms_le,
      FiniteResidues.val_combine_of_lt X' D _ hlo]
    unfold box_coordinate_difference
    push_cast at hd ⊢
    linear_combination hd
  rw [hU]
  push_cast
  ring

theorem right_coordinate_add_bound {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (wi : ℤ)
    (X' : Box (e.skew_adjoint_of_hermitian_contraction a Q)) (D : Box (e.skew_adjoint_of_hermitian_contraction a q)) (i : h_arg_11590)
    (h : (X' (e (Sum.inr i))).val + (D (e (Sum.inr i))).val < e.skew_adjoint_of_hermitian_contraction a Q (e (Sum.inr i))) :
    e.ex a wi (combine_residue_families_1 X' D) (e (Sum.inr i)) =
      e.ex a wi X' (e (Sum.inr i)) + (((D (e (Sum.inr i))).val : ℕ) : ZMod (Q (e (Sum.inr i)))) := by
  have hD : (D (e (Sum.inr i))).val < e.skew_adjoint_of_hermitian_contraction a Q (e (Sum.inr i)) := by omega
  simp only [ex, Equiv.symm_apply_apply, combine_residue_families_1]
  rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast_of_lt hD]
  · push_cast; rfl
  · exact h

end Action

theorem residue_carry_probability_le {Q q : ℕ} [NeZero Q] [NeZero q] (B : characteristic_locus → ZMod Q) (D : characteristic_locus → ZMod q)
    (h : siegel_uniformization_1 fun o => (B o, D o)) : thi_100 (fun o => Q ≤ (B o).val + (D o).val) ≤ (q : ℝ) / Q := by
  exact ModularAverages_1.carry_probability_le B D h (fun d => d.val) (G := q) (fun d => (ZMod.val_lt d).le)

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.endpoint_order_condition
