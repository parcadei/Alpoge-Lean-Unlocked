module

public import P.ExUpEqIntCast_M66099

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

section Char
variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590]
  (e : endpoint_order_condition Pl h_arg_11590 σ)

theorem scaled_modulus_dvd_shift {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q) (wi : ℤ)
    (X' : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) :
    ((a : ℤ) * q (e.up π)) ∣ (a : ℤ) * (((e.ex a wi X' (e.up π)).val : ℤ) + wi * ((e.ex a wi X' (e.lo π)).val : ℤ)) +
      ((e.ex a wi X' (e.lo π)).val : ℤ) - ((X' (e.up π)).val : ℤ) := by
  have hX : (e.ex a wi X' (e.lo π)).val = e.box_place_index a X' π := by
    rw [extension_apply_lower, ZMod.val_natCast_of_lt (box_place_index_lt e ha X' π)]
  have hY : ((e.ex a wi X' (e.up π)).val : ZMod (q (e.up π))) = ((e.box_place_weight a wi X' π : ℤ) : ZMod (q (e.up π))) := by
    rw [ex_up_eq_int_cast, ZMod.natCast_val, ZMod.cast_id]
  have hY' : (q (e.up π) : ℤ) ∣ ((e.ex a wi X' (e.up π)).val : ℤ) - e.box_place_weight a wi X' π := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simpa using hY.symm
  obtain ⟨k, hk⟩ := hY'
  refine ⟨k, ?_⟩
  rw [hX]
  have hL := Nat.div_add_mod (X' (e.up π)).val a
  unfold endpoint_order_condition.box_place_weight at hk
  unfold endpoint_order_condition.box_place_index at hk ⊢
  generalize (X' (e.up π)).val / a = u at hk hL
  generalize (X' (e.up π)).val % a = r at hk hL ⊢
  rw [← hL]
  push_cast at hk ⊢
  linear_combination (a : ℤ) * hk

end Char

section h_arg_5695
variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590]
  (e : endpoint_order_condition Pl h_arg_11590 σ)

theorem box_endpoint_lift {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q) (wi : ℤ)
    (x : Box (e.skew_adjoint_of_hermitian_contraction a q)) (y : Box q)
    (height_linear_forms_le : ∀ π, x (e.up π) = (((a : ℤ) * (((y (e.up π)).val : ℤ) + wi * ((y (e.lo π)).val : ℤ)) +
      ((y (e.lo π)).val : ℤ) : ℤ) : ZMod (e.skew_adjoint_of_hermitian_contraction a q (e.up π))))
    (hlo : ∀ π, (x (e.lo π)).val = (y (e.lo π)).val / a)
    (local_valuation_transfer_of_variable_family : ∀ j, (x (e (Sum.inr j))).val = (y (e (Sum.inr j))).val) : e.ex a wi x = y := by
  obtain ⟨x₀, rfl⟩ := (extension_bijective e ha wi).2 y
  congr 1
  have harnack_imaginary_part : 0 < a := ha.1
  have com_102 : ∀ α, (x α).val = (x₀ α).val := by
    intro α
    obtain ⟨s, rfl⟩ := e.surjective α
    rcases s with ⟨π, j⟩ | j
    · fin_cases j
      · show (x (e.up π)).val = (x₀ (e.up π)).val
        congr 1
        rw [height_linear_forms_le π]
        obtain ⟨k, hk⟩ := scaled_modulus_dvd_shift e ha wi x₀ π
        have hN : ((e.skew_adjoint_of_hermitian_contraction a q (e.up π) : ℕ) : ℤ) = (a : ℤ) * q (e.up π) := by rw [lifted_modulus_apply]; push_cast; ring
        rw [← ZMod.natCast_zmod_val (x₀ (e.up π)),
          show (((x₀ (e.up π)).val : ℕ) : ZMod (e.skew_adjoint_of_hermitian_contraction a q (e.up π))) =
            ((((x₀ (e.up π)).val : ℕ) : ℤ) : ZMod (e.skew_adjoint_of_hermitian_contraction a q (e.up π))) by simp,
          ZMod.intCast_eq_intCast_iff_dvd_sub, hN]
        exact ⟨-k, by linarith⟩
      · show (x (e.lo π)).val = (x₀ (e.lo π)).val
        rw [hlo π, extension_apply_lower, ZMod.val_natCast_of_lt (box_place_index_lt e ha x₀ π)]
        unfold endpoint_order_condition.box_place_index
        rw [Nat.mul_add_div harnack_imaginary_part, Nat.div_eq_of_lt (Nat.mod_lt _ harnack_imaginary_part), add_zero]
    · show (x (e (Sum.inr j))).val = (x₀ (e (Sum.inr j))).val
      rw [local_valuation_transfer_of_variable_family j, extend_right_coordinate]
      exact ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans_eq (substitution_right e a q j))
  funext α
  exact ZMod.val_injective _ (com_102 α)

end h_arg_5695

section Sum
variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590]
  (e : endpoint_order_condition Pl h_arg_11590 σ)

theorem box_weight_mul_eq {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q) (wi : ℤ)
    (c : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) :
    (a : ℤ) * q (e.up π) * e.box_place_weight_1 a wi c π = (a : ℤ) * (((e.ex a wi c (e.up π)).val : ℤ) +
      wi * ((e.ex a wi c (e.lo π)).val : ℤ)) + ((e.ex a wi c (e.lo π)).val : ℤ) - ((c (e.up π)).val : ℤ) := by
  unfold endpoint_order_condition.box_place_weight_1
  rw [mul_comm]
  exact Int.ediv_mul_cancel (scaled_modulus_dvd_shift e ha wi c π)

theorem box_change_modulus_bound {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)]
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (ha : e.AuxiliarySizeBounds a q) (h_loc_11852 : e.AuxiliarySizeBounds a Q) (h_loc_1783 : ∀ α, q α ≤ Q α) (wi : ℤ)
    (b : Box (e.skew_adjoint_of_hermitian_contraction a Q)) (c : Box (e.skew_adjoint_of_hermitian_contraction a q)) (hno : ∀ π, e.box_place_index a b π + e.box_place_index a c π < Q (e.lo π)) :
    e.ex (q := Q) a wi (single_variable_substitution e 0 (fun π => (a : ℤ) * q (e.up π) * e.box_place_weight_1 a wi c π)
      (single_variable_substitution e 1 (box_place_coordinate e a b c) (combine_residue_families_1 b c))) = combine_residue_families_1 (e.ex a wi b) (e.ex a wi c) := by
  have harnack_imaginary_part : 0 < a := ha.1
  have h_le_6741 : ∀ π, (e.ex (q := Q) a wi b (e.lo π)).val = e.box_place_index a b π := fun π => by
    rw [extension_apply_lower, ZMod.val_natCast_of_lt (box_place_index_lt e h_loc_11852 b π)]
  have h_loc_8274 : ∀ π, (e.ex (q := q) a wi c (e.lo π)).val = e.box_place_index a c π := fun π => by
    rw [extension_apply_lower, ZMod.val_natCast_of_lt (box_place_index_lt e ha c π)]
  have h_loc_23267 : ∀ π, (combine_residue_families_1 (e.ex (q := Q) a wi b) (e.ex (q := q) a wi c) (e.lo π)).val =
      e.box_place_index a b π + e.box_place_index a c π := fun π => by
    unfold combine_residue_families_1
    rw [ZMod.val_add, ZMod.val_natCast, h_le_6741, h_loc_8274, Nat.mod_eq_of_lt ((box_place_index_lt e ha c π).trans_le (h_loc_1783 _)),
      Nat.mod_eq_of_lt (hno π)]
  apply box_endpoint_lift e h_loc_11852 wi
  · intro π
    set N := e.skew_adjoint_of_hermitian_contraction a Q (e.up π) with h_loc_22791
    have hN : (N : ℤ) = (a : ℤ) * Q (e.up π) := by rw [h_loc_22791, lifted_modulus_apply]; push_cast; ring
    rw [lifted_coordinate_update, lifted_coordinate_update, if_pos rfl, if_neg (by decide), h_loc_23267 π]
    unfold combine_residue_families_1
    have hvc : ((c (e.up π)).val : ZMod N) = ((((c (e.up π)).val : ℕ) : ℤ) : ZMod N) := by simp
    rw [← ZMod.natCast_zmod_val (b (e.up π)), hvc,
      show (((b (e.up π)).val : ℕ) : ZMod N) = ((((b (e.up π)).val : ℕ) : ℤ) : ZMod N) by simp,
      ← Int.cast_add, ← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub, hN]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt
      ((ZMod.val_lt (e.ex (q := q) a wi c (e.up π))).trans_le (h_loc_1783 _))]
    have nor_101 := box_weight_mul_eq e ha wi c π
    obtain ⟨k₁, hk₁⟩ := scaled_modulus_dvd_shift e h_loc_11852 wi b π
    rw [h_le_6741] at hk₁
    rw [h_loc_8274] at nor_101
    rw [nor_101]
    set exists_dot_product_eq_1 := Q (e.up π)
    set h_loc_20320 := (e.ex (q := Q) a wi b (e.up π)).val
    set h_loc_19372 := (e.ex (q := q) a wi c (e.up π)).val
    have hm : (((h_loc_20320 + h_loc_19372) % exists_dot_product_eq_1 : ℕ) : ℤ) = (h_loc_20320 : ℤ) + h_loc_19372 - exists_dot_product_eq_1 * (((h_loc_20320 + h_loc_19372) / exists_dot_product_eq_1 : ℕ) : ℤ) := by
      have := Nat.mod_add_div (h_loc_20320 + h_loc_19372) exists_dot_product_eq_1
      push_cast
      linarith [show ((h_loc_20320 + h_loc_19372 : ℕ) : ℤ) = ((h_loc_20320 + h_loc_19372) % exists_dot_product_eq_1 : ℕ) + exists_dot_product_eq_1 * (((h_loc_20320 + h_loc_19372) / exists_dot_product_eq_1 : ℕ) : ℤ) by
        exact_mod_cast this.symm]
    rw [hm]
    refine ⟨k₁ - (((h_loc_20320 + h_loc_19372) / exists_dot_product_eq_1 : ℕ) : ℤ), ?_⟩
    push_cast at hk₁ ⊢
    linear_combination hk₁
  · intro π
    have h1 := hno π
    unfold endpoint_order_condition.box_place_index at h1
    rw [h_loc_23267 π, residue_update_at_lower_index, residue_update_at_lower_index, if_neg (by decide), if_pos rfl]
    unfold combine_residue_families_1 box_place_coordinate endpoint_order_condition.box_place_index
    set M := e.skew_adjoint_of_hermitian_contraction a Q (e.lo π) with h_arg_5284
    have hM : Q (e.lo π) = a * M := by
      obtain ⟨m, hm⟩ := h_loc_11852.2 π
      rw [h_arg_5284, contraction_lower_endpoint, hm, Nat.mul_div_cancel_left _ harnack_imaginary_part]
    have h_loc_19743 : e.skew_adjoint_of_hermitian_contraction a q (e.lo π) ≤ M := by
      rw [h_arg_5284, contraction_lower_endpoint, contraction_lower_endpoint]
      exact Nat.div_le_div_right (h_loc_1783 _)
    set quadratic_residual_le_two := (b (e.lo π)).val
    set lifting_relation_term := (c (e.lo π)).val
    set degree_weight_3 := (b (e.up π)).val % a
    set eval_comp_const := (c (e.up π)).val % a
    have h_loc_10226 : lifting_relation_term < M := (ZMod.val_lt _).trans_le h_loc_19743
    have hsum := Nat.div_add_mod (degree_weight_3 + eval_comp_const) a
    have hlt : quadratic_residual_le_two + lifting_relation_term + (degree_weight_3 + eval_comp_const) / a < M := by
      rw [hM] at h1
      by_contra hcon
      push_neg at hcon
      have h2 : a * M ≤ a * (quadratic_residual_le_two + lifting_relation_term + (degree_weight_3 + eval_comp_const) / a) := Nat.mul_le_mul_left _ hcon
      have e1 : a * (quadratic_residual_le_two + lifting_relation_term + (degree_weight_3 + eval_comp_const) / a) + (degree_weight_3 + eval_comp_const) % a = a * quadratic_residual_le_two + degree_weight_3 + (a * lifting_relation_term + eval_comp_const) := by
        rw [Nat.mul_add, Nat.mul_add, add_assoc, hsum]
        ring
      omega
    rw [Int.cast_natCast]
    rw [ZMod.val_add, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h_loc_10226,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hlt),
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hlt),
      Nat.mod_eq_of_lt hlt]
    have hr : a * quadratic_residual_le_two + degree_weight_3 + (a * lifting_relation_term + eval_comp_const) = a * (quadratic_residual_le_two + lifting_relation_term + (degree_weight_3 + eval_comp_const) / a) + (degree_weight_3 + eval_comp_const) % a := by
      rw [Nat.mul_add, Nat.mul_add]
      omega
    rw [hr, Nat.mul_add_div harnack_imaginary_part, Nat.div_eq_of_lt (Nat.mod_lt _ harnack_imaginary_part), add_zero]
  · intro j
    rw [substitution_inr, substitution_inr]
    unfold combine_residue_families_1
    rw [extend_right_coordinate, extend_right_coordinate, ZMod.val_add, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast,
      ZMod.val_natCast]
    have hb := (ZMod.val_lt (b (e (Sum.inr j)))).trans_eq (substitution_right e a Q j)
    have hc := (ZMod.val_lt (c (e (Sum.inr j)))).trans_eq (substitution_right e a q j)
    generalize (b (e (Sum.inr j))).val = vb at hb ⊢
    generalize (c (e (Sum.inr j))).val = valuation_nat_eq_one_of_comap_eq at hc ⊢
    rw [substitution_right e a Q j, Nat.mod_eq_of_lt (hc.trans_le (h_loc_1783 _)), Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc,
      Nat.mod_eq_of_lt (hc.trans_le (h_loc_1783 _))]

end Sum

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies
