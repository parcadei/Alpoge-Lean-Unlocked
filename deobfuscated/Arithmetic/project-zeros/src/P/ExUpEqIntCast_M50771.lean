module

public import P.RationalBoxApproximation_M51188

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteResidues

open ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem add_div_eq_div_add_carry (L M a : ℕ) (ha : 0 < a) :
    (L + M) / a = L / a + M / a + (L % a + M % a) / a := by
  have h1 := Nat.div_add_mod L a
  have h2 := Nat.div_add_mod M a
  have h3 := Nat.div_add_mod (L % a + M % a) a
  have h : L + M = a * (L / a + M / a + (L % a + M % a) / a) + (L % a + M % a) % a := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  rw [h, Nat.mul_add_div ha, Nat.div_eq_of_lt (Nat.mod_lt _ ha), add_zero]

theorem add_mod_add_carry (L M a : ℕ) : (L + M) % a + a * ((L % a + M % a) / a) = L % a + M % a := by
  rw [Nat.add_mod]
  exact Nat.mod_add_div _ _

theorem quotient_remainder_unique {a x y r s : ℕ} (ha : 0 < a) (hr : r < a) (hs : s < a)
    (h : a * x + r = a * y + s) : x = y ∧ r = s := by
  have h1 : (a * x + r) / a = x := by rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hr, add_zero]
  have h2 : (a * y + s) / a = y := by rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hs, add_zero]
  have hxy : x = y := by rw [← h1, ← h2, h]
  subst hxy
  exact ⟨rfl, by omega⟩

theorem val_combine_of_lt {σ : Type} {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (X : Box Q) (D : Box q) (α : σ)
    (h : (X α).val + (D α).val < Q α) : (combine_residue_families_1 X D α).val = (X α).val + (D α).val := by
  have hD : (D α).val < Q α := by omega
  simp only [combine_residue_families_1]
  rw [ZMod.val_add_of_lt (by rwa [ZMod.val_natCast_of_lt hD]), ZMod.val_natCast_of_lt hD]

variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : endpoint_order_condition Pl h_arg_11590 σ)

theorem lifted_modulus_apply (a : ℕ) (q : σ → ℕ) (π : Pl) : e.skew_adjoint_of_hermitian_contraction a q (e.up π) = a * q (e.up π) := by
  have h : e.symm (e.up π) = Sum.inl (π, 0) := Equiv.symm_apply_apply e _
  simp only [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, h] <;> rfl

theorem contraction_lower_endpoint (a : ℕ) (q : σ → ℕ) (π : Pl) : e.skew_adjoint_of_hermitian_contraction a q (e.lo π) = q (e.lo π) / a := by
  have h : e.symm (e.lo π) = Sum.inl (π, 1) := Equiv.symm_apply_apply e _
  simp only [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, h] <;> rfl

theorem substitution_right (a : ℕ) (q : σ → ℕ) (i : h_arg_11590) : e.skew_adjoint_of_hermitian_contraction a q (e (Sum.inr i)) = q (e (Sum.inr i)) := by
  simp only [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, Equiv.symm_apply_apply]

variable {q : σ → ℕ}

theorem ex_up_eq_int_cast (a : ℕ) (w : ℤ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) :
    e.ex a w X' (e.up π) = ((e.box_place_weight a w X' π : ℤ) : ZMod (q (e.up π))) := by
  have h : e.symm (e.up π) = Sum.inl (π, 0) := Equiv.symm_apply_apply e _
  simp only [endpoint_order_condition.ex, h] <;> rfl

theorem extension_apply_lower (a : ℕ) (w : ℤ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) :
    e.ex a w X' (e.lo π) = ((e.box_place_index a X' π : ℕ) : ZMod (q (e.lo π))) := by
  have h : e.symm (e.lo π) = Sum.inl (π, 1) := Equiv.symm_apply_apply e _
  simp only [endpoint_order_condition.ex, h] <;> rfl

theorem extend_right_coordinate (a : ℕ) (w : ℤ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a q)) (i : h_arg_11590) :
    e.ex a w X' (e (Sum.inr i)) = ((X' (e (Sum.inr i))).val : ZMod (q (e (Sum.inr i)))) := by
  simp only [endpoint_order_condition.ex, Equiv.symm_apply_apply]

theorem box_place_index_lt {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q) (X : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) :
    e.box_place_index a X π < q (e.lo π) := by
  have ha0 : 0 < a := ha.1
  have hx : (X (e.lo π)).val < q (e.lo π) / a := (ZMod.val_lt _).trans_eq (contraction_lower_endpoint e a q π)
  have height_ratio_le : a * (q (e.lo π) / a) = q (e.lo π) := Nat.mul_div_cancel' (ha.2 π)
  have hr := Nat.mod_lt (X (e.up π)).val ha0
  have hm : a * ((X (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left a hx
  rw [Nat.mul_add, height_ratio_le] at hm
  unfold endpoint_order_condition.box_place_index
  omega

theorem residue_shift_no_wrap {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (X' : Box (e.skew_adjoint_of_hermitian_contraction a Q))
    (D : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) (height_linear_forms_le : (X' (e.up π)).val + (D (e.up π)).val < e.skew_adjoint_of_hermitian_contraction a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.skew_adjoint_of_hermitian_contraction a Q (e.lo π)) :
    ((e.box_place_index a (combine_residue_families_1 X' D) π : ℕ) : ℤ) = e.box_place_index a X' π +
      ((e.box_place_index a D π : ℤ) - a * ((((X' (e.up π)).val % a + (D (e.up π)).val % a) / a : ℕ) : ℤ)) := by
  have hm := congrArg (Nat.cast : ℕ → ℤ) (add_mod_add_carry (X' (e.up π)).val (D (e.up π)).val a)
  push_cast at hm
  simp only [endpoint_order_condition.box_place_index, val_combine_of_lt X' D _ height_linear_forms_le, val_combine_of_lt X' D _ hlo]
  push_cast
  linear_combination hm

variable [∀ α, NeZero (q α)]

theorem coordinate_extension_injective_1 {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q) (w : ℤ) :
    Function.Injective (e.ex (q := q) a w) := by
  have ha0 : 0 < a := ha.1
  intro X Y hXY
  funext α
  obtain ⟨s, rfl⟩ := Equiv.surjective e α
  apply ZMod.val_injective
  rcases s with ⟨π, i⟩ | j
  · have hlo := congrFun hXY (e.lo π)
    have height_linear_forms_le := congrFun hXY (e.up π)
    rw [extension_apply_lower, extension_apply_lower] at hlo
    rw [ex_up_eq_int_cast, ex_up_eq_int_cast] at height_linear_forms_le
    have hei_109 : e.box_place_index a X π = e.box_place_index a Y π := by
      have h := congrArg ZMod.val hlo
      rwa [ZMod.val_natCast_of_lt (box_place_index_lt e ha X π), ZMod.val_natCast_of_lt (box_place_index_lt e ha Y π)] at h
    have h_loc_3292 : a * (X (e.lo π)).val + (X (e.up π)).val % a =
        a * (Y (e.lo π)).val + (Y (e.up π)).val % a := hei_109
    obtain ⟨hxy, orbit_height⟩ := quotient_remainder_unique ha0 (Nat.mod_lt _ ha0) (Nat.mod_lt _ ha0) h_loc_3292
    have e1 : (((X (e.up π)).val / a : ℕ) : ℤ) =
        e.box_place_weight a w X π + (X (e.lo π)).val + w * (e.box_place_index a X π : ℤ) := by
      unfold endpoint_order_condition.box_place_weight; ring
    have e2 : (((Y (e.up π)).val / a : ℕ) : ℤ) =
        e.box_place_weight a w Y π + (Y (e.lo π)).val + w * (e.box_place_index a Y π : ℤ) := by
      unfold endpoint_order_condition.box_place_weight; ring
    have key : ((((X (e.up π)).val / a : ℕ) : ℤ) : ZMod (q (e.up π))) =
        ((((Y (e.up π)).val / a : ℕ) : ℤ) : ZMod (q (e.up π))) := by
      rw [e1, e2, hxy, hei_109]
      push_cast
      rw [height_linear_forms_le]
    rw [Int.cast_natCast, Int.cast_natCast] at key
    have h_loc_20584 : (X (e.up π)).val < a * q (e.up π) := (ZMod.val_lt _).trans_eq (lifted_modulus_apply e a q π)
    have h_mem_1021 : (Y (e.up π)).val < a * q (e.up π) := (ZMod.val_lt _).trans_eq (lifted_modulus_apply e a q π)
    have height_ratio_le := congrArg ZMod.val key
    rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul h_loc_20584),
      ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul h_mem_1021)] at height_ratio_le
    have hL : (X (e.up π)).val = (Y (e.up π)).val := by
      calc (X (e.up π)).val = a * ((X (e.up π)).val / a) + (X (e.up π)).val % a :=
            (Nat.div_add_mod _ a).symm
        _ = a * ((Y (e.up π)).val / a) + (Y (e.up π)).val % a := by rw [height_ratio_le, orbit_height]
        _ = (Y (e.up π)).val := Nat.div_add_mod _ a
    fin_cases i
    · exact hL
    · exact hxy
  · have local_valuation_transfer_of_variable_family := congrFun hXY (e (Sum.inr j))
    rw [extend_right_coordinate, extend_right_coordinate] at local_valuation_transfer_of_variable_family
    have hX : (X (e (Sum.inr j))).val < q (e (Sum.inr j)) := (ZMod.val_lt _).trans_eq (substitution_right e a q j)
    have hY : (Y (e (Sum.inr j))).val < q (e (Sum.inr j)) := (ZMod.val_lt _).trans_eq (substitution_right e a q j)
    have h := congrArg ZMod.val local_valuation_transfer_of_variable_family
    rwa [ZMod.val_natCast_of_lt hX, ZMod.val_natCast_of_lt hY] at h

theorem card_transformed_box {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q) :
    Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a q)) = Fintype.card (Box q) := by
  letI : Fintype h_arg_11590 :=
    Fintype.ofInjective (fun j => e (Sum.inr j)) fun j k h => Sum.inr_injective (Equiv.injective e h)
  simp only [Fintype.card_pi, ZMod.card]
  rw [← Equiv.prod_comp e (e.skew_adjoint_of_hermitian_contraction a q), ← Equiv.prod_comp e q, Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun π _ => ?_
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    change e.skew_adjoint_of_hermitian_contraction a q (e.up π) * e.skew_adjoint_of_hermitian_contraction a q (e.lo π) = q (e.up π) * q (e.lo π)
    rw [lifted_modulus_apply, contraction_lower_endpoint, mul_comm a, mul_assoc, Nat.mul_div_cancel' (ha.2 π)]
  · exact Finset.prod_congr rfl fun j _ => substitution_right e a q j

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteResidues
