module
public import P.IntegralDifferentialBasis_M66931
import P.AbsoluteValueExtensionLaws_M08817
import P.EffectiveFormBoundMono_M83746
import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open AbcStatement_1 NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness
open w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition (alg_111 val_eq_hom_of_mem residue_congr_mul)

namespace normalized_valuation_condition_1

theorem factorial_bound_eq_one_of_le {F : Type} [Field F] [NumberField F] (w : Place_1 F) {a c : ℕ} (h : a ≤ c)
    (hc : w.bound (counting_profile_condition_factorial c) = 1) : w.bound (counting_profile_condition_factorial a) = 1 := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : counting_profile_condition_factorial c = counting_profile_condition_factorial a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (absolute_value_extension_laws_1 F).2.1 w
  rw [he, (hl (counting_profile_condition_factorial a) ⟨m, hm0⟩).2.1] at hc
  have h1 := (hl (counting_profile_condition_factorial a) 1).1
  have h2 := (hl ⟨m, hm0⟩ 1).1
  exact le_antisymm (by nlinarith) h1

theorem val_100 {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z z.A.one_mem]
  exact map_one z.φ

theorem place_val_zero {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z z.A.zero_mem]
  exact map_zero z.φ

theorem not_valuation_inv_lt_one {K : Type} [Field K] (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h1 : O.valuation x ≤ 1) (h2 : O.valuation x⁻¹ < 1) : False := by
  have h := (mul_le_of_le_one_left' h1 : O.valuation x * O.valuation x⁻¹ ≤ O.valuation x⁻¹)
  rw [← map_mul, mul_inv_cancel₀ hx, map_one] at h
  exact lt_irrefl _ (h.trans_lt h2)

end normalized_valuation_condition_1

open normalized_valuation_condition_1 in
theorem valuation_normalization_holds_1 : normalized_valuation_condition_1 := by
  classical
  intro G G' h_le_8207 hL hC h_le_7061 E g F _ _ z w hcard hz hw
  have hG := h_le_8207.1
  set g₀ := G g
  have h_le_2115 : g ≤ g₀ := hG.le_iterate_of_growth 1 g
  have h_le_4538 : g₀ ≤ G' g := h_le_8207.le (i := 1) le_rfl (by norm_num)
  have hτ : Fintype.card E.τ ≤ g₀ := hcard.trans h_le_2115
  obtain ⟨h_finite_53, hSc⟩ := hC E g₀ hτ
  let S : Set E.K := {f | Alg_102 g₀ E.y f}
  have : Fintype S := h_finite_53.fintype
  have h_loc_14249 : Fintype.card S ≤ G g₀ := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  set g₁ := G^[2] g
  have h_le_6799 : G g₀ ≤ g₁ := le_rfl
  have h_le_6570 : g₀ ≤ g₁ := hG.le_iterate_of_growth 1 g₀
  have h_le_7762 : g₁ ≤ G' g := h_le_8207.le (i := 2) le_rfl (by norm_num)
  have h_le_5576 : G g₁ ≤ G' g := h_le_8207.le (i := 3) (Function.iterate_succ_apply' G 2 g).ge (by norm_num)
  let α := {f : S // w (z.val f) ≤ 1}
  let β := {f : S // w (z.val f) < 1}
  let a : α → E.K := fun f => f.1.1
  let b : β → E.K := fun f => f.1.1
  have hFa : E.Inv_100 g₁ a :=
    ⟨hτ.trans h_le_6570, (Fintype.card_subtype_le _).trans (h_loc_14249.trans h_le_6799), fun f => alg_111 h_le_6570 f.1.2⟩
  have h_ne_zero_193 : E.Inv_100 g₁ b :=
    ⟨hτ.trans h_le_6570, (Fintype.card_subtype_le _).trans (h_loc_14249.trans h_le_6799), fun f => alg_111 h_le_6570 f.1.2⟩
  have hgen : point_complexity_bound (G g₁) E.y z := fun f hf => hz f (alg_111 h_le_5576 hf)
  have hw₁ : Place_1.bound (.inr w) (counting_profile_condition_factorial g₁) = 1 := factorial_bound_eq_one_of_le _ h_le_7762 hw
  have hw₂ : Place_1.bound (.inr w) (counting_profile_condition_factorial (G g₁)) = 1 := factorial_bound_eq_one_of_le _ h_le_5576 hw
  obtain ⟨O, h_loc_16836, h_arg_12961⟩ : ∃ O : ValuationSubring E.K, rationals_and_tuple_mem_valuation_subring O a ∧ ∀ j, O.valuation (b j) < 1 := by
    by_contra hno
    push_neg at hno
    obtain ⟨j, hj⟩ := h_le_7061 E g₁ α β a b hFa h_ne_zero_193 hno F z (.inr w) hgen fun i => by
      rw [hw₁]
      exact i.2
    rw [hw₂, one_mul] at hj
    exact not_lt.mpr hj j.2
  refine ⟨O, h_loc_16836.1, fun x hx => ?_⟩
  have hx₀ : Alg_102 g₀ E.y x := alg_111 h_le_2115 hx
  have hxi : Alg_102 g₀ E.y x⁻¹ := (hL.1 E g x x hx hx).2.2.2.1
  have hxA : x ∈ z.A := hz x (alg_111 h_le_4538 hx₀)
  have h_mem_452 : x⁻¹ ∈ z.A := hz _ (alg_111 h_le_4538 hxi)
  have hinv : x ≠ 0 → w (z.val x⁻¹) = (w (z.val x))⁻¹ := by
    intro h0
    have h1 : z.val x * z.val x⁻¹ = 1 := by rw [← residue_congr_mul z hxA h_mem_452, mul_inv_cancel₀ h0, val_100]
    rw [eq_inv_of_mul_eq_one_right h1, map_inv₀]
  have h_loc_3417 : w (z.val 0) = 0 := by rw [place_val_zero, map_zero]
  have mem_regular_away_iff : w (z.val x) ≤ 1 → x ∈ O := fun h => h_loc_16836.2 ⟨⟨x, hx₀⟩, h⟩
  have h_mem_290 : w (z.val x) < 1 → O.valuation x < 1 := fun h => h_arg_12961 ⟨⟨x, hx₀⟩, h⟩
  have h_mem_92 : w (z.val x⁻¹) ≤ 1 → x⁻¹ ∈ O := fun h => h_loc_16836.2 ⟨⟨x⁻¹, hxi⟩, h⟩
  have h_exists_68 : w (z.val x⁻¹) < 1 → O.valuation x⁻¹ < 1 := fun h => h_arg_12961 ⟨⟨x⁻¹, hxi⟩, h⟩
  refine ⟨⟨fun h_loc_13692 => ?_, mem_regular_away_iff⟩, ⟨fun wed_100 => ?_, h_mem_290⟩⟩
  · by_contra hgt
    push_neg at hgt
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [h_loc_3417] at hgt
      exact absurd hgt (by norm_num)
    have hlt : w (z.val x⁻¹) < 1 := by
      rw [hinv h0]
      exact inv_lt_one_of_one_lt₀ hgt
    exact not_valuation_inv_lt_one O h0 ((O.valuation_le_one_iff x).mpr h_loc_13692) (h_exists_68 hlt)
  · by_contra has_independent_restrictions
    push_neg at has_independent_restrictions
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [h_loc_3417] at has_independent_restrictions
      exact absurd has_independent_restrictions (by norm_num)
    have hle : w (z.val x⁻¹) ≤ 1 := by
      rw [hinv h0]
      exact inv_le_one_of_one_le₀ has_independent_restrictions
    exact not_valuation_inv_lt_one O (inv_ne_zero h0) ((O.valuation_le_one_iff _).mpr (h_mem_92 hle)) (by rwa [inv_inv])

end w_arith.polynomial_submodule_integrality_condition
