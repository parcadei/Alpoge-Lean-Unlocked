import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.WittMatrixEstimate_M21923

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma sign_mul_1 (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (if 0 < x * y then (1 : ℤˣ) else -1) =
      (if 0 < x then (1 : ℤˣ) else -1) * (if 0 < y then (1 : ℤˣ) else -1) := by
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy
  · rw [if_pos (mul_pos_of_neg_of_neg hx hy), if_neg (not_lt.mpr hx.le), if_neg (not_lt.mpr hy.le)]
    decide
  · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos hx hy).le), if_neg (not_lt.mpr hx.le),
      if_pos hy]
    decide
  · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg hx hy).le), if_pos hx,
      if_neg (not_lt.mpr hy.le)]
    decide
  · rw [if_pos (mul_pos hx hy), if_pos hx, if_pos hy]
    decide

private noncomputable def real_place_sign_hom (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] : Kˣ →* (↥(real_places_1 K M) → ℤˣ) where
  toFun a v := if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1
  map_one' := by
    funext v
    simp
  map_mul' a b := by
    funext v
    simp only [Units.val_mul, map_mul, Pi.mul_apply]
    exact sign_mul_1 _ _ (by simp) (by simp)

omit [IsGalois K M] in
private lemma real_place_sign_apply (a : Kˣ) (v : ↥(real_places_1 K M)) :
    real_place_sign_hom K M a v = if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1 := rfl

private lemma real_map_ker : (real_place_sign_hom K M).ker = unit_subgroup_1 K M := by
  ext a
  rw [MonoidHom.mem_ker, mem_positive_units_iff, funext_iff]
  constructor
  · intro h v wed_100
    have := h ⟨v, wed_100⟩
    rw [real_place_sign_apply, Pi.one_apply] at this
    by_contra hc
    rw [if_neg hc] at this
    exact absurd this (by decide : (-1 : ℤˣ) ≠ 1)
  · intro h v
    rw [real_place_sign_apply, Pi.one_apply, if_pos (h v.1 v.2)]

private lemma real_map_surjective : Function.Surjective (real_place_sign_hom K M) := by
  classical
  intro f
  let s : {v : InfinitePlace K // v.IsReal} → Kˣ := fun v =>
    if h : v ∈ real_places_1 K M then (if f ⟨v, h⟩ = 1 then 1 else -1) else 1
  obtain ⟨b, -, hb⟩ := witt_matrix_estimate (K := K) ∅ (by simp) (fun _ => 0) (fun _ => 1) s
  refine ⟨b, ?_⟩
  funext v
  rw [real_place_sign_apply]
  have intermediate_field_valuation_condition_holds_3 : s v.1 = if f v = 1 then 1 else -1 := by
    simp only [s, dif_pos v.2]
  have hb' := hb v.1
  rw [intermediate_field_valuation_condition_holds_3] at hb'
  rcases Int.units_eq_one_or (f v) with h1 | h1
  · rw [if_pos h1] at hb'
    rw [h1, if_pos (hb'.mpr (by simp))]
  · have eva_108 : f v ≠ 1 := by rw [h1]; decide
    rw [if_neg eva_108] at hb'
    rw [h1, if_neg]
    rw [hb']
    simp

theorem real_sign_index : (unit_subgroup_1 K M).index = 2 ^ (real_places_1 K M).card := by
  rw [← real_map_ker, Subgroup.index_ker,
    (MonoidHom.range_eq_top (f := real_place_sign_hom K M)).mpr real_map_surjective, Subgroup.card_top,
    Nat.card_fun, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int,
    Nat.card_eq_fintype_card, Fintype.card_coe]

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
