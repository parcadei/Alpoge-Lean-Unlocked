import Mathlib
import P.CubicSplittingHeightData_M33870
import P.CardGaloisIndexType_M27301
import P.ExistsBoundedEliminantOfInvariantFamil_M29640

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace valuation_matches_extension

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

private theorem coprime_ideal_class_mul_1 {I J : Ideal (𝓞 K)} (h : I = J) (hI : I ≠ ⊥ ∧ IsCoprime I m)
    (blo_104 : J ≠ ⊥ ∧ IsCoprime J m) : coprime_ideal_class (M := M) hI = coprime_ideal_class blo_104 := by
  subst h; rfl

private theorem real_embedding_integer_ne_zero (v : {v : InfinitePlace K // v.IsReal}) {a : 𝓞 K} (ha : a ≠ 0) :
    embedding_of_isReal v.2 (a : K) ≠ 0 := by
  rw [map_ne_zero]
  exact_mod_cast ha

private theorem coe_ring_of_integers_mul (a b : 𝓞 K) : ((a * b : 𝓞 K) : K) = (a : K) * (b : K) := by
  push_cast; ring

private theorem mul_sub_one_mem {a b : 𝓞 K} (h1 : a - 1 ∈ m) (h_loc_21736 : b - 1 ∈ m) :
    a * b - 1 ∈ m := by
  have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [e]; exact m.add_mem (m.mul_mem_right b h1) h_loc_21736

private theorem coprime_class_eq_of_matching_signs {a b : 𝓞 K} (ha : a ≠ 0) (h1 : a - 1 ∈ m) (hb : b ≠ 0)
    (h_loc_21736 : b - 1 ∈ m)
    (hs : ∀ v ∈ real_places_1 K M,
      (0 < embedding_of_isReal v.2 (a : K) ↔ 0 < embedding_of_isReal v.2 (b : K))) :
    coprime_ideal_class (M := M) (span_ne_bot_and_coprime ha h1) = coprime_ideal_class (span_ne_bot_and_coprime hb h_loc_21736) := by
  rw [coprime_class_mul]
  have h_lt_1218 : (1 : Ideal (𝓞 M)) ≠ ⊥ := by rw [Ideal.one_eq_top]; exact top_ne_bot
  refine ⟨b * b, a * b, 1, 1, ⟨mul_ne_zero hb hb, mul_sub_one_mem h_loc_21736 h_loc_21736, ?_⟩,
    ⟨mul_ne_zero ha hb, mul_sub_one_mem h1 h_loc_21736, ?_⟩, h_lt_1218, h_lt_1218,
    isCoprime_one_left, isCoprime_one_left, ?_⟩
  · intro v _
    rw [coe_ring_of_integers_mul, map_mul]
    exact mul_self_pos.mpr (real_embedding_integer_ne_zero v hb)
  · intro v wed_100
    rw [coe_ring_of_integers_mul, map_mul]
    rcases lt_or_gt_of_ne (real_embedding_integer_ne_zero v ha) with hneg | hpos
    · have admissible_forms_criterion : embedding_of_isReal v.2 (b : K) < 0 := by
        rcases lt_or_gt_of_ne (real_embedding_integer_ne_zero v hb) with h | h
        · exact h
        · exact absurd ((hs v wed_100).mpr h) (not_lt.mpr hneg.le)
      exact mul_pos_of_neg_of_neg hneg admissible_forms_criterion
    · exact mul_pos hpos ((hs v wed_100).mp hpos)
  · rw [map_one, mul_one, mul_one, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton, show b * b * a = a * b * b by ring]

private noncomputable def sum_mul_map_sub_sum (a : 𝓞 K) : {v // v ∈ real_places_1 K M} → ℤˣ :=
  fun v => if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1

private theorem ideal_sum_relation : sum_mul_map_sub_sum (M := M) (1 : 𝓞 K) = 1 := by
  funext v
  simp [sum_mul_map_sub_sum]

private theorem principal_sum_relation {a b : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0) :
    sum_mul_map_sub_sum (M := M) (a * b) = sum_mul_map_sub_sum (M := M) a * sum_mul_map_sub_sum (M := M) b := by
  funext v
  simp only [sum_mul_map_sub_sum, Pi.mul_apply, coe_ring_of_integers_mul, map_mul]
  rcases lt_or_gt_of_ne (real_embedding_integer_ne_zero v.1 ha) with h | h <;>
  rcases lt_or_gt_of_ne (real_embedding_integer_ne_zero v.1 hb) with h' | h'
  · rw [if_pos (mul_pos_of_neg_of_neg h h'), if_neg (not_lt.mpr h.le), if_neg (not_lt.mpr h'.le)]
    simp
  · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos h h').le), if_neg (not_lt.mpr h.le), if_pos h']
    simp
  · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg h h').le), if_pos h, if_neg (not_lt.mpr h'.le)]
    simp
  · rw [if_pos (mul_pos h h'), if_pos h, if_pos h']
    simp

private theorem ideal_congruence_of_sum_relation {a b : 𝓞 K} (h : sum_mul_map_sub_sum (M := M) a = sum_mul_map_sub_sum (M := M) b) :
    ∀ v ∈ real_places_1 K M,
      (0 < embedding_of_isReal v.2 (a : K) ↔ 0 < embedding_of_isReal v.2 (b : K)) := by
  intro v wed_100
  have e := congrFun h ⟨v, wed_100⟩
  simp only [sum_mul_map_sub_sum] at e
  by_cases ha : 0 < embedding_of_isReal v.2 (a : K) <;>
    by_cases hb : 0 < embedding_of_isReal v.2 (b : K)
  · exact iff_of_true ha hb
  · rw [if_pos ha, if_neg hb] at e
    exact absurd e (by decide)
  · rw [if_neg ha, if_pos hb] at e
    exact absurd e (by decide)
  · exact iff_of_false ha hb

private def real_place_sign_subgroup : Subgroup ({v // v ∈ real_places_1 K M} → ℤˣ) where
  carrier := {u | ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ m ∧ sum_mul_map_sub_sum (M := M) a = u}
  one_mem' := ⟨1, one_ne_zero, by simp, ideal_sum_relation⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, h1, rfl⟩ ⟨b, hb, h_loc_21736, rfl⟩
    exact ⟨a * b, mul_ne_zero ha hb, mul_sub_one_mem h1 h_loc_21736, principal_sum_relation ha hb⟩
  inv_mem' := by
    rintro _ ⟨a, ha, h1, rfl⟩
    refine ⟨a, ha, h1, ?_⟩
    funext v
    simp [Int.units_inv_eq_self]

private theorem mem_real_place_sign_subgroup {u : {v // v ∈ real_places_1 K M} → ℤˣ} :
    u ∈ real_place_sign_subgroup (M := M) (m := m) ↔ ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ m ∧ sum_mul_map_sub_sum (M := M) a = u := Iff.rfl

private noncomputable def galois_character_value (χ : galois_index_type K M m →* ℂˣ) (x : real_place_sign_subgroup (M := M) (m := m)) : ℂˣ :=
  χ (coprime_ideal_class (span_ne_bot_and_coprime (mem_real_place_sign_subgroup.mp x.2).choose_spec.1 (mem_real_place_sign_subgroup.mp x.2).choose_spec.2.1))

private theorem galois_character_apply (χ : galois_index_type K M m →* ℂˣ) (x : real_place_sign_subgroup (M := M) (m := m)) {a : 𝓞 K} (ha : a ≠ 0)
    (h1 : a - 1 ∈ m) (hs : sum_mul_map_sub_sum (M := M) a = x) : galois_character_value χ x = χ (coprime_ideal_class (span_ne_bot_and_coprime ha h1)) := by
  unfold galois_character_value
  congr 1
  exact coprime_class_eq_of_matching_signs (mem_real_place_sign_subgroup.mp x.2).choose_spec.1 (mem_real_place_sign_subgroup.mp x.2).choose_spec.2.1 ha h1
    (ideal_congruence_of_sum_relation ((mem_real_place_sign_subgroup.mp x.2).choose_spec.2.2.trans hs.symm))

private noncomputable def restrict_galois_character (χ : galois_index_type K M m →* ℂˣ) : real_place_sign_subgroup (M := M) (m := m) →* ℂˣ where
  toFun := galois_character_value χ
  map_one' := by
    rw [galois_character_apply χ 1 one_ne_zero (by simp) ideal_sum_relation,
      coprime_ideal_class_mul_1 Ideal.span_singleton_one _ (top_ne_bot_and_coprime m), coprime_ideal_class_of_extension, map_one]
  map_mul' x y := by
    obtain ⟨a, ha, h1, hx⟩ := mem_real_place_sign_subgroup.mp x.2
    obtain ⟨b, hb, h_loc_21736, hy⟩ := mem_real_place_sign_subgroup.mp y.2
    rw [galois_character_apply χ x ha h1 hx, galois_character_apply χ y hb h_loc_21736 hy,
      galois_character_apply χ (x * y) (mul_ne_zero ha hb) (mul_sub_one_mem h1 h_loc_21736)
        (by rw [principal_sum_relation ha hb, hx, hy]; rfl),
      coprime_ideal_class_mul_1 (Ideal.span_singleton_mul_span_singleton a b).symm _
        (mul_ne_bot_and_coprime (span_ne_bot_and_coprime ha h1) (span_ne_bot_and_coprime hb h_loc_21736)), coprime_ideal_class_mul, map_mul]

private theorem galois_character_on_subgroup (χ : galois_index_type K M m →* ℂˣ) (x : real_place_sign_subgroup (M := M) (m := m)) : restrict_galois_character χ x = galois_character_value χ x := rfl

theorem exists_real_places_character_formula (χ : galois_index_type K M m →* ℂˣ) :
    ∃ A : Finset {v : InfinitePlace K // v.IsReal}, ∀ (a : 𝓞 K) (ha : a ≠ 0) (h1 : a - 1 ∈ m),
      (χ (coprime_ideal_class (M := M) (span_ne_bot_and_coprime ha h1)) : ℂ) =
        ∏ v ∈ A, complex_phase_2 (embedding_of_isReal v.2 (a : K)) := by
  obtain ⟨A₀, hA₀⟩ := exists_coordinate_product_character (real_place_sign_subgroup (M := M) (m := m)) (restrict_galois_character χ)
  refine ⟨A₀.map (Function.Embedding.subtype _), fun a ha h1 => ?_⟩
  have hx : sum_mul_map_sub_sum (M := M) a ∈ real_place_sign_subgroup (M := M) (m := m) := ⟨a, ha, h1, rfl⟩
  have e := hA₀ ⟨sum_mul_map_sub_sum (M := M) a, hx⟩
  rw [galois_character_on_subgroup, galois_character_apply χ _ ha h1 rfl] at e
  rw [e, Finset.prod_map]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [sum_mul_map_sub_sum, Function.Embedding.coe_subtype, complex_phase_2]
  by_cases h : 0 < embedding_of_isReal v.1.2 (a : K)
  · simp [h]
  · simp [h]

end valuation_matches_extension

end two_operator_vanishing_principle

end Deduction_1
