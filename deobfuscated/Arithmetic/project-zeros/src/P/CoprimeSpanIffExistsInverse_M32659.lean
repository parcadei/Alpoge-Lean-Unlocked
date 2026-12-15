import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.CoeIntegerNeZero_M79702

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
open Ideal in
private theorem coprime_span_iff_exists_inverse (I : Ideal (𝓞 K)) (a : 𝓞 K) :
    IsCoprime (span {a}) I ↔ ∃ u : 𝓞 K, u * a - 1 ∈ I := by
  rw [Ideal.isCoprime_iff_exists]
  constructor
  · rintro ⟨i, hi, j, hj, hij⟩
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hi
    refine ⟨u, ?_⟩
    have : u * a - 1 = -j := by rw [← hij]; ring
    rw [this]
    exact I.neg_mem hj
  · rintro ⟨u, hu⟩
    refine ⟨u * a, Ideal.mem_span_singleton'.mpr ⟨u, rfl⟩, 1 - u * a, ?_, by ring⟩
    have : 1 - u * a = -(u * a - 1) := by ring
    rw [this]
    exact I.neg_mem hu

open Ideal in
private theorem principal_character_top (c : IdealCharacterData K) (htop : c.modulus = ⊤) (a : 𝓞 K) :
    principal_character_value c a = 1 := by
  by_cases ha : a = 0
  · simp [principal_character_value, ha, htop]
  · have h1 : c.toFun (span {a}) = real_place_product c.real_places (a : K) := by
      rw [c.map_span a ha (by rw [htop]; exact Submodule.mem_top)]
      rfl
    have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
    simp only [principal_character_value, ha, ite_false]
    rw [h1, real_place_product_mul_self _ ha']

open Ideal in
private theorem principal_character_eq_zero_of_mem (c : IdealCharacterData K) (htop : c.modulus ≠ ⊤) {a : 𝓞 K}
    (ha : a ∈ c.modulus) : principal_character_value c a = 0 := by
  by_cases h0 : a = 0
  · simp [principal_character_value, h0, htop]
  · have eva_108 : span {a} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact h0
    have hnc : ¬ IsCoprime (span {a}) c.modulus := by
      rw [coprime_span_iff_exists_inverse]
      rintro ⟨u, hu⟩
      apply htop
      rw [Ideal.eq_top_iff_one]
      have : (1 : 𝓞 K) = u * a - (u * a - 1) := by ring
      rw [this]
      exact c.modulus.sub_mem (c.modulus.mul_mem_left u ha) hu
    have hz : c.toFun (span {a}) = 0 := ((c.eq_zero_iff _ eva_108).mpr hnc)
    simp only [principal_character_value, h0, ite_false]
    rw [hz, zero_mul]

open Ideal in
private theorem principal_character_eq_one_of_congr (c : IdealCharacterData K) {x : 𝓞 K} (hx : x ≠ 0)
    (h : x - 1 ∈ c.modulus) : principal_character_value c x = 1 := by
  have h1 : c.toFun (span {x}) = real_place_product c.real_places (x : K) := by
    rw [c.map_span x hx h]
    rfl
  have hx' : (x : K) ≠ 0 := by exact_mod_cast hx
  simp only [principal_character_value, hx, ite_false]
  rw [h1, real_place_product_mul_self _ hx']

open Ideal in
theorem principal_character_congr (c : IdealCharacterData K) {a b : 𝓞 K} (h : a - b ∈ c.modulus) :
    principal_character_value c a = principal_character_value c b := by
  by_cases htop : c.modulus = ⊤
  · rw [principal_character_top c htop, principal_character_top c htop]
  by_cases haM : a ∈ c.modulus
  · have h_le_6898 : b ∈ c.modulus := by
      have : b = a - (a - b) := by ring
      rw [this]; exact c.modulus.sub_mem haM h
    rw [principal_character_eq_zero_of_mem c htop haM, principal_character_eq_zero_of_mem c htop h_le_6898]
  have h_le_6898 : b ∉ c.modulus := by
    intro hb
    apply haM
    have : a = (a - b) + b := by ring
    rw [this]; exact c.modulus.add_mem h hb
  have ha0 : a ≠ 0 := fun h0 => haM (h0 ▸ c.modulus.zero_mem)
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := fun h0 => h_le_6898 (h0 ▸ c.modulus.zero_mem)
  by_cases co_mul_vec_eq_map_of_real_mul_vec : IsCoprime (span {a}) c.modulus
  · obtain ⟨u, hu⟩ := (coprime_span_iff_exists_inverse _ a).mp co_mul_vec_eq_map_of_real_mul_vec
    have valuation_polynomial_data : u * b - 1 ∈ c.modulus := by
      have : u * b - 1 = (u * a - 1) - u * (a - b) := by ring
      rw [this]
      exact c.modulus.sub_mem hu (c.modulus.mul_mem_left u h)
    have eva_108 : ∀ {x : 𝓞 K}, x - 1 ∈ c.modulus → x ≠ 0 := by
      intro x hx hx0
      apply htop
      rw [Ideal.eq_top_iff_one]
      have : (1 : 𝓞 K) = -(x - 1) := by rw [hx0]; ring
      rw [this]; exact c.modulus.neg_mem hx
    have complex_linear_part_basis := principal_character_eq_one_of_congr c (eva_108 hu) hu
    have antilinear_part_eq := principal_character_eq_one_of_congr c (eva_108 valuation_polynomial_data) valuation_polynomial_data
    rw [principal_character_mul] at complex_linear_part_basis antilinear_part_eq
    have hu0 : principal_character_value c u ≠ 0 := by
      intro h0; rw [h0, zero_mul] at complex_linear_part_basis; exact zero_ne_one complex_linear_part_basis
    exact mul_left_cancel₀ hu0 (complex_linear_part_basis.trans antilinear_part_eq.symm)
  · have hcb : ¬ IsCoprime (span {b}) c.modulus := by
      intro hcb
      apply co_mul_vec_eq_map_of_real_mul_vec
      obtain ⟨u, hu⟩ := (coprime_span_iff_exists_inverse _ b).mp hcb
      refine (coprime_span_iff_exists_inverse _ a).mpr ⟨u, ?_⟩
      have : u * a - 1 = (u * b - 1) + u * (a - b) := by ring
      rw [this]
      exact c.modulus.add_mem hu (c.modulus.mul_mem_left u h)
    have hna : span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha0
    have hnb : span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact analytic_polynomial_condition_of_special_linear
    have norm_sub_real_le_one_add_im : c.toFun (span {a}) = 0 := (c.eq_zero_iff _ hna).mpr co_mul_vec_eq_map_of_real_mul_vec
    have analytic_action_of_algebraic_data : c.toFun (span {b}) = 0 := (c.eq_zero_iff _ hnb).mpr hcb
    simp only [principal_character_value, ha0, analytic_polynomial_condition_of_special_linear, ite_false]
    rw [norm_sub_real_le_one_add_im, analytic_action_of_algebraic_data, zero_mul, zero_mul]

end graded_family_bound_2

end Deduction_1
