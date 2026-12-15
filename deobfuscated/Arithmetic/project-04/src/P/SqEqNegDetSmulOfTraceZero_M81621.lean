import P.RootTranslationCondition_M10717

namespace Corollaries_1.zilber_pink_conjecture_1

open Matrix
open scoped MatrixGroups Classical

namespace exceptional_prime_excludes_full_sl_image

variable {p : ℕ}

theorem sq_eq_neg_det_smul_of_trace_zero (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (blo_104 : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  rw [Matrix.trace_fin_two] at blo_104
  have hd : J 1 1 = -J 0 0 := by linear_combination blo_104
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, hd] <;> ring

theorem vec_mul_ne_smul_of_nonsplit [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : zmod_two_by_two_matrix_condition J)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) (x : ZMod p) : a ᵥ* J ≠ x • a := by
  intro h
  have h2 : a ᵥ* (J * J) = (x ^ 2) • a := by
    rw [← Matrix.vecMul_vecMul, h, Matrix.smul_vecMul, h, smul_smul, sq]
  rw [sq_eq_neg_det_smul_of_trace_zero J blo_104.1, Matrix.vecMul_smul, Matrix.vecMul_one] at h2
  have h3 : (x ^ 2 + J.det) • a = 0 := by
    rw [add_smul, ← h2, neg_smul, neg_add_cancel]
  exact blo_104.2 x ((smul_eq_zero.mp h3).resolve_right ha)

theorem prime_smul_image_eq_zero {M : Type*} [AddCommGroup M] (e : (Fin 2 → ZMod p) →+ M)
    (a : Fin 2 → ZMod p) : p • e a = 0 := by
  rw [← map_nsmul]
  have : p • a = 0 := by
    ext i
    simp
  rw [this, map_zero]

abbrev residue_vector_2 : Fin 2 → ZMod p := ![1, 0]

def special_linear_element_1 : SL(2, ZMod p) :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem unipotent_fixes_first_basis_vector :
    ((special_linear_element_1 : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ (residue_vector_2 : Fin 2 → ZMod p) = residue_vector_2 := by
  ext i
  fin_cases i <;> simp [special_linear_element_1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem unipotent_eigenvector_second_eq_zero [Fact p.Prime] (hp : 5 ≤ p) (w : Fin 2 → ZMod p) (s : ℤˣ)
    (h : ((special_linear_element_1 : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ w = (s : ℤ) • w) : w 1 = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [special_linear_element_1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using h0
  · have two : (2 : ZMod p) ≠ 0 := by
      intro h2
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this
      omega
    simp at h1
    have : (2 : ZMod p) * w 1 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left two

theorem eq_smul_basis_of_second_zero [NeZero p] (w : Fin 2 → ZMod p) (h : w 1 = 0) : w = (w 0).val • residue_vector_2 := by
  ext i
  fin_cases i <;> simp [h]

end exceptional_prime_excludes_full_sl_image

open exceptional_prime_excludes_full_sl_image in
theorem zilber_pink_weierstrass_height_bound : Corollaries_1.zilber_pink_conjecture_1.exceptional_prime_excludes_full_sl_image := by
  intro F _ _ W p hp five_le_prime_1 hN hB
  have := Fact.mk hp
  obtain ⟨e, J, ⟨he, h_loc_6344⟩, blo_104, hcomm⟩ := hN
  obtain ⟨e', ⟨lie_bracket_eq_zero_of_ne, h_arg_13435⟩, h_loc_15676⟩ := hB
  obtain ⟨σ, hσ⟩ := h_loc_15676 special_linear_element_1
  obtain ⟨s, hs⟩ := hcomm σ
  obtain ⟨a, ha⟩ := h_loc_6344 (e' residue_vector_2) (prime_smul_image_eq_zero (M := Corollaries_1.weierstrass_representation_space W) e' _)
  have hfix : Corollaries_1.galois_action_on_points W σ (e a) = e a := by
    rw [ha, hσ, unipotent_fixes_first_basis_vector]
  obtain ⟨w, hw⟩ := h_arg_13435 (e (a ᵥ* J)) (prime_smul_image_eq_zero (M := Corollaries_1.weierstrass_representation_space W) e _)
  have hQ := hs a a hfix
  rw [← hw, hσ, ← map_zsmul] at hQ
  have hw1 := unipotent_eigenvector_second_eq_zero five_le_prime_1 w s (lie_bracket_eq_zero_of_ne hQ)
  rw [eq_smul_basis_of_second_zero w hw1, map_nsmul, ← ha, ← map_nsmul] at hw
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    have := lie_bracket_eq_zero_of_ne (ha.symm.trans (map_zero e').symm)
    simpa using congrFun this 0
  apply vec_mul_ne_smul_of_nonsplit blo_104 ha0 (w 0)
  rw [← he hw, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

end Corollaries_1.zilber_pink_conjecture_1
