module
public import P.ModularResidueValue_M31420

@[expose] public section

noncomputable section

namespace Corollaries_1

open Matrix
open scoped MatrixGroups

namespace local_number_field_valuation_condition

variable {p : ℕ} [Fact p.Prime]

def standard_additive_character (p : ℕ) [Fact p.Prime] : AddChar (ZMod p) ℂ :=
  (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹

theorem prime_character_eq_residue_character (t : ZMod p) : standard_additive_character p t = residue_character_1 t := by
  simp [standard_additive_character, residue_character_1, AddChar.mulShift_apply]

theorem residue_character_add (u v : ZMod p) : residue_character_1 (u + v) = residue_character_1 u * residue_character_1 v := by
  simp only [← prime_character_eq_residue_character, AddChar.map_add_eq_mul]

theorem forty_eight_ne_zero_mod_prime (hp : 5 ≤ p) : (48 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 48 := (ZMod.natCast_eq_zero_iff 48 p).1 (by exact_mod_cast h)
  have hle : p ≤ 48 := Nat.le_of_dvd (by norm_num) hd
  have hpr := (Fact.out : p.Prime)
  interval_cases p <;> simp_all (config := {decide := true})

theorem two_ne_zero_mod_large_prime_1 (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  apply forty_eight_ne_zero_mod_prime hp
  have : (48 : ZMod p) = 2 * 24 := by norm_num
  rw [this, h, zero_mul]

theorem zmod_char_ne_two (hp : 5 ≤ p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

theorem residue_character_primitive (hp : 5 ≤ p) : (standard_additive_character p).IsPrimitive := by
  intro a ha
  rw [standard_additive_character, AddChar.mulShift_mulShift]
  exact ZMod.isPrimitive_stdAddChar p (mul_ne_zero (inv_ne_zero (forty_eight_ne_zero_mod_prime hp)) ha)

def quadratic_character (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem quadratic_character_eq_cast (a : ZMod p) : quadratic_character p a = (quadraticChar (ZMod p) a : ℂ) := by
  simp [quadratic_character, MulChar.ringHomComp_apply]

theorem quadratic_character_is_quadratic : (quadratic_character p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

theorem quadratic_character_ne_one (hp : 5 ≤ p) : quadratic_character p ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (zmod_char_ne_two hp)
  intro h
  have := congrArg (fun χ : MulChar (ZMod p) ℂ => χ a) h
  simp [quadratic_character_eq_cast, ha, MulChar.one_apply a.isUnit] at this
  norm_num at this

theorem quadratic_character_mul_self {a : ZMod p} (ha : a ≠ 0) : quadratic_character p a * quadratic_character p a = 1 := by
  rw [quadratic_character_eq_cast, ← Int.cast_mul, ← sq, quadraticChar_sq_one ha, Int.cast_one]

theorem quadratic_character_inv {a : ZMod p} (ha : a ≠ 0) : quadratic_character p a⁻¹ = quadratic_character p a := by
  have h1 : quadratic_character p a * quadratic_character p a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  calc quadratic_character p a⁻¹ = quadratic_character p a * quadratic_character p a * quadratic_character p a⁻¹ := by
        rw [quadratic_character_mul_self ha, one_mul]
    _ = quadratic_character p a := by rw [mul_assoc, h1, mul_one]

def pow_dvd_of_mem_sup_span (p : ℕ) [Fact p.Prime] : ℂ := gaussSum (quadratic_character p) (standard_additive_character p)

theorem gauss_sum_square (hp : 5 ≤ p) : pow_dvd_of_mem_sup_span p ^ 2 = quadratic_character p (-1) * p := by
  have h := gaussSum_sq (quadratic_character_ne_one hp) quadratic_character_is_quadratic (residue_character_primitive hp)
  rw [ZMod.card] at h
  exact h

theorem gauss_sum_ne_zero (hp : 5 ≤ p) : pow_dvd_of_mem_sup_span p ≠ 0 := by
  intro h
  have h2 := gauss_sum_square hp
  rw [h, zero_pow two_ne_zero] at h2
  have hm1 : quadratic_character p (-1) ≠ 0 := by
    intro h0
    have := quadratic_character_mul_self (p := p) (neg_ne_zero.mpr one_ne_zero)
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact mul_ne_zero hm1 hp0 h2.symm

theorem sum_residue_character_mul (hp : 5 ≤ p) (β : ZMod p) :
    ∑ z : ZMod p, residue_character_1 (z * β) = if β = 0 then (p : ℂ) else 0 := by
  simp_rw [← prime_character_eq_residue_character]
  rw [AddChar.sum_mulShift β (residue_character_primitive hp), ZMod.card]
  split_ifs <;> simp

theorem sum_squares_eq_character_weighted_sum (hp : 5 ≤ p) (f : ZMod p → ℂ) :
    ∑ z : ZMod p, f (z ^ 2) = ∑ t : ZMod p, (quadratic_character p t + 1) * f t := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun z : ZMod p => z ^ 2)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hc := quadraticChar_card_sqrts (zmod_char_ne_two hp) t
  rw [Finset.sum_congr rfl (g := fun _ => f t) (fun z hz => by rw [(Finset.mem_filter.1 hz).2]),
    Finset.sum_const, nsmul_eq_mul, quadratic_character_eq_cast]
  congr 1
  have : ((Finset.univ.filter fun z : ZMod p => z ^ 2 = t).card : ℤ) = quadraticChar (ZMod p) t + 1 := by
    rw [← hc, Set.toFinset_ofPred]
  exact_mod_cast this

theorem quadratic_gauss_sum_twist (hp : 5 ≤ p) {α : ZMod p} (hα : α ≠ 0) :
    ∑ z : ZMod p, residue_character_1 (α * z ^ 2) = quadratic_character p α * pow_dvd_of_mem_sup_span p := by
  rw [sum_squares_eq_character_weighted_sum hp (fun t => residue_character_1 (α * t))]
  simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
  have h0 : ∑ t : ZMod p, residue_character_1 (α * t) = 0 := by
    simp_rw [mul_comm α]
    rw [sum_residue_character_mul hp, ite_eq_right_iff.2 fun h => absurd h hα]
  have h1 : ∑ t : ZMod p, quadratic_character p t * residue_character_1 (α * t) =
      gaussSum (quadratic_character p) ((standard_additive_character p).mulShift (Units.mk0 α hα)) := by
    simp [gaussSum, AddChar.mulShift_apply, prime_character_eq_residue_character]
  rw [h0, add_zero, h1, gaussSum_mulShift_eq, quadratic_character_is_quadratic.inv, pow_dvd_of_mem_sup_span]
  rfl

theorem quadratic_phase_sum_eq_gauss_sum (hp : 5 ≤ p) : ∑ z : ZMod p, residue_character_1 (z ^ 2) = pow_dvd_of_mem_sup_span p := by
  simpa using quadratic_gauss_sum_twist hp (α := 1) one_ne_zero

theorem star_gauss_sum (hp : 5 ≤ p) : star (pow_dvd_of_mem_sup_span p) = quadratic_character p (-1) * pow_dvd_of_mem_sup_span p := by
  rw [← quadratic_gauss_sum_twist hp (neg_ne_zero.mpr one_ne_zero), ← quadratic_phase_sum_eq_gauss_sum hp, star_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← prime_character_eq_residue_character, ← prime_character_eq_residue_character, neg_one_mul, AddChar.map_neg_eq_conj]
  rfl


theorem mul_apply' (s g : SL(2, ZMod p)) (i j : Fin 2) : (s * g) i j = s i 0 * g 0 j + s i 1 * g 1 j := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem derivation_cross_mul_of_cyclic (g : SL(2, ZMod p)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.2
  rwa [Matrix.det_fin_two] at this

theorem inv_gauss_sum_sq_mul_prime (hp : 5 ≤ p) : (pow_dvd_of_mem_sup_span p)⁻¹ ^ 2 * p = quadratic_character p (-1) := by
  have hm := quadratic_character_mul_self (p := p) (neg_ne_zero.mpr one_ne_zero)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [inv_pow, gauss_sum_square hp, mul_inv, mul_assoc, inv_mul_cancel₀ hp0, mul_one]
  calc (quadratic_character p (-1))⁻¹ = (quadratic_character p (-1))⁻¹ * (quadratic_character p (-1) * quadratic_character p (-1)) := by
        rw [hm, mul_one]
    _ = quadratic_character p (-1) := by
        rw [← mul_assoc, inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one hm), one_mul]

def modular_representation_matrix (g : SL(2, ZMod p)) : Matrix (ZMod p) (ZMod p) ℂ := Matrix.of fun x y =>
  if g 1 0 = 0 then
    (if y = g 0 0 * x then quadratic_character p (g 0 0) * residue_character_1 (g 0 0 * g 0 1 * x ^ 2) else 0)
  else (pow_dvd_of_mem_sup_span p)⁻¹ * quadratic_character p (g 1 0) * residue_character_1 ((g 0 0 * x ^ 2 - 2 * x * y + g 1 1 * y ^ 2) / g 1 0)

theorem triangular_action_entry_1 {g : SL(2, ZMod p)} (hg : g 1 0 = 0) (x y : ZMod p) :
    modular_representation_matrix g x y =
      if y = g 0 0 * x then quadratic_character p (g 0 0) * residue_character_1 (g 0 0 * g 0 1 * x ^ 2) else 0 := by
  simp [modular_representation_matrix, hg]

theorem residue_kernel_of_lower_left_ne_zero {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) (x y : ZMod p) :
    modular_representation_matrix g x y = (pow_dvd_of_mem_sup_span p)⁻¹ * quadratic_character p (g 1 0) *
      residue_character_1 ((g 0 0 * x ^ 2 - 2 * x * y + g 1 1 * y ^ 2) / g 1 0) := by
  simp [modular_representation_matrix, hg]

theorem weil_upper_triangular_mul_apply {s : SL(2, ZMod p)} (hs : s 1 0 = 0) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (x y : ZMod p) : (modular_representation_matrix s * K) x y =
      quadratic_character p (s 0 0) * residue_character_1 (s 0 0 * s 0 1 * x ^ 2) * K (s 0 0 * x) y := by
  simp [Matrix.mul_apply, triangular_action_entry_1 hs, ite_mul, zero_mul, Finset.sum_ite_eq']

theorem residue_representation_mul {s : SL(2, ZMod p)} (hs : s 1 0 = 0) (g : SL(2, ZMod p)) :
    modular_representation_matrix (s * g) = modular_representation_matrix s * modular_representation_matrix g := by
  have hds := derivation_cross_mul_of_cyclic s
  rw [hs, mul_zero, sub_zero] at hds
  have ha : s 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hds
  have hd : s 1 1 = (s 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hds
  have symplectic_entry_eq_dot_product : (s * g) 0 0 = s 0 0 * g 0 0 + s 0 1 * g 1 0 := mul_apply' s g 0 0
  have h_loc_17818 : (s * g) 0 1 = s 0 0 * g 0 1 + s 0 1 * g 1 1 := mul_apply' s g 0 1
  have frame_sub_ne_zero : (s * g) 1 0 = (s 0 0)⁻¹ * g 1 0 := by rw [mul_apply', hs, hd, zero_mul, zero_add]
  have h_loc_8636 : (s * g) 1 1 = (s 0 0)⁻¹ * g 1 1 := by rw [mul_apply', hs, hd, zero_mul, zero_add]
  ext x y
  rw [weil_upper_triangular_mul_apply hs]
  by_cases hg : g 1 0 = 0
  · have con_105 := derivation_cross_mul_of_cyclic g
    rw [hg, mul_zero, sub_zero] at con_105
    have hsg : (s * g) 1 0 = 0 := by rw [frame_sub_ne_zero, hg, mul_zero]
    rw [triangular_action_entry_1 hsg, triangular_action_entry_1 hg, symplectic_entry_eq_dot_product, h_loc_17818, hg, mul_zero, add_zero]
    by_cases hy : y = s 0 0 * g 0 0 * x
    · have hy' : y = g 0 0 * (s 0 0 * x) := by rw [hy]; ring
      rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true hy'), map_mul]
      have : residue_character_1 (s 0 0 * g 0 0 * (s 0 0 *  g 0 1 + s 0 1 * g 1 1) * x ^ 2) =
          residue_character_1 (s 0 0 * s 0 1 * x ^ 2) * residue_character_1 (g 0 0 * g 0 1 * (s 0 0 * x) ^ 2) := by
        rw [← residue_character_add]
        congr 1
        linear_combination s 0 0 * s 0 1 * x ^ 2 * con_105
      rw [this]
      ring
    · have hy' : ¬ y = g 0 0 * (s 0 0 * x) := fun h => hy (by rw [h]; ring)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hy), ite_eq_right_of_eq_false _ _ (eq_false hy'), mul_zero]
  · have eva_108 : (s * g) 1 0 ≠ 0 := by rw [frame_sub_ne_zero]; exact mul_ne_zero (inv_ne_zero ha) hg
    rw [residue_kernel_of_lower_left_ne_zero eva_108, residue_kernel_of_lower_left_ne_zero          hg, symplectic_entry_eq_dot_product, frame_sub_ne_zero, h_loc_8636, map_mul, quadratic_character_inv ha]
    have : residue_character_1 (((s 0 0 * g 0 0 +     s 0 1 * g 1 0) * x ^ 2 - 2 * x * y + (s 0 0)⁻¹ * g 1 1 * y ^ 2) /
        ((s 0 0)⁻¹ * g 1 0)) = residue_character_1    (s 0 0 * s 0 1 * x ^ 2) *
          residue_character_1 ((g 0 0 * (s 0 0 *      x) ^ 2 - 2 * (s 0 0 * x) * y + g 1 1 * y ^ 2) / g 1 0) := by
      rw [← residue_character_add]
      congr 1
      field_simp
      ring
    rw [this]
    ring

def special_linear_generator_1 (p : ℕ) [Fact p.Prime] : SL(2, ZMod p) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

theorem weyl_element_entries : (special_linear_generator_1 p) 0 0 = 0 ∧ (special_linear_generator_1 p) 0 1 = -1 ∧ (special_linear_generator_1 p) 1 0 = 1 ∧
    (special_linear_generator_1 p) 1 1 = 0 := by
  simp [special_linear_generator_1]

theorem weil_weyl_mul (hp : 5 ≤ p) (g : SL(2, ZMod p)) :
    modular_representation_matrix (special_linear_generator_1 p * g) = modular_representation_matrix (special_linear_generator_1 p) * modular_representation_matrix g := by
  obtain ⟨h_arg_9847, h_loc_2786, h_loc_22824, h_arg_8618⟩ := weyl_element_entries (p := p)
  have hw : ∀ x z : ZMod p, modular_representation_matrix (special_linear_generator_1 p) x z = (pow_dvd_of_mem_sup_span p)⁻¹ * residue_character_1 (-2 * x * z) := by
    intro x z
    rw [residue_kernel_of_lower_left_ne_zero (by rw [h_loc_22824]; exact one_ne_zero), h_arg_9847, h_loc_22824, h_arg_8618, map_one, mul_one]
    congr 2
    ring
  have symplectic_entry_eq_dot_product : (special_linear_generator_1 p * g) 0 0 = - g 1 0 := by rw [mul_apply', h_arg_9847, h_loc_2786]; ring
  have h_loc_17818 : (special_linear_generator_1 p * g) 0 1 = - g 1 1 := by rw [mul_apply', h_arg_9847, h_loc_2786]; ring
  have frame_sub_ne_zero : (special_linear_generator_1 p * g) 1 0 = g 0 0 := by rw [mul_apply', h_loc_22824, h_arg_8618]; ring
  have h_loc_8636 : (special_linear_generator_1 p * g) 1 1 = g 0 1 := by rw [mul_apply', h_loc_22824, h_arg_8618]; ring
  have hG := gauss_sum_ne_zero hp
  have con_105 := derivation_cross_mul_of_cyclic g
  ext x y
  simp only [Matrix.mul_apply, hw]
  by_cases hc : g 1 0 = 0
  ·
    rw [hc, mul_zero, sub_zero] at con_105
    have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one con_105
    rw [residue_kernel_of_lower_left_ne_zero (by rw [frame_sub_ne_zero]; exact ha), symplectic_entry_eq_dot_product, frame_sub_ne_zero, h_loc_8636]
    simp only [triangular_action_entry_1 hc, mul_ite, mul_zero]
    have hz : ∀ z : ZMod p, (y = g 0 0 * z) ↔ (z = (g 0 0)⁻¹ * y) := by
      intro z
      constructor
      · intro h; rw [h, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      · intro h; rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    simp only [hz, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hc, neg_zero, zero_mul, zero_sub]
    have : residue_character_1 ((-(2 * x * y) + g 0 1 * y ^ 2) / g 0 0) =
        residue_character_1 (-2 * x * ((g 0 0)⁻¹ * y)) * residue_character_1 (g 0 0 * g 0 1 * ((g 0 0)⁻¹ * y) ^ 2) := by
      rw [← residue_character_add]
      congr 1
      field_simp
    rw [this]
    ring
  · by_cases ha : g 0 0 = 0
    ·
      rw [triangular_action_entry_1 (by rw [frame_sub_ne_zero]; exact ha), symplectic_entry_eq_dot_product, h_loc_17818]
      simp only [residue_kernel_of_lower_left_ne_zero hc]
      have key : ∀ z : ZMod p, (pow_dvd_of_mem_sup_span p)⁻¹ * residue_character_1 (-2 * x * z) * ((pow_dvd_of_mem_sup_span p)⁻¹ * quadratic_character p (g 1 0) *
          residue_character_1 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0)) =
          (pow_dvd_of_mem_sup_span p)⁻¹ ^ 2 * quadratic_character p (g 1 0) * residue_character_1 (g 1 1 * y ^ 2 / g 1 0) *
            residue_character_1 (z * (-2 * x - 2 * y / g 1 0)) := by
        intro z
        have : residue_character_1 (-2 * x * z) * residue_character_1 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0) =
            residue_character_1 (g 1 1 * y ^ 2 / g 1 0) * residue_character_1 (z * (-2 * x - 2 * y / g 1 0)) := by
          rw [← residue_character_add, ← residue_character_add]
          congr 1
          rw [ha]
          field_simp
          ring
        linear_combination (pow_dvd_of_mem_sup_span p)⁻¹ ^ 2 * quadratic_character p (g 1 0) * this
      simp only [key]
      rw [← Finset.mul_sum, sum_residue_character_mul hp]
      have h2 := two_ne_zero_mod_large_prime_1 hp
      have h_exists_120 : (-2 * x - 2 * y / g 1 0 = 0) ↔ (y = -g 1 0 * x) := by
        have hr : -2 * x - 2 * y / g 1 0 = -(2 * (g 1 0 * x + y)) / g 1 0 := by
          field_simp
          ring
        rw [hr, neg_div, neg_eq_zero, div_eq_zero_iff, or_iff_left hc, mul_eq_zero, or_iff_right h2]
        constructor
        · intro h; linear_combination h
        · intro h; linear_combination h
      by_cases hy : y = -g 1 0 * x
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true (h_exists_120.2 hy)), hy]
        have hχ : quadratic_character p (-g 1 0) = quadratic_character p (-1) * quadratic_character p (g 1 0) := by
          rw [← map_mul, neg_one_mul]
        have hψ : g 1 1 * (-g 1 0 * x) ^ 2 / g 1 0 = -g 1 0 * -g 1 1 * x ^ 2 := by
          field_simp
        rw [hχ, hψ, ← inv_gauss_sum_sq_mul_prime hp]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hy), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hy (h_exists_120.1 h))),
          mul_zero]
    ·
      rw [residue_kernel_of_lower_left_ne_zero (by rw [frame_sub_ne_zero]; exact ha), symplectic_entry_eq_dot_product, frame_sub_ne_zero, h_loc_8636]
      simp only [residue_kernel_of_lower_left_ne_zero hc]
      have hb : g 0 1 = (g 0 0 * g 1 1 - 1) / g 1 0 := by
        rw [eq_div_iff hc]
        linear_combination -con_105
      have key : ∀ z : ZMod p, (pow_dvd_of_mem_sup_span p)⁻¹ * residue_character_1 (-2 * x * z) * ((pow_dvd_of_mem_sup_span p)⁻¹ * quadratic_character p (g 1 0) *
          residue_character_1 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0)) =
          (pow_dvd_of_mem_sup_span p)⁻¹ ^ 2 * quadratic_character p (g 1 0) *
            residue_character_1 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
            residue_character_1 (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) := by
        intro z
        have : residue_character_1 (-2 * x * z) * residue_character_1 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0) =
            residue_character_1 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
              residue_character_1 (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) := by
          rw [← residue_character_add, ← residue_character_add]
          congr 1
          rw [hb]
          field_simp
          ring
        linear_combination (pow_dvd_of_mem_sup_span p)⁻¹ ^ 2 * quadratic_character p (g 1 0) * this
      simp only [key]
      rw [← Finset.mul_sum]
      have hshift : ∑ z : ZMod p, residue_character_1 (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) =
          ∑ z : ZMod p, residue_character_1 (g 0 0 / g 1 0 * z ^ 2) :=
        Fintype.sum_equiv (Equiv.subRight ((g 1 0 * x + y) / g 0 0)) _ _ (fun z => rfl)
      have hχ : quadratic_character p (g 0 0 / g 1 0) = quadratic_character p (g 0 0) * quadratic_character p (g 1 0) := by
        rw [div_eq_mul_inv, map_mul, quadratic_character_inv hc]
      rw [hshift, quadratic_gauss_sum_twist hp (div_ne_zero ha hc), hχ]
      have hcc := quadratic_character_mul_self hc
      calc (pow_dvd_of_mem_sup_span p)⁻¹ * quadratic_character p (g 0 0) *
            residue_character_1 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0)
          = (pow_dvd_of_mem_sup_span p)⁻¹ * quadratic_character p (g 0 0) *
            residue_character_1 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
              ((quadratic_character p (g 1 0) * quadratic_character p (g 1 0)) * ((pow_dvd_of_mem_sup_span p)⁻¹ * pow_dvd_of_mem_sup_span p)) := by
            rw [hcc, inv_mul_cancel₀ hG, mul_one, mul_one]
        _ = _ := by ring

def special_linear_matrix (t b : ZMod p) (ht : t ≠ 0) : SL(2, ZMod p) :=
  ⟨!![t, b; 0, t⁻¹], by simp [Matrix.det_fin_two, ht]⟩

theorem exists_upper_triangular_factor {g : SL(2, ZMod p)} (hc : g 1 0 ≠ 0) :
    ∃ u v : SL(2, ZMod p), u 1 0 = 0 ∧ v 1 0 = 0 ∧ g = u * (special_linear_generator_1 p * v) := by
  refine ⟨special_linear_matrix 1 (g 0 0 / g 1 0) one_ne_zero, special_linear_matrix (g 1 0) (g 1 1) hc, by simp [special_linear_matrix],
    by simp [special_linear_matrix], ?_⟩
  have con_105 := derivation_cross_mul_of_cyclic g
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [mul_apply'] <;> simp [special_linear_matrix, special_linear_generator_1]
  · field_simp
  · field_simp
    linear_combination -con_105

theorem weil_matrix_mul (hp : 5 ≤ p) (g h : SL(2, ZMod p)) :
    modular_representation_matrix (g * h) = modular_representation_matrix g * modular_representation_matrix h := by
  by_cases hc : g 1 0 = 0
  · exact residue_representation_mul hc h
  · obtain ⟨u, v, hu, wed_100, rfl⟩ := exists_upper_triangular_factor hc
    simp only [mul_assoc, residue_representation_mul hu, residue_representation_mul wed_100, weil_weyl_mul hp]

theorem residue_character_zero : residue_character_1 (0 : ZMod p) = 1 := by
  rw [← prime_character_eq_residue_character, AddChar.map_zero_eq_one]

theorem weil_matrix_one : modular_representation_matrix (1 : SL(2, ZMod p)) = 1 := by
  have h : (1 : SL(2, ZMod p)) 1 0 = 0 := by simp
  ext x y
  rw [triangular_action_entry_1 h]
  simp [Matrix.one_apply, eq_comm, residue_character_zero]

theorem special_linear_inv_entries (g : SL(2, ZMod p)) : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧
    g⁻¹ 1 1 = g 0 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem star_quadratic_character (a : ZMod p) : star (quadratic_character p a) = quadratic_character p a := by
  rw [quadratic_character_eq_cast]
  simp

theorem star_residue_character (t : ZMod p) : star (residue_character_1 t) = residue_character_1 (-t) := by
  rw [← prime_character_eq_residue_character, ← prime_character_eq_residue_character, AddChar.map_neg_eq_conj]
  rfl

theorem star_inv_gauss_sum (hp : 5 ≤ p) : star (pow_dvd_of_mem_sup_span p)⁻¹ = quadratic_character p (-1) * (pow_dvd_of_mem_sup_span p)⁻¹ := by
  have hm := quadratic_character_mul_self (p := p) (neg_ne_zero.mpr one_ne_zero)
  rw [star_inv₀, star_gauss_sum hp, mul_inv]
  congr 1
  exact inv_eq_of_mul_eq_one_right hm

theorem weil_conj_transpose_eq_inv_action (hp : 5 ≤ p) (g : SL(2, ZMod p)) : (modular_representation_matrix g)ᴴ = modular_representation_matrix g⁻¹ := by
  obtain ⟨h_arg_7485, h_loc_18379, gamma_le_two_pow, error_lt_two_pow⟩ := special_linear_inv_entries g
  have con_105 := derivation_cross_mul_of_cyclic g
  ext x y
  rw [Matrix.conjTranspose_apply]
  by_cases hc : g 1 0 = 0
  · have hci : g⁻¹ 1 0 = 0 := by rw [gamma_le_two_pow, hc, neg_zero]
    rw [hc, mul_zero, sub_zero] at con_105
    have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one con_105
    have hd : g 1 1 = (g 0 0)⁻¹ := eq_inv_of_mul_eq_one_right con_105
    rw [triangular_action_entry_1 hc, triangular_action_entry_1       hci, h_arg_7485, h_loc_18379, hd, quadratic_character_inv ha]
    by_cases hx : x = g 0 0 * y
    · have hy : y = (g 0 0)⁻¹ * x := by rw [hx, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hx), ite_eq_left_of_eq_true _ _ (eq_true hy), star_mul',
        star_quadratic_character, star_residue_character,                hx]
      congr 2
      field_simp
    · have hy : ¬ y = (g 0 0)⁻¹ * x := fun h => hx (by rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul])
      rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false hy), star_zero]
  · have hci : g⁻¹ 1 0 ≠ 0 := by rw [gamma_le_two_pow]; exact neg_ne_zero.mpr hc
    rw [residue_kernel_of_lower_left_ne_zero hc, residue_kernel_of_lower_left_ne_zero       hci, h_arg_7485, gamma_le_two_pow, error_lt_two_pow, star_mul', star_mul', star_inv_gauss_sum hp,
      star_quadratic_character, star_residue_character]
    have hχ : quadratic_character p (-g 1     0) = quadratic_character p (-1) * quadratic_character p (g 1 0) := by
      rw [← map_mul, neg_one_mul]
    rw [hχ]
    have : -((g 0 0 * y ^ 2 - 2 * y * x + g 1 1 * x ^ 2) / g 1 0) =
        (g 1 1 * x ^ 2 - 2 * x * y + g 0 0 * y ^ 2) / -g 1 0 := by
      rw [div_neg, neg_inj]
      ring
    rw [this]
    ring

theorem weil_mul_conj_transpose (hp : 5 ≤ p) (g : SL(2, ZMod p)) :
    modular_representation_matrix g * (modular_representation_matrix g)ᴴ = 1 := by
  rw [weil_conj_transpose_eq_inv_action hp, ← weil_matrix_mul hp, mul_inv_cancel, weil_matrix_one]

theorem residue_character_mem (t : ZMod p) : residue_character_1 t ∈ prime_complex_subring p := by
  have h : ∀ u : ZMod p, (ZMod.stdAddChar u : ℂ) = ZMod.stdAddChar (1 : ZMod p) ^ u.val := by
    intro u
    have e : ((u.val : ℕ) : ZMod p) = u.val • (1 : ZMod p) := (nsmul_one _).symm
    conv_lhs => rw [← ZMod.natCast_zmod_val u, e]
    exact AddChar.map_nsmul_eq_pow _ _ _
  unfold residue_character_1 prime_complex_subring
  rw [h ((48 : ZMod p)⁻¹ * t)]
  exact pow_mem (Subring.subset_closure (Set.mem_singleton (ZMod.stdAddChar (1 : ZMod p) : ℂ))) _

theorem quadratic_character_mem_prime_subring (a : ZMod p) : quadratic_character p a ∈ prime_complex_subring p := by
  rw [quadratic_character_eq_cast]
  exact intCast_mem _ _

theorem gauss_sum_mem_cyclotomic_subring : pow_dvd_of_mem_sup_span p ∈ prime_complex_subring p := by
  refine Subring.sum_mem _ fun a _ => Subring.mul_mem _ (quadratic_character_mem_prime_subring a) ?_
  rw [prime_character_eq_residue_character]
  exact residue_character_mem a

theorem prime_sq_mul_inv_gauss_sum (hp : 5 ≤ p) : (p : ℂ) ^ 2 * (pow_dvd_of_mem_sup_span p)⁻¹ = p * quadratic_character p (-1) * pow_dvd_of_mem_sup_span p := by
  have differential_eq := gauss_sum_square hp
  have hm := quadratic_character_mul_self (p := p) (neg_ne_zero.mpr one_ne_zero)
  rw [mul_comm, inv_mul_eq_iff_eq_mul₀ (gauss_sum_ne_zero hp)]
  linear_combination (-(p : ℂ) * quadratic_character p (-1)) * differential_eq - (p : ℂ) ^ 2 * hm

theorem scaled_weil_entry_mem_cyclotomic_subring (hp : 5 ≤ p) (g : SL(2, ZMod p)) (x y : ZMod p) :
    (p : ℂ) ^ 2 * modular_representation_matrix g x y ∈ prime_complex_subring p := by
  have projection_intertwines_matrix : ((p : ℂ) ^ 2) ∈ prime_complex_subring p := Subring.pow_mem _ (natCast_mem _ p) _
  by_cases hc : g 1 0 = 0
  · rw [triangular_action_entry_1 hc]
    split_ifs
    · exact Subring.mul_mem _ projection_intertwines_matrix (Subring.mul_mem _ (quadratic_character_mem_prime_subring _) (residue_character_mem _))
    · rw [mul_zero]
      exact Subring.zero_mem _
  · rw [residue_kernel_of_lower_left_ne_zero hc, ← mul_assoc, ← mul_assoc, prime_sq_mul_inv_gauss_sum hp]
    refine Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _
      (natCast_mem _ p) (quadratic_character_mem_prime_subring _)) gauss_sum_mem_cyclotomic_subring) (quadratic_character_mem_prime_subring _)) (residue_character_mem _)

def weil_representation (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ where
  toFun := modular_representation_matrix
  map_one' := weil_matrix_one
  map_mul' := weil_matrix_mul hp

theorem weil_representation_condition (hp : 5 ≤ p) : representation_condition (weil_representation p hp) :=
  ⟨fun g => weil_mul_conj_transpose hp g, fun g x y => scaled_weil_entry_mem_cyclotomic_subring hp g x y,
    fun g hg => ⟨(pow_dvd_of_mem_sup_span p)⁻¹ * quadratic_character p (g 1 0), fun x y => residue_kernel_of_lower_left_ne_zero hg x y⟩,
    fun g hg => ⟨quadratic_character p (g 0 0), fun h => by rw [h, map_one], fun x y => triangular_action_entry_1 hg x y⟩⟩

end local_number_field_valuation_condition

theorem exists_weil_representation_of_prime_ge_five : local_number_field_valuation_condition := fun p _ hp => ⟨local_number_field_valuation_condition.weil_representation p hp, local_number_field_valuation_condition.weil_representation_condition hp⟩


end Corollaries_1
