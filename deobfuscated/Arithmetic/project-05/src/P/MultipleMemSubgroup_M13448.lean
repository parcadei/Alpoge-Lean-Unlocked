module
public import P.NumberFieldEstimate_M11679
public import P.MultipleMemSubgroup_M02467

@[expose] public section

namespace IntegralModel

open NumberField IsDedekindDomain Module AbcStatement_1 Corollaries_1 Polynomial

def degree_dependent_bound (c : ℕ → ℕ) (d : ℕ) : ℕ := 28 * c d + 20

theorem dedekind_bound_mono_of_pointwise_le {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d : ℕ) :
    degree_dependent_bound c d ≤ degree_dependent_bound c' d := by
  unfold degree_dependent_bound
  have := h d
  omega

theorem computable_prime_bound_lift {c : ℕ → ℕ} (hc : Computable c) :
    Computable (degree_dependent_bound c) := by
  have h : Primrec fun n : ℕ => 28 * n + 20 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 28) Primrec.id) (Primrec.const 20)
  exact h.to_comp.comp hc

variable {F : Type} [Field F] [NumberField F]

private theorem multiple_mem_subgroup {v : HeightOneSpectrum (𝓞 F)} {a b e : F}
    (ha : v.valuation F a ≤ 1) (hb : v.valuation F b ≤ 1) (he : v.valuation F e = 1)
    (h : a ^ 2 - b ^ 2 = e) : v.valuation F (a - b) = 1 := by
  have h1 : v.valuation F (a - b) ≤ 1 := Valuation.map_sub_le _ ha hb
  have h2 : v.valuation F (a + b) ≤ 1 := Valuation.map_add_le _ ha hb
  have h3 : v.valuation F (a - b) * v.valuation F (a + b) = 1 := by
    rw [← map_mul, ← he, ← h]; congr 1; ring
  refine le_antisymm h1 ?_
  calc (1 : _) = v.valuation F (a - b) * v.valuation F (a + b) := h3.symm
    _ ≤ v.valuation F (a - b) * 1 := by gcongr
    _ = v.valuation F (a - b) := mul_one _

private theorem valuation_eq_one_off_support {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (wed_100 : v ∉ prime_support x) : v.valuation F x = 1 := by
  by_contra h
  exact wed_100 ((mem_valuation_support_iff hx).mpr h)

theorem prime_bound_lift_spec {c : ℕ → ℕ} (hc : prime_polynomial_growth_condition_2 c) :
    prime_polynomial_bound_spec (degree_dependent_bound c) := by
  classical
  intro d F _ _ hd S e₁ e₂ e₃ x α₁ α₂ α₃ _ _ _ h12 h13 h23 hα₁ hα₂ hα₃ hx₁ hx₂ hx₃
  simp only [degree_dependent_bound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  set c₀ : ℝ := (c d : ℝ) with h_arg_10403
  have hc₀ : 0 ≤ c₀ := Nat.cast_nonneg _
  have eva_108 : ∀ {a b e e' : F}, a ^ 2 = x - e → b ^ 2 = x - e' → e ≠ e' → a - b ≠ 0 := by
    intro a b e e' ha hb hee h
    apply hee
    have : a = b := sub_eq_zero.mp h
    have : x - e = x - e' := by rw [← ha, ← hb, this]
    linear_combination -this
  have hypersurface_presentation_fst_snd : α₁ - α₂ ≠ 0 := eva_108 hx₁ hx₂ h12
  have h_loc_2434 : α₁ - α₃ ≠ 0 := eva_108 hx₁ hx₃ h13
  have h_loc_10939 : α₂ - α₃ ≠ 0 := eva_108 hx₂ hx₃ h23
  have h_loc_9940 : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr h12
  have h_loc_20328 : e₁ - e₃ ≠ 0 := sub_ne_zero.mpr h13
  have h_loc_19026 : e₂ - e₃ ≠ 0 := sub_ne_zero.mpr h23
  set T := S ∪ prime_support (e₁ - e₂) ∪ prime_support (e₁ - e₃) ∪ prime_support (e₂ - e₃) with h_arg_14208
  have hunit : ∀ v ∉ T, v.valuation F (α₁ - α₂) = 1 ∧ v.valuation F (α₁ - α₃) = 1 ∧
      v.valuation F (α₂ - α₃) = 1 := by
    intro v wed_100
    simp only [h_arg_14208, Finset.mem_union, not_or] at wed_100
    obtain ⟨⟨⟨h_mem_1658, h_loc_13680⟩, h_loc_20928⟩, h_loc_9600⟩ := wed_100
    refine ⟨?_, ?_, ?_⟩
    · refine multiple_mem_subgroup (hα₁ v h_mem_1658) (hα₂ v h_mem_1658)
        (e := -(e₁ - e₂)) ?_ (by rw [hx₁, hx₂]; ring)
      rw [Valuation.map_neg, valuation_eq_one_off_support h_loc_9940 h_loc_13680]
    · refine multiple_mem_subgroup (hα₁ v h_mem_1658) (hα₃ v h_mem_1658)
        (e := -(e₁ - e₃)) ?_ (by rw [hx₁, hx₃]; ring)
      rw [Valuation.map_neg, valuation_eq_one_off_support h_loc_20328 h_loc_20928]
    · refine multiple_mem_subgroup (hα₂ v h_mem_1658) (hα₃ v h_mem_1658)
        (e := -(e₂ - e₃)) ?_ (by rw [hx₂, hx₃]; ring)
      rw [Valuation.map_neg, valuation_eq_one_off_support h_loc_19026 h_loc_9600]
  have sublattice_degree_inequalities : (α₁ - α₂) * (α₁ + α₂) = e₂ - e₁ := by linear_combination hx₁ - hx₂
  have modular_matrix_family : (α₁ - α₃) * (α₁ + α₃) = e₃ - e₁ := by linear_combination hx₁ - hx₃
  set u := (α₁ - α₂) / (α₁ - α₃) with h_arg_6372
  set w := (α₂ - α₃) / (α₁ - α₃) with h_arg_482
  have hu : integral_outside_places T u := by
    refine ⟨div_ne_zero hypersurface_presentation_fst_snd h_loc_2434, fun v wed_100 => ?_⟩
    obtain ⟨h1, h2, -⟩ := hunit v wed_100
    rw [h_arg_6372, map_div₀, h1, h2, div_one]
  have hw : integral_outside_places T w := by
    refine ⟨div_ne_zero h_loc_10939 h_loc_2434, fun v wed_100 => ?_⟩
    obtain ⟨-, h2, h3⟩ := hunit v wed_100
    rw [h_arg_482, map_div₀, h3, h2, div_one]
  have huw : 1 * u + 1 * w = 1 := by
    rw [h_arg_6372, h_arg_482, one_mul, one_mul, ← add_div, div_eq_one_iff_eq h_loc_2434]; ring
  have h_loc_6432 := hc d F hd T 1 1 u w one_ne_zero one_ne_zero hu hw huw
  simp only [height_singleton_le, add_zero] at h_loc_6432
  have hw' : 1 - u = w := by linear_combination -huw
  have hu0 : u ≠ 0 := hu.1
  have hw0 : w ≠ 0 := hw.1
  have tangent_size_one_of_height_axioms : (e₂ - e₁) / u = (α₁ + α₂) * (α₁ - α₃) := by
    rw [← sublattice_degree_inequalities, h_arg_6372]; field_simp
  have hlo_166 : (α₁ - α₃) ^ 2 * w = (α₁ - α₃) * (α₂ - α₃) := by
    rw [h_arg_482]; field_simp
  have h_loc_16250 : (α₁ - α₃) ^ 2 = ((e₂ - e₁) / u - (e₃ - e₁)) / (1 - u) := by
    rw [hw', eq_div_iff hw0, hlo_166, tangent_size_one_of_height_axioms, ← modular_matrix_family]; ring
  have h_loc_6856 : α₁ = ((α₁ - α₃) + (e₃ - e₁) / (α₁ - α₃)) / 2 := by
    rw [← modular_matrix_family]; field_simp; ring
  have h_analytic_1 : x = α₁ ^ 2 + e₁ := by linear_combination -hx₁
  set t := α₁ - α₃ with h_arg_6956
  have L2 : ht (2 : F) = Real.log 2 := by
    have := height_int_cast_1 (F := F) 2
    simp only [Int.cast_ofNat] at this
    rw [this]; norm_num
  have h_lt_325 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have coefficient_norm_4 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h21 := height_sub_le_1 e₂ e₁
  have h31 := height_sub_le_1 e₃ e₁
  have hq : ht ((e₂ - e₁) / u - (e₃ - e₁)) ≤ ht (e₂ - e₁) + ht u + ht (e₃ - e₁) + Real.log 2 :=
    (height_sub_le_1 _ _).trans (by linarith [height_div_le_2 (e₂ - e₁) u])
  have h_loc_20071 : ht (1 - u) ≤ ht u + Real.log 2 := by
    have := height_sub_le_1 (1 : F) u; rw [height_singleton_le] at this; linarith
  have polynomial_criterion_of_level_bounds : 2 * ht t ≤ ht (e₂ - e₁) + ht (e₃ - e₁) + 2 * ht u + 2 * Real.log 2 := by
    have h := ht_pow t 2
    rw [h_loc_16250] at h
    have := height_div_le_2 ((e₂ - e₁) / u - (e₃ - e₁)) (1 - u)
    push_cast at h
    linarith
  have hα : ht α₁ ≤ 2 * ht t + ht (e₃ - e₁) + 2 * Real.log 2 := by
    rw [h_loc_6856]
    have a1 := height_div_le_2 (t + (e₃ - e₁) / t) 2
    have a2 := ht_add_le t ((e₃ - e₁) / t)
    have a3 := height_div_le_2 (e₃ - e₁) t
    linarith
  have h_le_8727 : ht x ≤ 2 * ht α₁ + ht e₁ + Real.log 2 := by
    rw [h_analytic_1]
    have evr_100 := ht_add_le (α₁ ^ 2) e₁
    have blm_100 := ht_pow α₁ 2
    push_cast at blm_100
    linarith
  have hT : finite_prime_weight T ≤ finite_prime_weight S + 2 * ht (e₁ - e₂) + 2 * ht (e₁ - e₃) +
      2 * ht (e₂ - e₃) := by
    have shifted_commutator_sandwich_eq_zero := ideal_bound_union_le (S ∪ prime_support (e₁ - e₂) ∪ prime_support (e₁ - e₃))
      (prime_support (e₂ - e₃))
    have mul_106 := ideal_bound_union_le (S ∪ prime_support (e₁ - e₂)) (prime_support (e₁ - e₃))
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := ideal_bound_union_le S (prime_support (e₁ - e₂))
    have p1 := ideal_height_le_twice_height (e₁ - e₂)
    have p2 := ideal_height_le_twice_height (e₁ - e₃)
    have projection_eq_of_bracket_eq_zero := ideal_height_le_twice_height (e₂ - e₃)
    rw [h_arg_14208]
    linarith
  have h_loc_17291 := height_sub_le_1 e₁ e₂
  have h_loc_6680 := height_sub_le_1 e₁ e₃
  have h_loc_18508 := height_sub_le_1 e₂ e₃
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have n1 := ht_nonneg_of_number_field e₁
  have power_growth_estimate_of_le_pow := ht_nonneg_of_number_field e₂
  have polynomial_bound_by_sixth_power := ht_nonneg_of_number_field e₃
  have scale_cutoff_1 := finite_place_sum_nonneg S
  set X := 1 + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + finite_prime_weight S with hX
  have adj_101 : 0 ≤ 1 + Real.log |(discr F : ℝ)| + finite_prime_weight T :=
    by linarith [finite_place_sum_nonneg T]
  have h_le_169 : 1 + Real.log |(discr F : ℝ)| + finite_prime_weight T ≤ 7 * X := by linarith
  have hu_le : ht u ≤ c₀ * (7 * X) := h_loc_6432.trans (mul_le_mul_of_nonneg_left h_le_169 hc₀)
  have hX1 : 1 ≤ X := by linarith
  nlinarith

end IntegralModel
