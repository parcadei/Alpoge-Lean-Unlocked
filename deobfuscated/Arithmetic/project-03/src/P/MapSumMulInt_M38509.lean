module
public import P.RecursiveIndependenceBound_M48537

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

variable {A : ℕ → ℕ → ℕ → ℕ → ℕ}

theorem map_sum_mul_int {F : Type} [Field F] (σ : F →+* ℂ) {n : ℕ} (α : Fin n → F) (x : Fin n → ℤ) :
    σ (∑ i, α i * (x i : F)) = ∑ i, σ (α i) * (x i : ℂ) := by
  simp [map_sum, map_mul, map_intCast]

theorem independence_bound_one (hL : height_independence_condition) (hB : form_and_integer_vector_height_bounds) (d t : ℕ) : uniform_complex_degree_bound 1 d t d := by
  intro F _ _ hd σ α x eva_108
  have hsum : ∑ i, σ (α i) * (x i : ℂ) = σ (α 0) * (x 0 : ℂ) := Fin.sum_univ_one _
  rw [hsum] at eva_108 ⊢
  have hα : α 0 ≠ 0 := by intro h; apply eva_108; simp [h]
  have hx0 : x 0 ≠ 0 := by intro h; apply eva_108; simp [h]
  have hx : x ≠ 0 := fun h => hx0 (by simp [h])
  have hs1 : 1 ≤ integer_vector_height x := hB.2 1 x hx
  obtain ⟨_, h_le_594⟩ := hB.1 F 1 α
  have h_loc_24748 := hL F σ (α 0) hα
  rw [hd] at h_loc_24748
  have weierstrass_root_parameters : (![α 0] : Fin 1 → F) = α := by ext i; fin_cases i; rfl
  rw [weierstrass_root_parameters] at h_loc_24748
  have h_loc_21116 : (1 : ℝ) ≤ ‖((x 0 : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hx0
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have ten_101 : integer_vector_height x ^ (-(((1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by push_cast; linarith)
  have hD : 0 ≤ formHeight_1 α := (hB.1 F 1 α).1
  have hdm : (d : ℝ) * formHeight_1 α ≤ (d : ℝ) * field_tuple_height α :=
    mul_le_mul_of_nonneg_left (show formHeight_1 α ≤ field_tuple_height α by linarith) (Nat.cast_nonneg d)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-((d : ℝ) * field_tuple_height α)) ≤ Real.exp (-((d : ℝ) * formHeight_1 α)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [norm_mul]
  calc Real.exp (-((d : ℝ) * field_tuple_height α)) * integer_vector_height x ^ (-(((1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1)))
      ≤ Real.exp (-((d : ℝ) * field_tuple_height α)) * 1 := by gcongr
    _ ≤ Real.exp (-((d : ℝ) * formHeight_1 α)) := by rw [mul_one]; exact parabolic_lie_automorphism_exp_of_nilpotent_ad
    _ ≤ ‖σ (α 0)‖ := h_loc_24748
    _ ≤ ‖σ (α 0)‖ * ‖((x 0 : ℤ) : ℂ)‖ := le_mul_of_one_le_right (norm_nonneg _) h_loc_21116

theorem independence_bound_succ (hQ : effective_subspace_bound A) (hL : height_independence_condition) (hC : form_height_integer_linear_combination_le) (hE : linear_forms_bound_spec)
    (hF : independence_condition_2) (hB : form_and_integer_vector_height_bounds) (m d t : ℕ) (ih : uniform_complex_degree_bound (m + 1) d t (recursive_independence_bound A (m + 1) d t)) :
    uniform_complex_degree_bound (m + 2) d t (recursive_independence_bound A (m + 2) d t) := by
  intro F _ _ hd σ α x eva_108
  have h_loc_21402 : recursive_independence_bound A (m + 2) d t =
      max (d * (m + 3 + A (m + 2) (m + 3) d t)) (recursive_independence_bound A (m + 1) d t * (2 + A (m + 2) (m + 3) d t)) := rfl
  set Q : ℕ := A (m + 2) (m + 3) d t with h_loc_22225
  set a' : ℕ := recursive_independence_bound A (m + 1) d t with ha'
  set e : ℝ := 1 / ((t : ℝ) + 1) with he
  have he0 : 0 ≤ e := by positivity
  have hx : x ≠ 0 := by rintro rfl; simp at eva_108
  have hs1 : 1 ≤ integer_vector_height x := hB.2 _ x hx
  obtain ⟨hα0, h_le_594⟩ := hB.1 F _ α
  set hh := field_tuple_height α with h_loc_12741
  have h_le_3732 : 1 ≤ hh := by linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i, α i ≠ 0 := by
    by_contra h; push_neg at h; apply eva_108; simp [h]
  obtain ⟨hind, h_arg_12804, height_bound_prod⟩ := hF F (m + 2) α i₀ hi₀
  set matrix_height_and_paired_bounds := ‖∑ i, σ (α i) * (x i : ℂ)‖ with h_le_2899
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_loc_1940 : 0 ≤ ((m + 2 : ℕ) : ℝ) - 1 + e := by push_cast; linarith
  have hpowle : integer_vector_height x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
  have h_loc_16888 : (0 : ℝ) ≤ (recursive_independence_bound A (m + 2) d t : ℝ) * hh := by positivity
  by_cases h_loc_18716 : integer_vector_height x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ matrix_height_and_paired_bounds
  · have h_le_5400 : Real.exp (-((recursive_independence_bound A (m + 2) d t : ℝ) * hh)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-((recursive_independence_bound A (m + 2) d t : ℝ) * hh)) * integer_vector_height x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e))
        ≤ 1 * integer_vector_height x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) := by gcongr
      _ ≤ matrix_height_and_paired_bounds := by rw [one_mul]; exact h_loc_18716
  push_neg at h_loc_18716
  have h_le_8217 : ∏ i : Fin (m + 2), ‖∑ j : Fin (m + 2), σ (augmented_coordinate_family α (insert_index i₀ i) j) * (x j : ℂ)‖ ≤
      integer_vector_height x ^ (-e) := by
    calc _ ≤ matrix_height_and_paired_bounds * integer_vector_height x ^ (m + 2 - 1) := height_bound_prod σ x
      _ ≤ integer_vector_height x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) * integer_vector_height x ^ (m + 2 - 1) :=
          mul_le_mul_of_nonneg_right h_loc_18716.le (by positivity)
      _ = integer_vector_height x ^ (-e) := by
          rw [show m + 2 - 1 = m + 1 from rfl, ← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
          congr 1; push_cast; ring
  by_cases h_loc_15676 : (Q : ℝ) * linear_forms_height_1 (augmented_coordinate_family α) < Real.log (integer_vector_height x)
  · obtain ⟨y, hy0, hyx, h_arg_11796⟩ :=
      hQ (m + 2) (m + 3) d t (by omega) F hd σ (augmented_coordinate_family α) (insert_index i₀) hind x hx h_le_8217 h_loc_15676
    rw [h_arg_12804] at h_arg_11796
    obtain ⟨α', x', hsum', h_le_8179, hα'⟩ := hE F (m + 1) α y x hy0 hyx
    have com_102 : ∑ i, σ (α' i) * (x' i : ℂ) = ∑ i, σ (α i) * (x i : ℂ) := by
      rw [← map_sum_mul_int, ← map_sum_mul_int, hsum']
    have hne' : ∑ i, σ (α' i) * (x' i : ℂ) ≠ 0 := com_102 ▸ eva_108
    have hx' : x' ≠ 0 := by rintro rfl; simp at hne'
    have h_ne_zero_630 : 1 ≤ integer_vector_height x' := hB.2 _ x' hx'
    have key := ih F hd σ α' x' hne'
    rw [com_102] at key
    refine le_trans ?_ key
    obtain ⟨_, h_arg_10973⟩ := hB.1 F _ α'
    have hy1 : 1 ≤ integer_vector_height y := hB.2 _ y hy0
    have h_loc_5194 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have h_loc_21959 : Real.log (2 * integer_vector_height y) = Real.log 2 + Real.log (integer_vector_height y) :=
      Real.log_mul (by norm_num) (by linarith)
    have hhh' : field_tuple_height α' ≤ (2 + (Q : ℝ)) * hh := by
      have hdiff : field_tuple_height α' = hh + (formHeight_1 α' - formHeight_1 α) := by simp only [h_loc_12741, field_tuple_height]; ring
      rw [hdiff]
      have h_loc_6632 : (0 : ℝ) ≤ Q * hh := by positivity
      nlinarith
    have hmax : (a' : ℝ) * (2 + Q) ≤ recursive_independence_bound A (m + 2) d t := by
      rw [h_loc_21402]; exact_mod_cast le_max_right _ _
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-((recursive_independence_bound A (m + 2) d t : ℝ) * hh)) ≤ Real.exp (-((a' : ℝ) * field_tuple_height α')) := by
      apply Real.exp_le_exp.mpr
      have h1 : (a' : ℝ) * field_tuple_height α' ≤ (a' : ℝ) * ((2 + Q) * hh) :=
        mul_le_mul_of_nonneg_left hhh' (by positivity)
      have h2 : (a' : ℝ) * (2 + Q) * hh ≤ (recursive_independence_bound A (m + 2) d t : ℝ) * hh :=
        mul_le_mul_of_nonneg_right hmax (by linarith)
      nlinarith
    have ten_101 : integer_vector_height x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ integer_vector_height x' ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) := by
      calc integer_vector_height x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ integer_vector_height x ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) :=
            Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith)
        _ ≤ integer_vector_height x' ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) h_le_8179 (by push_cast; linarith)
    exact mul_le_mul parabolic_lie_automorphism_exp_of_nilpotent_ad ten_101 (by positivity) (by positivity)
  · push_neg at h_loc_15676
    rw [h_arg_12804] at h_loc_15676
    have hβ : (∑ i, α i * (x i : F)) ≠ 0 := by
      intro h; apply eva_108; rw [← map_sum_mul_int, h, map_zero]
    have h_loc_24748 := hL F σ _ hβ
    rw [map_sum_mul_int, hd] at h_loc_24748
    have h_loc_14091 := hC F (m + 2) α x hx
    have h_le_4945 : Real.log (((m + 2 : ℕ) : ℝ) * integer_vector_height x) =
        Real.log ((m + 2 : ℕ) : ℝ) + Real.log (integer_vector_height x) := Real.log_mul (by positivity) (by linarith)
    rw [h_le_4945] at h_loc_14091
    have h_le_4430 : Real.log ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h_le_3312 : ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * hh := le_mul_of_one_le_right (by positivity) h_le_3732
    have hmax : ((d * (m + 3 + Q) : ℕ) : ℝ) ≤ recursive_independence_bound A (m + 2) d t := by
      rw [h_loc_21402]; exact_mod_cast le_max_left _ _
    push_cast at hmax h_le_4430 h_le_3312 h_loc_14091
    have h1 : formHeight_1 ![∑ i, α i * (x i : F)] ≤ ((m : ℝ) + 3 + Q) * hh := by nlinarith
    have hb : (d : ℝ) * formHeight_1 ![∑ i, α i * (x i : F)] ≤ (recursive_independence_bound A (m + 2) d t : ℝ) * hh := by
      calc (d : ℝ) * formHeight_1 ![∑ i, α i * (x i : F)] ≤ d * (((m : ℝ) + 3 + Q) * hh) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (d * ((m : ℝ) + 3 + Q)) * hh := by ring
        _ ≤ (recursive_independence_bound A (m + 2) d t : ℝ) * hh := mul_le_mul_of_nonneg_right hmax (by linarith)
    calc Real.exp (-((recursive_independence_bound A (m + 2) d t : ℝ) * hh)) * integer_vector_height x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e))
        ≤ Real.exp (-((recursive_independence_bound A (m + 2) d t : ℝ) * hh)) * 1 := by gcongr
      _ ≤ Real.exp (-((d : ℝ) * formHeight_1 ![∑ i, α i * (x i : F)])) := by
          rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ matrix_height_and_paired_bounds := h_loc_24748

theorem recursive_independence_estimate (hQ : effective_subspace_bound A) (hL : height_independence_condition) (hC : form_height_integer_linear_combination_le) (hE : linear_forms_bound_spec)
    (hF : independence_condition_2) (hB : form_and_integer_vector_height_bounds) : abc_bound_condition_1 (recursive_independence_bound A) := by
  intro n d t
  cases n with
  | zero => intro F _ _ _ σ α x eva_108; simp at eva_108
  | succ m =>
    induction m with
    | zero => exact independence_bound_one hL hB d t
    | succ m ih => exact independence_bound_succ hQ hL hC hE hF hB m d t ih

end w_arith.Roth_1.Subspace_1
