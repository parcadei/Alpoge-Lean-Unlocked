import P.ExceptionalMono_M22208

namespace w_arith.V.number_field_polynomial_2.valuation_extension_of_uniform_error_bounds
open AbcStatement_1 (tower_1)

private theorem le_pow_of_le_sq (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

private theorem local_log_height_sum_bound {N : ℕ+} {n S W : ℕ} (hN : (N : ℕ) ≤ 2 ^ n) (hS : S ≤ W) :
    (local_log_height N S : ℕ) ≤ 2 ^ (W * (n + W * 2 ^ W)) := by
  have h1 : (2 ^ S).factorial ≤ 2 ^ (W * 2 ^ W) :=
    calc (2 ^ S).factorial ≤ (2 ^ S) ^ 2 ^ S := Nat.factorial_le_pow _
      _ = 2 ^ (S * 2 ^ S) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul hS (Nat.pow_le_pow_right two_pos hS))
  have h2 : (local_log_height N S : ℕ) = (N * (2 ^ S).factorial) ^ S := by
    rw [local_log_height, PNat.pow_coe, PNat.mul_coe]
    rfl
  rw [h2, mul_comm W, pow_mul, pow_add]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul hN h1) _).trans (Nat.pow_le_pow_right (by positivity) hS)

private theorem derivation_bound_of_gauss_valuation {x n : ℕ} (hx : 0 < x) (h : x ≤ 2 ^ n) : Real.log x ≤ n := by
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  calc Real.log x ≤ Real.log (2 ^ n) := Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)
    _ = n * Real.log 2 := Real.log_pow _ _
    _ ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) h2

private theorem iterated_local_height_bound {n S S' W y : ℕ} (hn : n ≤ W) (hS : S ≤ W) (hS' : S' ≤ W) (hW : 1 ≤ W) (hy : 4 * W + 4 ≤ y) :
    2 * Real.log ((local_log_height 1 S ^ n * local_log_height (local_log_height 1 S) S' : ℕ+) : ℕ) + (1 + 2 * Real.log (local_log_height (local_log_height 1 S) S : ℕ)) ≤
      (2 ^ y : ℕ) := by
  have h1 := local_log_height_sum_bound (N := 1) (n := 0) le_rfl hS
  have h2 := local_log_height_sum_bound h1 hS
  have h3 := local_log_height_sum_bound h1 hS'
  generalize local_log_height (local_log_height 1 S) S' = N₃ at h3
  generalize local_log_height (local_log_height 1 S) S = N₂ at h2
  generalize local_log_height 1 S = N₁ at h1
  have wed_100 := le_pow_of_le_sq W
  have hy' : (2 ^ W) ^ 4 * 16 ≤ 2 ^ y := by
    rw [← pow_mul, show 16 = 2 ^ 4 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  generalize 2 ^ W = v at h1 h2 h3 wed_100 hy'
  have hv1 : 1 ≤ v := hW.trans wed_100
  have e1 : W * (0 + W * v) ≤ v ^ 3 := by
    calc W * (0 + W * v) ≤ v * (0 + v * v) := by gcongr
      _ = v ^ 3 := by ring
  have e2 : W * (W * (0 + W * v) + W * v) ≤ 2 * v ^ 4 := by
    calc _ ≤ v * (v ^ 3 + v * v) := by gcongr
      _ = v ^ 4 + v ^ 3 := by ring
      _ ≤ _ := by have := Nat.pow_le_pow_right hv1 (show 3 ≤ 4 by norm_num); omega
  have h4 : ((N₁ ^ n * N₃ : ℕ+) : ℕ) ≤ 2 ^ (3 * v ^ 4) := by
    rw [PNat.mul_coe, PNat.pow_coe, show 3 * v ^ 4 = v ^ 3 * v + 2 * v ^ 4 by ring, pow_add, pow_mul]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (h1.trans (Nat.pow_le_pow_right two_pos e1)) _).trans
      (Nat.pow_le_pow_right (by positivity) (hn.trans wed_100))) (h3.trans (Nat.pow_le_pow_right two_pos e2))
  have l1 := derivation_bound_of_gauss_valuation (N₁ ^ n * N₃).pos h4
  have exists_square_decomposition_of_quartic := derivation_bound_of_gauss_valuation N₂.pos (h2.trans (Nat.pow_le_pow_right two_pos e2))
  have exi_119 : 2 * (3 * v ^ 4) + (1 + 2 * (2 * v ^ 4)) ≤ 2 ^ y := by
    have := Nat.one_le_pow 4 v hv1
    omega
  generalize 3 * v ^ 4 = p at l1 exi_119
  generalize 2 * v ^ 4 = p' at exists_square_decomposition_of_quartic exi_119
  generalize 2 ^ y = Y at exi_119
  have exists_affine_fourth_power_repr : (2 * p + (1 + 2 * p') : ℝ) ≤ Y := by exact_mod_cast exi_119
  linarith

private theorem four_mul_genus_bound_le (g : ℕ) : 4 * submodule_dimension_bound_of_span (g + 1) 4 ≤ submodule_dimension_bound_of_span g 5 := by
  have : submodule_dimension_bound_of_span (g + 1) 4 ≤ (2 * (1000 * (g + 1))) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  rw [mul_pow] at this
  rw [genus_bound_of_span_succ g 4, submodule_dimension_bound_of_span, submodule_dimension_bound_of_span] at *
  nlinarith [Nat.zero_le ((1000 * (g + 1)) ^ 4 * g)]

private theorem polynomial_cost_le_iterate {g a : ℕ} (ha : a = g + 1 + ((g + 2) ^ (2 * g + 3)) ^ g) : 4 * submodule_dimension_bound_of_span a 5 ≤ 2 ^ submodule_dimension_bound_of_span g 3 := by
  have h1 : ((g + 2) ^ (2 * g + 3)) ^ g ≤ 2 ^ ((g + 2) * (2 * g + 3) * g) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (le_pow_of_le_sq _) _) _
  have h2 : 1000 * (a + 1) ≤ 2 ^ ((g + 2) * (2 * g + 3) * g + (g + 2) + 11) := by
    have evr_100 := le_pow_of_le_sq (g + 2)
    have blm_100 : 1 ≤ 2 ^ ((g + 2) * (2 * g + 3) * g) := Nat.one_le_two_pow
    rw [pow_add, pow_add, ha]
    generalize ((g + 2) ^ (2 * g + 3)) ^ g = M at h1
    generalize 2 ^ ((g + 2) * (2 * g + 3) * g) = u at h1 blm_100
    generalize 2 ^ (g + 2) = v at evr_100
    nlinarith [Nat.mul_le_mul blm_100 evr_100, Nat.mul_le_mul h1 (show 1 ≤ v by omega)]
  have h3 : 2 + ((g + 2) * (2 * g + 3) * g + (g + 2) + 11) * 5 ≤ submodule_dimension_bound_of_span g 3 := by
    rw [submodule_dimension_bound_of_span, mul_pow]
    nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos h3)
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 5)

private theorem period_series_relation {g q s c : ℕ} (h : q + s ≤ g) (hc : (g + 2) * (2 * g + 5) ≤ c) :
    (q + 1) * (s + s + size c * (g + 2) ^ (2 * g + 3)) ≤ size (c + 2) := by
  have h1 : (g + 2) ^ (2 * g + 5) ≤ size c :=
    (Nat.pow_le_pow_left (le_pow_of_le_sq _) _).trans ((pow_mul _ _ _).ge.trans
      (Nat.pow_le_pow_right two_pos (hc.trans (le_pow_of_le_sq c))))
  have h2 : size (c + 2) = size c ^ 4 := by rw [size, size, ← pow_mul, pow_add, show 2 ^ 2 = 4 by norm_num]
  have h3 : (g + 2) ^ (2 * g + 3) ≤ size c := (Nat.pow_le_pow_right (by omega) (by omega)).trans h1
  have h4 : (g + 2) ^ 2 ≤ size c := (Nat.pow_le_pow_right (by omega) (by omega)).trans h1
  rw [h2]
  generalize (g + 2) ^ (2 * g + 3) = M at h3
  generalize size c = S at h3 h4
  have h5 : 2 * (g + 2) ≤ S := by nlinarith
  calc (q + 1) * (s + s + S * M) ≤ S * (S + S * S) := Nat.mul_le_mul (by omega) (by gcongr; omega)
    _ = S ^ 2 * (1 + S) := by ring
    _ ≤ S ^ 2 * S ^ 2 := Nat.mul_le_mul le_rfl (by nlinarith)
    _ = S ^ 4 := by ring

theorem exists_rank_level_size_bounds {g j x : ℕ} (hx : j + 1 ≤ (g + 1) * 2 ^ x) :
    ∃ a L N, RankLevelSizeBounds g j (2 ^ submodule_dimension_bound_of_span g 5 + x) (tower_1 3 (submodule_dimension_bound_of_span g 3)) (tower_1 4 (submodule_dimension_bound_of_span g 4)) a L N := by
  obtain ⟨a, ha⟩ : ∃ a, a = g + 1 + ((g + 2) ^ (2 * g + 3)) ^ g := ⟨_, rfl⟩
  have hga : g + 1 ≤ a := ha ▸ Nat.le_add_right _ _
  have hl := polynomial_cost_le_iterate ha
  have c1 := four_mul_genus_bound_le g
  have c2 := lt_genus_bound (a := a) (show 0 < 5 by norm_num)
  have curve_point_vanishing_of_fiber_hypotheses : submodule_dimension_bound_of_span (g + 1) 5 ≤ submodule_dimension_bound_of_span a 5 := genus_bound_monotone_1 5 hga
  have integer_ring_criterion_of_saturation : submodule_dimension_bound_of_span (g + 1) 4 ≤ submodule_dimension_bound_of_span (g + 1) 5 := genus_bound_mono _ (by norm_num)
  have curve_point_bound_of_auxiliary_bounds : submodule_dimension_bound_of_span (g + 1) 3 ≤ submodule_dimension_bound_of_span (g + 1) 4 := genus_bound_mono _ (by norm_num)
  have valuation_extension_of_approximation : submodule_dimension_bound_of_span (g + 1) 2 ≤ submodule_dimension_bound_of_span (g + 1) 3 := genus_bound_mono _ (by norm_num)
  have polynomial_reduction_of_finite_count := lt_genus_bound (a := g + 1) (show 0 < 2 by norm_num)
  have polynomial_criterion_of_valuation_bounds : submodule_dimension_bound_of_span a 3 ≤ submodule_dimension_bound_of_span a 5 := genus_bound_mono _ (by norm_num)
  have polynomial_elimination_of_local_criteria : submodule_dimension_bound_of_span g 2 ≤ submodule_dimension_bound_of_span (g + 1) 2 := genus_bound_monotone_1 2 (Nat.le_succ g)
  have rational_representation_exists : 2 * submodule_dimension_bound_of_span g 3 ≤ submodule_dimension_bound_of_span g 4 := twice_genus_bound_le_succ g 3
  have polynomial_degree_hypothesis_holds := lt_genus_bound (a := g) (show 0 < 3 by norm_num)
  have hle_128 : (g + 2) * (2 * g + 5) ≤ submodule_dimension_bound_of_span g 2 := by
    rw [submodule_dimension_bound_of_span, mul_pow]
    nlinarith [Nat.zero_le (g ^ 2)]
  have matrix_submodule_bound_combined : ∀ c, tower_1 3 c = size (2 ^ c) := fun _ => rfl
  have integral_base_of_positive_level : ∀ c, tower_1 4 c = 2 ^ size (2 ^ c) := fun _ => rfl
  have hβ : size (submodule_dimension_bound_of_span g 5) ≤ 2 ^ (2 ^ submodule_dimension_bound_of_span g 5 + x) := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have hsq : ∀ c, size (c + 1) = size c * size c := fun c => by rw [size, size, ← pow_add, pow_succ, mul_two]
  have neg_three_quarters_lt_im : 2 ^ submodule_dimension_bound_of_span g 3 + 1 ≤ 2 ^ submodule_dimension_bound_of_span g 4 := Nat.pow_lt_pow_right one_lt_two (show submodule_dimension_bound_of_span g 3 < submodule_dimension_bound_of_span g 4 by omega)
  rw [matrix_submodule_bound_combined, integral_base_of_positive_level]
  generalize 2 ^ submodule_dimension_bound_of_span g 3 = p at hl neg_three_quarters_lt_im
  generalize 2 ^ submodule_dimension_bound_of_span g 4 = p' at neg_three_quarters_lt_im
  refine ⟨a, _, _, rfl, hga, rfl, polynomial_size_bounds_mono_2 (by omega), fun q s h => ?_, ?_, fun s n y hs hn hy => ?_, ?_, fun n hn => ?_⟩
  · exact (period_series_relation h hle_128).trans ((polynomial_size_bounds_mono_2 (by omega)).trans hβ)
  · exact (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_add_right _ _)
  · have hM : g + 2 ≤ (g + 2) ^ (2 * g + 3) := Nat.le_self_pow (by omega) _
    generalize (g + 2) ^ (2 * g + 3) = M at ha hy hM
    have evr_100 := (Nat.pow_le_pow_left hy n).trans (Nat.pow_le_pow_right (by omega) hn)
    have blm_100 := (Nat.pow_le_pow_left (show s ≤ M by omega) n).trans (Nat.pow_le_pow_right (by omega) hn)
    omega
  · have evr_100 : g + 1 ≤ size (g + 1 + submodule_dimension_bound_of_span (g + 1) 3) := (Nat.le_add_right _ _).trans (one_add_sum_pos_and_ge _)
    have blm_100 : size (g + 1 + submodule_dimension_bound_of_span (g + 1) 3 + 1) ≤ size (submodule_dimension_bound_of_span g 5) := polynomial_size_bounds_mono_2 (by omega)
    rw [hsq] at blm_100
    rw [pow_add]
    change _ ≤ size (submodule_dimension_bound_of_span g 5) * 2 ^ x
    generalize size (g + 1 + submodule_dimension_bound_of_span (g + 1) 3) = S at evr_100 blm_100
    calc (j + 1) * S ≤ S * 2 ^ x * S := Nat.mul_le_mul_right _ (hx.trans (Nat.mul_le_mul_right _ evr_100))
      _ = S * S * 2 ^ x := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ blm_100
  · have evr_100 := one_add_sum_pos_and_ge p
    have blm_100 : size (p + 1) ≤ size p' := polynomial_size_bounds_mono_2 neg_three_quarters_lt_im
    rw [hsq] at blm_100
    exact iterated_local_height_bound (W := size p) (by omega) (polynomial_size_bounds_mono_2 (by omega)) (polynomial_size_bounds_mono_2 (by omega)) (by omega)
      (by nlinarith [show 5 ≤ size p by omega])

end w_arith.V.number_field_polynomial_2.valuation_extension_of_uniform_error_bounds
