import P.ModelLiftingPrinciples_M31198

noncomputable section

open NumberField Module w_arith.V.EffectiveForm_1

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance
open Cone OppositeUnipotentFactorization

private def add_two_pow_self (b : ℕ) : ℕ := (b + 2) ^ (b + 2)

private theorem sq_le_ack_three_1 (a : ℕ) : a ^ 2 ≤ ack 3 a := by
  have h := ack_add_one_sq_lt_ack_add_three 0 a
  rw [ack_zero] at h
  exact le_trans (Nat.pow_le_pow_left (by omega) 2) h

private theorem sq_le_ack_three (b : ℕ) : (b + 2) ^ 2 ≤ ack 3 b := by
  have h := ack_add_one_sq_lt_ack_add_three 0 b
  rw [ack_zero] at h
  exact h

private theorem two_pow_le_ack_three_1 (a : ℕ) : 2 ^ a ≤ ack 3 a := by
  rw [ack_three]
  have h1 : 2 ^ (a + 3) = 2 ^ a * 8 := by rw [pow_add]; norm_num
  have h2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  omega

private theorem linear_le_shifted_ack_three (b : ℕ) : 2 * b + 99 ≤ ack 3 (b + 4) := by
  rw [ack_three]
  have h1 : 2 ^ (b + 4 + 3) = 2 ^ b * 128 := by rw [show b + 4 + 3 = b + 7 by ring, pow_add]; norm_num
  have h2 : b < 2 ^ b := Nat.lt_two_pow_self
  omega

private theorem factorial_le_two_pow_square (a : ℕ) : a.factorial ≤ 2 ^ (a ^ 2) :=
  calc a.factorial ≤ a ^ a := Nat.factorial_le_pow a
    _ ≤ (2 ^ a) ^ a := Nat.pow_le_pow_left Nat.lt_two_pow_self.le a
    _ = 2 ^ (a ^ 2) := by rw [← pow_mul, pow_two]

private theorem iterate_le_ack_succ {f : ℕ → ℕ} {m : ℕ} (hf : ∀ x, f x ≤ ack m x) (b : ℕ) :
    ∀ k, f^[k] b ≤ ack (m + 1) (b + k)
  | 0 => (lt_ack_right _ _).le
  | k + 1 => by
    rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]
    exact (hf _).trans (ack_mono_right m (iterate_le_ack_succ hf b k))

private theorem polynomial_bound_le_ackermann (b : ℕ) : add_two_pow_self b ≤ ack 5 b :=
  calc (b + 2) ^ (b + 2) ≤ (2 ^ (b + 2)) ^ (b + 2) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((b + 2) ^ 2) := by rw [← pow_mul, pow_two]
    _ ≤ ack 3 ((b + 2) ^ 2) := two_pow_le_ack_three_1 _
    _ ≤ ack 3 (ack 3 b) := ack_mono_right 3 (sq_le_ack_three b)
    _ ≤ ack 5 b := (ack_ack_lt_ack_max_add_two 3 3 b).le

private theorem jump_le_ack_twelve (b : ℕ) : jump_1 add_two_pow_self b ≤ ack 12 (b + 4) := by
  have h_loc_21002 : add_two_pow_self^[99] b ≤ ack 8 (b + 4) :=
    calc add_two_pow_self^[99] b ≤ ack 6 (b + 99) := iterate_le_ack_succ polynomial_bound_le_ackermann b 99
      _ ≤ ack 6 (ack 3 (b + 4)) := ack_mono_right 6 ((by omega : b + 99 ≤ 2 * b + 99).trans
          (linear_le_shifted_ack_three b))
      _ ≤ ack 8 (b + 4) := (ack_ack_lt_ack_max_add_two 6 3 _).le
  have hb : b + 4 < ack 8 (b + 4) := lt_ack_right _ _
  have hsum : b + add_two_pow_self^[99] b ≤ ack 10 (b + 4) :=
    calc b + add_two_pow_self^[99] b ≤ ack 2 (ack 8 (b + 4)) := by rw [ack_two]; omega
      _ ≤ ack 10 (b + 4) := (ack_ack_lt_ack_max_add_two 2 8 _).le
  calc jump_1 add_two_pow_self b ≤ ack 6 (b + add_two_pow_self^[99] b) := iterate_le_ack_succ polynomial_bound_le_ackermann b _
    _ ≤ ack 6 (ack 10 (b + 4)) := ack_mono_right 6 hsum
    _ ≤ ack 12 (b + 4) := (ack_ack_lt_ack_max_add_two 6 10 _).le

private theorem growth_prime_power_window : Num_100 add_two_pow_self := by
  refine ⟨fun a b hab => ?_, fun _ => le_rfl⟩
  unfold add_two_pow_self
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem growth_theta_locus : theta_locus_at 1 add_two_pow_self (jump_1 add_two_pow_self) :=
  ⟨growth_prime_power_window, fun b => by rw [Function.iterate_one]⟩

private theorem effective_form_bound_mono {σ : Type} {P : MvPolynomial σ ℤ} {s s' : ℕ} (h : Bounded_1 s P) (hs : s ≤ s') :
    Bounded_1 s' P :=
  ⟨h.1.trans hs, h.2.trans (Nat.pow_le_pow_right (by norm_num) hs)⟩

private theorem polynomial_size_bounds_mono_2 {Q : System} {s s' : ℕ} (h : Q.Pol_100 s) (hs : s ≤ s') : Q.Pol_100 s' :=
  ⟨h.1.trans hs, fun i => ⟨effective_form_bound_mono (h.2 i).1 hs,
    fun S => ⟨effective_form_bound_mono ((h.2 i).2 S).1 hs, effective_form_bound_mono ((h.2 i).2 S).2 hs⟩⟩⟩

private theorem place_weight_add_log_discr_nonneg (sums_1 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) (F : Type) [Field F] [NumberField F]
    (S : Set (FinitePlace F)) : 0 ≤ finite_place_set_weight S + Real.log |(discr F : ℝ)| := by
  have h1 : 0 ≤ finite_place_set_weight S := (sums_1.1 F S S).1
  have h2 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h2]

private theorem frame_bounds_mono (sums_1 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) {Q : System} {r r' : ℕ} {ε ε' B B' : ℝ}
    (h : Q.function_field_height_condition_1 r ε B) (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : Q.function_field_height_condition_1 r' ε' B' := by
  intro F _ _ hF x S hx hS hlo_168
  obtain ⟨E, _, _, _, a, b, ha, hb, hfin, hsum⟩ := h F (hF.trans hr) x S hx hS hlo_168
  refine ⟨E, inferInstance, inferInstance, inferInstance, a, b, ha, hb, hfin, hsum.trans ?_⟩
  have hP := place_weight_add_log_discr_nonneg sums_1 F S
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hP) hB)
    (Nat.cast_nonneg _)

private theorem arithmetic_bound_mono_1 {g r : ℕ} {ε B B' : ℝ} (h : sharp_mordell_bound_3 g r ε B) (hB : B ≤ B') :
    sharp_mordell_bound_3 g r ε B' := by
  intro F _ _ hF A S hA hS
  obtain ⟨E, _, _, _, μ, ν, h1, h2, h3, h4⟩ := h F hF A S hA hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h1, h2, h3,
    h4.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

private theorem matrix_bound_add_level_bound_succ_le_ack {g s : ℕ} (hg : g ≤ s) :
    s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 11 s := by
  have hp : 4 * g + 4 ≤ ack 4 s :=
    calc 4 * g + 4 ≤ ack 2 (ack 2 s) := by rw [ack_two, ack_two]; omega
      _ ≤ ack 4 s := (ack_ack_lt_ack_max_add_two 2 2 s).le
  have hp2 : 2 ^ (4 * g + 4) ^ 2 ≤ ack 7 s :=
    calc 2 ^ (4 * g + 4) ^ 2 ≤ ack 3 ((4 * g + 4) ^ 2) := two_pow_le_ack_three_1 _
      _ ≤ ack 3 (ack 3 (4 * g + 4)) := ack_mono_right 3 (sq_le_ack_three_1 _)
      _ ≤ ack 5 (4 * g + 4) := (ack_ack_lt_ack_max_add_two 3 3 _).le
      _ ≤ ack 5 (ack 4 s) := ack_mono_right 5 hp
      _ ≤ ack 7 s := (ack_ack_lt_ack_max_add_two 5 4 s).le
  have hn : (4 * g + 2) ^ 4 ≤ ack 5 (4 * g + 4) :=
    calc (4 * g + 2) ^ 4 ≤ ((4 * g + 4) ^ 2) ^ 2 := by
          rw [← pow_mul]; exact Nat.pow_le_pow_left (by omega) 4
      _ ≤ ack 3 ((4 * g + 4) ^ 2) := sq_le_ack_three_1 _
      _ ≤ ack 3 (ack 3 (4 * g + 4)) := ack_mono_right 3 (sq_le_ack_three_1 _)
      _ ≤ ack 5 (4 * g + 4) := (ack_ack_lt_ack_max_add_two 3 3 _).le
  have h_loc_18716 : small g ≤ ack 9 s :=
    calc small g = ((4 * g + 2) ^ 4).factorial := rfl
      _ ≤ 2 ^ (((4 * g + 2) ^ 4) ^ 2) := factorial_le_two_pow_square _
      _ ≤ ack 3 (((4 * g + 2) ^ 4) ^ 2) := two_pow_le_ack_three_1 _
      _ ≤ ack 3 (ack 3 ((4 * g + 2) ^ 4)) := ack_mono_right 3 (sq_le_ack_three_1 _)
      _ ≤ ack 5 ((4 * g + 2) ^ 4) := (ack_ack_lt_ack_max_add_two 3 3 _).le
      _ ≤ ack 5 (ack 5 (4 * g + 4)) := ack_mono_right 5 hn
      _ ≤ ack 7 (4 * g + 4) := (ack_ack_lt_ack_max_add_two 5 5 _).le
      _ ≤ ack 7 (ack 4 s) := ack_mono_right 7 hp
      _ ≤ ack 9 s := (ack_ack_lt_ack_max_add_two 7 4 s).le
  have h_le_6609 : ack 7 s ≤ ack 9 s := ack_le_ack (by norm_num) le_rfl
  have hs : s ≤ ack 9 s := (lt_ack_right 9 s).le
  calc s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 9 s * (3 * ack 9 s) := Nat.mul_le_mul hs (by omega)
    _ ≤ ack 2 (ack 9 s) ^ 2 := by rw [ack_two]; nlinarith
    _ ≤ ack 3 (ack 2 (ack 9 s)) := sq_le_ack_three_1 _
    _ ≤ ack 5 (ack 9 s) := (ack_ack_lt_ack_max_add_two 3 2 _).le
    _ ≤ ack 11 s := (ack_ack_lt_ack_max_add_two 5 9 s).le

private theorem jump_add_le_ack_nineteen {g s : ℕ} (hg : g ≤ s) : jump_1 add_two_pow_self g + s + 6 ≤ ack 19 (s + 4) := by
  have h1 := (jump_le_ack_twelve g).trans (ack_mono_right 12 (by omega : g + 4 ≤ s + 4))
  have h2 : s + 4 < ack 12 (s + 4) := lt_ack_right _ _
  calc jump_1 add_two_pow_self g + s + 6 ≤ ack 2 (ack 12 (s + 4)) := by rw [ack_two]; omega
    _ ≤ ack 14 (s + 4) := (ack_ack_lt_ack_max_add_two 2 12 _).le
    _ ≤ ack 19 (s + 4) := ack_le_ack (by norm_num) le_rfl

private theorem ack_add_genus_le_ack_nineteen {g s t : ℕ} (hg : g ≤ s) (hst : s ≤ t) (ht : t + 6 ≤ ack 19 (s + 4)) :
    ack 18 (t + 5) + s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 19 (s + 5) := by
  have hX := (matrix_bound_add_level_bound_succ_le_ack hg).trans (ack_le_ack (by norm_num : 11 ≤ 18) (by omega : s ≤ t + 5))
  calc ack 18 (t + 5) + s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 2 (ack 18 (t + 5)) := by
        rw [ack_two]; omega
    _ ≤ ack 17 (ack 18 (t + 5)) := ack_le_ack (by norm_num) le_rfl
    _ = ack 18 (t + 6) := (ack_succ_succ 17 (t + 5)).symm
    _ ≤ ack 18 (ack 19 (s + 4)) := ack_mono_right 18 ht
    _ = ack 19 (s + 5) := (ack_succ_succ 18 (s + 4)).symm

private theorem differential_estimate_of_growth_bound (sums_1 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) (exists_universal_chart_overlap : polynomial_system_property)
    (exists_bihomogeneous_coordinates : system_principle System.EquivariantRadialContraction) (filtered_piece_le_homogeneous_image : system_principle System.DifferentialExactness)
    (height : function_field_height_of_differential_exactness fun s => ack 18 (s + 5)) (h_arg_5889 : valuation_derivation_condition_2) {g t r : ℕ} {ε : ℝ}
    (hg : 0 < g) (ht : jump_1 add_two_pow_self g ≤ t) (hr : r ≤ t) (hε : 1 / ((t : ℝ) + 1) ≤ ε) :
    sharp_mordell_bound_3 g r ε (ack 18 (t + 5) + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g)) := by
  refine h_arg_5889 g r ε _ hg fun S₀ hS => ?_
  obtain ⟨Q, co, cell, hD, hsize⟩ := exists_universal_chart_overlap _ _ growth_theta_locus g S₀ hg hS
  have hQ := height t Q (polynomial_size_bounds_mono_2 hsize ht) (exists_bihomogeneous_coordinates g S₀ Q co cell hg hD) (filtered_piece_le_homogeneous_image g S₀ Q co cell hg hD)
  exact ⟨Q, co, cell, hD, frame_bounds_mono sums_1 hQ hr hε le_rfl⟩

theorem number_field_growth_bound : core_arithmetic_condition_2 := by
  intro sums_1 exists_universal_chart_overlap exists_bihomogeneous_coordinates filtered_piece_le_homogeneous_image height h_arg_5889
  refine ⟨fun s g hg hgs => ?_, fun g r hg ε hε => ?_⟩
  · have hε : 1 / (((jump_1 add_two_pow_self g + s : ℕ) : ℝ) + 1) ≤ 1 / ((s : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ jump_1 add_two_pow_self g)])
    refine arithmetic_bound_mono_1 (differential_estimate_of_growth_bound sums_1 exists_universal_chart_overlap exists_bihomogeneous_coordinates filtered_piece_le_homogeneous_image height h_arg_5889 hg
      (by omega) (by omega) hε) ?_
    exact_mod_cast ack_add_genus_le_ack_nineteen hgs (by omega) (by have := jump_add_le_ack_nineteen hgs; omega)
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    refine ⟨_, differential_estimate_of_growth_bound sums_1 exists_universal_chart_overlap exists_bihomogeneous_coordinates filtered_piece_le_homogeneous_image height h_arg_5889 (t := jump_1 add_two_pow_self g + r + n) hg
      (by omega) (by omega) ?_⟩
    generalize jump_1 add_two_pow_self g = J
    have hn' : (n : ℝ) ≤ ((J + r + n : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h1 : 1 < n * ε := (div_lt_iff₀ hε).mp hn
    rw [div_le_iff₀ (by positivity)]
    nlinarith

end w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance
