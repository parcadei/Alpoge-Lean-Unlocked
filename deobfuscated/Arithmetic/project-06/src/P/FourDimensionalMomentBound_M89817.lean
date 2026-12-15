import P.ExistsSIntegerToValuationSubring_M63483

namespace w_arith.RelativeForm_1
open w_arith.One w_arith.V.CoprimeSumHypotheses
open AbcStatement_1 (tower_1)

theorem complexity_add_le_factorial_mul {d n L : ℕ} (hL : d + 2 ≤ L) :
    adjusted_degree_complexity_bound d n L + d + 3 ≤ (d + 3).factorial ^ 76 * (n + 2) * L := by
  have bracket_map_of_fixed_vector : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
  have fd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  rw [adjusted_degree_complexity_bound, polynomial_degree_bound_3, degree_cutoff]
  generalize (d + 3).factorial = f at bracket_map_of_fixed_vector fd
  have h1 : (f ^ 6) ^ 3 + 1 ≤ f ^ 19 := by
    have : 0 < f ^ 18 := by positivity
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring, pow_succ f 18]
    nlinarith [Nat.mul_le_mul_left (f ^ 18) bracket_map_of_fixed_vector]
  have h2 : 10 ^ 12 * 2 * 15 ≤ f ^ 18 := le_trans (by norm_num) (Nat.pow_le_pow_left bracket_map_of_fixed_vector 18)
  have h3 : 1 ≤ (f ^ 19) ^ 3 * (n + 2) * L := Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega)
  have h4 : f ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) := by
    have : f ≤ f ^ 18 := Nat.le_self_pow (by norm_num) f
    nlinarith [Nat.mul_le_mul_left (f ^ 18) h3]
  have hk : 10 ^ 12 * ((f ^ 6) ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) ≤
      10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) := by gcongr; omega
  calc _ ≤ 10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) + f := by omega
    _ ≤ 10 ^ 12 * 2 * 15 * ((f ^ 19) ^ 3 * (n + 2) * L) + f := by nlinarith
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) + f := by gcongr
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) * f := by nlinarith
    _ = _ := by ring

theorem lt_polynomial_complexity (d n L : ℕ) : L < adjusted_degree_complexity_bound d n L :=
  le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem le_iterate_complexity_1 (d n s : ℕ) : ∀ L, L ≤ (fun L => adjusted_degree_complexity_bound d n L + d + 3)^[s] L := by
  induction s with
  | zero => exact fun L => le_rfl
  | succ s ih =>
    intro L
    rw [Function.iterate_succ_apply]
    exact le_trans (by have := lt_polynomial_complexity d n L; omega) (ih _)

theorem iterate_complexity_le_geometric_bound (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    (fun L => adjusted_degree_complexity_bound d n L + d + 3)^[s] L ≤ ((d + 3).factorial ^ 76 * (n + 2)) ^ s * L := by
  induction s with
  | zero => intro L _; simp
  | succ s ih =>
    intro L hL
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    exact (ih _ (by omega)).trans (Nat.mul_le_mul_left _ (complexity_add_le_factorial_mul hL))

theorem trace_congruence_le_tower (exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds) {d L : ℕ} (hL : d + 2 ≤ L) :
    hom_congruence_of_trace_nondegenerate d 3 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ 2 ^ (L + 13) := by
  have h0 : hom_congruence_of_trace_nondegenerate d 3 (2 ^ 2 ^ L) ≤ (d + 2 ^ 2 ^ L + 2) ^ (d + 11) ^ (2 * 9 ^ 3) := (exists_bihomogeneous_coordinates d).2.1 (9 ^ 3) _
  have coefficient_norm_4 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have hb : 2 ^ L ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le
  have hd : d + 11 ≤ 2 ^ (d + 4) := by
    have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have hbase : d + 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
    rw [pow_succ]
    omega
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (2 ^ L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3)) ≤ 2 ^ 2 ^ (L + 13) := by
    have h13 : 2 ^ (L + 13) = 2 ^ L * 8192 := by rw [pow_add]; norm_num
    calc _ ≤ 2 ^ (L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3)) := by
          gcongr
          rw [pow_succ]
          have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          omega
      _ = 2 ^ (L + 1 + (d + 4) * (2 * 9 ^ 3)) := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [h13]; norm_num; omega)
  refine h0.trans ?_
  calc _ ≤ (2 ^ (2 ^ L + 1)) ^ (d + 11) ^ (2 * 9 ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (2 ^ L + 1)) ^ (2 ^ (d + 4)) ^ (2 * 9 ^ 3) :=
        Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left hd _)
    _ = 2 ^ ((2 ^ L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3))) := by rw [← pow_mul, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos parabolic_lie_automorphism_exp_of_nilpotent_ad

theorem four_dimensional_moment_bound (exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds) (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    exists_s_integer_to_valuation_subring d n s L ≤ 2 ^ 2 ^ 2 ^ ((fun L => adjusted_degree_complexity_bound d n L + d + 3)^[s] L + s + 13) := by
  induction s with
  | zero =>
    intro L hL
    rw [exists_s_integer_to_valuation_subring, Function.iterate_zero_apply, add_zero]
    exact trace_congruence_le_tower exists_bihomogeneous_coordinates hL
  | succ s ih =>
    intro L hL
    have h₁ := ih (adjusted_degree_complexity_bound d n L + d + 3) (by omega)
    have h₂ := le_iterate_complexity_1 d n s (adjusted_degree_complexity_bound d n L + d + 3)
    rw [exists_s_integer_to_valuation_subring, Function.iterate_succ_apply, show ∀ X, X + (s + 1) + 13 = X + s + 13 + 1 from fun X => by ring]
    generalize (fun L => adjusted_degree_complexity_bound d n L + d + 3)^[s] (adjusted_degree_complexity_bound d n L + d + 3) = X at h₁ h₂ ⊢
    generalize exists_s_integer_to_valuation_subring d n s (adjusted_degree_complexity_bound d n L + d + 3) = F at h₁
    generalize adjusted_degree_complexity_bound d n L = S at h₂ ⊢
    have hE : S + d + 16 ≤ X + s + 13 := by omega
    generalize X + s + 13 = E at h₁ hE ⊢
    have hS : 2 ^ S < 2 ^ E := Nat.pow_lt_pow_right one_lt_two (by omega)
    have hd : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    have hS1 : 1 ≤ 2 ^ S := Nat.one_le_two_pow
    have hP : (2 ^ S + 1) * d + 2 ≤ 2 ^ E := by
      have h : 2 ^ (S + 1 + d) ≤ 2 ^ E := Nat.pow_le_pow_right two_pos (by omega)
      rw [pow_add, pow_succ] at h
      nlinarith [Nat.mul_le_mul_left (2 ^ S) hd]
    have h_lt_1275 : E < 2 ^ E := Nat.lt_two_pow_self
    rw [pow_succ 2 E]
    generalize 2 ^ E = G at h₁ hS hP h_lt_1275 ⊢
    have hb : (2 ^ 2 ^ S + 1) ^ d ≤ 2 ^ ((2 ^ S + 1) * d) := by
      rw [pow_mul]
      refine Nat.pow_le_pow_left ?_ d
      have : 1 ≤ 2 ^ 2 ^ S := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have h_loc_7162 : (2 ^ S + 1) * d + 2 ≤ 2 ^ G := hP.trans Nat.lt_two_pow_self.le
    have combine_arithmetic_bounds : 2 * (2 ^ 2 ^ S + 1) ^ d * F + 2 ≤ 2 ^ 2 ^ (G + 1) := by
      have hpos : 1 ≤ 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ 2 * 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G + 2 := by gcongr
        _ ≤ 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G * 2 ^ 2 := by nlinarith
        _ = 2 ^ ((2 ^ S + 1) * d + 2 + 2 ^ G) := by rw [pow_add, pow_add]; ring
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [pow_succ]; omega)
    calc _ ≤ (2 ^ 2 ^ (G + 1)) ^ 2 ^ 2 ^ S := Nat.pow_le_pow_left combine_arithmetic_bounds _
      _ = 2 ^ 2 ^ (G + 1 + 2 ^ S) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

theorem number_field_polynomial_condition_holds_13 : tower_bounds_for_polynomial_degree_and_size := fun exists_bihomogeneous_coordinates d n => by
  have hF := four_dimensional_moment_bound exists_bihomogeneous_coordinates d n d (d + n + 2) (by omega)
  have hI := iterate_complexity_le_geometric_bound d n d (d + n + 2) (by omega)
  have hB : ((d + 3).factorial ^ 76 * (n + 2)) ^ d * (d + n + 2) + d + 13 <
      (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) := by
    have bracket_map_of_fixed_vector : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
    have fd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
    generalize (d + 3).factorial = g at bracket_map_of_fixed_vector fd
    have symmetric_shear_conjugation : 0 < g := by omega
    have exists_preimage_of_mem_degree_zero : 0 < (g ^ 76 * (n + 2)) ^ d := pow_pos (Nat.mul_pos (pow_pos symmetric_shear_conjugation _) (by omega)) _
    have gg : 6 * g ≤ g * g := Nat.mul_le_mul_right g bracket_map_of_fixed_vector
    have adjoin_image_eq_top_of_base_change : n ≤ g * g * n := Nat.le_mul_of_pos_left n (Nat.mul_pos symmetric_shear_conjugation symmetric_shear_conjugation)
    calc _ ≤ (g ^ 76 * (n + 2)) ^ d * (d + n + 2 + d + 13) := by nlinarith
      _ < (g ^ 76 * (n + 2)) ^ d * (g * g * (n + 2)) := Nat.mul_lt_mul_of_pos_left (by nlinarith) exists_preimage_of_mem_degree_zero
      _ = g ^ (76 * d + 2) * (n + 2) ^ (d + 1) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right symmetric_shear_conjugation (by omega))
  generalize (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) = B at hB
  refine ⟨?_, ?_⟩
  · show 2 * exists_s_integer_to_valuation_subring d n d (d + n + 2) ≤ 2 ^ 2 ^ 2 ^ B
    generalize (fun L => adjusted_degree_complexity_bound d n L + d + 3)^[d] (d + n + 2) = X at hF hI
    have h : 2 ^ 2 ^ (X + d + 13) < 2 ^ 2 ^ B :=
      Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right one_lt_two (by omega))
    calc _ ≤ 2 * 2 ^ 2 ^ 2 ^ (X + d + 13) := by gcongr
      _ = 2 ^ (2 ^ 2 ^ (X + d + 13) + 1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos h
  · show 2 ^ 2 ^ ((fun L => adjusted_degree_complexity_bound d n L + d + 3)^[d] (d + n + 2)) ≤ 2 ^ 2 ^ B
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

end w_arith.RelativeForm_1
