module
public import P.IteratedComputableBound_M93280
public import P.NcardLeOfBoundedParameters_M80387

@[expose] public section

noncomputable section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1 w_arith.FiniteIndexFilters w_arith.FiniteIndexFilters.consecutive_count_subpower

namespace consecutive_count_explicit_bound

theorem consecutive_powerful_pair_bound (h_loc_13937 : natural_bound_1) (δ K : ℝ) (hδ : 0 < δ) (hK0 : 0 ≤ K) (hK : NaturalInequalityAt_1 δ K)
    (x a b c d : ℕ) (hn1 : 1 ≤ a ^ 2 * b ^ 3) (hnx : a ^ 2 * b ^ 3 ≤ x)
    (hcd : a ^ 2 * b ^ 3 + 1 = c ^ 2 * d ^ 3) (hb : b ≠ 0) (hd : d ≠ 0) :
    ((b * d : ℕ) : ℝ) ≤ (K * ((2 : ℝ) * x) ^ δ) ^ 2 := by
  have hab := h_loc_13937 δ K hδ hK (a ^ 2 * b ^ 3) a b c d (by omega) rfl hcd
  have hn2 : ((a ^ 2 * b ^ 3 + 1 : ℕ) : ℝ) ≤ 2 * x := by
    have : a ^ 2 * b ^ 3 + 1 ≤ 2 * x := by omega
    exact_mod_cast this
  have h_loc_17100 : (1 : ℝ) ≤ ((b * d : ℕ) : ℝ) := by
    have : 1 ≤ b * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hb hd)
    exact_mod_cast this
  have hB : ((b * d : ℕ) : ℝ) ^ ((1 + δ) / 2) ≤ K * ((2 : ℝ) * x) ^ δ :=
    hab.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hn2 hδ.le) hK0)
  exact le_sq_of_rpow_le δ _ _ hδ.le h_loc_17100 hB

theorem prime_window_count_bound (h_loc_16225 : square_mul_cube_representation) (hP : natural_growth_condition) (h_loc_13937 : natural_bound_1)
    (δ K : ℝ) (hδ : 0 < δ) (hK0 : 0 ≤ K) (hK : NaturalInequalityAt_1 δ K) (x : ℕ) (hx : 1 ≤ x) :
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ is_positive_squarefull n ∧ is_positive_squarefull (n + 1)}.ncard : ℝ) ≤
      K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1) * ((x : ℝ) ^ δ) ^ 5 := by
  set M : ℝ := (K * ((2 : ℝ) * x) ^ δ) ^ 2 with hM
  have first_period_eq : 0 ≤ M := sq_nonneg _
  set N : ℕ := ⌊M⌋₊
  have hNM : (N : ℝ) ≤ M := Nat.floor_le first_period_eq
  have h_loc_18314 := ncard_le_of_bounded_parameters hP x N
    {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ is_positive_squarefull n ∧ is_positive_squarefull (n + 1)} (by
      rintro n ⟨hn1, hnx, hpn, h_loc_19703⟩
      obtain ⟨a, b, rfl⟩ := h_loc_16225 _ hpn
      obtain ⟨c, d, hcd⟩ := h_loc_16225 _ h_loc_19703
      have ha : a ≠ 0 := by rintro rfl; simp at hn1
      have hb : b ≠ 0 := by rintro rfl; simp at hn1
      have hd : d ≠ 0 := by rintro rfl; simp at hcd
      have h_loc_13990 := consecutive_powerful_pair_bound h_loc_13937 δ K hδ hK0 hK x a b c d hn1 hnx hcd hb hd
      have h_le_3292 : b ≤ N := by
        apply Nat.le_floor
        have : b ≤ b * d := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hd)
        exact (Nat.cast_le.mpr this).trans h_loc_13990
      have h_le_4383 : d ≤ N := by
        apply Nat.le_floor
        have : d ≤ b * d := Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hb)
        exact (Nat.cast_le.mpr this).trans h_loc_13990
      have hax : a ≤ x := by
        have h1 : a ≤ a ^ 2 := by nlinarith [Nat.pos_of_ne_zero ha]
        have h2 : a ^ 2 ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      exact ⟨a, b, c, d, rfl, by rw [mul_comm (d ^ 3), ← hcd]; ring, Nat.pos_of_ne_zero ha, hax,
        Nat.pos_of_ne_zero hb, h_le_3292, Nat.pos_of_ne_zero hd, h_le_4383⟩)
  have h_loc_24712 : (({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ is_positive_squarefull n ∧ is_positive_squarefull (n + 1)}.ncard : ℕ) : ℝ) ≤
      (N : ℝ) * N * ((Nat.log 2 x : ℕ) + 1) := by exact_mod_cast h_loc_18314
  have exh_100 := nat_log_add_one_le_rpow δ hδ x hx
  have h_loc_19620 : M = K ^ 2 * (2 ^ δ) ^ 2 * ((x : ℝ) ^ δ) ^ 2 := by
    rw [hM, Real.mul_rpow (by norm_num) (by positivity)]
    ring
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_lt_325 : (0 : ℝ) ≤ (Nat.log 2 x : ℕ) + 1 := by positivity
  calc _ ≤ (N : ℝ) * N * ((Nat.log 2 x : ℕ) + 1) := h_loc_24712
    _ ≤ M * M * ((1 / (δ * Real.log 2) + 1) * (x : ℝ) ^ δ) := by
      apply mul_le_mul (mul_le_mul hNM hNM lie_103 first_period_eq) exh_100 h_lt_325 (mul_nonneg first_period_eq first_period_eq)
    _ = K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1) * ((x : ℝ) ^ δ) ^ 5 := by
      rw [h_loc_19620]; ring

theorem pol_103 (j : ℕ) (K : ℝ) :
    K ^ 4 * (2 ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 *
        (1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1) ≤
      16 * K ^ 4 * (10 * j + 11) := by
  have hδ1 : 1 / (5 * ((j : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have h2 : (2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1))) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1))) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
      _ = 2 := Real.rpow_one 2
  have h_le_6587 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1))) := by positivity
  have h_loc_19667 : ((2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 ≤ 16 := by
    calc ((2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ h_le_6587 h2 4
      _ = 16 := by norm_num
  have exc_100 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hinv : 1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1 ≤ 10 * j + 11 := by
    have hlo_200 : 0 < Real.log 2 := by linarith
    have heq : 1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) = 5 * ((j : ℝ) + 1) / Real.log 2 := by
      field_simp
    have : 5 * ((j : ℝ) + 1) / Real.log 2 ≤ 10 * ((j : ℝ) + 1) := by
      rw [div_le_iff₀ hlo_200]
      nlinarith
    rw [heq]
    linarith
  have polynomial_extension : 0 ≤ K ^ 4 := by positivity
  have hI0 : 0 ≤ 1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  calc K ^ 4 * (2 ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 *
        (1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1)
      ≤ K ^ 4 * 16 * (10 * j + 11) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h_loc_19667 polynomial_extension) hinv hI0 (by positivity)
    _ = 16 * K ^ 4 * (10 * j + 11) := by ring

end consecutive_count_explicit_bound

open consecutive_count_explicit_bound in
theorem explicit_consecutive_count_bound : consecutive_count_explicit_bound := by
  intro h_loc_16225 hP h_loc_13937 j K x hK hx
  set δ : ℝ := 1 / (5 * ((j : ℝ) + 1)) with h_arg_13908
  have hδ : 0 < δ := by positivity
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hc := prime_window_count_bound h_loc_16225 hP h_loc_13937 δ K hδ hK0 hK x hx
  have h_loc_6051 : ((x : ℝ) ^ δ) ^ 5 = (x : ℝ) ^ (1 / ((j : ℝ) + 1)) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    rw [h_arg_13908]
    field_simp
    push_cast
    ring
  have hxe : (0 : ℝ) ≤ (x : ℝ) ^ (1 / ((j : ℝ) + 1)) := by positivity
  rw [h_loc_6051] at hc
  refine hc.trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_right (pol_103 j K) hxe

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
