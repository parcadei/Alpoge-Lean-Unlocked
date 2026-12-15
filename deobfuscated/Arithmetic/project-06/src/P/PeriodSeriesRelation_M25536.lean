import P.ModelLiftingPrinciples_M89658

namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

variable {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n)

private theorem scale_parameter_nonneg_1 (hU : L.ScaleSeparationBounds) : 0 ≤ L.x :=
  le_trans (Nat.cast_nonneg _) hU.size.2.2.2

private theorem scale_parameter_nonneg (hU : L.ScaleSeparationBounds) : 0 ≤ L.J := by
  have hx := scale_parameter_nonneg_1 L hU
  have hH := hU.size.2.2.1
  have hpos : (0 : ℝ) ≤ (L.U : ℝ) ^ 36 := by positivity
  have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem three_mul_scale_le (hU : L.ScaleSeparationBounds) : 3 * L.x ≤ L.J := by
  have hx := scale_parameter_nonneg_1 L hU
  have hH := hU.size.2.2.1
  have h_loc_18083 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.hundred_le_u_of_scale_separation.1
  have h3 : (3 : ℝ) ≤ (L.U : ℝ) ^ 36 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem scale_kappa_nonneg (hU : L.ScaleSeparationBounds) : 0 ≤ L.κ₁ := by
  have h := hU.lam.2.1
  have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 / 3 := by positivity
  have : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
  unfold ArithmeticScaleData.κ₁
  linarith

private theorem weighted_log_sum_nonneg (hU : L.ScaleSeparationBounds) : 0 ≤ L.local_log_height := by
  have := scale_parameter_nonneg L hU
  unfold ArithmeticScaleData.local_log_height
  positivity

private theorem lift_mono_bounds (hB : prime_degree_condition_3) (hU : L.ScaleSeparationBounds) {z : ℝ} {a : Unit × Fin n → NNReal}
    {D D' : ℝ} {c c' : ℕ} (hD : D ≤ D') (hc : c ≤ c')
    (h : L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.Pol_101)) a D c) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.Pol_101)) a D' c' := by
  have hh : 0 ≤ L.h := by
    have := scale_parameter_nonneg L hU
    unfold ArithmeticScaleData.h
    positivity
  have hcast : (c : ℝ) * L.h ≤ (c' : ℝ) * L.h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh
  exact (((hB L hU).2 _ _).2 _ _ _ h).1 D' c' (by linarith) hc

private theorem constant_projective_direction (P : A.IntegralFieldRealization) : projective_direction_relation P fun _ _ : Unit => (1 : A.Pol_101) := by
  unfold projective_direction_relation IntegralDifferentialBasis
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem quadratic_factor_le (K a b a' : ℕ) (hK : 5 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ a') :
    K * a - 5 + (K * b - 5) + 5 ≤ K * a' - 5 := by
  have h1 : K * a + K * b ≤ K * a' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
  have h2 : 5 ≤ K * b := le_trans hK (Nat.le_mul_of_pos_right _ hb)
  have h3 : 5 ≤ K * a := le_trans hK (Nat.le_mul_of_pos_right _ ha)
  omega

private theorem add_powers_le_large_power (p j : ℕ) :
    (p + 1) ^ (j + 1) + (p + 1) ^ j ≤ (p + 1 + 1) ^ (j + 1) := by
  have : (p + 1) ^ j ≤ (p + 1 + 1) ^ j := Nat.pow_le_pow_left (by omega) _
  calc (p + 1) ^ (j + 1) + (p + 1) ^ j = (p + 1 + 1) * (p + 1) ^ j := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ j := Nat.mul_le_mul_left _ this
    _ = (p + 1 + 1) ^ (j + 1) := by ring

private theorem period_series_relation (p : ℕ) (j : Fin n) :
    6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * n * (p + 1) ^ n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hj : (p + 1) ^ ((j : ℕ) + 1) ≤ (p + 1) ^ n := Nat.pow_le_pow_right (by omega) j.isLt
  calc 6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * (p + 1) ^ ((j : ℕ) + 1) := Nat.sub_le _ _
    _ ≤ 6 * (p + 1) ^ n := Nat.mul_le_mul_left _ hj
    _ ≤ 6 * (n * (p + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    _ = 6 * n * (p + 1) ^ n := by ring

private theorem lift_of_base_reduction (hB : prime_degree_condition_3) (hD : prime_arithmetic_hypothesis) (hU : L.ScaleSeparationBounds) (hN : 2 ≤ L.N)
    (p : ℕ) : 6 * n * (p + 1) ^ n ≤ L.U → ∀ (z : ℝ) (j : Fin n), 2 ^ p * (10 * L.x) ≤ z →
    z ≤ 2 * L.J → (∀ z' ∈ ArithmeticScaleData.complex_matrix_reduction_consequences L.x p z, L.Base z') →
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.Pol_101)) (Pi.single ((), j) 1)
      (((j : ℕ) + 1) * L.κ₁ * z) (6 * (p + 1) ^ ((j : ℕ) + 1) - 5) := by
  have hx := scale_parameter_nonneg_1 L hU
  have hκ := scale_kappa_nonneg L hU
  induction p with
  | zero =>
    intro _ z j hz _ h_loc_17243
    have hz' : 10 * L.x ≤ z := by simpa using hz
    have hmem : z ∈ ArithmeticScaleData.complex_matrix_reduction_consequences L.x 0 z := by simp [ArithmeticScaleData.complex_matrix_reduction_consequences]
    have hb := (hB L hU).1 z (by linarith) (h_loc_17243 z hmem) j
    rw [show 6 * (0 + 1) ^ ((j : ℕ) + 1) - 5 = 1 by simp]
    exact lift_mono_bounds L hB hU (mul_nonneg (mul_nonneg (by positivity) hκ) (by linarith)) le_rfl hb
  | succ p ih =>
    intro hp z j hz hzJ h_loc_17243
    have hp' : 6 * n * (p + 1) ^ n ≤ L.U :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hp
    have h_loc_12155 := three_mul_scale_le L hU
    have ten_101 : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    have hq : 10 * L.x ≤ 2 ^ p * (10 * L.x) := le_mul_of_one_le_left (by linarith) ten_101
    have hz2 : 2 ^ p * (10 * L.x) ≤ z / 2 := by rw [pow_succ] at hz; linarith
    have hm : ((ArithmeticScaleData.encard_ge_of_short_vector z : ℕ) : ℝ) ≤ Real.exp (z / 2) :=
      Nat.floor_le (Real.exp_pos _).le
    have exh_100 : Real.log (ArithmeticScaleData.encard_ge_of_short_vector z) ≤ z / 2 := by
      rcases Nat.eq_zero_or_pos (ArithmeticScaleData.encard_ge_of_short_vector z) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · calc Real.log (ArithmeticScaleData.encard_ge_of_short_vector z) ≤ Real.log (Real.exp (z / 2)) :=
            Real.log_le_log (by exact_mod_cast h) hm
          _ = z / 2 := Real.log_exp _
    have hle_124 : 0 ≤ Real.log (ArithmeticScaleData.encard_ge_of_short_vector z) := Real.log_natCast_nonneg _
    have ih₁ := ih hp' (z / 2 + 3 * L.x) j (by linarith) (by linarith) fun z' hz' =>
      h_loc_17243 z' (by simp only [ArithmeticScaleData.complex_matrix_reduction_consequences, Finset.mem_union]; exact Or.inl hz')
    have ih₂ : ∀ i : Fin n, (i : ℕ) + 1 = j →
        L.Lift (fun _ : Unit => z - Real.log (ArithmeticScaleData.encard_ge_of_short_vector z)) (fun _ _ : Unit => (1 : A.Pol_101))
          (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (ArithmeticScaleData.encard_ge_of_short_vector z)))
          (6 * (p + 1) ^ (j : ℕ) - 5) := by
      intro i hi
      have := ih hp' (z - Real.log (ArithmeticScaleData.encard_ge_of_short_vector z)) i (by linarith) (by linarith)
        fun z' hz' =>
          h_loc_17243 z' (by simp only [ArithmeticScaleData.complex_matrix_reduction_consequences, Finset.mem_union]; exact Or.inr hz')
      rwa [hi] at this
    have exists_square_parameter_configuration := quadratic_factor_le 6 _ _ _ (by omega)
      (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) (add_powers_le_large_power p j)
    have hUc := le_trans (period_series_relation (p + 1) j) hp
    have hd := hD L hU z j _ _ hN (by linarith) hzJ (le_trans exists_square_parameter_configuration hUc) ih₁ ih₂
    exact lift_mono_bounds L hB hU le_rfl exists_square_parameter_configuration hd

private theorem nonmembership_relation : relation_of_nonmembership (n := n) (fun _ : Unit => (0 : ℕ)) = 0 := by
  funext q
  simp [relation_of_nonmembership]

private theorem relation_of_index_lt (k : ℕ) (hk : k < n) :
    relation_of_nonmembership (n := n) (fun _ : Unit => k + 1) = Pi.single ((), (⟨k, hk⟩ : Fin n)) 1 := by
  funext q
  rcases q with ⟨u, i⟩
  simp [relation_of_nonmembership, Pi.single_apply, Fin.ext_iff]

theorem nonnegative_finite_bound : auxiliary_core_condition_1 := by
  intro hB hD A n L hU p z hN hp hz hzJ h_loc_17243 j hj
  have hx := scale_parameter_nonneg_1 L hU
  have blo_104 := scale_parameter_nonneg L hU
  have h_loc_8439 : 0 ≤ z := le_trans (by positivity) hz
  have h_le_3117 := weighted_log_sum_nonneg L hU
  unfold ArithmeticScaleData.weighted_order_bound
  rcases Nat.eq_zero_or_pos j with rfl | h_lt_753
  · rw [nonmembership_relation]
    have h0 := ((hB L hU).2 (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.Pol_101))).1
      fun P => constant_projective_direction P
    refine lift_mono_bounds L hB hU ?_ (Nat.zero_le _) h0
    push_cast
    have : (0 : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.local_log_height := by positivity
    push_cast at this
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < n := by omega
    rw [relation_of_index_lt k hk]
    have h := lift_of_base_reduction L hB hD hU hN p hp z ⟨k, hk⟩ hz hzJ h_loc_17243
    refine lift_mono_bounds L hB hU ?_ (period_series_relation p ⟨k, hk⟩) h
    have analytic_bound_of_normalizer_reduction : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have h_le_1542 : 2 * n ≤ 6 * n * (p + 1) ^ n :=
      calc 2 * n ≤ 6 * n * 1 := by omega
        _ ≤ 6 * n * (p + 1) ^ n := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    have hC : (2 * n : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast h_le_1542
    have key : ((k : ℝ) + 1) * z ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J :=
      calc ((k : ℝ) + 1) * z ≤ n * (2 * L.J) := mul_le_mul analytic_bound_of_normalizer_reduction hzJ h_loc_8439 (Nat.cast_nonneg _)
        _ = (2 * n) * L.J := by ring
        _ ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J := mul_le_mul_of_nonneg_right hC blo_104
    have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
    have commutator_of_weight_vector := mul_le_mul_of_nonneg_right key hl
    have e1 : (((⟨k, hk⟩ : Fin n) : ℕ) + 1 : ℝ) * L.κ₁ * z =
        L.S.κ * (((k + 1 : ℕ) : ℝ) * z) + ((k : ℝ) + 1) * z * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold ArithmeticScaleData.κ₁
      push_cast
      ring
    have e2 : ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.local_log_height =
        ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold ArithmeticScaleData.local_log_height
      ring
    rw [e1, e2]
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
