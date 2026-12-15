import P.TangentMinorCrossIdentity_M82031

open scoped ENNReal BigOperators

namespace w_arith.witt_lift_polynomial_condition

private lemma tsum_indicator_lt_1 (r : ℕ → Prop) [DecidablePred r] (n : ℕ) (a : ℝ≥0∞)
    (h : ∀ c, r c ↔ c < n) : ∑' c, (if r c then a else 0) = n * a := by
  have hf : (fun c => if r c then a else 0) = fun c => if c < n then a else 0 := by
    funext c
    simp only [h c]
  rw [hf, tsum_eq_sum (s := Finset.range n) (fun c hc => by simp_all)]
  rw [Finset.sum_ite_of_true fun c hc => Finset.mem_range.mp hc]
  simp [nsmul_eq_mul]

private lemma tsum_subtype_eq_indicator {γ : Type*} (r : γ → Prop) [DecidablePred r] (F : γ → ℝ≥0∞) :
    ∑' x : {x // r x}, F x.1 = ∑' x, if r x then F x else 0 :=
  (tsum_subtype {x | r x} F).trans (tsum_congr fun x => by simp [Set.indicator_apply])

private lemma tsum_triple_mul {ι β : Type*} (g : ι × β → ℝ≥0∞) (h : β → ℝ≥0∞) :
    ∑' x : ι × β × β, g (x.1, x.2.1) * h x.2.2 = (∑' x : ι × β, g x) * ∑' b, h b := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]
  exact ((Equiv.prodAssoc ι β β).tsum_eq fun x => g (x.1, x.2.1) * h x.2.2).symm

private lemma weighted_tsum_factorization {ι β : Type*} (r : ι × β → Prop) [DecidablePred r] (w : β → ℝ≥0∞) :
    ∑' x : {x : ι × β × β // r (x.1, x.2.1)}, w x.1.2.1 * w x.1.2.2 =
      (∑' z : ι × β, if r z then w z.2 else 0) * ∑' b, w b := by
  rw [tsum_subtype_eq_indicator (fun x : ι × β × β => r (x.1, x.2.1)) fun x => w x.2.1 * w x.2.2]
  rw [← tsum_triple_mul (fun z : ι × β => if r z then w z.2 else 0) w]
  refine tsum_congr fun x => ?_
  split_ifs <;> simp

private lemma tsum_weight_shift_lt {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' z : ℕ × β, (if z.1 + u z.2 < X then w z.2 else 0) = ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun a => tsum_indicator_lt_1 _ (X - u a) (w a) fun c => by dsimp only; omega

private lemma mul_tsum_eq_tsum_prod {β : Type*} (f g : β → ℝ≥0∞) :
    (∑' a, f a) * ∑' b, g b = ∑' norm_bound_operator_action : β × β, f norm_bound_operator_action.1 * g norm_bound_operator_action.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]

private lemma tsum_weight_pair_shift_le {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' x : {x : ℕ × β × β // x.1 + u x.2.1 + u x.2.2 ≤ X}, w x.1.2.1 * w x.1.2.2 =
      ∑' norm_bound_operator_action : β × β, ((X + 1 - (u norm_bound_operator_action.1 + u norm_bound_operator_action.2) : ℕ) : ℝ≥0∞) * (w norm_bound_operator_action.1 * w norm_bound_operator_action.2) := by
  rw [tsum_subtype_eq_indicator (fun x : ℕ × β × β => x.1 + u x.2.1 + u x.2.2 ≤ X)
    fun x => w x.2.1 * w x.2.2]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun norm_bound_operator_action =>
    tsum_indicator_lt_1 _ (X + 1 - (u norm_bound_operator_action.1 + u norm_bound_operator_action.2)) (w norm_bound_operator_action.1 * w norm_bound_operator_action.2) fun c => by
      dsimp only; omega

private lemma tsum_split_first_multiplier {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (Y V : ℕ) :
    ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) =
      ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) := by
  rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    exact tsum_congr fun a => tsum_indicator_lt_1 _ (u a - (Y + V)) (w a) fun s => by
      dsimp only; omega
  · rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_prod']

private lemma log_exp_bound_nonneg (m D i : ℕ) {T : ℝ} (hT : 0 < T) : 0 ≤ weighted_level_bound m D i T := by
  unfold weighted_level_bound
  have he : Real.exp (-(i : ℝ) / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hT.le)
  have hl : Real.log (1 - Real.exp (-(i : ℝ) / T)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(i : ℝ) / T)])
  have exh_100 : 0 ≤ -T * Real.log (1 - Real.exp (-(i : ℝ) / T)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hl
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (add_nonneg exh_100 (by positivity))

theorem nonnegative_norm_estimate : extended_nonnegative_convergence := by
  intro h_loc_21451 h_loc_23654 q p m D i N T hq hp hT hm hi h_loc_2028
  obtain ⟨h_diff, h_loc_11800, μ, hμ0, hμ, hK⟩ := h_loc_21451 p m T hp hT
  have h_loc_14038 := h_loc_23654 p m D i T hp hT hm hi
  set y := tangent_minor_cross_identity p m T with hy
  set w : (Fin m → ℕ) → ℝ≥0∞ := fun a => y ^ finsum_over_fiber_eq_base_add_ite p a with hw
  set Z := lie_word_functional_of_graph_condition p m T with int_109
  have h_loc_4923 : Z = ∑' a, w a := rfl
  set K := ∑' a, (compare_local_measure_profiles p a : ℝ≥0∞) * w a with h_loc_10744
  have hK' : K = ENNReal.ofReal μ * Z := hK
  set X := (D + i) * p ^ m with hX
  set A := ∑' a, ((X - compare_local_measure_profiles p a : ℕ) : ℝ≥0∞) * w a with hA
  set subgroup_coefficient_ring := ∑' z : (ℕ × ℕ) × (Fin m → ℕ),
    (if D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < compare_local_measure_profiles p z.2 then w z.2 else 0) with h_loc_19980
  set R := ENNReal.ofReal ((p : ℝ) ^ m * weighted_level_bound m D i T) with hR
  have h_le_2504 : ∑' x : wit_100 p m D i, y ^ (finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2) = A * Z := by
    simp only [pow_add]
    exact (weighted_tsum_factorization (fun z : ℕ × (Fin m → ℕ) => z.1 + compare_local_measure_profiles p z.2 < X) w).trans
      (by rw [tsum_weight_shift_lt]; rfl)
  have h_loc_24474 : ∑' x : idempotent_transform_condition p m D i, y ^ (finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2) = subgroup_coefficient_ring * Z := by
    simp only [pow_add]
    exact weighted_tsum_factorization (fun z : (ℕ × ℕ) × (Fin m → ℕ) =>
      D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < compare_local_measure_profiles p z.2) w
  have h_loc_9284 : ∑' x : bid_100 p m N, y ^ (finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2) =
      ∑' norm_bound_operator_action : (Fin m → ℕ) × (Fin m → ℕ),
        ((N * p ^ m + 1 - (compare_local_measure_profiles p norm_bound_operator_action.1 + compare_local_measure_profiles p norm_bound_operator_action.2) : ℕ) : ℝ≥0∞) * (w norm_bound_operator_action.1 * w norm_bound_operator_action.2) := by
    simp only [pow_add]
    exact tsum_weight_pair_shift_le (compare_local_measure_profiles p) w (N * p ^ m)
  have h_le_8445 : A + K + subgroup_coefficient_ring ≤ (X + R) * Z := by
    have h1 : A + K = X * Z + ∑' a, ((compare_local_measure_profiles p a - X : ℕ) : ℝ≥0∞) * w a := by
      rw [h_loc_4923, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
      refine tsum_congr fun a => ?_
      rw [← add_mul, ← add_mul]
      congr 1
      exact_mod_cast (show X - compare_local_measure_profiles p a + compare_local_measure_profiles p a = X + (compare_local_measure_profiles p a - X) by omega)
    have hsplit := tsum_split_first_multiplier (compare_local_measure_profiles p) w (D * p ^ m) (i * p ^ m)
    rw [show D * p ^ m + i * p ^ m = X by rw [hX]; ring] at hsplit
    calc A + K + subgroup_coefficient_ring = X * Z + (∑' a, ((compare_local_measure_profiles p a - X : ℕ) : ℝ≥0∞) * w a + subgroup_coefficient_ring) := by
          rw [h1, add_assoc]
      _ ≤ X * Z + R * Z := by
          gcongr
          rw [h_loc_19980, ← hsplit]
          exact h_loc_14038
      _ = (X + R) * Z := by rw [add_mul]
  have h_loc_17422 : (q : ℝ≥0∞) * (X + R) ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal μ := by
    have hpc := log_exp_bound_nonneg m D i hT
    have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ m := by positivity
    have rat_norm_inv_two_le_one : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have key : (q : ℝ) * ((X : ℝ) + (p : ℝ) ^ m * weighted_level_bound m D i T) ≤
        ((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ := by
      rw [hX]
      push_cast [Nat.cast_sub hq]
      unfold FiniteMeasureScaleBounds at h_loc_2028
      have h1 := mul_le_mul_of_nonneg_right h_loc_2028 hp0
      have h2 := mul_le_mul_of_nonneg_left hμ (show (0 : ℝ) ≤ q - 2 by linarith)
      linarith
    calc (q : ℝ≥0∞) * (X + R) = ENNReal.ofReal ((q : ℝ) * ((X : ℝ) + (p : ℝ) ^ m * weighted_level_bound m D i T)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ) := ENNReal.ofReal_le_ofReal key
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hU : ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) * (Z * Z) ≤
      ∑' x : bid_100 p m N, y ^ (finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2) + (K * Z + Z * K) := by
    rw [h_loc_9284, h_loc_10744, h_loc_4923, mul_tsum_eq_tsum_prod w w, mul_tsum_eq_tsum_prod, mul_tsum_eq_tsum_prod,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun norm_bound_operator_action => ?_
    have hc : ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) ≤
        ((N * p ^ m + 1 - (compare_local_measure_profiles p norm_bound_operator_action.1 + compare_local_measure_profiles p norm_bound_operator_action.2) : ℕ) : ℝ≥0∞) + compare_local_measure_profiles p norm_bound_operator_action.1 + compare_local_measure_profiles p norm_bound_operator_action.2 := by
      exact_mod_cast (le_tsub_add.trans (add_assoc _ _ _).symm.le)
    calc _ ≤ (((N * p ^ m + 1 - (compare_local_measure_profiles p norm_bound_operator_action.1 + compare_local_measure_profiles p norm_bound_operator_action.2) : ℕ) : ℝ≥0∞) + compare_local_measure_profiles p norm_bound_operator_action.1 + compare_local_measure_profiles p norm_bound_operator_action.2) *
          (w norm_bound_operator_action.1 * w norm_bound_operator_action.2) := by gcongr
      _ = _ := by ring
  have hne_109 : K * Z ≠ ⊤ := by
    rw [hK']
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_loc_11800) h_loc_11800
  rw [h_le_2504, h_loc_24474]
  have h1 : q * (A * Z + subgroup_coefficient_ring * Z) + q * (K * Z) ≤
      ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) + ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) :=
    calc q * (A * Z + subgroup_coefficient_ring * Z) + q * (K * Z) = q * ((A + K + subgroup_coefficient_ring) * Z) := by ring
      _ ≤ q * ((X + R) * Z * Z) := by gcongr
      _ = (q * (X + R)) * (Z * Z) := by ring
      _ ≤ (((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal           μ) * (Z * Z) :=
          by gcongr
      _ = _ := by rw [hK']; ring
  have rat_norm_inv_two_le_one : (q : ℝ≥0∞) = 2 + ((q - 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show q = 2 + (q - 2) by omega)
  have h2 : q * (A * Z + subgroup_coefficient_ring * Z) + 2 * (K * Z) ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) := by
    have eva_108 : ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hne_109
    refine (ENNReal.add_le_add_iff_right eva_108).mp ?_
    calc _ = q * (A * Z + subgroup_coefficient_ring * Z) + q * (K * Z) := by rw [rat_norm_inv_two_le_one]; ring
      _ ≤ _ := h1
  have h_loc_11407 : ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top h_loc_11800 h_loc_11800)
  have h3 : q * (A * Z + subgroup_coefficient_ring * Z) + 2 * (K * Z) <
      ∑' x : bid_100 p m N, y ^ (finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2) + 2 * (K * Z) :=
    calc _ ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) := h2
      _ < ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) + Z * Z := ENNReal.lt_add_right h_loc_11407 (mul_ne_zero h_diff h_diff)
      _ = ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) * (Z * Z) := by push_cast; ring
      _ ≤ _ := hU
      _ = _ := by ring
  exact lt_of_add_lt_add_right h3

end w_arith.witt_lift_polynomial_condition
