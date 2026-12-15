import P.TangentMinorCrossIdentity_M82031

open scoped ENNReal

namespace w_arith.witt_lift_polynomial_condition

private theorem tsum_indicator_lt (r : ℕ → Prop) [DecidablePred r] (n : ℕ)
    (a : ℝ≥0∞) (hr : ∀ c, r c ↔ c < n) : ∑' c, (if r c then a else 0) = n * a := by
  simp only [hr]
  rw [tsum_eq_sum (s := Finset.range n) fun c hc => by simp_all,
    Finset.sum_ite_of_true fun c hc => Finset.mem_range.mp hc]
  simp [nsmul_eq_mul]

private theorem tsum_subtype_eq_tsum_ite {γ : Type*} (r : γ → Prop) [DecidablePred r]
    (F : γ → ℝ≥0∞) : ∑' x : {x // r x}, F x.1 = ∑' x, if r x then F x else 0 :=
  (tsum_subtype {x | r x} F).trans (tsum_congr fun x => by simp [Set.indicator_apply])

private theorem tsum_mul_tsum_prod {β γ : Type*} (f : β → ℝ≥0∞) (g : γ → ℝ≥0∞) :
    (∑' a, f a) * ∑' b, g b = ∑' norm_bound_operator_action : β × γ, f norm_bound_operator_action.1 * g norm_bound_operator_action.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]

private theorem tsum_restricted_product_factor {ι β : Type*} (r : ι × β → Prop)
    [DecidablePred r] (w : β → ℝ≥0∞) :
    ∑' x : {x : ι × β × β // r (x.1, x.2.1)}, w x.1.2.1 * w x.1.2.2 =
      (∑' z : ι × β, if r z then w z.2 else 0) * ∑' b, w b := by
  rw [tsum_subtype_eq_tsum_ite (fun x : ι × β × β => r (x.1, x.2.1)) fun x => w x.2.1 * w x.2.2,
    tsum_mul_tsum_prod,
    ← (Equiv.prodAssoc ι β β).symm.tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [Equiv.prodAssoc_symm_apply]
  split_ifs <;> simp

private theorem tsum_lt_eq_sub_mul {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' z : ℕ × β, (if z.1 + u z.2 < X then w z.2 else 0) =
      ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun a => tsum_indicator_lt _ (X - u a) (w a) fun c => by
    dsimp only; omega

private theorem pair_weight_tsum_bound {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' x : {x : ℕ × β × β // x.1 + u x.2.1 + u x.2.2 ≤ X}, w x.1.2.1 * w x.1.2.2 =
      ∑' norm_bound_operator_action : β × β, ((X + 1 - (u norm_bound_operator_action.1 + u norm_bound_operator_action.2) : ℕ) : ℝ≥0∞) * (w norm_bound_operator_action.1 * w norm_bound_operator_action.2) := by
  rw [tsum_subtype_eq_tsum_ite (fun x : ℕ × β × β => x.1 + u x.2.1 + u x.2.2 ≤ X)
    fun x => w x.2.1 * w x.2.2]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun norm_bound_operator_action =>
    tsum_indicator_lt _ (X + 1 - (u norm_bound_operator_action.1 + u norm_bound_operator_action.2)) (w norm_bound_operator_action.1 * w norm_bound_operator_action.2) fun c => by
      dsimp only; omega

private theorem excess_weight_tsum_decomposition {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (Y V : ℕ) :
    ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) =
      ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) := by
  rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    exact tsum_congr fun a =>
      tsum_indicator_lt _ (u a - (Y + V)) (w a) fun s => by dsimp only; omega
  · rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_prod']

private theorem truncated_weight_tsum_le {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞)
    (X Y V : ℕ) (hX : Y + V = X) (R : ℝ≥0∞)
    (h_loc_23654 : ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) ≤
      R * ∑' a, w a) :
    ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a + ∑' a, (u a : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) ≤
      (X + R) * ∑' a, w a := by
  subst hX
  have h_loc_17230 : ∑' a, ((Y + V - u a : ℕ) : ℝ≥0∞) * w a + ∑' a, (u a : ℝ≥0∞) * w a =
      ((Y + V : ℕ) : ℝ≥0∞) * ∑' a, w a + ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine tsum_congr fun a => ?_
    rw [← add_mul, ← add_mul]
    congr 1
    exact_mod_cast (show Y + V - u a + u a = Y + V + (u a - (Y + V)) by omega)
  rw [h_loc_17230, add_assoc, add_mul, ← excess_weight_tsum_decomposition]
  gcongr

private theorem pair_moment_tsum_estimate {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (M : ℕ) :
    ((M + 1 : ℕ) : ℝ≥0∞) * ((∑' a, w a) * ∑' a, w a) ≤
      ∑' norm_bound_operator_action : β × β, ((M + 1 - (u norm_bound_operator_action.1 + u norm_bound_operator_action.2) : ℕ) : ℝ≥0∞) * (w norm_bound_operator_action.1 * w norm_bound_operator_action.2) +
        ((∑' a, (u a : ℝ≥0∞) * w a) * ∑' a, w a + (∑' a, w a) * ∑' a, (u a : ℝ≥0∞) * w a) := by
  rw [tsum_mul_tsum_prod w w, tsum_mul_tsum_prod, tsum_mul_tsum_prod,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun norm_bound_operator_action => ?_
  have h_loc_18314 : ((M + 1 : ℕ) : ℝ≥0∞) ≤
      ((M + 1 - (u norm_bound_operator_action.1 + u norm_bound_operator_action.2) : ℕ) : ℝ≥0∞) + u norm_bound_operator_action.1 + u norm_bound_operator_action.2 := by
    exact_mod_cast (le_tsub_add.trans (add_assoc _ _ _).symm.le)
  calc _ ≤ (((M + 1 - (u norm_bound_operator_action.1 + u norm_bound_operator_action.2) : ℕ) : ℝ≥0∞) + u norm_bound_operator_action.1 + u norm_bound_operator_action.2) * (w norm_bound_operator_action.1 * w norm_bound_operator_action.2) := by
        gcongr
    _ = _ := by ring

private theorem log_exp_bound_nonneg (m D i : ℕ) {T : ℝ} (hT : 0 < T) : 0 ≤ weighted_level_bound m D i T := by
  unfold weighted_level_bound
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-(i : ℝ) / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hT.le)
  have exh_100 : Real.log (1 - Real.exp (-(i : ℝ) / T)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(i : ℝ) / T)])
  have hneg : 0 ≤ -T * Real.log (1 - Real.exp (-(i : ℝ) / T)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) exh_100
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (add_nonneg hneg (by positivity))

private theorem interpolation_weight_lower_bound {q p m D i N : ℕ} {T μ : ℝ} (hq : 2 ≤ q) (hT : 0 < T) (hμ0 : 0 ≤ μ)
    (hμ : (p : ℝ) ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ) (h_loc_2028 : FiniteMeasureScaleBounds q m D i N T) :
    (q : ℝ≥0∞) * (((D + i) * p ^ m : ℕ) + ENNReal.ofReal ((p : ℝ) ^ m * weighted_level_bound m D i T)) ≤
      ((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal μ := by
  unfold FiniteMeasureScaleBounds at h_loc_2028
  have hpc := log_exp_bound_nonneg m D i hT
  have h_loc_17422 : (q : ℝ) * ((((D + i) * p ^ m : ℕ) : ℝ) + (p : ℝ) ^ m * weighted_level_bound m D i T) ≤
      ((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ := by
    have rat_norm_inv_two_le_one : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 := mul_le_mul_of_nonneg_right h_loc_2028 (pow_nonneg (Nat.cast_nonneg p) m)
    have h2 := mul_le_mul_of_nonneg_left hμ (sub_nonneg.mpr rat_norm_inv_two_le_one)
    rw [Nat.cast_sub hq]
    push_cast
    linarith
  calc _ = ENNReal.ofReal
        ((q : ℝ) * ((((D + i) * p ^ m : ℕ) : ℝ) + (p : ℝ) ^ m * weighted_level_bound m D i T)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg q),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ) :=
        ENNReal.ofReal_le_ofReal h_loc_17422
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private theorem weighted_dimension_comparison {q M : ℕ} {A B K k X R U Z : ℝ≥0∞} (hq : 2 ≤ q) (h_diff : Z ≠ 0)
    (h_loc_11800 : Z ≠ ⊤) (hk : k ≠ ⊤) (hK : K = k * Z) (h_exists_120 : A + K + B ≤ (X + R) * Z)
    (h_loc_2028 : q * (X + R) ≤ M + ((q - 2 : ℕ) : ℝ≥0∞) * k)
    (hU : ((M + 1 : ℕ) : ℝ≥0∞) * (Z * Z) ≤ U + (K * Z + Z * K)) :
    q * (A * Z + B * Z) < U := by
  have hne_109 : K * Z ≠ ⊤ := hK ▸ ENNReal.mul_ne_top (ENNReal.mul_ne_top hk h_loc_11800) h_loc_11800
  have hle : q * (A * Z + B * Z) + q * (K * Z) ≤
      (M : ℝ≥0∞) * (Z * Z) + ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) :=
    calc q * (A * Z + B * Z) + q * (K * Z) = q * ((A + K + B) * Z) := by ring
      _ ≤ q * ((X + R) * Z * Z) := by gcongr
      _ = (q * (X + R)) * (Z * Z) := by ring
      _ ≤ ((M : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * k) * (Z * Z) := by gcongr
      _ = _ := by rw [hK]; ring
  have h_loc_8224 : (q : ℝ≥0∞) = 2 + ((q - 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show q = 2 + (q - 2) by omega)
  have h_le_2141 : q * (A * Z + B * Z) + 2 * (K * Z) ≤ (M : ℝ≥0∞) * (Z * Z) := by
    refine (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (q - 2)) hne_109)).mp ?_
    calc _ = q * (A * Z + B * Z) + q * (K * Z) := by rw [h_loc_8224]; ring
      _ ≤ _ := hle
  have h_le_4271 : (M : ℝ≥0∞) * (Z * Z) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top h_loc_11800 h_loc_11800)
  refine lt_of_add_lt_add_right (a := 2 * (K * Z)) ?_
  calc _ ≤ (M : ℝ≥0∞) * (Z * Z) := h_le_2141
    _ < (M : ℝ≥0∞) * (Z * Z) + Z * Z := ENNReal.lt_add_right h_le_4271 (mul_ne_zero h_diff h_diff)
    _ = ((M + 1 : ℕ) : ℝ≥0∞) * (Z * Z) := by push_cast; ring
    _ ≤ _ := hU
    _ = _ := by ring

theorem nonnegative_norm_estimate : extended_nonnegative_convergence := by
  intro h_loc_21451 h_loc_23654 q p m D i N T hq hp hT hm hi h_loc_2028
  obtain ⟨h_diff, h_loc_11800, μ, hμ0, hμ, hK⟩ := h_loc_21451 p m T hp hT
  set w : (Fin m → ℕ) → ℝ≥0∞ := fun a => tangent_minor_cross_identity p m T ^ finsum_over_fiber_eq_base_add_ite p a
  have h_le_2504 : ∑' x : wit_100 p m D i, tangent_minor_cross_identity p m T ^ (finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2) =
      (∑' a, (((D + i) * p ^ m - compare_local_measure_profiles p a : ℕ) : ℝ≥0∞) * w a) * lie_word_functional_of_graph_condition p m T := by
    simp only [pow_add]
    exact (tsum_restricted_product_factor
      (fun z : ℕ × (Fin m → ℕ) => z.1 + compare_local_measure_profiles p z.2 < (D + i) * p ^ m) w).trans
      (by rw [tsum_lt_eq_sub_mul]; rfl)
  have h_loc_24474 : ∑' x : idempotent_transform_condition p m D i, tangent_minor_cross_identity p m T ^ (finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2) =
      (∑' z : (ℕ × ℕ) × (Fin m → ℕ), if D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) <
        compare_local_measure_profiles p z.2 then w z.2 else 0) * lie_word_functional_of_graph_condition p m T := by
    simp only [pow_add]
    exact tsum_restricted_product_factor (fun z : (ℕ × ℕ) × (Fin m → ℕ) =>
      D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < compare_local_measure_profiles p z.2) w
  have h_loc_9284 : ∑' x : bid_100 p m N, tangent_minor_cross_identity p m T ^ (finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2) =
      ∑' norm_bound_operator_action : (Fin m → ℕ) × (Fin m → ℕ),
        ((N * p ^ m + 1 - (compare_local_measure_profiles p norm_bound_operator_action.1 + compare_local_measure_profiles p norm_bound_operator_action.2) : ℕ) : ℝ≥0∞) * (w norm_bound_operator_action.1 * w norm_bound_operator_action.2) := by
    simp only [pow_add]
    exact pair_weight_tsum_bound (compare_local_measure_profiles p) w (N * p ^ m)
  rw [h_le_2504, h_loc_24474]
  refine weighted_dimension_comparison hq h_diff h_loc_11800 ENNReal.ofReal_ne_top hK
    (truncated_weight_tsum_le (compare_local_measure_profiles p) w ((D + i) * p ^ m) (D * p ^ m) (i * p ^ m)
      (add_mul D i (p ^ m)).symm _ (h_loc_23654 p m D i T hp hT hm hi))
    (interpolation_weight_lower_bound hq hT hμ0 hμ h_loc_2028) ?_
  rw [h_loc_9284]
  exact pair_moment_tsum_estimate (compare_local_measure_profiles p) w (N * p ^ m)

end w_arith.witt_lift_polynomial_condition
