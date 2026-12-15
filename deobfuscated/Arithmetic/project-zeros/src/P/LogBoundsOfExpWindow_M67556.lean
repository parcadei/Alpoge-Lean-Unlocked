module
public import P.ResidueDerivationData_M23050
public import P.SiegelUniformizationFstOfProd_M67785
public import P.ExistsUniformPairApproximationBound_M60352
public import P.ProfileComparisonTransfer_M01917
public import P.BoundedParameterSetAtZero_M54249
public import P.InvariantPairApproximationEstimate_M26940
public import P.LocalSizeAddLe_M30703
public import P.UniformizedNormSqLe_M92004
public import P.DistMidpointLe_M96460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

namespace ModularMeasure_7

theorem log_bounds_of_exp_window {T x : ℝ} (hT : 1 ≤ T)
    (log_terms_le_fractional_powers : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ))
    (hlo : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ x) (hhi : x ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) :
    T ^ (1 / 2000 : ℝ) ≤ Real.log x ∧ Real.log x ≤ T ^ (1 / 1000 : ℝ) := by
  have hE : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have adj_101 : 0 < T := by linarith
  constructor
  · calc T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hE hlo
  · calc Real.log x ≤ Real.log (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) := Real.log_le_log (hE.trans_le hlo) hhi
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; ring
      _ ≤ _ := log_terms_le_fractional_powers

theorem exists_separated_moduli_1 {T : ℝ} (hT : 4 ≤ T)
    (log_terms_le_fractional_powers : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (h_loc_17165 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q Q₂ : ℕ, 0 < Q ∧ 0 < Q₂ ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ)) ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ)) := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have number_field_polynomial_4 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (by positivity)
  have h_ne_zero_1243 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ pol_110
  have h_le_4120 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 := one_le_mul_of_one_le_of_one_le number_field_polynomial_4 h_ne_zero_1243
  have h_loc_22238 : (q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := by
    have tan_101 : (0 : ℝ) < q := by exact_mod_cast hq
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log tan_101).symm
      _ ≤ _ := Real.exp_le_exp.mpr h_loc_17165
  have h2 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by
    have h4 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    calc Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 / 2 := by linarith
      _ ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T / 2 := by linarith
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by ring
  obtain ⟨Q, h_le_947, h_loc_8283⟩ : ∃ Q : ℕ, (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 ∧
      Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 ≤ Q :=
    ⟨⌊Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2⌋₊, Nat.floor_le (by positivity), by
      have h1 := Nat.lt_floor_add_one (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2)
      linarith⟩
  obtain ⟨Q₂, h_lt_1235, h_loc_23761⟩ : ∃ Q₂ : ℕ, (Q : ℝ) * T ^ 10 ≤ Q₂ ∧ (Q₂ : ℝ) < Q * T ^ 10 + 1 :=
    ⟨⌈(Q : ℝ) * T ^ 10⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hC : 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have h := mul_le_mul (mul_le_mul h_le_4120 h_ne_zero_1243 zero_le_one (by positivity)) hT (by norm_num) (by positivity)
    calc (4 : ℝ) = 1 * 1 * 4 := by norm_num
      _ ≤ _ := h
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by
    calc (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 * T ^ 10 :=
          mul_le_mul_of_nonneg_right h_le_947 (by positivity)
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by ring
  have h_le_784 : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ Q := (le_mul_of_one_le_right (by positivity) h_ne_zero_1243).trans h_loc_8283
  have h_loc_969 : (Q : ℝ) ≤ Q * T ^ 10 := le_mul_of_one_le_right (by positivity) h_ne_zero_1243
  have h_ne_zero_368 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) h_le_784
  have h_loc_5274 : T ^ 11 ≤ T ^ 21 := pow_le_pow_right₀ pol_110 (by norm_num)
  have hEpos : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have h_loc_22335 : (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 :=
      mul_le_mul_of_nonneg_left h_loc_5274 hEpos.le
    have : 0 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 := by positivity
    linarith
  refine ⟨Q, Q₂, by exact_mod_cast h_ne_zero_368, by exact_mod_cast (lt_of_lt_of_le h_ne_zero_368 (h_loc_969.trans h_lt_1235)), ?_, h_lt_1235,
    log_bounds_of_exp_window pol_110 log_terms_le_fractional_powers h_le_784 h_loc_22335, log_bounds_of_exp_window pol_110 log_terms_le_fractional_powers (h_le_784.trans (h_loc_969.trans h_lt_1235)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right h_loc_22238 (by positivity)).trans h_loc_8283


theorem nonnegative_family_smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (t : ℝ≥0) :
    com_125.nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem ball_bound_smul_3 {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {a : ℕ → ℝ → ℝ≥0} (ha : transfer_invariant_valuation_predicate.is_ball_bound a) (t : ℝ≥0) :
    transfer_invariant_valuation_predicate.is_ball_bound (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q q' : ℕ} [NeZero q] [NeZero q']

theorem padic_condition_residue_difference : padic_coefficient_condition (fun a : ZMod q × ZMod q' => a.1 - ((a.2.val : ℕ) : ZMod q)) := by
  intro c
  have e : {a : ZMod q × ZMod q' // a.1 - ((a.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, h⟩
        simp only [Subtype.mk.injEq, Prod.mk.injEq, and_true]
        rw [← h]; ring
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

theorem invariant_pair_residue_bound (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {Q : ℕ} [NeZero Q] (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) (hq' : (q' : ℝ) * sc.T ^ 4 ≤ q) {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc Q a)
    {y : Inv_100 w (ZMod q × ZMod q')} {δ : ℝ}
    (h : Le (fun (B : ZMod Q) (d : ZMod q × ZMod q') =>
      B + (((d.1 - ((d.2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + ((d.2.val : ℕ) : ZMod Q)) J.toEquivariantApproximation.toInv_100 y δ) :
    Le (fun (B : ZMod Q) (d : ZMod q × ZMod q') => B + ((d.1.val : ℕ) : ZMod Q)) J.toEquivariantApproximation.toInv_100 y
      (δ + 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 1) := by
  refine ⟨fun d => (Equiv.addRight _).bijective, fun A X h_le_5470 => ?_⟩
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (v.1 - ((v.2.val : ℕ) : ZMod q), v.2)
      invFun := fun v => (v.1 + ((v.2.val : ℕ) : ZMod q), v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have hE : siegel_uniformization_1 (exi_114 A fun o => e (X o)) :=
    uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv ((Equiv.refl (ZMod Q)).prodCongr e)) _ h_le_5470
  obtain ⟨hA, h_loc_16937, hIE⟩ := uniform_pair_iff.1 hE
  obtain ⟨hX1, hβ, hI1⟩ := uniform_pair_iff.1 (show siegel_uniformization_1 (exi_114 (fun o => (X o).1 - (((X o).2.val : ℕ) : ZMod q))
    (fun o => (X o).2)) from h_loc_16937)
  have hκ : ∀ x : ZMod q', |(((x.val : ℕ) : ℤ) : ℝ)| * sc.T ^ 4 ≤ q := by
    intro x
    have hx : (x.val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt x).le
    have integral_base_eq : (0 : ℝ) ≤ sc.T ^ 4 := by positivity
    calc |(((x.val : ℕ) : ℤ) : ℝ)| * sc.T ^ 4 = (x.val : ℝ) * sc.T ^ 4 := by
          rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
      _ ≤ q' * sc.T ^ 4 := mul_le_mul_of_nonneg_right hx integral_base_eq
      _ ≤ q := hq'
  have hw := prime_power_residue_family_condition.AdelicIntegration_1.invariant_pair_approximation_estimate_3 hT h_loc_21966 hq J (A := A) (X := fun o => (X o).1 - (((X o).2.val : ℕ) : ZMod q))
    (β := fun o => (X o).2) hA hX1 hβ.1 (show Indep A (exi_114 _ _) from hIE) hI1 (fun x : ZMod q' => ((x.val : ℕ) : ℤ)) hκ
  have h1 := h.2 A X h_le_5470
  calc dist (J.toEquivariantApproximation.toInv_100.Y A ⊞₂ y.Y X)
        (J.toEquivariantApproximation.toInv_100.Y (fun o => A o + (((X o).1.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
      ≤ dist (J.toEquivariantApproximation.toInv_100.Y A ⊞₂ y.Y X) (J.toEquivariantApproximation.toInv_100.Y (fun o =>
            A o + ((((X o).1 - (((X o).2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + (((X o).2.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
        + dist (J.toEquivariantApproximation.toInv_100.Y (fun o =>
            A o + ((((X o).1 - (((X o).2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + (((X o).2.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
          (J.toEquivariantApproximation.toInv_100.Y (fun o => A o + (((X o).1.val : ℕ) : ZMod Q)) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ δ + 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
        refine add_le_add h1 ((dist_midpoint_le _ _ _).trans ?_)
        have hw' := hw
        simp only [Int.cast_natCast, sub_add_cancel] at hw'
        exact hw'


theorem small_power_and_square_bounds {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) :
    prime_power_residue_family_condition.neg_mul_error_bound sc 1 + 10 * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 + prime_power_residue_family_condition.neg_mul_error_bound sc 1 + 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 1) * sc.T ^ (1 / 1000 : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 ∧
    ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) → x ≤ sc.T ^ (1 / 2 : ℝ) / 2 := by
  have h_loc_10886 : (2 : ℝ) ^ 9000 ≤ (10 : ℝ) ^ 5000 := by
    calc (2 : ℝ) ^ 9000 = 8 ^ 3000 := by rw [show (9000 : ℕ) = 3 * 3000 from rfl, pow_mul]; norm_num
      _ ≤ 10 ^ 3000 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  set r := sc.T ^ (1 / 9000 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos adj_101 _
  have h_loc_8922 : ∀ x : ℝ, sc.T ^ x = r ^ (9000 * x) := fun x => by
    rw [hr, ← Real.rpow_mul adj_101.le]; ring_nf
  have rea_104 : (2 : ℝ) ≤ r := by
    have h : ((2 : ℝ) ^ (9000 : ℕ) : ℝ) ≤ sc.T := h_loc_10886.trans hT.1
    calc (2 : ℝ) = ((2 : ℝ) ^ (9000 : ℕ)) ^ (1 / 9000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ r := Real.rpow_le_rpow (by positivity) h (by norm_num)
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have e1 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 = r ^ (-3000 : ℝ) := by unfold prime_power_residue_family_condition.neg_mul_error_bound; rw [h_loc_8922]; norm_num
  have e2 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 = r ^ (-1000 : ℝ) := by unfold prime_power_residue_family_condition.neg_mul_error_bound; rw [h_loc_8922]; norm_num
  have spe_100 : sc.T ^ (1 / 1000 : ℝ) = r ^ (9 : ℕ) := by rw [h_loc_8922, ← Real.rpow_natCast]; norm_num
  have finite_prime_condition_of_max_valuation_diff : sc.T ^ (1 / 2 : ℝ) = r ^ (4500 : ℕ) := by rw [h_loc_8922, ← Real.rpow_natCast]; norm_num
  have abv_100 : (64 : ℝ) ≤ r ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num) rea_104 6; norm_num at this; linarith
  have h_loc_102 : (1 : ℝ) ≤ r ^ 9 := one_le_pow₀ hr1
  refine ⟨?_, fun x hx0 hx => ?_⟩
  · have key : 1 + 40 * r ^ 9 ≤ r ^ (2000 : ℝ) := by
      rw [show (2000 : ℝ) = ((2000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc 1 + 40 * r ^ 9 ≤ 64 * r ^ 9 := by linarith
        _ ≤ r ^ 6 * r ^ 9 := mul_le_mul_of_nonneg_right abv_100 (by positivity)
        _ = r ^ 15 := by ring
        _ ≤ r ^ 2000 := pow_le_pow_right₀ hr1 (by norm_num)
    rw [e1, e2, spe_100]
    calc r ^ (-3000 : ℝ) + 10 * (r ^ (-3000 : ℝ) + r ^ (-3000 : ℝ) + 2 * r ^ (-3000 : ℝ)) * r ^ 9
        = r ^ (-3000 : ℝ) * (1 + 40 * r ^ 9) := by ring
      _ ≤ r ^ (-3000 : ℝ) * r ^ (2000 : ℝ) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = r ^ (-1000 : ℝ) := by rw [← Real.rpow_add hr0]; norm_num
  · rw [spe_100] at hx
    rw [finite_prime_condition_of_max_valuation_diff]
    have h_loc_15676 : 2 * r ^ 9 ≤ (r ^ 4500 / 2) ^ 2 := by
      have h1 : r ^ 15 ≤ r ^ 9000 := pow_le_pow_right₀ hr1 (by norm_num)
      have h2 : 8 * r ^ 9 ≤ r ^ 15 := by
        calc 8 * r ^ 9 ≤ r ^ 6 * r ^ 9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = r ^ 15 := by ring
      calc 2 * r ^ 9 ≤ r ^ 9000 / 4 := by linarith
        _ = (r ^ 4500 / 2) ^ 2 := by ring
    by_contra hc
    push_neg at hc
    have := pow_lt_pow_left₀ hc (by positivity) (two_ne_zero)
    linarith

end ModularMeasure_7

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem residue_moment_estimate_3 (H : ResidueDerivationData w sc transfer_invariant_valuation_predicate q q' p g g' top lam)
    {h_arg_4290 : ResidueCellEstimate w sc q ((1 - lam) • g')} {h_loc_1150 : ResidueCellEstimate w sc q' ((1 - lam) • g)} (h_loc_2999 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_4290)
    (h_arg_6199 : prime_power_residue_family_condition.ResidueMomentBounds h_loc_1150) {d : ℕ → ℝ → ℝ≥0} (hd : com_125.nonnegative_function_family_bound sc.n d) (hdt : transfer_invariant_valuation_predicate.is_ball_bound d)
    (h_arg_9236 : ∀ j μ, d j μ ≤ top j μ) {h_arg_39 : ResidueCellEstimate w sc q d} (h_diff_4 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_39)
    {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    com_125.profile_comparison sc.n ((1 - lam) • g) d - prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤
      matrix_family_bilinear_form (h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_loc_1150.Y X') (h_arg_39.Y Z) := by
  classical
  have h_loc_18944 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) H.exists_small_power_specialization.1
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have integral_base_eq : (4 : ℝ) ≤ sc.T := by linarith
  have h_mem_1226 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, h_ne_zero_368, h_loc_5132, h_loc_1783, h_loc_20916, ⟨h_loc_8283, h_le_947⟩, ⟨h_lt_1235, h_loc_23761⟩⟩ :=
    ModularMeasure_7.exists_separated_moduli_1 integral_base_eq H.log_terms_le_fractional_powers h_mem_1226 H.augmented_variable
  haveI : NeZero Q := ⟨h_ne_zero_368.ne'⟩
  haveI : NeZero Q₂ := ⟨h_loc_5132.ne'⟩
  obtain ⟨-, sg, h_loc_10991, -⟩ := H.concatenate_intervals
  obtain ⟨-, tg, tg', -⟩ := H.tiles
  have hg' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)
  have hgg : ∀ j μ, ((1 - lam) • g) j μ ≤ ((1 - lam) • g') j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (H.standard_growth_le j μ) (by positivity)
  have hg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => (hgg j μ).trans (hg' j μ)
  have valuative_approximation := H.exists_uniform_prime_thresholds _ (ModularMeasure_7.nonnegative_family_smul h_loc_10991 (1 - lam)) (ModularMeasure_7.ball_bound_smul_3 tg' (1 - lam)) hg'
  have RootCorootAxioms := H.exists_uniform_prime_thresholds _ (ModularMeasure_7.nonnegative_family_smul sg (1 - lam)) (ModularMeasure_7.ball_bound_smul_3 tg (1 - lam)) hg
  have HeightGrowthBounds := H.exists_uniform_prime_thresholds d hd hdt h_arg_9236
  have MatrixParameterBounds : w.InvariantPairApproximation sc Q ((1 - lam) • g') := (valuative_approximation.1 Q h_loc_8283 h_le_947).some
  have SiegelAnalyticHypotheses : w.InvariantPairApproximation sc Q ((1 - lam) • g) := (RootCorootAxioms.1 Q h_loc_8283 h_le_947).some
  have h_loc_24438 : w.InvariantPairApproximation sc Q₂ ((1 - lam) • g) := (RootCorootAxioms.1 Q₂ h_lt_1235 h_loc_23761).some
  have valuation_level_ideal : w.InvariantPairApproximation sc Q d := (HeightGrowthBounds.1 Q h_loc_8283 h_le_947).some
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (by positivity)).trans H.qq
  have h_loc_19535 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ pol_110)).trans h_loc_1783
  have h_loc_20828 : (q' : ℝ) * sc.T ^ 10 ≤ Q := H.qq.trans h_loc_19535
  have L1 := prime_power_residue_family_condition.invariant_pair_scale_comparison hgg SiegelAnalyticHypotheses MatrixParameterBounds h_loc_20916 h_loc_23761 h_loc_24438 h_loc_2999 h_loc_1783 h_le_947 H.exists_small_power_specialization
  have L2 := prime_power_residue_family_condition.invariant_pair_scale_comparison (fun _ _ => le_rfl) SiegelAnalyticHypotheses SiegelAnalyticHypotheses h_loc_20916 h_loc_23761 h_loc_24438 h_arg_6199 h_loc_20828 h_le_947 H.exists_small_power_specialization
  have h_loc_20496 := action_le_reindex L1 (ModularMeasure_7.padic_condition_residue_difference (q := q) (q' := q'))
  have h_le_631 := action_le_reindex L2 (snd_projection_condition (Φ := ZMod q) (Γ := ZMod q'))
  set u := exi_108 _ (ModularMeasure_7.padic_condition_residue_difference (q := q) (q' := q')) h_arg_4290.toInv_100 with hu
  set v := exi_108 _ (snd_projection_condition (Φ := ZMod q) (Γ := ZMod q')) h_loc_1150.toInv_100 with wed_100
  have FreeGradedGenerators := le_add_right_1 h_loc_20496 v
  have M2 := le_of_square_corner_bounds (le_add_right_1 h_le_631 u) (y' := add u v) (e := 0) (fun X _ => by
    rw [dist_le_zero]; exact binary_sum_comm _ _)
  have M := le_comp_add FreeGradedGenerators M2
  have M' := ModularMeasure_7.invariant_pair_residue_bound H.exists_small_power_specialization h_le_947 h_loc_1783 hq SiegelAnalyticHypotheses (y := add u v) (δ := prime_power_residue_family_condition.neg_mul_error_bound sc 1 + (prime_power_residue_family_condition.neg_mul_error_bound sc 1 + 2 * 0)) M
  obtain ⟨E, hE, -⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound (ZMod Q) h_loc_11117.1
  have h_le_6909 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow pol_110 (by norm_num)
  have hsq : sc.T ^ (1 / 1000 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 := by nlinarith
  have hga : profile_comparison sc.n ((1 - lam) • g) ((1 - lam) • g) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 :=
    ((prime_power_residue_family_condition.IntegrableFunctions_9.profile_comparison_self_le_1 SiegelAnalyticHypotheses hE).trans H.exists_small_power_specialization.2.1).trans hsq
  have hgd : profile_comparison sc.n d d ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 :=
    ((prime_power_residue_family_condition.IntegrableFunctions_9.profile_comparison_self_le_1 valuation_level_ideal hE).trans H.exists_small_power_specialization.2.1).trans hsq
  obtain ⟨hfin, hnb⟩ := ModularMeasure_7.small_power_and_square_bounds H.exists_small_power_specialization
  have hy : ∀ X : characteristic_locus → ZMod q × ZMod q', siegel_uniformization_1 X → isi_100 ((add u v).Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    have h1 := prime_power_residue_family_condition.FiniteResidueMeasure_2.siegel_coordinate_sq_le H.exists_small_power_specialization MatrixParameterBounds h_loc_2999
      (uniformization_comp_1 (ModularMeasure_7.padic_condition_residue_difference (q := q) (q' := q')) X hX)
    have h2 := prime_power_residue_family_condition.FiniteResidueMeasure_2.siegel_coordinate_sq_le H.exists_small_power_specialization SiegelAnalyticHypotheses h_arg_6199 (uniformization_comp_1 snd_projection_condition X hX)
    have n1 := hnb _ (matrix_norm_nonneg _) h1
    have power_growth_estimate_of_le_pow := hnb _ (matrix_norm_nonneg _) h2
    calc isi_100 ((add u v).Y X) ≤ isi_100 (u.Y X) + isi_100 (v.Y X) := prime_power_residue_family_condition.FiniteMeasureSum_3.uniformization_weighted_bound _ _
      _ ≤ sc.T ^ (1 / 2 : ℝ) / 2 + sc.T ^ (1 / 2 : ℝ) / 2 := add_le_add n1 power_growth_estimate_of_le_pow
      _ = sc.T ^ (1 / 2 : ℝ) := by ring
  have hip := prime_power_residue_family_condition.profile_comparison_transfer_1 H.exists_small_power_specialization h_le_6909 le_rfl hga hgd (χ := Prod.fst) fst_satisfies_prime_condition SiegelAnalyticHypotheses (add u v) hy M' h_loc_1783 h_le_947 valuation_level_ideal
    h_diff_4 h_loc_11117
  have h_loc_5482 : (add u v).Y (fun o => (Z o, X' o)) = h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_loc_1150.Y X' := rfl
  rw [h_loc_5482] at hip
  linarith

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures
