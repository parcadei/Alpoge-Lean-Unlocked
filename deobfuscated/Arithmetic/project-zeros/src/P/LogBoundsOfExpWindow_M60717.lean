module
public import P.ResidueDerivationData_M23050
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.IndependentFactorEstimate_M13521
public import P.IndepCoordRestrict_M21759
public import P.SqRpowEqRpowTwoMul_M15472

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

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

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem joint_uniformization_dist_bound (H : ResidueDerivationData w sc transfer_invariant_valuation_predicate q q' p g g' top lam)
    {h_loc_22486 : ResidueCellEstimate w sc q p} (h_loc_16132 : prime_power_residue_family_condition.ResidueMomentBounds h_loc_22486)
    {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    dist (mat_100 w.A.toNormalizedMeasureAction 2 (h_loc_22486.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' ⊞₂
        (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂ (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X'))
      (h_loc_22486.Y Z ⊞₂ lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by
  classical
  have h_loc_18944 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) H.exists_small_power_specialization.1
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have integral_base_eq : (4 : ℝ) ≤ sc.T := by linarith
  have h_mem_1226 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, h_ne_zero_368, h_loc_5132, h_loc_1783, h_loc_20916, ⟨h_loc_8283, h_le_947⟩, ⟨h_lt_1235, h_loc_23761⟩⟩ :=
    exists_separated_moduli_1 integral_base_eq H.log_terms_le_fractional_powers h_mem_1226 H.augmented_variable
  haveI : NeZero Q := ⟨h_ne_zero_368.ne'⟩
  haveI : NeZero Q₂ := ⟨h_loc_5132.ne'⟩
  have h_le_8267 : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_self_add.trans (H.le_top j μ)
  have hsup := H.exists_uniform_prime_thresholds p H.concatenate_intervals.1 H.tiles.1 h_le_8267
  have J : w.InvariantPairApproximation sc Q p := (hsup.1 Q h_loc_8283 h_le_947).some
  have J₂ : w.InvariantPairApproximation sc Q₂ p := (hsup.1 Q₂ h_lt_1235 h_loc_23761).some
  have int_109 : siegel_uniformization_1 Z := siegel_uniformization_1.exists_level_three_translate (E' := X') h_loc_11117
  have hX' : siegel_uniformization_1 X' := siegel_uniformization_1.snd (E := Z) h_loc_11117
  have hI : Indep Z X' := siegel_uniformization_1.alg_100 h_loc_11117
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (by positivity)).trans H.qq
  have hlo_172 : (q' : ℝ) ≤ q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ pol_110)).trans hq
  have h_loc_19535 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ pol_110)).trans h_loc_1783
  have h_loc_12463 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hf1 : ∀ V : characteristic_locus → ZMod q × ZMod q', siegel_uniformization_1 V →
      siegel_uniformization_1 fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) := by
    intro V hV
    have h := siegel_uniformization_1.exists_level_three_translate (siegel_uniformization_1.siegel_uniformization_add_right_function (E := fun o => (V o).1) (E' := fun o => (V o).2) hV
      (fun d : ZMod q' => -((d.val : ℕ) : ZMod q)))
    simpa only [sub_eq_add_neg] using h
  have hf2 : ∀ V : characteristic_locus → ZMod q × ZMod q', siegel_uniformization_1 V → siegel_uniformization_1 fun o => (fun v : ZMod q × ZMod q' => v.1) (V o) :=
    fun V hV => siegel_uniformization_1.exists_level_three_translate (E' := fun o => (V o).2) hV
  let self_adjoint_lie_projection_sum : Inv_100 w (ZMod q × ZMod q') :=
    square_corner_bounds_map lam Prod.snd (h_loc_22486.toInv_100.exi_108 (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) hf1)
  let frame_residual : Inv_100 w (ZMod q × ZMod q') := square_corner_bounds_map lam Prod.snd (h_loc_22486.toInv_100.exi_108 (fun v : ZMod q × ZMod q' => v.1) hf2)
  have h_loc_19040 : SquareCornerBounds self_adjoint_lie_projection_sum frame_residual (prime_power_residue_family_condition.neg_mul_error_bound sc 2) := by
    intro V hV
    have dedekind_valuation : siegel_uniformization_1 fun o => (V o).1 := hf2 V hV
    have double_le_scaled_pow : siegel_uniformization_1 fun o => (V o).2 := siegel_uniformization_1.snd (E := fun o => (V o).1) hV
    have key := prime_power_residue_family_condition.invariant_pair_modulus_estimate (a := p) (θ := lam) H.residue_inf_pp_le_of_valuation_le H.bounded_basis_of_large_gap h_loc_1783 h_le_947 H.exists_small_power_specialization J h_loc_20916 h_loc_23761 J₂ h_loc_16132
      (β := fun o => (V o).2) double_le_scaled_pow.1 double_le_scaled_pow
      (by
        rw [double_le_scaled_pow.H, ZMod.card]
        exact (Real.log_le_log h_loc_12463 (hlo_172.trans h_loc_19535)).trans h_le_947)
      dedekind_valuation (siegel_uniformization_1.alg_100 (E := fun o => (V o).1) (E' := fun o => (V o).2) hV)
      (fun d : ZMod q' => -((d.val : ℕ) : ℤ)) (fun d => by
        have wed_100 : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
        have habs : |((-((d.val : ℕ) : ℤ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by
          push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
        rw [habs]
        calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
              mul_le_mul_of_nonneg_right wed_100 (by positivity)
          _ ≤ (q : ℝ) := hq)
    have h_loc_20222 : valuation_of_directional_difference (fun o => (V o).1) ((fun d : ZMod q' => -((d.val : ℕ) : ℤ)) ∘ fun o => (V o).2) =
        fun o => (V o).1 - (((V o).2.val : ℕ) : ZMod q) := by
      funext o; simp [valuation_of_directional_difference, sub_eq_add_neg]
    rw [h_loc_20222] at key
    exact key
  have h1 := SquareCornerBounds.exists_annihilator_mod_principal 2 Prod.fst Prod.snd h_loc_19040 (exi_114 Z X') h_loc_11117
  have hx : bou_100 Z (h_loc_22486.Y Z) := h_loc_22486.fix Z int_109
  have hx' : bou_100 X' (lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') := Inv_100.bounded_parameter_set_smul_matrix (w := w) lam X' hX'
  have h2 := independent_factor_estimate (w := w) 2 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) frame_residual (exi_114 Z X')
    h_loc_11117 hI hx hx' (h_loc_22486.mean Z int_109) (Inv_100.projection_coloring_eq_zero (w := w) lam X' hX') rfl
  have e1 : (exists_annihilator_mod_principal 2 Prod.fst Prod.snd self_adjoint_lie_projection_sum).Y (exi_114 Z X') =
      mat_100 w.A.toNormalizedMeasureAction 2 (h_loc_22486.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' ⊞₂
        (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂ (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') := rfl
  have e2 : frame_residual.Y (exi_114 Z X') = h_loc_22486.Y Z ⊞₂ lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' := rfl
  rw [← e1, ← e2, ← h2]
  exact h1

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures
