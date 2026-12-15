module
public import P.NegMulErrorBound_M48366
public import P.ScaleEstimateOfCardAndLogBounds_M88786
public import P.CardCarryPairsLe_M43925
public import P.EventFunctionalMono_M01722
public import P.EntropyLeOfObservable_M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.AdelicIntegration_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

theorem invariant_pair_approximation_estimate_3 (hT : modular_divisibility_data_condition_1 sc) {q Q : ℕ} [NeZero q] [NeZero Q]
    (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) {a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc Q a) {Δ : Type} [Fintype Δ] {A : characteristic_locus → ZMod Q} {X : characteristic_locus → ZMod q} {β : characteristic_locus → Δ}
    (hA : siegel_uniformization_1 A) (hX : siegel_uniformization_1 X) (hβ : Loc β) (h_arg_13961 : Indep A (exi_114 X β)) (h_arg_3956 : Indep X β) (κ : Δ → ℤ)
    (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ q) :
    dist (J.Y fun o => A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q))
      (J.Y fun o => A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q)) ≤ 2 * neg_mul_error_bound sc 1 := by
  classical
  have hlo_156 : (100 : ℝ) ≤ 10 ^ 5000 := by
    calc (100 : ℝ) = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := le_trans hlo_156 hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_ne_zero_1238 : siegel_uniformization_1 (fun o => A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q)) := by
    have := (Indep.finite_polynomial_system_estimate hA h_arg_13961 fun c : ZMod q × Δ =>
      Equiv.addRight ((((c.1).val : ℕ) : ZMod Q) + ((κ c.2 : ℤ) : ZMod Q))).1
    simpa only [exi_114, Equiv.coe_addRight, add_assoc] using this
  have h_loc_5448 : siegel_uniformization_1 (fun o => A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q)) := by
    have := (Indep.finite_polynomial_system_estimate hA h_arg_13961 fun c : ZMod q × Δ =>
      Equiv.addRight ((((c.1 + ((κ c.2 : ℤ) : ZMod q)).val : ℕ) : ZMod Q))).1
    simpa only [exi_114, Equiv.coe_addRight] using this
  generalize h_arg_4920 : (fun o => A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q)) = B at h_ne_zero_1238 ⊢
  generalize h_arg_2380 : (fun o => A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q)) = B' at h_loc_5448 ⊢
  have hno : ∀ o, (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ℤ) = ((X o).val : ℤ) + κ (β o) →
      B o = B' o := by
    intro o h
    have e1 : B o = A o + (((X o).val : ℕ) : ZMod Q) + ((κ (β o) : ℤ) : ZMod Q) := by rw [← h_arg_4920]
    have e2 : B' o = A o + (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℕ) : ZMod Q) := by rw [← h_arg_2380]
    rw [e1, e2, add_assoc]
    congr 1
    rw [← Int.cast_natCast (R := ZMod Q) ((X o + ((κ (β o) : ℤ) : ZMod q)).val), h]
    push_cast
    ring
  have hmem : ∀ o, exists_uniform_adjoint_residual_bound B o - exists_uniform_adjoint_residual_bound B' o ∈ Finset.Ioo (-(Q : ℤ)) (Q : ℤ) := by
    intro o
    have h1 : (B o).val < Q := ZMod.val_lt _
    have h2 : (B' o).val < Q := ZMod.val_lt _
    simp only [Finset.mem_Ioo, exists_uniform_adjoint_residual_bound]
    constructor <;> omega
  let β' : characteristic_locus → ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) := fun o => ⟨exists_uniform_adjoint_residual_bound B o - exists_uniform_adjoint_residual_bound B' o, hmem o⟩
  have h_loc_9149 : (0 : ℤ) ∈ Finset.Ioo (-(Q : ℤ)) (Q : ℤ) := by
    have : (0 : ℤ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    simp only [Finset.mem_Ioo]; constructor <;> omega
  let c₀ : ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) := ⟨0, h_loc_9149⟩
  have h_loc_166 : Loc β' := by
    obtain ⟨I, hI⟩ := ResidueSums.loc_map_two h_ne_zero_1238.1 h_loc_5448.1 fun b b' : ZMod Q => ((b.val : ℤ) - (b'.val : ℤ))
    refine ⟨I, ?_⟩
    intro x y hxy
    exact Subtype.ext (hI hxy)
  have h_loc_20465 : ∀ d, thi_100 (fun o => ((X o + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ d) ≤
      (sc.T ^ 4)⁻¹ := by
    intro d
    rw [FiniteMeasureModels.uniform_event_pullback_eq hX (fun x => ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d)]
    unfold complex_function_condition_2.thi_100
    rw [ZMod.card, div_le_iff₀ tan_101]
    have hc := com_125.Field.card_carry_pairs_le q (κ d)
    have hc' : ((Finset.univ.filter fun x : ZMod q =>
        ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d).card : ℝ) ≤ ((κ d).natAbs : ℝ) := by
      exact_mod_cast (by convert hc)
    have habs : ((κ d).natAbs : ℝ) = |(κ d : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hk := hκ d
    have integral_base_eq : (0 : ℝ) < sc.T ^ 4 := by positivity
    have hfin : ((Finset.univ.filter fun x : ZMod q =>
        ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d).card : ℝ) ≤ (sc.T ^ 4)⁻¹ * q :=
      (hc'.trans habs.le).trans (by rw [le_inv_mul_iff₀ integral_base_eq, mul_comm]; exact hk)
    convert hfin
  have h_loc_17797 : ∑ d, thi_100 (fun o => β o = d) ≤ 1 := by
    have h := ResidueSums.sum_over_fibers_2 (A := fun _ => True) (W := β) (ResidueSums.loc_const True) hβ (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    simp only [true_and] at h
    rw [← h]
    exact ResidueSums.event_weight_le_one _
  have h_loc_1740 : thi_100 (fun o => ((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ (β o)) ≤
      (sc.T ^ 4)⁻¹ := by
    rw [ResidueSums.sum_over_fibers_2 (W := β) (ResidueSums.loc_map_two hX.1 hβ
      (fun x d => ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d)) hβ (s := Finset.univ)
      (fun _ => Finset.mem_univ _)]
    calc ∑ d, thi_100 (fun o => (((X o + ((κ (β o) : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ (β o)) ∧ β o = d)
        = ∑ d, thi_100 (fun o => ((X o + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ ((X o).val : ℤ) + κ d) *
            thi_100 (fun o => β o = d) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← ResidueSums.independent_event_factorization h_arg_3956 (fun x => ((x + ((κ d : ℤ) : ZMod q)).val : ℤ) ≠ (x.val : ℤ) + κ d) d]
          congr 1
          funext o
          apply propext
          constructor
          · rintro ⟨h, h'⟩; subst h'; exact ⟨h, rfl⟩
          · rintro ⟨h, h'⟩; subst h'; exact ⟨h, rfl⟩
      _ ≤ ∑ d, (sc.T ^ 4)⁻¹ * thi_100 (fun o => β o = d) := by
          refine Finset.sum_le_sum fun d _ => ?_
          exact mul_le_mul_of_nonneg_right (h_loc_20465 d) (ResidueSums.frame_weight_nonneg _)
      _ = (sc.T ^ 4)⁻¹ * ∑ d, thi_100 (fun o => β o = d) := by rw [Finset.mul_sum]
      _ ≤ (sc.T ^ 4)⁻¹ * 1 := mul_le_mul_of_nonneg_left h_loc_17797 (by positivity)
      _ = (sc.T ^ 4)⁻¹ := mul_one _
  have hp : thi_100 (fun o => β' o ≠ c₀) ≤ (sc.T ^ 4)⁻¹ := by
    refine le_trans (ResidueSums.event_functional_mono fun o h => ?_) h_loc_1740
    intro heq
    apply h
    apply Subtype.ext
    show exists_uniform_adjoint_residual_bound B o - exists_uniform_adjoint_residual_bound B' o = 0
    simp only [exists_uniform_adjoint_residual_bound, hno o heq, sub_self]
  have hH := entropy_le_bin_entropy_add_mul_log h_loc_166 c₀
  have hp0 : 0 ≤ thi_100 (fun o => β' o ≠ c₀) := ResidueSums.frame_weight_nonneg _
  set x : ℝ := (sc.T ^ 4)⁻¹ with hx
  have hx0 : 0 < x := by positivity
  clear_value x
  have h_loc_8028 : sc.T * x = (sc.T ^ 3)⁻¹ := by
    rw [hx, show sc.T ^ 4 = sc.T * sc.T ^ 3 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ adj_101.ne', one_mul]
  have hx12 : x ≤ 2⁻¹ := by
    rw [hx]
    have : (2 : ℝ) ≤ sc.T ^ 4 := by
      have := le_self_pow₀ pol_110 (by norm_num : (4 : ℕ) ≠ 0); linarith
    have h2 : (sc.T ^ 4)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
    exact h2
  have h_loc_10850 : Real.binEntropy (thi_100 fun o => β' o ≠ c₀) ≤ Real.binEntropy x :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨hx0.le, hx12⟩ hp
  have h_le_7195 : Real.binEntropy x ≤ 4 * sc.T * x + x := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    show -x * Real.log x + -(1 - x) * Real.log (1 - x) ≤ 4 * sc.T * x + x
    have e1 : -x * Real.log x = x * Real.log x⁻¹ := by rw [Real.log_inv, mul_neg, neg_mul]
    have spe_100 : -(1 - x) * Real.log (1 - x) = (1 - x) * Real.log (1 - x)⁻¹ := by
      rw [Real.log_inv, mul_neg, neg_mul]
    rw [e1, spe_100]
    have level_ne_one : Real.log x⁻¹ ≤ 4 * sc.T := by
      rw [hx, inv_inv, Real.log_pow]
      have := Real.log_le_sub_one_of_pos adj_101
      push_cast; linarith
    have h1x : 0 < 1 - x := by linarith
    have exc_100 : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have e2 : (1 - x) * ((1 - x)⁻¹ - 1) = x := by field_simp; ring
    have a1 : x * Real.log x⁻¹ ≤ 4 * sc.T * x :=
      calc x * Real.log x⁻¹ ≤ x * (4 * sc.T) := mul_le_mul_of_nonneg_left level_ne_one hx0.le
        _ = 4 * sc.T * x := by ring
    have a2 : (1 - x) * Real.log (1 - x)⁻¹ ≤ (1 - x) * ((1 - x)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left exc_100 h1x.le
    linarith
  have hcard : Real.log (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ))) ≤ 2 * sc.T := by
    have nor_101 : (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) : ℝ) ≤ 2 * Q := by
      rw [Fintype.card_coe, Int.card_Ioo]
      exact_mod_cast (by omega : (((Q : ℤ) - -(Q : ℤ) - 1).toNat) ≤ 2 * Q)
    have hcpos : (0 : ℝ) < Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ)) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨c₀⟩
    have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hl := Real.log_le_log hcpos nor_101
    rw [Real.log_mul (by norm_num) h_ne_zero_368.ne'] at hl
    have h_loc_5194 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have h_loc_8922 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      have := Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    linarith
  have hcard0 : 0 ≤ Real.log (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨c₀⟩)
  have mat_106 : (thi_100 fun o => β' o ≠ c₀) * Real.log (Fintype.card ↥(Finset.Ioo (-(Q : ℤ)) (Q : ℤ))) ≤
      x * (2 * sc.T) := mul_le_mul hp hcard hcard0 hx0.le
  have h_loc_17913 : H β' ≤ 7 * (sc.T ^ 3)⁻¹ := by
    have : H β' ≤ 6 * (sc.T * x) + x := by linarith
    have h_loc_6446 : x ≤ sc.T * x := by nlinarith
    rw [h_loc_8028] at this h_loc_6446
    linarith
  set E : ℝ := neg_mul_error_bound sc 1 with hE
  have h_loc_1940 : 0 < E := by rw [hE, neg_mul_error_bound]; exact Real.rpow_pos_of_pos adj_101 _
  have double_block_equiv_1 : sc.T⁻¹ ≤ E ^ 2 := by
    rw [hE, neg_mul_error_bound, pow_one, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_18716 : 7 * (sc.T ^ 3)⁻¹ ≤ sc.T⁻¹ / 16 := by
    have h2 : (sc.T ^ 2)⁻¹ ≤ (112 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith [h_loc_22210])
    have hTi : 0 < sc.T⁻¹ := inv_pos.mpr adj_101
    have e : (sc.T ^ 3)⁻¹ = sc.T⁻¹ * (sc.T ^ 2)⁻¹ := by rw [← mul_inv]; ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left h2 hTi.le
    have h4 : (112 : ℝ)⁻¹ = 1 / 112 := by norm_num
    rw [h4] at h3
    linarith
  have h_loc_20581 : H β' ≤ (E / 4) ^ 2 := by
    have : (E / 4) ^ 2 = E ^ 2 / 16 := by ring
    linarith
  have hsq : Real.sqrt (H β') ≤ E / 4 := by
    calc Real.sqrt (H β') ≤ Real.sqrt ((E / 4) ^ 2) := Real.sqrt_le_sqrt h_loc_20581
      _ = E / 4 := Real.sqrt_sq (by positivity)
  have hHT : H β' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow pol_110 (by norm_num)
    have h2 : 7 * (sc.T ^ 3)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos adj_101 3)]; have := le_self_pow₀ pol_110 (by norm_num : (3 : ℕ) ≠ 0); linarith
    linarith
  have key := uniform_residue_translate hT h_loc_21966 J (β := β') (fun z => (z : ℤ)) h_ne_zero_1238 h_loc_5448 h_loc_166 hHT (fun o => rfl)
  linarith
end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.AdelicIntegration_1
