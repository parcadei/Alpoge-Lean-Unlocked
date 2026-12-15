module
public import P.ExistsIterateCloseToConstant_M47972
public import P.ChangeModulus_M63690
public import P.DistResidueMapLe_M30227
public import P.EntropyLeLogCardOfLoc_M03106
public import P.BoundedCoordinateFamilyEstimate_M20407
public import P.SumIteratesEqIterateSum_M44202
public import P.ResidueConditionAddSmul_M34394

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeResidues_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125

variable {K : Type} [Field K] (W : NormalizedMeasureAction K) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (v α)]

theorem uniform_prime_weight_estimate (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, characteristic_locus → ZMod (q α)} (hX : siegel_uniformization_1 fun ω α => X α ω)
    (P : Nat.Primes) (is_term_sum : σ → ℝ≥0) (hsi : ∀ α, is_term_sum α ≤ 1) {T : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) :
    isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun α => is_term_sum α • witt_lift_matrix_condition W (exi_114 (derivation_residue_set (P : ℕ) (exists_uniform_adjoint_residual_bound (X α))) (change_modulus_1 (Ω α) (v α) (X α)))) ≤
      √((Fintype.card σ : ℝ) * T) := by
  have hP : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have hI := residue_change_modulus (Ω := Ω) (v := v) (P : ℕ) hX
  have h_loc_6512 : (prime_power_fiber_scaling_finset_sum Finset.univ fun α => is_term_sum α • witt_lift_matrix_condition W (exi_114 (derivation_residue_set (P : ℕ) (exists_uniform_adjoint_residual_bound (X α))) (change_modulus_1 (Ω α) (v α) (X α)))) =
      exists_iterate_close_to_constant W (fun α => exi_114 (derivation_residue_set (P : ℕ) (exists_uniform_adjoint_residual_bound (X α))) (change_modulus_1 (Ω α) (v α) (X α))) is_term_sum := rfl
  have hsq : isi_100 (exists_iterate_close_to_constant W (fun α => exi_114 (derivation_residue_set (P : ℕ) (exists_uniform_adjoint_residual_bound (X α))) (change_modulus_1 (Ω α) (v α) (X α))) is_term_sum) ^ 2 ≤
      (Fintype.card σ : ℝ) * T := by
    rw [← pairing_self_eq_norm_sq, bilinear_form_convex_lifts W hK hI hI.1]
    rw [show (Fintype.card σ : ℝ) * T = ∑ _α : σ, T by simp]
    refine Finset.sum_le_sum fun α _ => ?_
    have h_le_85 : v α ≤ q α := by
      rw [hq α]
      have : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero this)
    have hH : H (exi_114 (derivation_residue_set (P : ℕ) (exists_uniform_adjoint_residual_bound (X α))) (change_modulus_1 (Ω α) (v α) (X α))) ≤ T := by
      refine (entropy_le_log_card_of_loc (hI.1 α)).trans (le_trans ?_ (hT α))
      rw [Fintype.card_prod, ZMod.card, ZMod.card]
      have h0 : (0 : ℝ) < (P : ℕ) * v α := by
        have := NeZero.pos (v α); have := P.2.pos; positivity
      push_cast
      apply Real.log_le_log h0
      have : (v α : ℝ) ≤ q α := by exact_mod_cast h_le_85
      have : (0 : ℝ) ≤ (P : ℕ) := by positivity
      nlinarith
    have adj_101 : 0 ≤ T := by
      refine le_trans (Real.log_nonneg ?_) (hT α)
      have := NeZero.pos (q α); have := P.2.pos
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hs0 : (0 : ℝ) ≤ is_term_sum α := (is_term_sum α).2
    have hs1 : (is_term_sum α : ℝ) ≤ 1 := by exact_mod_cast hsi α
    have : (is_term_sum α : ℝ) * is_term_sum α ≤ 1 := by nlinarith
    nlinarith
  rw [h_loc_6512]
  exact Real.le_sqrt_of_sq_le hsq

theorem uniform_trace_family (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, characteristic_locus → ZMod (q α)} (P : Nat.Primes) {n : ℕ}
    {DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod (P : ℕ)} (h_le_2645 : siegel_uniformization_1 (exi_114 (fun ω α => X α ω) DifferentialHeightData)) (is_term_sum : σ → ℝ≥0)
    (hsi : ∀ α, is_term_sum α ≤ 1) {T τ : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ)
    (h_loc_17262 : τ ≤ 1 / 4) (k : Fin n) (g : ↥residue_coordinate_space)
    (hg : (∀ α, prime_power_lift_condition_reindex g (X α) = valuation_of_directional_difference (X α) fun ω => ((DifferentialHeightData ω k α).val : ℤ)) ∧ prime_power_lift_condition_reindex g DifferentialHeightData = DifferentialHeightData) :
    dist (g • prime_power_fiber_scaling_finset_sum Finset.univ fun α => is_term_sum α • witt_lift_matrix_condition W (exi_114 (derivation_residue_set (P : ℕ) (exists_uniform_adjoint_residual_bound (X α))) (change_modulus_1 (Ω α) (v α) (X α))))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => is_term_sum α • witt_lift_matrix_condition W (exi_114 (augmented_residue_family (P : ℕ) n Ω v X DifferentialHeightData (.inl (k, α)))
        (augmented_residue_family (P : ℕ) n Ω v X DifferentialHeightData (.inr α)))) ≤ √(Fintype.card σ : ℝ) * (2 * exists_uniform_approximation_exponent (2 * τ) T) := by
  have hP : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  classical
  obtain ⟨h_loc_20584, h_le_4685, h_arg_11441⟩ := uniform_pair_iff.mp h_le_2645
  obtain ⟨h_loc_2332, hXI⟩ := joint_iff_marginals_and_independence.mp h_loc_20584
  set matrix_pair_compatible_1 : σ → characteristic_locus → ℤ := fun α ω => ((DifferentialHeightData ω k α).val : ℤ) with h_loc_3366
  set Z : ∀ α, characteristic_locus → ZMod (P : ℕ) × ZMod (v α) := fun α => exi_114 (derivation_residue_set (P : ℕ) (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (X α) (matrix_pair_compatible_1 α))))
    (change_modulus_1 (Ω α) (v α) (valuation_of_directional_difference (X α) (matrix_pair_compatible_1 α))) with int_109
  set Z' : ∀ α, characteristic_locus → ZMod (P : ℕ) × ZMod (v α) := fun α => exi_114 (augmented_residue_family (P : ℕ) n Ω v X DifferentialHeightData (.inl (k, α)))
    (augmented_residue_family (P : ℕ) n Ω v X DifferentialHeightData (.inr α)) with hZ'
  have h_le_1237 := trace_uniformization_consequence h_le_2645
  have h_loc_2342 : joint_observable_condition fun α => exi_114 (Z α) (Z' α) := by
    refine joint_observable_condition.joint_observable_of_related h_le_1237 fun α => ?_
    intro ω ω' h
    simp only [exi_114, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : DifferentialHeightData ω k α = DifferentialHeightData ω' k α := congrFun h2 k
    simp only [int_109, hZ', h_loc_3366, exi_114, augmented_residue_family, valuation_of_directional_difference, derivation_residue_set, exists_uniform_adjoint_residual_bound, change_modulus_1, h1, h3]
  have hL : ∀ α, Loc (Z α) := fun α => (h_loc_2342.1 α).comp Prod.fst
  have hL' : ∀ α, Loc (Z' α) := fun α => (h_loc_2342.1 α).comp Prod.snd
  have h_loc_6259 : g • (prime_power_fiber_scaling_finset_sum Finset.univ fun α => is_term_sum α • witt_lift_matrix_condition W (exi_114 (derivation_residue_set (P : ℕ) (exists_uniform_adjoint_residual_bound (X α))) (change_modulus_1 (Ω α) (v α) (X α)))) =
      exists_iterate_close_to_constant W Z is_term_sum := by
    rw [smul_finset_sum_character_1]
    unfold exists_iterate_close_to_constant
    refine congrArg _ (funext fun α => ?_)
    rw [smul_comm, smul_local_observable g ((residue_change_modulus (Ω := Ω) (v := v) (P : ℕ) h_loc_20584).1 α)]
    congr 2
    show exi_114 (derivation_residue_set (P : ℕ) (exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex g (X α)))) (change_modulus_1 (Ω α) (v α) (prime_power_lift_condition_reindex g (X α))) = _
    rw [hg.1 α]
  rw [h_loc_6259]
  have hd := iterate_dist_sq_le_sum W hK h_loc_2342 hL hL' is_term_sum
  have h_le_85 : ∀ α, (Ω α : ℝ) ≤ q α ∧ (0 : ℝ) < Ω α := fun α => by
    have h_mem_2487 : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
    refine ⟨?_, by exact_mod_cast Nat.pos_of_ne_zero h_mem_2487⟩
    rw [hq α]; push_cast
    have : (1 : ℝ) ≤ v α := by exact_mod_cast NeZero.one_le
    have : (0 : ℝ) ≤ Ω α := by positivity
    nlinarith
  have hper : ∀ α, dist (witt_lift_matrix_condition W (Z α)) (witt_lift_matrix_condition W (Z' α)) ≤ 2 * exists_uniform_approximation_exponent (2 * τ) T := by
    intro α
    have h_loc_10636 : Indep (X α) (matrix_pair_compatible_1 α) :=
      Indep.mono h_arg_11441 (fun ω ω' h => congrFun h α) (fun ω ω' h => by simp only [h_loc_3366, h])
    have hB := residue_disagreement_bound_1 (P := (P : ℕ)) (h_loc_2332 α) (matrix_pair_compatible_1 := matrix_pair_compatible_1 α)
      (fun ω => ⟨by positivity, by simp only [h_loc_3366]; exact_mod_cast (DifferentialHeightData ω k α).val_lt⟩)
    have hC := directional_difference_measure_estimate (hq α) (h_loc_2332 α) h_loc_10636 (B := (P : ℕ))
      (fun ω => ⟨by positivity, by simp only [h_loc_3366]; exact_mod_cast (DifferentialHeightData ω k α).val_lt⟩)
    have hpr : thi_100 (fun ω => Z α ω ≠ Z' α ω) ≤ 2 * τ := by
      refine le_trans (ResidueSums.measure_le_add_of_cover fun ω h1 h2 h => ?_) (add_le_add hB hC) |>.trans ?_
      · apply h
        simp only [int_109, hZ', exi_114, augmented_residue_family, change_modulus_1, Prod.mk.injEq]
        refine ⟨?_, not_not.mp h2⟩
        rw [not_not.mp h1]
        simp [h_loc_3366]
      · have h1 : (P : ℝ) / q α ≤ (P : ℝ) / Ω α :=
          div_le_div_of_nonneg_left (by positivity) (h_le_85 α).2 (h_le_85 α).1
        linarith [hτ α]
    have exh_100 : Real.log (Fintype.card (ZMod (P : ℕ) × ZMod (v α)) : ℝ) ≤ T := by
      refine le_trans ?_ (hT α)
      rw [Fintype.card_prod, ZMod.card, ZMod.card]
      have h0 : (0 : ℝ) < (P : ℕ) * v α := by
        have := NeZero.pos (v α); have := P.2.pos; positivity
      push_cast
      apply Real.log_le_log h0
      have h_lt_999 : (v α : ℝ) ≤ q α := by
        rw [hq α]; push_cast
        have : (1 : ℝ) ≤ Ω α := by
          have := (h_le_85 α).2
          have h_mem_2487 : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_mem_2487
        have : (0 : ℝ) ≤ v α := by positivity
        nlinarith
      have : (0 : ℝ) ≤ (P : ℕ) := by positivity
      nlinarith
    exact dist_le_of_rare_disagreement_1 W (hL α) (hL' α) hpr (by linarith) exh_100
  have hφ : 0 ≤ 2 * exists_uniform_approximation_exponent (2 * τ) T := by unfold exists_uniform_approximation_exponent; positivity
  have hsq : dist (exists_iterate_close_to_constant W Z is_term_sum) (exists_iterate_close_to_constant W Z' is_term_sum) ^ 2 ≤ (Fintype.card σ : ℝ) * (2 * exists_uniform_approximation_exponent (2 * τ) T) ^ 2 := by
    refine hd.trans ?_
    rw [show (Fintype.card σ : ℝ) * (2 * exists_uniform_approximation_exponent (2 * τ) T) ^ 2 = ∑ _α : σ, (2 * exists_uniform_approximation_exponent (2 * τ) T) ^ 2 by simp]
    refine Finset.sum_le_sum fun α _ => ?_
    have hs0 : (0 : ℝ) ≤ is_term_sum α := (is_term_sum α).2
    have hs1 : (is_term_sum α : ℝ) ≤ 1 := by exact_mod_cast hsi α
    have has_matrix_derivative_at_ratio := dist_nonneg (x := witt_lift_matrix_condition W (Z α)) (y := witt_lift_matrix_condition W (Z' α))
    have h2 : dist (witt_lift_matrix_condition W (Z α)) (witt_lift_matrix_condition W (Z' α)) ^ 2 ≤ (2 * exists_uniform_approximation_exponent (2 * τ) T) ^ 2 := pow_le_pow_left₀ has_matrix_derivative_at_ratio (hper α) 2
    have : (is_term_sum α : ℝ) ^ 2 ≤ 1 := by nlinarith
    have : (0 : ℝ) ≤ dist (witt_lift_matrix_condition W (Z α)) (witt_lift_matrix_condition W (Z' α)) ^ 2 := by positivity
    nlinarith
  show dist (exists_iterate_close_to_constant W Z is_term_sum) (exists_iterate_close_to_constant W Z' is_term_sum) ≤ _
  rw [← Real.sqrt_sq hφ, ← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le hsq

theorem joint_prime_weight_estimate (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, characteristic_locus → ZMod (q α)}
    {P n : ℕ} [NeZero P] {DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod P} (h_le_2645 : siegel_uniformization_1 (exi_114 (fun ω α => X α ω) DifferentialHeightData))
    (is_term_sum : σ → ℝ≥0) (hsi : ∀ α, is_term_sum α ≤ 1) :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun k : Fin n => prime_power_fiber_scaling_finset_sum Finset.univ fun α => is_term_sum α • witt_lift_matrix_condition W (exi_114 (augmented_residue_family P n Ω v X DifferentialHeightData (.inl (k, α)))
        (augmented_residue_family P n Ω v X DifferentialHeightData (.inr α)))) ⊞₂
      exists_iterate_close_to_constant W (augmented_residue_family P n Ω v X DifferentialHeightData) (Sum.elim (fun p => 1 - is_term_sum p.2) fun α => (n : ℝ≥0) * (1 - is_term_sum α)) =
      exists_iterate_close_to_constant W (augmented_residue_family P n Ω v X DifferentialHeightData) (Sum.elim (fun _ => 1) fun _ => (n : ℝ≥0)) := by
  classical
  obtain ⟨hI, -, -⟩ := residue_digit_uniformization hq h_le_2645
  have hL := hI.1
  have h_loc_7251 : ∀ k α, is_term_sum α • witt_lift_matrix_condition W (exi_114 (augmented_residue_family P n Ω v X DifferentialHeightData (.inl (k, α))) (augmented_residue_family P n Ω v X DifferentialHeightData (.inr α))) =
      exists_iterate_close_to_constant W (augmented_residue_family P n Ω v X DifferentialHeightData) (is_term_sum α • (Pi.single (.inl (k, α)) 1 + Pi.single (.inr α) 1)) := by
    intro k α
    rw [pair_sum_eq_two_singletons W hI hL (by simp), close_to_constant_smul]
  simp_rw [h_loc_7251, sum_iterates_eq_iterate_sum W hK hI hL, ← iterate_add_3 W hK hI hL]
  congr 1
  funext i
  rcases i with ⟨k, α⟩ | α
  · simp [Finset.sum_apply, Pi.single_apply, ite_and, Finset.sum_ite_eq]
    exact add_tsub_cancel_of_le (hsi α)
  · simp [Finset.sum_apply, Pi.single_apply]
    rw [← mul_add, add_tsub_cancel_of_le (hsi α), mul_one]

theorem joint_trace_norm_bound (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, characteristic_locus → ZMod (q α)}
    {P n : ℕ} [NeZero P] {DifferentialHeightData : characteristic_locus → Fin n → σ → ZMod P} (h_le_2645 : siegel_uniformization_1 (exi_114 (fun ω α => X α ω) DifferentialHeightData)) :
    isi_100 (exists_iterate_close_to_constant W (augmented_residue_family P n Ω v X DifferentialHeightData) (Sum.elim (fun _ => 1) fun _ => (n : ℝ≥0))) ^ 2 =
      ∑ α, ((n : ℝ) * Real.log P + (n : ℝ) ^ 2 * Real.log (v α)) := by
  obtain ⟨hI, hu1, hu2⟩ := residue_digit_uniformization hq h_le_2645
  rw [← pairing_self_eq_norm_sq, bilinear_form_convex_lifts W hK hI hI.1, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_comm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h1 : ∀ k, H (augmented_residue_family P n Ω v X DifferentialHeightData (.inl (k, α))) = Real.log P := fun k => by
    rw [(hu1 k α).H]; congr 1; exact_mod_cast ZMod.card P
  have h2 : H (augmented_residue_family P n Ω v X DifferentialHeightData (.inr α)) = Real.log (v α) := by
    rw [(hu2 α).H]; congr 1; exact_mod_cast ZMod.card (v α)
  simp only [Sum.elim_inl, Sum.elim_inr, h1, h2, NNReal.coe_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, NNReal.coe_natCast]
  ring

end com_125.PrimeResidues_1
