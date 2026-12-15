module
public import P.PrimeWeightMajorantEstimate_M72183
public import P.EqOfModDivEq_M69774
public import P.UniformizationCoord_M01095

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
namespace FinitePrimeSets_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

theorem large_modulus_prime_estimate (w : FlatUltrafilterModel) {σ : Type} [Fintype σ] [DecidableEq σ] {N representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair]
    (Ω : σ → ℕ) (h_arg_10207 : ∀ α, Ω α ∣ representation_mem_of_pair) (h_loc_5753 : ∀ α, 1 ≤ Ω α) {T z : ℝ} (hT : 100 ≤ T)
    (h_le_4125 : ∀ α, T ^ 41 ≤ (Ω α : ℝ)) (Ps : Finset Nat.Primes) (hPs : ∀ P ∈ Ps, (P : ℝ) ≤ T)
    (h_le_1475 : Real.log representation_mem_of_pair ≤ z) (h_loc_16434 : z ≤ T)
    (CompatibleTorsionAction : σ × Fin N → characteristic_locus → ZMod representation_mem_of_pair) (h_loc_13152 : siegel_uniformization_1 fun ω k => CompatibleTorsionAction k ω) (S : σ → (characteristic_locus → ZMod representation_mem_of_pair) → w.A.M.F)
    (h_loc_1912 : ∀ α, Eqv (S α)) (h_loc_21451 : ∀ α X, siegel_uniformization_1 X → (S α X).mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hnorm : ∀ α X, siegel_uniformization_1 X → isi_100 (S α X) ≤ 2 * Real.sqrt (2 * T))
    (hshift : ∀ α X, siegel_uniformization_1 X → ∀ (Δ : Type) [Fintype Δ] (Z : characteristic_locus → Δ) (κ : Δ → ℤ), Indep X Z → Loc Z →
        H Z ≤ T ^ 10 → (∀ d, |(κ d : ℝ)| ≤ T) →
        dist (S α (valuation_of_directional_difference X (κ ∘ Z)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (S α X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤ (T ^ 20)⁻¹)
    (hpos : ∀ α X, siegel_uniformization_1 X → ∀ (Δ : Type) (Z : characteristic_locus → Δ), Loc Z → H Z ≤ T ^ 10 →
        -(T ^ 20)⁻¹ ≤ matrix_family_bilinear_form (S α X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z))
    (h_loc_8795 : ∀ α X, siegel_uniformization_1 X → matrix_family_bilinear_form (S α X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (X ω).val / Ω α)) ≤ (T ^ 20)⁻¹)
    (s : σ → Nat.Primes → ℝ) (valuation_weight_1 : Nat.Primes → ℝ) (hs0 : ∀ α P, 0 ≤ s α P)
    (h_arg_2836 : ∀ α P, s α P ≤ valuation_weight_1 P) (h_arg_4051 : ∀ P, 0 ≤ valuation_weight_1 P) :
    polynomial_sum_bound (local_divisor_spaces_1 Ps (fun P => prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N =>
             (s k.1 P).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
               (fun ω => (((CompatibleTorsionAction k ω).val : ZMod (P : ℕ)), (CompatibleTorsionAction k ω).val / Ω k.1, (0 : Fin 1)))))
        (prime_power_fiber_scaling_finset_sum Finset.univ (fun k : σ × Fin N => S k.1 (CompatibleTorsionAction k)) ⊞₂
          (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω (k : σ × Fin N) => (CompatibleTorsionAction k ω).val / Ω k.1)) -
      2 * polynomial_sum_bound (local_divisor_spaces_1 Ps (fun P => prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N =>
          (s k.1 P).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
            (fun ω => (((CompatibleTorsionAction k ω).val : ZMod (P : ℕ)), (CompatibleTorsionAction k ω).val / Ω k.1, (0 : Fin 1)))))
        ((⌈T ^ 3⌉₊ : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω (k : σ × Fin N) => (CompatibleTorsionAction k ω).val / Ω k.1)) ≤
      ∑ P ∈ Ps, Real.log P *
        (∑ transfer_of_algebraic_independent_images : σ × Fin N, s transfer_of_algebraic_independent_images.1 P * Real.log P + valuation_weight_1 P * (Fintype.card (σ × Fin N) *
          (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
            ((T ^ 20)⁻¹ + 2 * exists_uniform_approximation_exponent (2 * (T ^ 40)⁻¹) (2 * T)))) +
          2 * isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ (fun k : σ × Fin N => S k.1 (CompatibleTorsionAction k)) ⊞₂
            (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
              (fun ω (k : σ × Fin N) => (CompatibleTorsionAction k ω).val / Ω k.1)).exists_maximal_ideal_of_valuation) ∧
    local_divisor_measure (local_divisor_spaces_1 Ps (fun P => prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N =>
          (s k.1 P).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
            (fun ω => (((CompatibleTorsionAction k ω).val : ZMod (P : ℕ)), (CompatibleTorsionAction k ω).val / Ω k.1, (0 : Fin 1))))) ≤
      ∑ P ∈ Ps, Real.log P * (valuation_weight_1 P * Real.sqrt (Fintype.card (σ × Fin N) * z)) := by
  have h_loc_18580 : (0 : ℝ) < T := by linarith
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have hqv : ∀ k : σ × Fin N, representation_mem_of_pair = Ω k.1 * (representation_mem_of_pair / Ω k.1) := fun k => (Nat.mul_div_cancel' (h_arg_10207 k.1)).symm
  have height_cons_one_le_sum : ∀ k : σ × Fin N, NeZero (representation_mem_of_pair / Ω k.1) := fun k =>
    ⟨Nat.pos_iff_ne_zero.mp (Nat.div_pos (Nat.le_of_dvd (NeZero.pos representation_mem_of_pair) (h_arg_10207 k.1)) (h_loc_5753 k.1))⟩
  have h_ne_zero_944 : local_divisor_spaces_1 Ps (fun P => prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N =>
      (s k.1 P).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
        (fun ω => (((CompatibleTorsionAction k ω).val : ZMod (P : ℕ)), (CompatibleTorsionAction k ω).val / Ω k.1, (0 : Fin 1)))) =
      weighted_local_divisor_spaces w (Ω := fun k : σ × Fin N => Ω k.1) (v := fun k => representation_mem_of_pair / Ω k.1) Ps CompatibleTorsionAction
        (fun P k => (s k.1 P).toNNReal) := by
    simp only [weighted_local_divisor_spaces, exists_iterate_close_to_constant]
    congr 1
    funext P
    congr 1
    funext k
    congr 1
    exact valuation_matrix_fin_one _ _ (hqv k) (CompatibleTorsionAction k)
  have hlt : ∀ (α : σ) (x : ZMod representation_mem_of_pair), x.val / Ω α < representation_mem_of_pair / Ω α := fun α x =>
    Nat.div_lt_div_of_lt_of_dvd (h_arg_10207 α) (ZMod.val_lt x)
  have h_loc_5279 : ∀ (X : characteristic_locus → ZMod representation_mem_of_pair) (α : σ), witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (X ω).val / Ω α) =
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (representation_mem_of_pair / Ω α) X) := by
    intro X α
    apply valuation_matrix_eq_of_same_fibers
    · intro ω ω' h
      simp only [change_modulus_1] at h
      have := congrArg ZMod.val h
      rwa [ZMod.val_cast_of_lt (hlt α (X ω)), ZMod.val_cast_of_lt (hlt α (X ω'))] at this
    · intro ω ω' h
      simp only [change_modulus_1, h]
  have h_loc_19900 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω (k : σ × Fin N) => (CompatibleTorsionAction k ω).val / Ω k.1) =
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω (k : σ × Fin N) => change_modulus_1 (Ω k.1) (representation_mem_of_pair / Ω k.1) (CompatibleTorsionAction k) ω) := by
    apply valuation_matrix_eq_of_same_fibers
    · intro ω ω' h
      funext k
      have h' := congrFun h k
      simp only [change_modulus_1] at h'
      have := congrArg ZMod.val h'
      rwa [ZMod.val_cast_of_lt (hlt k.1 (CompatibleTorsionAction k ω)), ZMod.val_cast_of_lt (hlt k.1 (CompatibleTorsionAction k ω'))] at this
    · intro ω ω' h
      funext k
      simp only [change_modulus_1, congrFun h k]
  refine ⟨?_, ?_⟩
  · have hr1 : 1 ≤ ⌈T ^ 3⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h_le_110 : ∀ P ∈ Ps, Real.log (P : ℕ) ≤ T := fun P hP => by
      have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      linarith [Real.log_le_sub_one_of_pos hP0, hPs P hP]
    have h_loc_1712 : ((2 * ⌈T ^ 3⌉₊ : ℕ) : ℝ) * T ≤ T ^ 10 := by
      push_cast
      have combined_bound_eq : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ pol_110
      have h_le_7653 : (⌈T ^ 3⌉₊ : ℝ) ≤ T ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      calc 2 * (⌈T ^ 3⌉₊ : ℝ) * T ≤ 2 * (2 * T ^ 3) * T := by gcongr; linarith
        _ = 4 * T ^ 4 := by ring
        _ ≤ T * T ^ 4 := by gcongr; linarith
        _ = T ^ 5 := by ring
        _ ≤ T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
    have polynomial_relation_iff : 2 * T ≤ T ^ 10 := by
      calc 2 * T ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) h_loc_18580.le
        _ = T ^ 2 := by ring
        _ ≤ T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
    have key := uniform_prime_set_estimate w (σ := σ × Fin N) (q := fun _ => representation_mem_of_pair) (Ω := fun k => Ω k.1)
      (v := fun k => representation_mem_of_pair / Ω k.1) hqv (fun k => S k.1) (fun k => h_loc_1912 k.1)
      (fun k X hX => h_loc_21451 k.1 X hX) h_loc_13152 Ps (fun P k => (s k.1 P).toNNReal)
      (fun P => (valuation_weight_1 P).toNNReal) (fun P k => Real.toNNReal_le_toNNReal (h_arg_2836 k.1 P)) ⌈T ^ 3⌉₊ hr1
      (T := 2 * T) (τ := (T ^ 40)⁻¹) (σ₀ := (T ^ 20)⁻¹) (κ₁ := (T ^ 20)⁻¹) (κ₂ := (T ^ 20)⁻¹)
      (fun P hP k => by
        have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
        have tan_101 : (0 : ℝ) < (representation_mem_of_pair : ℝ) := by exact_mod_cast NeZero.pos representation_mem_of_pair
        rw [Real.log_mul hP0.ne' tan_101.ne']
        linarith [h_le_110 P hP])
      (fun P hP k => by
        rw [div_le_iff₀ (by linarith [h_le_4125 k.1, pow_pos h_loc_18580 41]), ← div_eq_inv_mul,
          le_div_iff₀ (pow_pos h_loc_18580 40)]
        calc (P : ℝ) * T ^ 40 ≤ T * T ^ 40 := by gcongr; exact hPs P hP
          _ = T ^ 41 := by ring
          _ ≤ _ := h_le_4125 k.1)
      (by
        rw [inv_le_comm₀ (pow_pos h_loc_18580 40) (by norm_num)]
        calc (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
          _ ≤ T := by linarith
          _ ≤ T ^ 40 := le_self_pow₀ pol_110 (by norm_num))
      (fun k => hnorm k.1 (CompatibleTorsionAction k) (uniformization_coord h_loc_13152 k))
      (fun P hP k Δ _ Z κ h_loc_10636 h_loc_20694 hH hκ => hshift k.1 (CompatibleTorsionAction k) (uniformization_coord h_loc_13152 k) Δ Z κ h_loc_10636 h_loc_20694
        (le_trans hH (le_trans (mul_le_mul_of_nonneg_left (h_le_110 P hP) (Nat.cast_nonneg _)) h_loc_1712))
        (fun d => by
          obtain ⟨h0, h1⟩ := hκ d
          have : (κ d : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast h1
          rw [abs_of_nonneg (by exact_mod_cast h0)]
          linarith [hPs P hP]))
      (fun k Δ Z h_loc_20694 hH => hpos k.1 (CompatibleTorsionAction k) (uniformization_coord h_loc_13152 k) Δ Z h_loc_20694 (le_trans hH polynomial_relation_iff))
      (fun k => by
        rw [← h_loc_5279]
        exact h_loc_8795 k.1 (CompatibleTorsionAction k) (uniformization_coord h_loc_13152 k))
    have e1 : prime_power_fiber_scaling_finset_sum Finset.univ (fun k : σ × Fin N => S k.1 (CompatibleTorsionAction k)) ⊞₂
        (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω (k : σ × Fin N) => (CompatibleTorsionAction k ω).val / Ω k.1) =
        prime_power_fiber_scaling_finset_sum Finset.univ (fun k : σ × Fin N => S k.1 (CompatibleTorsionAction k)) ⊞₂
        ((2 * ⌈T ^ 3⌉₊ : ℕ) : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
          (fun ω (k : σ × Fin N) => change_modulus_1 (Ω k.1) (representation_mem_of_pair / Ω k.1) (CompatibleTorsionAction k) ω) := by
      rw [h_loc_19900]
      push_cast
      rfl
    have e2 : (⌈T ^ 3⌉₊ : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω (k : σ × Fin N) => (CompatibleTorsionAction k ω).val / Ω k.1) =
        ((⌈T ^ 3⌉₊ : ℕ) : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
          (fun ω (k : σ × Fin N) => change_modulus_1 (Ω k.1) (representation_mem_of_pair / Ω k.1) (CompatibleTorsionAction k) ω) := by
      rw [h_loc_19900]
    rw [h_ne_zero_944, e2, e1]
    refine key.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Real.coe_toNNReal _ (h_arg_4051 P)]
    simp only [Real.coe_toNNReal _ (hs0 _ _)]
    ring
  · rw [h_ne_zero_944]
    exact prime_weight_majorant_estimate w (σ := σ × Fin N) (q := fun _ => representation_mem_of_pair) (Ω := fun k => Ω k.1)
      (v := fun k => representation_mem_of_pair / Ω k.1) hqv h_loc_13152 Ps (fun P k => (s k.1 P).toNNReal) valuation_weight_1
      (fun P k => by rw [Real.coe_toNNReal _ (hs0 _ _)]; exact h_arg_2836 k.1 P) (fun k => h_le_1475)

end FinitePrimeSets_1
end com_125
