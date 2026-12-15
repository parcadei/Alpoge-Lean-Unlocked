module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.ExistsBoundedIntegerArrays_M86104

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

private theorem log_le_fifth {Θ : ℝ} (hΘ : 100 ≤ Θ) : Real.log Θ ≤ Θ / 5 := by
  have h := Real.log_le_rpow_div (x := Θ) (ε := 1 / 2) (by linarith) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ Θ by linarith)
  have hlo_156 : (10 : ℝ) ≤ Real.sqrt Θ := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hΘ
  nlinarith

private theorem log_product_power_le {Θ : ℝ} {C κ m N : ℕ} (hN : 1 ≤ N) (hC : 1 ≤ C) (hκ : 1 ≤ κ) (hm : 1 ≤ m)
    (hΘ : 100 ≤ Θ) (h_loc_16224 : (C : ℝ) ≤ Θ) (h_loc_6687 : (κ : ℝ) ≤ Θ) (h_loc_10017 : (m : ℝ) ≤ Θ)
    (h_loc_2619 : Real.log N ≤ Θ) :
    Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ≤ Θ ^ 2 := by
  have lie_103 : (0 : ℝ) < N := by exact_mod_cast hN
  have integral_finset : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have h_le_1469 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_le_3811 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_le_1469 hm1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have h_le_8701 : Real.log C ≤ Real.log Θ := Real.log_le_log (by linarith) h_loc_16224
  have h_loc_24925 : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
    have h2 : Real.log ((κ : ℝ) * m) ≤ Real.log (Θ ^ 2) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at h2
  have h1 : (m : ℝ) * Real.log C ≤ Θ * Real.log Θ :=
    mul_le_mul h_loc_10017 h_le_8701 (Real.log_nonneg integral_finset) (by linarith)
  have h2 : (C : ℝ) * Real.log ((κ : ℝ) * m) ≤ Θ * (2 * Real.log Θ) :=
    mul_le_mul h_loc_16224 h_loc_24925 (Real.log_nonneg h_le_3811) (by linarith)
  have h5 := log_le_fifth hΘ
  have abv_100 : Θ * Real.log Θ ≤ Θ * (Θ / 5) := mul_le_mul_of_nonneg_left h5 (by linarith)
  nlinarith

private theorem normalized_weight_abs_le {κ m : ℕ} {E : Finset (Fin κ → Fin (m + 1) → ℤ)} {h_loc_12532 : ℝ}
    (noe_100 : ∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ h_loc_12532) :
    ∀ z ∈ normalized_weight_forms E, ∀ α, |((z α : ℤ) : ℝ)| ≤ h_loc_12532 := by
  intro z hz α
  simp only [normalized_weight_forms, Finset.mem_map] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  exact noe_100 a ha α.1 α.2

private theorem domain_weight_vector_injective {κ m N : ℕ} [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) :
    Function.Injective (domain_weight_vector 𝓔 N) := by
  intro x y hxy
  have h : ∀ α, (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ) = (N : ℤ) * y.1.1 α + ((y.2 α).val : ℤ) :=
    fun α => congrFun hxy α
  have hξ : ∀ α, x.2 α = y.2 α := by
    intro α
    have h' := congrArg (fun z : ℤ => (z : ZMod N)) (h α)
    simpa using h'
  have he : ∀ α, x.1.1 α = y.1.1 α := by
    intro α
    have h' := h α
    rw [hξ α] at h'
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact mul_left_cancel₀ hN (by linarith)
  exact Prod.ext (Subtype.ext (funext he)) (funext hξ)

theorem exists_nonempty_normalized_weight_forms : ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ (Θ : ℝ) (κ m N : ℕ) [NeZero N], 1 ≤ κ → 1 ≤ m →
    100 ≤ Θ → (C : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → (m : ℝ) ≤ Θ → Real.log N ≤ Θ →
    ∃ E : Finset (Fin κ → Fin (m + 1) → ℤ), (normalized_weight_forms E).Nonempty ∧
      Function.Injective (domain_weight_vector (normalized_weight_forms E) N) ∧
      (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) ∧
      (∀ x α, |(domain_weight_vector (normalized_weight_forms E) N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      1 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ∧
      Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ≤ Θ ^ 2 ∧
      (∑ v, exists_bounded_projective_scaling v * ∑ i : Fin m,
          Ari_102.complex_function_condition_2.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              bilinear_map_mem_of_compatible v (lift_residue_array (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * Ari_102.complex_function_condition_2.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (rational_matrix_point_condition m : ℝ) * recursive_weight_bound + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) := by
  obtain ⟨CompatibleRealComplexCoordinates, h_arg_4479, hreg⟩ := exists_bounded_integer_arrays
  refine ⟨⌈8 * CompatibleRealComplexCoordinates⌉₊, ?_⟩
  intro C hC Θ κ m N _ hκ hm hΘ h_loc_16224 h_loc_6687 h_loc_10017 h_loc_2619
  obtain ⟨E, h_loc_12532, eva_108, hRb, noe_100, hH⟩ := hreg m κ hκ
  have h_loc_1703 : 8 * CompatibleRealComplexCoordinates ≤ (C : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hC)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have integral_finset : 1 ≤ C := by exact_mod_cast (show (1 : ℝ) ≤ C by linarith)
  have h_le_1469 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_le_3811 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_le_1469 hm1
  have exh_100 := log_product_power_le (N := N) (by exact_mod_cast hN1) integral_finset hκ hm hΘ h_loc_16224 h_loc_6687 h_loc_10017 h_loc_2619
  have h_le_1527 : 0 ≤ h_loc_12532 := by
    obtain ⟨y, hy⟩ := eva_108
    exact (abs_nonneg _).trans (noe_100 y hy ⟨0, hκ⟩ 0)
  have hsq : (((m + 1) * κ : ℕ) : ℝ) ^ 2 ≤ 4 * ((κ : ℝ) * m) ^ 2 := by
    push_cast
    have h1 : ((m : ℝ) + 1) * κ ≤ 2 * ((κ : ℝ) * m) := by nlinarith
    have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * κ := by positivity
    calc (((m : ℝ) + 1) * κ) ^ 2 ≤ (2 * ((κ : ℝ) * m)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 4 * ((κ : ℝ) * m) ^ 2 := by ring
  have mem_of_coeff_mem : 8 * CompatibleRealComplexCoordinates ^ m ≤ (C : ℝ) ^ m := by
    have h_loc_9582 : (8 : ℝ) ≤ 8 ^ m := by
      calc (8 : ℝ) = 8 ^ 1 := by norm_num
        _ ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hm
    calc 8 * CompatibleRealComplexCoordinates ^ m ≤ 8 ^ m * CompatibleRealComplexCoordinates ^ m :=
          mul_le_mul_of_nonneg_right h_loc_9582 (by positivity)
      _ = (8 * CompatibleRealComplexCoordinates) ^ m := (mul_pow _ _ _).symm
      _ ≤ (C : ℝ) ^ m := pow_le_pow_left₀ (by positivity) h_loc_1703 m
  have finite_group_eq : 2 ≤ C := by exact_mod_cast (show (2 : ℝ) ≤ C by linarith)
  have h_loc_8891 : ((κ : ℝ) * m) ^ 2 ≤ ((κ : ℝ) * m) ^ C := pow_le_pow_right₀ h_le_3811 finite_group_eq
  have hX1 : 1 ≤ ((κ : ℝ) * m) ^ 2 * CompatibleRealComplexCoordinates ^ m := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_3811) (one_le_pow₀ h_arg_4479)
  have h_le_4561 : h_loc_12532 ≤ 4 * ((κ : ℝ) * m) ^ 2 * CompatibleRealComplexCoordinates ^ m :=
    hRb.trans (mul_le_mul_of_nonneg_right hsq (by positivity))
  have h_le_6048 : h_loc_12532 + 1 ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C :=
    calc h_loc_12532 + 1 ≤ ((κ : ℝ) * m) ^ 2 * (8 * CompatibleRealComplexCoordinates ^ m) := by nlinarith
      _ ≤ ((κ : ℝ) * m) ^ C * (C : ℝ) ^ m := mul_le_mul h_loc_8891     mem_of_coeff_mem (by positivity) (by positivity)
      _ = (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := mul_comm _ _
  have h_finite_13 : 1 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    have h1 : (1 : ℝ) ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by linarith
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) := mul_le_mul hN1 h1 (by norm_num) (by linarith)
      _ = (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by ring
  have h_le_760 : h_loc_12532 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    have h1 : (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) :=
      le_mul_of_one_le_left (by positivity) hN1
    rw [← mul_assoc] at h1
    linarith
  refine ⟨E, eva_108.map, domain_weight_vector_injective _, ?_, ?_, h_finite_13, exh_100, hH N⟩
  · intro y hy k l
    calc |((y k l : ℤ) : ℝ)| ≤ h_loc_12532 := noe_100 y hy k l
      _ ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := h_le_760
      _ = Real.exp (Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)) :=
          (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Θ ^ 2) := Real.exp_le_exp.mpr exh_100
  · intro x α
    have hz := normalized_weight_abs_le noe_100 x.1.1 x.1.2 α
    have height_cons_one_le_sum : (0 : ℝ) ≤ ((x.2 α).val : ℝ) := by positivity
    have h_le_8635 : ((x.2 α).val : ℝ) < N := by exact_mod_cast ZMod.val_lt (x.2 α)
    have hT : (domain_weight_vector (normalized_weight_forms E) N x α : ℝ) = (N : ℝ) * (x.1.1 α : ℝ) + ((x.2 α).val : ℝ) := by
      simp [domain_weight_vector]
    rw [hT]
    have lie_103 : (0 : ℝ) ≤ N := by linarith
    calc |(N : ℝ) * (x.1.1 α : ℝ) + ((x.2 α).val : ℝ)|
        ≤ |(N : ℝ) * (x.1.1 α : ℝ)| + |((x.2 α).val : ℝ)| := abs_add_le _ _
      _ = (N : ℝ) * |(x.1.1 α : ℝ)| + ((x.2 α).val : ℝ) := by
          rw [abs_mul, abs_of_nonneg lie_103, abs_of_nonneg height_cons_one_le_sum]
      _ ≤ (N : ℝ) * h_loc_12532 + N := by nlinarith
      _ = (N : ℝ) * (h_loc_12532 + 1) := by ring
      _ ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) := mul_le_mul_of_nonneg_left h_le_6048 lie_103
      _ = (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by ring

end ExtendedRiemannHypothesis_1.Filter
