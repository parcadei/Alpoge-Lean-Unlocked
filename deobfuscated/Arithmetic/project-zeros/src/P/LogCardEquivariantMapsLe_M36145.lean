module

public import P.EqZeroOfGridVanishing_M91130

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.WeightCongruences

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.Filter

theorem log_card_equivariant_maps_le (BoundedProjectionData : ℕ) {κ m : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (N : ℕ) [NeZero N] (hm : 1 ≤ m) (hκ : 1 ≤ κ)
    (h_arg_9053 : weight_encoding_condition BoundedProjectionData 𝓔 N) :
    Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤
      κ * (m + 1) * (Real.log N + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * Real.log (κ * m)) := by
  obtain ⟨eva_108, hinj, noe_100⟩ := h_arg_9053
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_le_1469 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have h_le_3811 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_le_1469 hm1
  have h_le_5865 : (0 : ℝ) ≤ BoundedProjectionData := Nat.cast_nonneg BoundedProjectionData
  set B : ℝ := (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData with h_arg_4920
  have hB0 : 0 ≤ B := by positivity
  set b : ℤ := ⌊B⌋ with h_arg_12842
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := Int.floor_nonneg.mpr hB0
  have h_le_1937 : (b : ℝ) ≤ B := Int.floor_le B
  have h_mem_1054 : (0 : ℝ) ≤ b := by exact_mod_cast analytic_polynomial_condition_of_special_linear
  let T : Finset (NormalizedWeightCoordinates κ m → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-b) b
  have hmem : ∀ x, domain_weight_vector 𝓔 N x ∈ T := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    have h1 := abs_le.mp (noe_100 x α)
    rw [Finset.mem_Icc]
    constructor
    · have h2 : -(domain_weight_vector 𝓔 N x α) ≤ b := Int.le_floor.mpr (by push_cast; linarith [h1.1])
      omega
    · exact Int.le_floor.mpr h1.2
  have hcard : Fintype.card (EquivariantDomainMap 𝓔 N) ≤ T.card := by
    have h := Fintype.card_le_of_injective (fun x => (⟨domain_weight_vector 𝓔 N x, hmem x⟩ : T))
      (fun x y hxy => hinj (congrArg Subtype.val hxy))
    simpa using h
  have e2 : b + 1 - -b = 2 * b + 1 := by ring
  have hme_102 : T.card = (2 * b + 1).toNat ^ (κ * (m + 1)) := by
    simp only [T, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    rw [e2]
  have hcR : (Fintype.card (EquivariantDomainMap 𝓔 N) : ℝ) ≤ (2 * (b : ℝ) + 1) ^ (κ * (m + 1)) := by
    have h1 : ((2 * b + 1).toNat : ℝ) = 2 * (b : ℝ) + 1 := by
      have h0 : ((2 * b + 1).toNat : ℤ) = 2 * b + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h0
    calc (Fintype.card (EquivariantDomainMap 𝓔 N) : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
      _ = ((2 * b + 1).toNat : ℝ) ^ (κ * (m + 1)) := by rw [hme_102, Nat.cast_pow]
      _ = _ := by rw [h1]
  have hpos : (0 : ℝ) < Fintype.card (EquivariantDomainMap 𝓔 N) := by
    have : Nonempty (EquivariantDomainMap 𝓔 N) := by
      obtain ⟨e, he⟩ := eva_108
      exact ⟨(⟨e, he⟩, fun _ => 0)⟩
    exact_mod_cast Fintype.card_pos
  have hb1 : (0 : ℝ) < 2 * (b : ℝ) + 1 := by linarith
  have coefficient_norm_4 : Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * (b : ℝ) + 1) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hpos hcR
  have hL2 : Real.log (2 * (b : ℝ) + 1) ≤ Real.log (2 * B + 1) :=
    Real.log_le_log hb1 (by linarith)
  have scale_eq : B ≤ (N : ℝ) * ((BoundedProjectionData : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData := by
    rw [h_arg_4920]
    gcongr <;> linarith
  have h_le_6454 : (1 : ℝ) ≤ (N : ℝ) * ((BoundedProjectionData : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData := by
    have h1 : (1 : ℝ) ≤ ((BoundedProjectionData : ℝ) + 1) ^ m := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ BoundedProjectionData := one_le_pow₀ h_le_3811
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 h1) h2
  have lie_103 : (N : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have analytic_geometry : ((BoundedProjectionData : ℝ) + 1) ^ m ≠ 0 := pow_ne_zero _ (ne_of_gt (by linarith))
  have hK0 : ((κ : ℝ) * m) ^ BoundedProjectionData ≠ 0 := pow_ne_zero _ (ne_of_gt (by linarith))
  have h_loc_3706 : Real.log (3 * ((N : ℝ) * ((BoundedProjectionData : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData)) =
      Real.log 3 + Real.log N + m * Real.log ((BoundedProjectionData : ℝ) + 1) + BoundedProjectionData * Real.log ((κ : ℝ) * m) := by
    have e : 3 * ((N : ℝ) * ((BoundedProjectionData : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData) =
        3 * (N : ℝ) * ((BoundedProjectionData : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData := by ring
    rw [e, Real.log_mul (mul_ne_zero (mul_ne_zero (by norm_num) lie_103) analytic_geometry) hK0,
      Real.log_mul (mul_ne_zero (by norm_num) lie_103) analytic_geometry, Real.log_mul (by norm_num) lie_103,
      Real.log_pow, Real.log_pow]
  have h_le_2791 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have h_le_8701 : Real.log ((BoundedProjectionData : ℝ) + 1) ≤ BoundedProjectionData := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (BoundedProjectionData : ℝ) + 1)
    linarith
  have h_loc_23058 : 0 ≤ Real.log ((κ : ℝ) * m) := Real.log_nonneg h_le_3811
  have hS : Real.log (2 * B + 1) ≤ Real.log N + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * Real.log (κ * m) := by
    have h3 : Real.log (2 * B + 1) ≤
        Real.log (3 * ((N : ℝ) * ((BoundedProjectionData : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData)) :=
      Real.log_le_log (by linarith) (by linarith)
    have h_lt_825 : (m : ℝ) * Real.log ((BoundedProjectionData : ℝ) + 1) ≤ m * BoundedProjectionData :=
      mul_le_mul_of_nonneg_left h_le_8701 (by linarith)
    rw [h_loc_3706] at h3
    nlinarith [h_lt_825, h3, h_le_2791, hm1, h_loc_23058]
  have hK : (0 : ℝ) ≤ (κ : ℝ) * ((m : ℝ) + 1) := by positivity
  calc Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * (b : ℝ) + 1) := coefficient_norm_4
    _ ≤ (κ : ℝ) * ((m : ℝ) + 1) * Real.log (2 * B + 1) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hL2 hK
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hK

end ExtendedRiemannHypothesis_1.Base.WeightCongruences
