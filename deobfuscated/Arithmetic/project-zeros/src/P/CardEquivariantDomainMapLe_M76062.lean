module
public import P.LeSuccIterateOfAbsLe_M19124
public import P.DistSumLeSumDist_M33129
public import P.AnalyticMatrixBoundsMono_M00916

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

namespace MeasurePartition

theorem card_equivariant_domain_map_le {κ m N : ℕ} [NeZero N] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} (hinj : Function.Injective (domain_weight_vector 𝓔 N)) {valuation_range : ℝ}
    (hR : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) (hlo_118 : 0 ≤ valuation_range) :
    (Fintype.card (EquivariantDomainMap 𝓔 N) : ℝ) ≤ (2 * valuation_range + 1) ^ (κ * (m + 1)) := by
  have hmem : ∀ x α, domain_weight_vector 𝓔 N x α ∈ Finset.Icc (-⌊valuation_range⌋) ⌊valuation_range⌋ := by
    intro x α
    have h := hR x α
    rw [Finset.mem_Icc]
    constructor
    · have h1 : ((-(domain_weight_vector 𝓔 N x α) : ℤ) : ℝ) ≤ valuation_range := by
        have := neg_abs_le ((domain_weight_vector 𝓔 N x α : ℤ) : ℝ)
        push_cast
        linarith
      have h2 : -(domain_weight_vector 𝓔 N x α) ≤ ⌊valuation_range⌋ := Int.le_floor.mpr h1
      linarith
    · exact Int.le_floor.mpr (le_trans (le_abs_self _) h)
  let f : EquivariantDomainMap 𝓔 N → (NormalizedWeightCoordinates κ m → Finset.Icc (-⌊valuation_range⌋) ⌊valuation_range⌋) := fun x α => ⟨domain_weight_vector 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    exact congrArg Subtype.val (congrFun hxy α)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc] at hc
  have h_loc_4948 : Fintype.card (NormalizedWeightCoordinates κ m) = κ * (m + 1) := by
    simp only [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
  rw [h_loc_4948] at hc
  have hF0 : 0 ≤ ⌊valuation_range⌋ := Int.floor_nonneg.mpr hlo_118
  have h0 : 0 ≤ ⌊valuation_range⌋ + 1 - -⌊valuation_range⌋ := by omega
  have e : (((⌊valuation_range⌋ + 1 - -⌊valuation_range⌋).toNat : ℕ) : ℝ) = 2 * (⌊valuation_range⌋ : ℝ) + 1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    push_cast
    ring
  have hfl := Int.floor_le valuation_range
  have hc' : (Fintype.card (EquivariantDomainMap 𝓔 N) : ℝ) ≤ (((⌊valuation_range⌋ + 1 - -⌊valuation_range⌋).toNat : ℕ) : ℝ) ^ (κ * (m + 1)) := by
    exact_mod_cast hc
  rw [e] at hc'
  refine hc'.trans (pow_le_pow_left₀ ?_ (by linarith) _)
  have : (0 : ℝ) ≤ (⌊valuation_range⌋ : ℝ) := by exact_mod_cast hF0
  linarith

theorem standard_triple_lattice_point : FiniteIndexData.lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem geometric_fiber_weight_le_four (v : marked_geometric_fiber) : (bounded_weighted_family_estimate v : ℝ) ≤ 4 := by
  cases v <;> norm_num [bounded_weighted_family_estimate]

end MeasurePartition

open MeasurePartition

theorem modular_scale_implication : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {ε Θ : ℝ} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {ϖ : ℝ≥0}
      {R i₀ : ℕ},
    FiniteMeasureScaleBounds c sc g → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (domain_weight_vector 𝓔 N) →
    (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    FiniteIndexData.dist_le_of_observable_family_close (lattice_span_locus_mono (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (prime_power_residue_family_condition.neg_mul_error_bound sc 7) := by
  refine ⟨5, 2, fun C c submodule_geometry nor_101 => ?_⟩
  intro w sc g ε Θ κ m N _ 𝓔 ϖ R i₀ h_loc_2028 aev_102 hε hκ hm h_loc_6687 hΘ h_loc_16224 theta_pow_le_scale_1 hϖ h_loc_5338 hRT hinj hB h_le_5243 h_le_5949
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have h_loc_12998 : (0 : ℝ) < Θ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have lie_103 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hNe : (N : ℝ) ≤ Real.exp Θ := by
    calc (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log lie_103).symm
      _ ≤ Real.exp Θ := Real.exp_le_exp.mpr h_le_5243
  have analytic_geometry : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have mem_of_coeff_mem : (C : ℝ) ^ m ≤ Θ ^ m := pow_le_pow_left₀ analytic_geometry h_loc_16224 m
  have h_le_3811 : (κ : ℝ) * m ≤ Θ ^ 2 := by
    rw [sq]; exact mul_le_mul h_loc_6687 hm hm0 h_le_3767
  have h_loc_8891 : ((κ : ℝ) * m) ^ C ≤ (Θ ^ 2) ^ C := pow_le_pow_left₀ (by positivity) h_le_3811 C
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Real.exp Θ * Θ ^ m * (Θ ^ 2) ^ C := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by
    have a : 1 ≤ Real.exp Θ := Real.one_le_exp h_le_3767
    have b : 1 ≤ Θ ^ m := one_le_pow₀ h_le_5806
    have c' : 1 ≤ (Θ ^ 2) ^ C := one_le_pow₀ (one_le_pow₀ h_le_5806)
    rw [hP]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Real.exp Θ * Θ ^ m * (Θ ^ 2) ^ C :=
        mul_le_mul (mul_le_mul a b zero_le_one (by linarith)) c' zero_le_one (by positivity)
  have h_loc_19423 : (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ P := by
    rw [hP]
    exact mul_le_mul (mul_le_mul hNe mem_of_coeff_mem (by positivity) (Real.exp_pos _).le) h_loc_8891 (by positivity)
      (by positivity)
  have h_loc_14222 := card_equivariant_domain_map_le hinj hB (by positivity)
  have h_loc_16641 : (Fintype.card (EquivariantDomainMap 𝓔 N) : ℝ) ≤ (3 * P) ^ (κ * (m + 1)) :=
    h_loc_14222.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have h_loc_6797 : Real.log Θ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Θ)
    linarith
  have h_le_5446 : 0 ≤ Real.log Θ := Real.log_nonneg h_le_5806
  have heq : Real.log (3 * P) = Real.log 3 + Θ + m * Real.log Θ + C * (2 * Real.log Θ) := by
    rw [hP, Real.log_mul, Real.log_mul, Real.log_mul, Real.log_exp, Real.log_pow, Real.log_pow,
      Real.log_pow]
    · push_cast
      ring
    all_goals positivity
  have h_le_67 : Real.log (3 * P) ≤ 4 * Θ ^ 2 := by
    rw [heq]
    have h_loc_12444 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have h1 : (m : ℝ) * Real.log Θ ≤ Θ * Θ := mul_le_mul hm h_loc_6797 h_le_5446 h_le_3767
    have h2 : (C : ℝ) * (2 * Real.log Θ) ≤ Θ * (2 * Θ) := mul_le_mul h_loc_16224 (by linarith) (by linarith) h_le_3767
    have h3 : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ h_le_3767
    linarith
  have hcard : Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ Θ ^ C := by
    rcases Nat.eq_zero_or_pos (Fintype.card (EquivariantDomainMap 𝓔 N)) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    · have h_lt_1150 : (0 : ℝ) < Fintype.card (EquivariantDomainMap 𝓔 N) := by exact_mod_cast hpos
      have h1 := Real.log_le_log h_lt_1150 h_loc_16641
      rw [Real.log_pow] at h1
      have hk : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
        push_cast
        have hm1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
        have := mul_le_mul h_loc_6687 hm1 (by positivity) h_le_3767
        linarith
      have hlo_200 : 0 ≤ Real.log (3 * P) := Real.log_nonneg (by linarith)
      have h2 : ((κ * (m + 1) : ℕ) : ℝ) * Real.log (3 * P)       ≤ 8 * Θ ^ 4 := by
        calc ((κ * (m + 1) : ℕ) : ℝ) * Real.log (3 * P) ≤ 2      * Θ ^ 2 * (4 * Θ ^ 2) :=
              mul_le_mul hk h_le_67 hlo_200 (by positivity)
          _ = 8 * Θ ^ 4 := by ring
      have h5 : Θ ^ 5 ≤ Θ ^ C := pow_le_pow_right₀ h_le_5806 submodule_geometry
      have h_loc_9582 : 8 * Θ ^ 4 ≤ Θ ^ 5 := by
        have e : Θ ^ 5 = Θ * Θ ^ 4 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (by linarith) (by       positivity)
      linarith
  have hz : ∀ i : Fin 3, FiniteIndexData.dist_le_of_observable_family_close (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (invariant_family_of_fiber (w := w) m (marked_fiber_triple i) (domain_weight_vector 𝓔 N)))
      (Θ ^ C) (8 * m) 0 := by
    intro i
    have h := FiniteIndexData.analytic_matrix_bounds_smul_1 (bounded_weighted_family_estimate (marked_fiber_triple i))
      (FiniteSetCounting.analytic_matrix_bounds_of_fiber (w := w) (marked_fiber_triple i) (domain_weight_vector 𝓔 N) hcard)
    refine FiniteIndexData.analytic_matrix_bounds_mono h ?_ (by simp)
    have := mul_le_mul_of_nonneg_right (geometric_fiber_weight_le_four (marked_fiber_triple i)) (by positivity : (0 : ℝ) ≤ 2 * m)
    linarith
  have h_lt_1188 := g.beta_condition
  have h_ne_zero_1094 : (0 : ℝ) < ϖ := by
    rw [hϖ]
    have := Real.exp_pos (i₀ * g.η)
    positivity
  have h_lt_46 : 0 < ϖ := by exact_mod_cast h_ne_zero_1094
  have hme_108 := FiniteIndexData.analytic_bounds_family zero_one_two_injective standard_triple_lattice_point (by norm_num : 0 < 3) h_lt_46 R hz
  have hΛ : ((3 : ℝ≥0) : ℝ) * (8 * m) ≤ 100 * m := by
    push_cast
    linarith
  have hT : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_le_5806 nor_101).trans theta_pow_le_scale_1
  have integral_base_eq : (10000 : ℝ) ≤ sc.T := by
    have : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by norm_num) hΘ 2
    norm_num at this
    linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_18580 : (0 : ℝ) < sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := by
    unfold com_125.FiniteMeasureScaleBounds com_125.AdmissibleScale at h_loc_2028
    exact h_loc_2028.2.2.2.1
  have he : ((3 : ℝ≥0) : ℝ) * (0 + 2 / (ϖ : ℝ)) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by
    have hlo_101 : sc.T⁻¹ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by
      unfold prime_power_residue_family_condition.neg_mul_error_bound
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have polynomial_relation_iff : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 nor_101
    have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.inv_sq_pos; positivity)
    have h_le_632 : 2 / 5 * sc.T ^ 2 ≤ (ϖ : ℝ) := by
      rw [hϖ]
      have h1 : sc.T ^ 2 ≤ g.β := polynomial_relation_iff.trans hβ
      have h2 := mul_le_mul_of_nonneg_left he1 h_lt_1188.le
      linarith
    have hinv : sc.T⁻¹ * sc.T ^ 2 = sc.T := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h_le_632 (inv_nonneg.mpr h_loc_18580.le)
    have h4 : 2 / (ϖ : ℝ) ≤ 1 / 3 * sc.T⁻¹ := by
      rw [div_le_iff₀ h_ne_zero_1094]
      linarith
    push_cast
    linarith
  exact FiniteIndexData.analytic_matrix_bounds_mono (FiniteIndexData.analytic_bounds_projection _ (FiniteIndexData.analytic_matrix_bounds_smul_1 3 hme_108)) hΛ he

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1
