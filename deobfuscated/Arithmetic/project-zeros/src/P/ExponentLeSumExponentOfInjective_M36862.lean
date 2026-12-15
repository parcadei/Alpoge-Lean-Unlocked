module

public import P.FiniteBallRegion_M22158
public import P.BoundedParameterSetZero_M46757
public import P.UniformizedNormSqLe_M92004
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ExceptionalIntervals

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.FiniteMeasureSum_5


section Bounds

variable {w : com_125.FlatUltrafilterModel}

private lemma specialized_height_le {Γ : Type} [Fintype Γ] (y : Inv_100 w Γ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ X : characteristic_locus → Γ, siegel_uniformization_1 X → isi_100 (y.Y X) ≤ B) : FiniteIndexData.specialized_height_data y ≤ B := by
  by_cases hX : ∃ X : characteristic_locus → Γ, siegel_uniformization_1 X
  · obtain ⟨X, h_loc_20584⟩ := hX
    rw [FiniteIndexData.siegel_value_eq_of_uniformization y X h_loc_20584]
    exact h X h_loc_20584
  · simp [FiniteIndexData.specialized_height_data, hX, hB]

private lemma integral_le_scale {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc)
    (J : w.InvariantPairApproximation sc q a) {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) : isi_100 (J.Y X) ≤ 2 * sc.T ^ (1 / 2000 : ℝ) := by
  have h := prime_power_residue_family_condition.FiniteResidueMeasure_2.uniformized_norm_sq_le hT J hX
  have adj_101 : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have hs : (sc.T ^ (1 / 2000 : ℝ)) ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101]
    norm_num
  have h0 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg adj_101 _
  nlinarith [matrix_norm_nonneg (J.Y X)]

private lemma siegel_family_sum_norm_bound {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {B M : ℝ} (F : ∀ α, Inv_100 w (Γ α)) (c : σ → ℝ≥0) (hc : ∀ α, (c α : ℝ) ≤ M)
    (hF : ∀ α (Z : characteristic_locus → Γ α), siegel_uniformization_1 Z → isi_100 ((F α).Y Z) ≤ B) (X : characteristic_locus → ∀ α, Γ α) (hX : siegel_uniformization_1 X) :
    isi_100 ((Inv_100.wei_100 fun α => Inv_100.smul (c α) (F α)).Y X) ≤ Fintype.card σ * (M * B) := by
  show isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (c α) • (F α).Y fun o => X o α) ≤ _
  refine (size_sum_le_sum_size _ _).trans ?_
  have h_loc_2770 := ((joint_iff_marginals_and_independence (E := fun α o => X o α)).mp hX).1
  calc ∑ α, isi_100 (c α • (F α).Y fun o => X o α) ≤ ∑ _α : σ, M * B := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [gauss_valuation_smul]
        exact mul_le_mul (hc α) (hF α _ (h_loc_2770 α)) (matrix_norm_nonneg _) (le_trans (NNReal.coe_nonneg _) (hc α))
    _ = Fintype.card σ * (M * B) := by simp

private lemma exponent_le_sum_exponent_of_injective (m i : ℕ) : (((m : ℝ≥0) - (i : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := by
  have h : (m : ℝ≥0) - (i : ℝ≥0) ≤ m := tsub_le_self
  exact_mod_cast h

private lemma residue_family_fiber_bound {sc : RationalUltrascale} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (J : ∀ i, w.InvariantPairApproximation sc (Q i) a) (v : marked_geometric_fiber)
    (X : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q) (hX : siegel_uniformization_1 X) :
    isi_100 ((siegel_family_of_pair_approximations (κ := κ) J v).Y X) ≤ (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * (m * (2 * sc.T ^ (1 / 2000 : ℝ))) := by
  cases v with
  | some b =>
    exact siegel_family_sum_norm_bound (fun α : NormalizedWeightCoordinates κ m => (J α.2).toEquivariantApproximation.toInv_100) (fun α => (m : ℝ≥0) - (α.2 : ℕ))
      (fun α => exponent_le_sum_exponent_of_injective m α.2) (fun α Z int_109 => integral_le_scale hT (J α.2) int_109) (fun o => exists_unique_controlled_labelling b (X o))
      (FiniteIndexData.uniformization_comp_1 (precomp_bijective_preserves_fiber_condition (controlled_labelling_bijective b)) X hX)
  | none =>
    exact siegel_family_sum_norm_bound (fun α : NormalizedWeightCoordinates κ m => (J (Fin.rev α.2)).toEquivariantApproximation.toInv_100)
      (fun α => (m : ℝ≥0) - (α.2 : ℕ)) (fun α => exponent_le_sum_exponent_of_injective m α.2)
      (fun α Z int_109 => integral_le_scale hT (J (Fin.rev α.2)) int_109) (fun o => bounded_residue_data (X o))
      (FiniteIndexData.uniformization_comp_1 (precomp_bijective_preserves_fiber_condition residue_map_bijective) X hX)

private lemma common_modulus_injective_family_bound {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {ε Θ : ℝ} {r κ m N : ℕ} [NeZero N] {ϖ : ℝ≥0}
    {i₀ kl linear_approximation_filter C c : ℕ} (hS : CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter) (h_loc_1377 : (40 : ℝ) ≤ ϖ)
    (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (hinj : Function.Injective (domain_weight_vector 𝓔 N)) {valuation_range : ℝ}
    (h_loc_7091 : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) (exh_100 : Real.log valuation_range ≤ Θ ^ 2) (R : ℕ)
    (X : characteristic_locus → EquivariantDomainMap 𝓔 N) (h_loc_20584 : siegel_uniformization_1 X) : isi_100 ((lattice_span_locus_mono (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
  have hΘ := hS.hundred_le_theta
  have h_lt_46 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have h_le_1469 : 1 ≤ κ := by
    rw [hS.kappa_eq_ceil_inv_sq]
    exact Nat.one_le_iff_ne_zero.mpr (by
      have := hS.ε_pos
      exact (Nat.ceil_pos.mpr (by positivity)).ne')
  have hlo_118 : 0 ≤ valuation_range :=
    le_trans (abs_nonneg _) (h_loc_7091 (X (Classical.arbitrary characteristic_locus)) (⟨0, h_le_1469⟩, 0))
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.index_le_radius) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.kappa_le_theta
  have h_loc_5194 : Real.log (2 * valuation_range + 1) ≤ 2 * Θ ^ 2 := by
    rcases le_or_gt valuation_range 1 with h1 | h1
    · have : Real.log (2 * valuation_range + 1) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
      have h3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      nlinarith
    · have h3 : Real.log (2 * valuation_range + 1) ≤ Real.log 3 + Real.log valuation_range := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log (by linarith) (by linarith)
      have h4 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      nlinarith
  have h_le_6895 : (0 : ℝ) < Fintype.card (EquivariantDomainMap 𝓔 N) := by
    have : Nonempty (EquivariantDomainMap 𝓔 N) := ⟨X (Classical.arbitrary characteristic_locus)⟩
    exact_mod_cast Fintype.card_pos
  have hL : Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ 4 * Θ ^ 4 := by
    have hc := card_equivariant_domain_map_le 𝓔 hinj h_loc_7091 hlo_118
    have h1 : Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * valuation_range + 1) := by
      rw [← Real.log_pow]
      exact Real.log_le_log h_le_6895 hc
    have h2 : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
      push_cast
      nlinarith
    have h3 : 0 ≤ Real.log (2 * valuation_range + 1) := Real.log_nonneg (by linarith)
    calc Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * valuation_range + 1) := h1
      _ ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul h2 h_loc_5194 h3 (by positivity)
      _ = 4 * Θ ^ 4 := by ring
  have hsq : √(Real.log (Fintype.card (EquivariantDomainMap 𝓔 N))) ≤ 2 * Θ ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hF : ∀ v (Y : characteristic_locus → EquivariantDomainMap 𝓔 N), siegel_uniformization_1 Y → isi_100 ((invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)).Y Y) ≤ 2 * Θ ^ 3 := by
    intro v Y hY
    refine (fiber_family_integral v (domain_weight_vector 𝓔 N) Y hY).trans ?_
    calc (m : ℝ) * √(Real.log (Fintype.card (EquivariantDomainMap 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
          mul_le_mul hm hsq (Real.sqrt_nonneg _) (by linarith)
      _ = 2 * Θ ^ 3 := by ring
  have hH := siegel_family_average_norm_le h_lt_46 R (fun v => invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)) hF X h_loc_20584
  have h_loc_11894 : isi_100 ((lattice_span_locus_mono (w := w) 𝓔 N ϖ R).Y X) ≤ isi_100 ((SurjectiveParabolicLieEndomorphism (w := w) 𝓔 N ϖ R).Y X) :=
    local_transform_norm_le _ h_loc_20584.1 ((SurjectiveParabolicLieEndomorphism (w := w) 𝓔 N ϖ R).fix X h_loc_20584)
  have hb : isi_100 ((lattice_span_locus_mono (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
    have h_loc_19667 : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
      rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
      linarith
    have : isi_100 ((SurjectiveParabolicLieEndomorphism (w := w) 𝓔 N ϖ R).Y X) ≤ 3 * ((4 * (2 * Θ ^ 3) + 2 / ϖ) + 22 / ϖ) := hH
    have h_loc_3391 : 1 ≤ Θ ^ 3 := one_le_pow₀ (by linarith)
    have h4 : Θ ^ 4 = Θ * Θ ^ 3 := by ring
    have h5 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by linarith)
    linarith
  exact hb

private lemma scaled_residue_error_le_one {sc : RationalUltrascale} {Θ a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) (hΘ : 100 ≤ Θ)
    (ten_101 : Θ ^ 2916 ≤ sc.T) (ha : a ≤ 48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 2) (hb : b ≤ Θ ^ 4) :
    prime_power_residue_family_condition.neg_mul_error_bound sc 5 * (1 + a + b) ≤ 1 := by
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have pol_110 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h_le_3767 : 0 ≤ Θ := by linarith
  have theta_pow_le_scale_1 : Θ ≤ sc.T ^ (1 / 2916 : ℝ) := by
    have h1 : (Θ ^ 2916 : ℝ) ^ (1 / 2916 : ℝ) ≤ sc.T ^ (1 / 2916 : ℝ) :=
      Real.rpow_le_rpow (by positivity) ten_101 (by norm_num)
    have h2 : (Θ ^ 2916 : ℝ) ^ (1 / 2916 : ℝ) = Θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_3767]
      norm_num
    linarith
  have hlo_148 : ∀ k : ℕ, Θ ^ k ≤ sc.T ^ ((k : ℝ) / 2916) := by
    intro k
    have h1 : Θ ^ k ≤ (sc.T ^ (1 / 2916 : ℝ)) ^ k := pow_le_pow_left₀ h_le_3767 theta_pow_le_scale_1 k
    have h2 : (sc.T ^ (1 / 2916 : ℝ)) ^ k = sc.T ^ ((k : ℝ) / 2916) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_loc_18580.le]
      congr 1
      ring
    linarith
  set x := sc.T ^ (1 / 486 : ℝ) with hx
  have h3 : Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) ≤ x := by
    have h1 := hlo_148 3
    have h2 : sc.T ^ (((3 : ℕ) : ℝ) / 2916) * sc.T ^ (1 / 2000 : ℝ) ≤ x := by
      rw [← Real.rpow_add h_loc_18580]
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
  have h4 : Θ ^ 4 ≤ x :=
    le_trans (hlo_148 4) (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  have h_loc_21054 : (52 : ℝ) ≤ x := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 486 : ℝ) ≤ x := Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 486 : ℝ) = (10 : ℝ) ^ (((5000 : ℕ) : ℝ) * (1 / 486 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h3 : (10 : ℝ) ^ ((2 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (((5000 : ℕ) : ℝ) * (1 / 486 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_natCast] at h3
    linarith
  have hxx : x * x = sc.T ^ ((1 / 3 : ℝ) ^ 5) := by
    rw [hx, ← Real.rpow_add h_loc_18580]
    norm_num
  have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = (x * x)⁻¹ := by
    rw [hxx]
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [Real.rpow_neg h_loc_18580.le]
  have hx0 : 0 < x := by linarith
  have hsum : 1 + a + b ≤ x * x := by nlinarith
  rw [hlo_101, inv_mul_le_iff₀ (by positivity)]
  linarith

end Bounds

theorem exists_common_modulus_bounds (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, valuation_range * (g.β * sc.T) ^ c ≤ Q' i) →
      (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) → (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      denominator_growth_condition ((g.β * sc.T) ^ c) Q' →
    ∀ SiegelAnalyticHypotheses : ∀ i, w.InvariantPairApproximation sc (Q' i) (Cone.pri_103 m ((finite_ball_region g i₀ kl linear_approximation_filter).indicator 1)),
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    prime_power_residue_family_condition.neg_mul_error_bound sc 5 * (1 + FiniteIndexData.specialized_height_data (invariant_family_of_indicator (κ := κ) SiegelAnalyticHypotheses ϖ R') + FiniteIndexData.specialized_height_data (lattice_span_locus_mono (w := w) 𝓔 N ϖ R)) ≤ 1 := by
  refine ⟨0, 2916, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_loc_7091 exh_100 Q' _ _ _ _ _ SiegelAnalyticHypotheses R _ _ R' _ _
  have hT := hE.exists_small_power_specialization
  have hΘ := hS.hundred_le_theta
  have hβ : (100 : ℝ) ≤ g.β := by
    have hw := hE.log_terms_le_fractional_powers.2.2.2.1
    have := sc.hundred_le_thirtieth_power
    have : sc.T ≤ sc.T ^ 2916 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have h_loc_1377 : (40 : ℝ) ≤ ϖ := by
    rw [hS.radius_eq_scaled_exp]
    have : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.inv_sq_pos; positivity)
    nlinarith
  have h_lt_46 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.index_le_radius) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.kappa_le_theta
  have hs0 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hF : ∀ v (Y : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q'), siegel_uniformization_1 Y →
      isi_100 ((siegel_family_of_pair_approximations (κ := κ) SiegelAnalyticHypotheses v).Y Y) ≤ 4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) := by
    intro v Y hY
    refine (residue_family_fiber_bound hT SiegelAnalyticHypotheses v Y hY).trans ?_
    have hK : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
      simp only [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
      push_cast
      nlinarith
    have hM : (m : ℝ) * (2 * sc.T ^ (1 / 2000 : ℝ)) ≤ Θ * (2 * sc.T ^ (1 / 2000 : ℝ)) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    calc (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * (m * (2 * sc.T ^ (1 / 2000 : ℝ)))
        ≤ 2 * Θ ^ 2 * (Θ * (2 * sc.T ^ (1 / 2000 : ℝ))) :=
          mul_le_mul hK hM (by positivity) (by positivity)
      _ = 4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) := by ring
  have hxi : FiniteIndexData.specialized_height_data (invariant_family_of_indicator (κ := κ) SiegelAnalyticHypotheses ϖ R') ≤ 48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 2 := by
    refine specialized_height_le _ (by positivity) fun X hX => ?_
    have h1 := siegel_family_average_norm_le h_lt_46 R' (siegel_family_of_pair_approximations (κ := κ) SiegelAnalyticHypotheses) hF X hX
    have h2 : isi_100 ((invariant_family_of_indicator (κ := κ) SiegelAnalyticHypotheses ϖ R').Y X) ≤ isi_100 ((siegel_family_average ϖ R' (siegel_family_of_pair_approximations (κ := κ) SiegelAnalyticHypotheses)).Y X) :=
      local_transform_norm_le _ hX.1 ((siegel_family_average ϖ R' (siegel_family_of_pair_approximations (κ := κ) SiegelAnalyticHypotheses)).fix X hX)
    have h3 : (72 : ℝ) / ϖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h4 : 3 * ((4 * (4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ)) + 2 / ϖ) + 22 / ϖ) =
        48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 72 / ϖ := by ring
    linarith
  have hum : FiniteIndexData.specialized_height_data (lattice_span_locus_mono (w := w) 𝓔 N ϖ R) ≤ Θ ^ 4 :=
    specialized_height_le _ (by positivity) fun X hX => common_modulus_injective_family_bound hS h_loc_1377 𝓔 hinj h_loc_7091 exh_100 R X hX
  exact scaled_residue_error_le_one hT.1 hΘ hS.theta_pow_le_scale hxi hum

end ExtendedRiemannHypothesis_1.Filter.ExceptionalIntervals
