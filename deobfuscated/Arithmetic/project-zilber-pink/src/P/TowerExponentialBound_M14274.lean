module
public import P.ExistsProjectiveChainExponent_M43376
public import P.ExistsPowerScale_M10947
public import P.FamilyBoundComponent_M59124
public import P.PrimePowerGrowthEstimate_M70161
public import P.ExistsIndependentSubsetRankBound_M10074
public import P.BilinearFormLowerBound_M15707
public import P.ConcatenateIntervalsBound_M60849
public import P.ScaleIndexLe_M03445
import P.EventFunctionalMono_M01722

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone


set_option maxHeartbeats 800000 in
theorem tower_exponential_bound (hH : galois_field_measure_condition) (c₁ : ℕ) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g →
    ∀ (q₀ : Nat.Primes), ((q₀ : ℕ) : ℝ) ≤ sc.T → ∀ (Lp : ℕ) (t : Tow_100 g Lp), t.n ≤ sc.n → 0 < t.n →
    Real.exp (Lp * g.η) ≤ ((q₀ : ℕ) : ℝ) * (1 - 1 / sc.T) → ∀ k : ℕ,
    sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k → ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp sc.T →
    ∃ (sc' : RationalUltrascale) (L : PrimeBoundParameters) (G₀ e₀ ε₀ κ : ℝ)
      (ExtendedLieSubalgebraData : ∀ r k, w.EquivariantApproximation sc'.ω (L.MonotoneOrbitBounds k) sc'.n (t.trunc r).concatenate_intervals G₀ G₀ e₀ sc'.τ ε₀)
      (coordinate_relation_set : ∀ r k, w.EquivariantApproximation sc'.ω (L.M k) sc'.n (t.trunc r).concatenate_intervals G₀ G₀ e₀ sc'.τ ε₀),
      L.AuxiliarySizeBounds c₁ sc' g t G₀ e₀ ε₀ ∧ L.q₀ = q₀ ∧ L.n = t.n ∧ 2 * L.b * L.n + L.b₀ = k ∧
      sc'.T = sc.T ^ 20 ∧ sc.T ^ 8 ≤ (L.N : ℝ) ∧ (L.N : ℝ) ≤ 2 * sc.T ^ 8 ∧ sc.T ^ 20 ≤ g.β ∧
      sc'.e ≤ (sc'.T ^ 2)⁻¹ ∧ 0 ≤ κ ∧ 16 * (L.n : ℝ) * κ * sc.T ≤ 1 ∧ 40 * sc'.e * √sc'.T ≤ 1 / (2 * sc.T) ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc.T ≤ sc'.T ∧ sc.e ≤ sc'.e ∧ sc.G ≤ sc'.G ∧
      sc'.τ ≤ sc.τ ∧ 10 * sc'.Y ^ sc'.n ≤ sc'.τ * (L.M 0 : ℝ) ∧
      (∀ r k (X : characteristic_locus → ZMod (L.MonotoneOrbitBounds k)), siegel_uniformization_1 X → isi_100 ((ExtendedLieSubalgebraData r k).Y X) ≤ 2 * √sc.T) ∧
      (∀ (Γ : Type) (Z : characteristic_locus → Γ), Loc Z → H Z ≤ sc.T → ∀ r k (X : characteristic_locus → ZMod (L.M k)), siegel_uniformization_1 X →
        -κ ≤ matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ((coordinate_relation_set r k).Y X)) ∧
      ∃ J' : w.InvariantPairApproximation sc' (L.M 0) (t.trunc L.n).concatenate_intervals, J'.Y = (coordinate_relation_set L.n 0).Y := by
  obtain ⟨cH, hF⟩ := exists_constant_of_galois_measure hH
  obtain ⟨C, hC⟩ : ∃ C, C = c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 20 * C + 5 := ⟨_, rfl⟩
  obtain ⟨aH, h_mem_2390⟩ : ∃ aH, aH = a * cH := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = aH + c₁ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = aH + a + 25 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1000 * (C₂ + d + aH + 2 * a + C + 5) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have h_le_6697 : 200 * (C₂ + 5) ≤ c := by omega
  intro w sc g hR q₀ hq₀ Lp t height_comparison_of_auxiliary_hypotheses h_lt_269 h_mem_156 k height_bound_scaled_monomial h_le_1486
  obtain ⟨⟨he, h_mem_1684⟩, hK, h_loc_12435, h_loc_22088, hlo, hΛ, h_arg_13355, h_loc_5707, h_le_5311⟩ := hR
  have h_loc_22210 : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ sc.T := by linarith
  obtain ⟨h_le_4992, h_arg_2483, continuous_matrix_eq_2, combined_bound_eq⟩ := GaloisFamily.large_parameter_power_bounds h_loc_22210
  have adj_101 : 0 < sc.T := by linarith
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_ne_zero_1056 : 0 < g.β := by linarith
  have h_mem_2083 : 1 ≤ g.β * sc.T := by nlinarith
  have h_loc_7910 : ∀ m, m ≤ c → sc.T ^ m ≤ g.β := fun m hm => (pow_le_pow_right₀ pol_110 hm).trans h_loc_22088
  have h_le_4866 : ∀ m, m ≤ c → (g.β * sc.T) ^ m ≤ (g.β * sc.T) ^ c := fun m hm => pow_le_pow_right₀ h_mem_2083 hm
  have h_loc_24559 := GaloisFamily.ultrascale_lower_bounds sc
  have h_le_6454 : 1 ≤ sc.Y := by linarith [h_loc_24559.2]
  have h_le_4595 : (sc.n : ℝ) ≤ sc.T := GaloisFamily.scale_index_le sc
  have h_loc_5410 : (t.n : ℝ) ≤ sc.T := (Nat.cast_le.2 height_comparison_of_auxiliary_hypotheses).trans h_le_4595
  have h_le_4924 : sc.T ≤ sc.T ^ a := le_self_pow₀ pol_110 (by omega)
  have h_loc_19907 : sc.T ≤ sc.T ^ 20 := le_self_pow₀ pol_110 (by norm_num)
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have polynomial_relation_iff : sc.T ^ 2 ≤ sc.T ^ 20 := pow_le_pow_right₀ pol_110 (by norm_num)
  obtain ⟨b, b₀, b₁, hb1, hb₁, hb₀, h_loc_10980, hk, hu, h_loc_1979, exists_residue_coordinates, h_loc_684, hsize⟩ :=
    prime_power_growth_estimate C₂ q₀ (n := t.n) (n₁ := sc.n) (k := k) (T := sc.T ^ 20) (τ := g.β⁻¹) (Y := sc.Y)
      (β := g.β) height_comparison_of_auxiliary_hypotheses (by linarith) (hq₀.trans h_loc_19907) (by positivity) (inv_le_one_of_one_le₀ h_le_1699) h_le_1699 le_rfl h_le_6454
      (by
        have h1 : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := GaloisFamily.mul_pow_le_pow_of_lt h_le_1699 adj_101.le (by norm_num)
        have h2 : 20 * (10 * (C₂ + 5) * (t.n + 1)) ≤ c * (sc.n + 1) := by
          have := Nat.mul_le_mul h_le_6697 (Nat.succ_le_succ height_comparison_of_auxiliary_hypotheses)
          linarith
        refine le_trans ?_ height_bound_scaled_monomial
        gcongr sc.Y ^ sc.n * ?_
        calc (g.β * sc.T ^ 20) ^ (10 * (C₂ + 5) * (t.n + 1))
            ≤ ((g.β * sc.T) ^ 20) ^ (10 * (C₂ + 5) * (t.n + 1)) := by gcongr
          _ = (g.β * sc.T) ^ (20 * (10 * (C₂ + 5) * (t.n + 1))) := by rw [← pow_mul]
          _ ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) := pow_le_pow_right₀ h_mem_2083 h2)
      (by
        rw [show 2 * k * (sc.n + 2) = k * (2 * (sc.n + 2)) by ring, pow_mul]
        calc (((q₀ : ℕ) : ℝ) ^ k) ^ (2 * (sc.n + 2)) ≤ (Real.exp sc.T) ^ (2 * (sc.n + 2)) := by gcongr
          _ = Real.exp (((2 * (sc.n + 2) : ℕ) : ℝ) * sc.T) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (sc.T ^ 20) := by
            refine Real.exp_le_exp.2 ?_
            push_cast
            have h3 : 2 * ((sc.n : ℝ) + 2) ≤ 3 * sc.T := by linarith
            calc 2 * ((sc.n : ℝ) + 2) * sc.T ≤ 3 * sc.T * sc.T := mul_le_mul_of_nonneg_right h3 adj_101.le
              _ = 3 * sc.T ^ 2 := by ring
              _ ≤ sc.T ^ 20 := by nlinarith [sq_nonneg sc.T])
  obtain ⟨L, h_loc_13970, h_ne_zero_1086, h_arg_5497, h_arg_940, h_le_4045, h_loc_21568, -⟩ := PrimeBoundParameters.exists_independent_subset_rank_bound q₀ b b₀ b₁ t.n ⌈sc.T ^ 8⌉₊ hb1 hb₁
    hb₀ h_loc_10980 (fun _ : characteristic_locus => ()) (ResidueSums.loc_const ())
  have hqm : ∀ m m' : ℕ, m ≤ m' → ((q₀ : ℕ) : ℝ) ^ m ≤ ((q₀ : ℕ) : ℝ) ^ m' := fun m m' h =>
    pow_le_pow_right₀ tangent_size_one_of_height_axioms h
  have h_le_962 : ∀ m, b₁ ≤ m → sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((q₀ : ℕ) : ℝ) ^ m := by
    intro m hm
    have h1 : g.β * sc.T ^ a ≤ (g.β * sc.T ^ 20) ^ a := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ h_le_1699 (by omega)
    have h2 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T ^ 20) ^ C₂ := by
      have h3 : 1 ≤ g.β * sc.T ^ 20 := one_le_mul_of_one_le_of_one_le h_le_1699 (pol_110.trans h_loc_19907)
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T ^ 20) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T ^ 20) ^ aH := by rw [← pow_mul, h_mem_2390]
        _ ≤ (g.β * sc.T ^ 20) ^ C₂ := pow_le_pow_right₀ h3 (by omega)
    calc sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ C₂ := by gcongr
      _ ≤ ((q₀ : ℕ) : ℝ) ^ b₁ := h_loc_684
      _ ≤ ((q₀ : ℕ) : ℝ) ^ m := hqm _ _ hm
  have h_le_4423 : ∀ m, m ≤ k → ((q₀ : ℕ) : ℝ) ^ m ≤ Real.exp sc.T := fun m hm => (hqm _ _ hm).trans h_le_1486
  have h_le_6835 : b₁ ≤ b₀ := by omega
  have h_loc_15795 : ∀ j, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((L.MonotoneOrbitBounds j : ℕ) : ℝ) ∧
      ((L.MonotoneOrbitBounds j : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro j
    simp only [PrimeBoundParameters.MonotoneOrbitBounds, Nat.cast_pow, h_loc_13970, h_ne_zero_1086, h_arg_5497, h_le_4045]
    refine ⟨h_le_962 _ (by omega), h_le_4423 _ ?_⟩
    rw [← hk]
    have h1 : 2 * b * (t.n - j - 1) ≤ 2 * b * (t.n - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : b + 2 * b * (t.n - 1) ≤ 2 * b * t.n := by
      obtain ⟨m, hm⟩ : ∃ m, t.n = m + 1 := ⟨t.n - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel]
      ring_nf
      omega
    omega
  have hM : ∀ j, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((L.M j : ℕ) : ℝ) ∧
      ((L.M j : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro j
    simp only [PrimeBoundParameters.M, Nat.cast_pow, h_loc_13970, h_ne_zero_1086, h_arg_5497, h_le_4045]
    refine ⟨h_le_962 _ (by omega), h_le_4423 _ ?_⟩
    rw [← hk]
    have h1 : 2 * b * (t.n - j) ≤ 2 * b * t.n := Nat.mul_le_mul_left _ (by omega)
    omega
  have first_period_eq : ((L.M 0 : ℕ) : ℝ) = ((q₀ : ℕ) : ℝ) ^ k := by
    simp only [PrimeBoundParameters.M, Nat.cast_pow, h_loc_13970, h_ne_zero_1086, h_arg_5497, h_le_4045, Nat.sub_zero, hk]
  have h_le_4229 : sc.T ^ 5 ≤ sc.T ^ a := pow_le_pow_right₀ pol_110 (by omega)
  have hn1 : (t.n : ℝ) + 1 ≤ 2 * sc.T := by linarith
  have h_le_5387 : (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * C))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega))
  have h_loc_11213 : 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * ((L.M 0 : ℕ) : ℝ) := by
    rw [first_period_eq, ← div_eq_inv_mul, le_div_iff₀ h_ne_zero_1056]
    have h1 : 10 * g.β ≤ g.β * sc.T := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_1056.le
    have h2 : c * (sc.n + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    calc 10 * sc.Y ^ sc.n * g.β = sc.Y ^ sc.n * (10 * g.β) := by ring
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) := by gcongr
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) := by gcongr; exact le_self_pow₀ h_mem_2083 h2
      _ ≤ ((q₀ : ℕ) : ℝ) ^ k := height_bound_scaled_monomial
  have h_le_131 : g.β * sc.T ^ a ≤ (g.β * sc.T) ^ a := GaloisFamily.mul_pow_le_pow_of_lt h_le_1699 adj_101.le (by omega)
  have h_le_829 : 1 ≤ g.β * sc.T ^ a := one_le_mul_of_one_le_of_one_le h_le_1699 (pol_110.trans h_le_4924)
  have h_loc_137 : (g.β * sc.T ^ a) ^ (cH + 1) ≤ (g.β * sc.T) ^ (aH + a) := by
    calc (g.β * sc.T ^ a) ^ (cH + 1) ≤ ((g.β * sc.T) ^ a) ^ (cH + 1) := by gcongr
      _ = (g.β * sc.T) ^ (aH + a) := by rw [← pow_mul, h_mem_2390]; ring_nf
  have h_le_5425 : (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ (g.β * sc.T) ^ (aH + 2 * a) := by
    have h1 := h_loc_137
    have h2 : sc.T ^ a ≤ (g.β * sc.T) ^ a := by
      gcongr; exact le_mul_of_one_le_left adj_101.le h_le_1699
    calc (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ (g.β * sc.T) ^ (aH + a) * (g.β * sc.T) ^ a := by
          gcongr
      _ = (g.β * sc.T) ^ (aH + 2 * a) := by rw [← pow_add]; ring_nf
  have h_le_4053 : sc.T ≤ (g.β * sc.T ^ a) ^ (cH + 1) :=
    (h_le_4924.trans (le_mul_of_one_le_left (by positivity) h_le_1699)).trans (le_self_pow₀ h_le_829 (by omega))
  have h_le_5956 : (sc.T ^ a)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ adj_101 h_le_4924
  have h_le_3645 : g.β⁻¹ ≤ ((sc.T ^ a)⁻¹ / sc.T) ^ 4 := by
    have h : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * (a + 1)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (h_loc_7910 _ (by omega))
  have h_le_6569 : ((g.β * sc.T ^ a) ^ (cH + 1) / (sc.T ^ a)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc ((g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a) ^ 20 ≤ ((g.β * sc.T) ^ (aH + 2 * a)) ^ 20 := by
          gcongr
      _ = (g.β * sc.T) ^ (20 * (aH + 2 * a)) := by rw [← pow_mul]; ring_nf
      _ ≤ (g.β * sc.T) ^ c := h_le_4866 _ (by omega)
      _ ≤ sc.ω.Λ := hΛ
  let rational_scale_1 : RationalUltrascale := ⟨sc.ω, sc.n, sc.T, (sc.T ^ a)⁻¹, g.β⁻¹, (g.β * sc.T ^ a) ^ (cH + 1), sc.lo, sc.Y,
    sc.exists_computable_growth_exponent, sc.one_le_parameter, sc.log_bound_eq, sc.hundred_le_thirtieth_power, h_le_4053, by positivity, h_le_5956, by positivity, h_le_3645, h_le_6569⟩
  have h_lt_592 : 0 < sc.T ^ 20 := by positivity
  have h_lt_1099 : sc.T ^ 20 ≤ sc.T ^ (20 * C) := pow_le_pow_right₀ pol_110 (by omega)
  have h_le_198 : sc.T ^ 20 ≤ max sc.G ((g.β * sc.T) ^ d) := by
    refine le_max_of_le_right ?_
    calc sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by gcongr; exact le_mul_of_one_le_left adj_101.le h_le_1699
      _ ≤ (g.β * sc.T) ^ d := pow_le_pow_right₀ h_mem_2083 (by omega)
  have h_le_4467 : (sc.T ^ (20 * C))⁻¹ ≤ 1 / sc.T ^ 20 := by
    rw [one_div]; exact inv_anti₀ h_lt_592 h_lt_1099
  have h_le_6635 : g.β⁻¹ ≤ ((sc.T ^ (20 * C))⁻¹ / sc.T ^ 20) ^ 4 := by
    have h : ((sc.T ^ (20 * C))⁻¹ / sc.T ^ 20) ^ 4 = (sc.T ^ (4 * (20 * C + 20)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_add, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (h_loc_7910 _ (by omega))
  have hee : sc.e ≤ (sc.T ^ (20 * C))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)))
  have h_le_4118 : (max sc.G ((g.β * sc.T) ^ d) / (sc.T ^ (20 * C))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * sc.T) ^ d) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have h2 : sc.T ^ (20 * C) ≤ (g.β * sc.T) ^ (20 * C) := by gcongr; exact le_mul_of_one_le_left adj_101.le h_le_1699
      calc ((g.β * sc.T) ^ d * sc.T ^ (20 * C)) ^ 20 ≤ ((g.β * sc.T) ^ d * (g.β * sc.T) ^ (20 * C)) ^ 20 := by
            gcongr
        _ = (g.β * sc.T) ^ (20 * (d + 20 * C)) := by rw [← pow_add, ← pow_mul]; ring_nf
        _ ≤ (g.β * sc.T) ^ c := h_le_4866 _ (by omega)
        _ ≤ sc.ω.Λ := hΛ
    · rw [max_eq_left h]
      refine le_trans ?_ sc.bound_trans_eq
      have hne_106 : 0 ≤ sc.G := by linarith [sc.cubic_splitting_bound]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hne_106 sc.ramification_index_pos hee) 20
  let sc' : RationalUltrascale := ⟨sc.ω, sc.n, sc.T ^ 20, (sc.T ^ (20 * C))⁻¹, g.β⁻¹, max sc.G ((g.β * sc.T) ^ d), sc.lo,
    sc.Y, sc.exists_computable_growth_exponent, sc.one_le_parameter, sc.log_bound_eq.trans h_loc_19907, sc.hundred_le_thirtieth_power.trans h_loc_19907, h_le_198, by positivity, h_le_4467, by positivity,
    h_le_6635, h_le_4118⟩
  have h_le_1882 : (sc.T ^ a) ^ cH ≤ sc.T ^ c := by
    rw [← pow_mul, ← h_mem_2390]; exact pow_le_pow_right₀ pol_110 (by omega)
  have h_loc_16275 : AdmissibleScale cH rational_scale_1 g (sc.T ^ a) := by
    have h_le_8 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T) ^ aH := by rw [← pow_mul, h_mem_2390]
        _ ≤ (g.β * sc.T) ^ c := h_le_4866 _ (by omega)
    exact ⟨hK.trans h_le_4924, h_loc_12435.trans h_le_4924, h_le_1882.trans h_loc_22088, h_le_8.trans hlo, h_le_8.trans hΛ, h_arg_13355,
      GaloisFamily.complex_realization h_loc_5707 (inv_anti₀ (by positivity) h_le_1882), h_le_5311⟩
  have blo_104 : ∀ (q : ℕ) [NeZero q] (r : ℕ), sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) →
      (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.InvariantPairApproximation rational_scale_1 q (t.trunc r).concatenate_intervals) := by
    intro q _ r h1 h2
    refine hF w rational_scale_1 g (sc.T ^ a) h_le_4924 le_rfl h_loc_16275 (pow_le_pow_right₀ h_le_829 (by omega))
      (inv_anti₀ (by positivity) (h_le_1882.trans h_loc_22088)) le_rfl _ q ?_ (ValuativeRankOneBounds.interval_condition_of_affine_relation _)
      (ValuativeRankOneBounds.concatenate_intervals_le_one _) h1 h2
    refine ValuativeRankOneBounds.concatenate_intervals_bound_1 _ fun i => ?_
    show min (t.exists_common_period_mod_ideal i) r - min (t.exists_common_period_mod_ideal (i + Lp)) r ≤ sc.n
    have h3 := t.anti (Nat.zero_le i)
    have h4 : t.exists_common_period_mod_ideal 0 = t.n := rfl
    omega
  let ExtendedLieSubalgebraData : ∀ r j, w.EquivariantApproximation sc'.ω (L.MonotoneOrbitBounds j) sc'.n (t.trunc r).concatenate_intervals ((g.β * sc.T ^ a) ^ (cH + 1))
      ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r j => (Classical.choice (blo_104 (L.MonotoneOrbitBounds j) r (h_loc_15795 j).1 (h_loc_15795 j).2)).toEquivariantApproximation
  let coordinate_relation_set : ∀ r j, w.EquivariantApproximation sc'.ω (L.M j) sc'.n (t.trunc r).concatenate_intervals ((g.β * sc.T ^ a) ^ (cH + 1))
      ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r j => (Classical.choice (blo_104 (L.M j) r (hM j).1 (hM j).2)).toEquivariantApproximation
  have h_loc_19712 : (g.β * sc.T ^ a) ^ (cH + 1) ≤ max sc.G ((g.β * sc.T) ^ d) :=
    le_max_of_le_right (h_loc_137.trans (pow_le_pow_right₀ h_mem_2083 (by omega)))
  have h_loc_5702 : L.AuxiliarySizeBounds c₁ sc' g t ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ (sc.T ^ a)⁻¹ := by
    have h_le_2383 : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ c := by
      rw [← pow_mul]; exact pow_le_pow_right₀ pol_110 (by omega)
    have h_le_803 : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by
            gcongr; exact GaloisFamily.mul_pow_le_pow_of_lt h_le_1699 adj_101.le (by norm_num)
        _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
        _ ≤ (g.β * sc.T) ^ c := h_le_4866 _ (by omega)
    have h_le_4116 : 1 ≤ sc.T ^ 20 := pol_110.trans h_loc_19907
    refine
      { log_terms_le_fractional_powers := ⟨⟨?_, le_rfl⟩, hK.trans h_loc_19907, h_loc_12435.trans h_loc_19907, h_le_2383.trans h_loc_22088, h_le_803.trans hlo, h_le_803.trans hΛ,
          h_arg_13355, GaloisFamily.complex_realization h_loc_5707 (inv_anti₀ (by positivity) h_le_2383), h_le_5311⟩
        modulus_le_two_mul_pow := by rw [h_loc_13970]; exact hq₀.trans h_loc_19907
        n_eq := h_le_4045.symm
        scale_error_le_fourth_pow := by rw [h_le_4045]; exact height_comparison_of_auxiliary_hypotheses
        card_le := by show (L.n : ℝ) + 2 ≤ sc.T ^ 20; rw [h_le_4045]; linarith
        weight_sequence_bounds := by
          show Real.exp (Lp * g.η) ≤ ((L.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T ^ 20)
          rw [h_loc_13970]
          refine h_mem_156.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have := one_div_le_one_div_of_le adj_101 h_loc_19907
          linarith
        prime_power_scale_le := by
          show (sc.T ^ 20) ^ c₁ ≤ (((L.q₀ : ℕ) ^ L.b : ℕ) : ℝ)
          rw [Nat.cast_pow, h_loc_13970, h_ne_zero_1086]
          exact (pow_le_pow_right₀ h_le_4116 (by omega)).trans hu
        residue_condition := by
          show 8 * ((L.n : ℝ) + 1) / (((L.q₀ : ℕ) ^ L.b : ℕ) : ℝ) ≤ g.β⁻¹
          rw [Nat.cast_pow, h_loc_13970, h_ne_zero_1086, h_le_4045]
          exact h_loc_1979
        exists_uniform_witt_lifts := by
          intro P hP
          show 4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ g.β⁻¹ / 8
          rw [h_loc_13970, h_arg_940, h_le_4045, div_le_iff₀ (by positivity)]
          have h_loc_19448 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
            pow_le_pow_left₀ (by positivity) (sc.exists_computable_growth_exponent P hP).2 _
          have h1 : 4 * ((t.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n ≤ 4 * ((t.n : ℝ) + 1) * sc.Y ^ sc.n :=
            mul_le_mul_of_nonneg_left h_loc_19448 (by positivity)
          linarith
        scaled_product_le_1 := by
          show sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁
          rw [h_loc_13970, h_arg_940]
          refine le_trans ?_ h_loc_684
          gcongr
          · exact one_le_mul_of_one_le_of_one_le h_le_1699 h_le_4116
          · omega
        size_le := by
          show ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) * Real.log (L.q₀ : ℕ) ≤ sc.T ^ 20
          rw [h_le_4045, h_ne_zero_1086, h_arg_5497, h_arg_940, h_loc_13970]
          exact hsize
        parameter_pos_2 := by positivity
        share := by
          show ((L.n : ℝ) + 1) * (sc.T ^ a)⁻¹ + (sc.T ^ (20 * C))⁻¹ / 2 ≤ 1 / 10
          rw [h_le_4045]
          have h1 : ((t.n : ℝ) + 1) * (sc.T ^ a)⁻¹ ≤ 1 / 20 := by
            rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            linarith
          have h2 : (sc.T ^ (20 * C))⁻¹ ≤ 1 / 10 := by
            rw [one_div]
            exact inv_anti₀ (by norm_num) (by linarith)
          linarith
        residue_condition_2 := by
          show 60 * ((L.n : ℝ) + 1) * (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * C))⁻¹
          rw [h_le_4045, ha, pow_add, mul_inv]
          have h1 : 60 * ((t.n : ℝ) + 1) * (sc.T ^ 5)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            linarith
          calc 60 * ((t.n : ℝ) + 1) * ((sc.T ^ (20 * C))⁻¹ * (sc.T ^ 5)⁻¹)
              = (sc.T ^ (20 * C))⁻¹ * (60 * ((t.n : ℝ) + 1) * (sc.T ^ 5)⁻¹) := by ring
            _ ≤ (sc.T ^ (20 * C))⁻¹ * 1 := by gcongr
            _ = (sc.T ^ (20 * C))⁻¹ := mul_one _
        one_le_power := one_le_pow₀ h_le_829
        prime_residue_compatibility_2 := by
          show Real.log ((g.β * sc.T ^ a) ^ (cH + 1) / (sc.T ^ a)⁻¹) ≤ sc.T ^ 20
          rw [div_inv_eq_mul]
          have h1 : (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ sc.Y :=
            h_le_5425.trans ((h_le_4866 _ (by omega)).trans (hlo.trans h_loc_24559.1))
          have h2 := Real.log_le_log (by positivity) h1
          have h3 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_le_6454
          have h4 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
          have h5 : Real.log sc.Y ≤ sc.n * Real.log sc.Y := le_mul_of_one_le_left h3 h4
          linarith [sc.log_bound_eq]
        prime_power_condition := by
          show 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T ^ 20 * (g.β * sc.T ^ a) ^ (cH + 1) ≤
            max sc.G ((g.β * sc.T) ^ d)
          rw [h_le_4045]
          refine le_max_of_le_right ?_
          have h1 : 10 ^ 5 * ((t.n : ℝ) + 1) ^ 2 ≤ sc.T ^ 5 := by
            have h2 : ((t.n : ℝ) + 1) ^ 2 ≤ 4 * sc.T ^ 2 := by
              have := pow_le_pow_left₀ (by positivity) hn1 2
              linarith [show (2 * sc.T) ^ 2 = 4 * sc.T ^ 2 by ring]
            have h3 : 4 * 10 ^ 5 * sc.T ^ 2 ≤ sc.T ^ 5 := by
              have h4 : 10 ^ 6 ≤ sc.T ^ 3 := by
                calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
                  _ ≤ sc.T ^ 3 := by gcongr
              calc 4 * 10 ^ 5 * sc.T ^ 2 ≤ sc.T ^ 3 * sc.T ^ 2 := by gcongr; linarith
                _ = sc.T ^ 5 := by ring
            linarith
          have h5 : sc.T ^ 5 * sc.T ^ 20 ≤ (g.β * sc.T) ^ 25 := by
            rw [← pow_add]; gcongr; exact le_mul_of_one_le_left adj_101.le h_le_1699
          calc 10 ^ 5 * ((t.n : ℝ) + 1) ^ 2 * sc.T ^ 20 * (g.β * sc.T ^ a) ^ (cH + 1)
              ≤ sc.T ^ 5 * sc.T ^ 20 * (g.β * sc.T) ^ (aH + a) := by gcongr
            _ ≤ (g.β * sc.T) ^ 25 * (g.β * sc.T) ^ (aH + a) := by gcongr
            _ = (g.β * sc.T) ^ d := by rw [← pow_add, hd]; ring_nf }
    show (sc.T ^ (20 * C))⁻¹ ≤ ((sc.T ^ 20) ^ c₁)⁻¹
    rw [← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega))
  have h_loc_20097 : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ pol_110
  have hsq : √(sc.T ^ 20) = sc.T ^ 10 := by
    rw [show sc.T ^ 20 = (sc.T ^ 10) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  refine ⟨sc', L, (g.β * sc.T ^ a) ^ (cH + 1), (sc.T ^ a)⁻¹, (sc.T ^ a)⁻¹, 100 * (sc.T ^ a)⁻¹ * sc.T, ExtendedLieSubalgebraData, coordinate_relation_set,
    h_loc_5702, h_loc_13970, h_le_4045, by rw [h_ne_zero_1086, h_le_4045, h_arg_5497]; exact hk, rfl, ?_, ?_, h_loc_7910 20 (by omega), ?_, by positivity, ?_, ?_,
    rfl, rfl, rfl, rfl, h_loc_19907, hee, le_max_left _ _, h_mem_1684, h_loc_11213, ?_, ?_, ?_⟩
  · rw [h_loc_21568]; exact Nat.le_ceil _
  · rw [h_loc_21568]
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)
    linarith
  · show (sc.T ^ (20 * C))⁻¹ ≤ ((sc.T ^ 20) ^ 2)⁻¹
    rw [← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega))
  · rw [h_le_4045]
    have h1 : 1600 * (t.n : ℝ) * sc.T ^ 2 ≤ sc.T ^ a := by
      have h2 : 1600 * (t.n : ℝ) * sc.T ^ 2 ≤ 1600 * sc.T * sc.T ^ 2 := by gcongr
      have h3 : 1600 * sc.T * sc.T ^ 2 ≤ sc.T ^ 5 := by
        have h4 := h_arg_2483
        calc 1600 * sc.T * sc.T ^ 2 ≤ sc.T ^ 3 * sc.T ^ 2 := by gcongr
          _ = sc.T ^ 5 := by ring
      linarith
    calc 16 * (t.n : ℝ) * (100 * (sc.T ^ a)⁻¹ * sc.T) * sc.T = (1600 * (t.n : ℝ) * sc.T ^ 2) * (sc.T ^ a)⁻¹ := by
          ring
      _ ≤ sc.T ^ a * (sc.T ^ a)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · show 40 * (sc.T ^ (20 * C))⁻¹ * √(sc.T ^ 20) ≤ 1 / (2 * sc.T)
    rw [hsq, le_div_iff₀ (by positivity)]
    have h1 : 80 * sc.T ^ 11 ≤ sc.T ^ (20 * C) := by
      calc 80 * sc.T ^ 11 ≤ sc.T * sc.T ^ 11 := by gcongr; linarith
        _ = sc.T ^ 12 := by ring
        _ ≤ sc.T ^ (20 * C) := pow_le_pow_right₀ pol_110 (by omega)
    calc 40 * (sc.T ^ (20 * C))⁻¹ * sc.T ^ 10 * (2 * sc.T) = (80 * sc.T ^ 11) * (sc.T ^ (20 * C))⁻¹ := by ring
      _ ≤ sc.T ^ (20 * C) * (sc.T ^ (20 * C))⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · intro r j X hX
    exact FlatUltrafilterModel.InvariantPairApproximation.exists_uniform_weight_power_bound w _ hX
  · intro Γ Z int_109 hH r j X hX
    rw [matrix_family_pairing_comm]
    exact FlatUltrafilterModel.InvariantPairApproximation.bilinear_form_lower_bound_1 w (Classical.choice (blo_104 (L.M j) r (hM j).1 (hM j).2)) hX int_109 hH
  · exact FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w (sc' := sc')
      (Classical.choice (blo_104 (L.M 0) L.n (hM 0).1 (hM 0).2)) rfl rfl rfl rfl h_loc_19907 h_le_5387 h_loc_19712 le_rfl h_loc_11213

end com_125
