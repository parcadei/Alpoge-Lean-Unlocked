module

public import P.AdjointInvariantProjector_M93831
public import P.ResidueCellEstimate_M85243
public import P.ExistsUniformIntervalExpBound_M94676
public import P.BoundedFiltrationMapAddSmul_M67664
public import P.ExistsUniformWeightPowerBound_M38826
import P.ProfileComparisonSelfLe_M45505

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.RationalUltrafilter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1

private theorem finite_measure_scale_bounds_mono {c c' : ℕ} (hcc : c ≤ c') {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h : FiniteMeasureScaleBounds c' sc g) : FiniteMeasureScaleBounds c sc g := by
  obtain ⟨⟨he, hτ⟩, hK, h_loc_12435, h_loc_22088, h_le_6179, h_mem_1573, hlo, h_loc_5707, hY⟩ := h
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have ten_101 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ pol_110 hcc
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := by
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) h_loc_22088
    nlinarith
  have h_exists_94 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_loc_8098 hcc
  have hpos : 0 < sc.T ^ c := pow_pos (by linarith) c
  refine ⟨⟨le_trans he (inv_anti₀ hpos ten_101), hτ⟩, hK, h_loc_12435, le_trans ten_101 h_loc_22088, le_trans h_exists_94 h_le_6179,
    le_trans h_exists_94 h_mem_1573, hlo, ?_, hY⟩
  intro P hP
  obtain ⟨h1, h2⟩ := h_loc_5707 P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  have : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ hpos ten_101
  nlinarith

private theorem quadratic_scale_error_bound_2 {T s r : ℝ} (hs : 10 ≤ s) (hT : T = s ^ 2) (hr : r ≤ 3 / 2 * s) :
    (2 / T + 10 / T * (6 * r + 10 / T)) / 2 ≤ 100 / s := by
  subst hT
  have hs0 : 0 < s := by linarith
  have he : (2 / s ^ 2 + 10 / s ^ 2 * (6 * r + 10 / s ^ 2)) / 2 = (s ^ 2 + 30 * r * s ^ 2 + 50) / s ^ 4 := by
    field_simp
    ring
  rw [he, div_le_div_iff₀ (by positivity) hs0]
  have h3 : 0 ≤ s ^ 3 := by positivity
  have h1 := mul_le_mul_of_nonneg_right hr h3
  nlinarith [mul_le_mul_of_nonneg_right hs h3, mul_le_mul_of_nonneg_left hs (le_of_lt hs0)]

private theorem linear_scale_error_bound {T s r : ℝ} (hs : 10 ≤ s) (hT : T = s ^ 2) (hr : r ≤ 3 / 2 * s) :
    2 / T + 4 * (10 / T) * r ≤ 100 / s := by
  subst hT
  have hs0 : 0 < s := by linarith
  have he : 2 / s ^ 2 + 4 * (10 / s ^ 2) * r = (2 + 40 * r) / s ^ 2 := by
    field_simp
    ring
  rw [he, div_le_div_iff₀ (by positivity) hs0]
  nlinarith [mul_le_mul_of_nonneg_right hr (le_of_lt hs0)]

private theorem le_twice_sqrt_of_square_le {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ 8 * T) : x ≤ 2 * Real.sqrt (2 * T) := by
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (8 * T) := Real.sqrt_le_sqrt h
    _ = 2 * Real.sqrt (2 * T) := by
      rw [show (8 : ℝ) * T = 2 ^ 2 * (2 * T) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem exists_uniform_ball_estimate (hH : galois_field_measure_condition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : FlatUltrafilterModel), masked_coefficient_condition_1 w.A →
    ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ), AdjointInvariantProjector c sc g S z →
    ∀ (a : ℕ → ℝ → ℝ≥0), g.is_ball_bound a → ∀ (q : ℕ) [NeZero q], Real.log q ≤ z →
    ∀ (J : w.InvariantPairApproximation sc q a) (M : ℕ), (q : ℝ) * (g.β * sc.T) ^ c ≤ M → Real.log M + z ≤ sc.T / 2 →
      (∀ (Q : ℕ) [NeZero Q], M ≤ Q → Q ≤ M * q → Nonempty (w.InvariantPairApproximation sc Q a)) →
    ∀ (q' : ℕ) [NeZero q'], (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' →
    ∀ ζ' : ResidueCellEstimate w sc q' a,
      (∀ X : characteristic_locus → ZMod q', siegel_uniformization_1 X → |isi_100 (ζ'.Y X) ^ 2 - profile_comparison sc.n a a| ≤ 1 / sc.T) →
    ∀ (bounded_range_condition : ℕ) [NeZero bounded_range_condition], (∀ P ∈ sc.ω.S, Nat.Coprime bounded_range_condition P) →
      (bounded_range_condition : ℝ) * q' * (g.β * sc.T) ^ (2 * c) ≤ q →
    ∀ (X₁ : characteristic_locus → ZMod q) (E : characteristic_locus → ZMod bounded_range_condition) (X' : characteristic_locus → ZMod q'), siegel_uniformization_1 (fun o => (X₁ o, E o, X' o)) →
      |matrix_family_bilinear_form (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((bounded_range_condition * (X' o).val : ℕ) : ZMod q))
               (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 X₁ E))| ≤ 100 / Real.sqrt sc.T ∧
      ∀ ρ : ℝ≥0, 1 ≤ ρ →
        dist ((J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((bounded_range_condition * (X' o).val : ℕ) : ZMod q)) ⊞₂
            ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 X₁ E))
          (ζ'.Y X' ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 X₁ E)) ^ 2 ≤ 100 / Real.sqrt sc.T := by
  obtain ⟨cd, hcd⟩ := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.exists_uniform_interval_exp_bound hH
  refine ⟨cd + 3, ?_⟩
  intro c hc w hI sc g S z h_loc_4049 a ht q _ hqz J M hM h_loc_5860 h_le_5627 q' _ hq' ζ' hζ' bounded_range_condition _ h_le_7275 h_loc_21562 X₁ E X' hU
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_22088 : sc.T ^ c ≤ g.β := h_loc_4049.log_terms_le_fractional_powers.2.2.2.1
  have h_le_6305 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ pol_110
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_loc_2220 : (100 : ℝ) ≤ S := le_trans h_loc_4049.one_le_z h_loc_4049.valuation_bound_of_transcendental_ratio
  have hS2 : S ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) h_loc_4049.pow_le_scale_1
  have h_loc_16434 : z ≤ sc.T / 100 := by nlinarith [h_loc_4049.valuation_bound_of_transcendental_ratio]
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_loc_17531 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have h_loc_10123 : (1 : ℝ) ≤ bounded_range_condition := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne bounded_range_condition)
  have ten_101 : (g.β * sc.T) ^ cd ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_mem_2083 (by omega)
  have hpow2 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ (2 * c) := pow_le_pow_right₀ h_mem_2083 (by omega)
  have h_loc_4964 : (1 : ℝ) ≤ (g.β * sc.T) ^ c := one_le_pow₀ h_mem_2083
  have h_loc_23331 : (bounded_range_condition : ℝ) ≤ q := by
    have h1 : (bounded_range_condition : ℝ) ≤ bounded_range_condition * q' * (g.β * sc.T) ^ (2 * c) := by
      have : (1 : ℝ) ≤ q' * (g.β * sc.T) ^ (2 * c) := one_le_mul_of_one_le_of_one_le h_loc_17531 (one_le_pow₀ h_mem_2083)
      nlinarith
    linarith
  have h_le_4349 : bounded_range_condition ≤ q := by exact_mod_cast h_loc_23331
  have h_lt_1269 : (1 : ℝ) ≤ M := le_trans (one_le_mul_of_one_le_of_one_le tangent_size_one_of_height_axioms h_loc_4964) hM
  haveI : NeZero M := ⟨by intro h; rw [h] at h_lt_1269; norm_num at h_lt_1269⟩
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have h_le_6908 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_le_1757 : 1 ≤ bounded_range_condition := Nat.one_le_iff_ne_zero.mpr (NeZero.ne bounded_range_condition)
  have invariant_pair_approx : w.InvariantPairApproximation sc M a := (h_le_5627 M le_rfl (Nat.le_mul_of_pos_right M h_le_6908)).some
  have h_loc_10782 : w.InvariantPairApproximation sc (bounded_range_condition * M) a :=
    (h_le_5627 (bounded_range_condition * M) (Nat.le_mul_of_pos_left M h_le_1757) (by rw [mul_comm M q]; exact Nat.mul_le_mul_right M h_le_4349)).some
  have h_loc_23593 : Real.log ((bounded_range_condition * M : ℕ) : ℝ) ≤ sc.T / 2 := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_log (by positivity) h_loc_23331
    linarith
  have hsupp : ∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + g.K), μ ∈ g.tendsto_centered_value_log i := by
    intro j μ hj
    by_contra hno
    apply hj
    refine ht.2 j μ fun i hi hμ => hno ⟨i, ?_, hμ⟩
    simp [hi]
  have h_loc_12435 : (g.K : ℝ) * g.η ≤ 1 := by
    have := Real.add_one_le_exp ((g.K : ℝ) * g.η)
    linarith [h_loc_4049.exp_le_pow_mul_exp]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (((g.K : ℕ) : ℝ) * g.η) ≤ ((5 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    have : 1 / sc.T ≤ 1 / 100 := by gcongr
    have := h_loc_4049.exp_le_pow_mul_exp
    push_cast
    linarith
  have hd := hcd w sc g (finite_measure_scale_bounds_mono (by omega) h_loc_4049.log_terms_le_fractional_powers) (ten_101.trans h_loc_4049.bound_eq_trans) 5 Nat.prime_five
    (by push_cast; linarith) 0 g.K (by simp) (by simpa using parabolic_lie_automorphism_exp_of_nilpotent_ad) a sc.n le_rfl J.concatenate_intervals J.le_one ht hsupp q'
    (by
      have : sc.T ^ cd ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
      have h5 : (0 : ℝ) ≤ ((5 : ℕ) : ℝ) ^ sc.n := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left this h5) (by exact_mod_cast hq'))
    ζ' bounded_range_condition h_le_7275 q
    (by
      have h0 : (0 : ℝ) ≤ bounded_range_condition * q' := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left (ten_101.trans hpow2) h0) h_loc_21562)
    (by linarith) M
    (by
      have h0 : (0 : ℝ) ≤ q := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left ten_101 h0) hM)
    h_loc_23593 invariant_pair_approx h_loc_10782 J X₁ E X' hU
  have h_loc_10578 : siegel_uniformization_1 (exi_114 X₁ (exi_114 E X')) := hU
  have hU' : siegel_uniformization_1 (exi_114 (exi_114 X₁ E) X') := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_10578 (Equiv.prodAssoc _ _ _).symm
  obtain ⟨nor_101, hX', hind⟩ := uniform_pair_iff.mp hU'
  obtain ⟨hX₁, -, h_loc_19229⟩ := uniform_pair_iff.mp h_loc_10578
  have h_loc_20584 : siegel_uniformization_1 fun o => X₁ o + ((E o).val : ZMod q) + ((bounded_range_condition * (X' o).val : ℕ) : ZMod q) := by
    have h := (Indep.finite_polynomial_system_estimate hX₁ h_loc_19229 fun v : ZMod bounded_range_condition × ZMod q' =>
      Equiv.addRight (((v.1).val : ZMod q) + ((bounded_range_condition * v.2.val : ℕ) : ZMod q))).1
    convert h using 2 with o
    simp [exi_114, add_assoc]
  have ha : (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((bounded_range_condition * (X' o).val : ℕ) : ZMod q)).mul_volume_ball_le_lintegral_of_circle_average = 0 := J.mean _ h_loc_20584
  have h_exists_75 : (ζ'.Y X').mul_volume_ball_le_lintegral_of_circle_average = 0 := ζ'.mean _ hX'
  have hfix : bou_100 X' (ζ'.Y X') := ζ'.fix _ hX'
  have hle_122 : H (exi_114 X₁ E) ≤ 2 * sc.T := by
    rw [nor_101.H, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_log (by positivity) h_loc_23331
    linarith
  have h_loc_4200 : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have normalized_weight_parameter_eq : sc.e ≤ (sc.T ^ c)⁻¹ := h_loc_4049.log_terms_le_fractional_powers.1.1
    have h3 : sc.T ^ 3 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
    have h_loc_24669 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ 3)⁻¹ := inv_anti₀ (by positivity) h3
    have hee : sc.e * sc.T ≤ (sc.T ^ 3)⁻¹ * sc.T := mul_le_mul_of_nonneg_right (normalized_weight_parameter_eq.trans h_loc_24669) adj_101.le
    have local_valuation_transfer_of_variable_family : (sc.T ^ 3)⁻¹ * sc.T * 100 ≤ 1 / sc.T := by
      rw [show (sc.T ^ 3)⁻¹ * sc.T * 100 = 100 / sc.T ^ 2 by field_simp, div_le_div_iff₀ (by positivity) adj_101]
      nlinarith
    nlinarith
  have hg : profile_comparison sc.n a a ≤ z := by
    have h1 := profile_comparison_self_le_2 (n := sc.n) ht J.le_one J.concatenate_intervals.1
    have h2 : (sc.n : ℝ) * ((g.K : ℝ) * g.η) ≤ z * 1 :=
      mul_le_mul h_loc_4049.scale_error_le_fourth_pow h_loc_12435 (by have := g.inv_sq_pos; positivity) (by linarith [h_loc_4049.one_le_z])
    linarith
  have h_exists_25 := abs_le.mp (FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w J h_loc_20584)
  have h_loc_9076 := abs_le.mp (hζ' X' hX')
  have h_le_8034 : 1 / sc.T ≤ 1 := by rw [div_le_one adj_101]; exact pol_110
  have hna : isi_100 (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((bounded_range_condition * (X' o).val : ℕ) : ZMod q)) ≤
      2 * Real.sqrt (2 * sc.T) := le_twice_sqrt_of_square_le (matrix_norm_nonneg _) (by linarith [h_exists_25.1, h_exists_25.2, h_loc_9076.1, h_loc_9076.2])
  have hnx : isi_100 (ζ'.Y X') ≤ 2 * Real.sqrt (2 * sc.T) := le_twice_sqrt_of_square_le (matrix_norm_nonneg _) (by linarith [h_exists_25.1, h_exists_25.2, h_loc_9076.1, h_loc_9076.2])
  have hn : |isi_100 (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((bounded_range_condition * (X' o).val : ℕ) : ZMod q)) ^ 2 -
      isi_100 (ζ'.Y X') ^ 2| ≤ 2 / sc.T := by
    have h_loc_20011 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, h_loc_20011]; constructor <;> linarith [h_exists_25.1, h_exists_25.2, h_loc_9076.1, h_loc_9076.2]
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt sc.T := ⟨_, rfl⟩
  have h_le_5896 : 10 ≤ s := by
    rw [hs, show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_loc_23778 : sc.T = s ^ 2 := by rw [hs, Real.sq_sqrt adj_101.le]
  have hr : Real.sqrt (2 * sc.T) ≤ 3 / 2 * s := by
    have h_loc_18967 : 2 * sc.T ≤ (3 / 2 * s) ^ 2 := by
      rw [show (3 / 2 * s) ^ 2 = 9 / 4 * s ^ 2 by ring, ← h_loc_23778]
      linarith
    calc Real.sqrt (2 * sc.T) ≤ Real.sqrt ((3 / 2 * s) ^ 2) := Real.sqrt_le_sqrt h_loc_18967
      _ = 3 / 2 * s := Real.sqrt_sq (by linarith)
  rw [← hs]
  refine ⟨?_, fun ρ hρ => ?_⟩
  · have h := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.cartier_image_condition.fixed_parameter_height_bound w.A nor_101.1 hX'.1 hind.symm ha h_exists_75 hfix hle_122 hna hnx hd hn
    exact h.trans (quadratic_scale_error_bound_2 h_le_5896 h_loc_23778 hr)
  · have h := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.cartier_image_condition.bounded_parameter_height_comparison w.A nor_101.1 hX'.1 hind.symm ha h_exists_75 hfix hle_122 hna hnx hd hn hρ
    exact h.trans (linear_scale_error_bound h_le_5896 h_loc_23778 hr)

end ExtendedRiemannHypothesis_1.RationalUltrafilter
