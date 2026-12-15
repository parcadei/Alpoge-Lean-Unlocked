module
public import P.ResidueMatrixConePairing_M44785
public import P.FinsetSumMemCone_M52545

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone Ari_102.PrimeLocalAnalysis.FiniteMeasureModels Ari_102.PrimeLocalAnalysis.ResidueSums

variable (w : FlatUltrafilterModel)

theorem paired_integral_eq_weight_integral (hW : pri_102) (P : Nat.Primes) [Fact (P : ℕ).Prime] {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} {lo : ℝ} (hmeas : ∀ m, Measurable (a m)) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hlo : lo ≤ P) :
    com_125.Cone.paired_integrals_eq_diagonal P n a = weight_family_integral n a := by
  unfold com_125.Cone.paired_integrals_eq_diagonal weight_family_integral
  refine Finset.sum_congr rfl fun i _ => ?_
  have h_loc_11894 : com_125.mat_100 P (a i) = a i := by
    funext μ
    unfold com_125.mat_100
    rw [hW.1 P]
    by_cases h : a i μ = 0
    · simp [h]
    · have hμ := hsupp i μ h
      exact Set.indicator_of_mem (show μ ∈ Set.Ioo 1 (P : ℝ) from ⟨hμ.1, lt_of_lt_of_le hμ.2 hlo⟩) _
  rw [h_loc_11894]
  show ∫ μ, (a i μ : ℝ) ∂((volume.restrict (Set.Ico (1 : ℝ) P)).withDensity
      fun μ => (((μ⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul (measurable_inv.real_toNNReal)]
  have house_zero_2 : ∀ μ, (a i μ : ℝ) ≠ 0 → 1 < μ ∧ μ < P := fun μ h => by
    have hμ := hsupp i μ (by exact_mod_cast h)
    exact ⟨hμ.1, lt_of_lt_of_le hμ.2 hlo⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    by_cases h : (a i μ : ℝ) = 0
    · simp [h]
    · have hμ := house_zero_2 μ h
      simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.mpr (by linarith))]
      rw [div_eq_inv_mul]
  · intro μ hμ
    by_contra h
    exact hμ (lt_trans zero_lt_one (house_zero_2 μ (by intro h0; simp [h0] at h)).1)
  · intro μ hμ
    by_contra h
    have := house_zero_2 μ (by intro h0; simp [h0] at h)
    exact hμ ⟨this.1.le, this.2⟩

theorem exists_residue_auxiliary_space {q : ℕ} [NeZero q] {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) {m : ℕ} [NeZero m] (hm : m ≤ q) :
    ∃ (E : characteristic_locus → ZMod m) (Q : characteristic_locus → Fin (q / m)), siegel_uniformization_1 (exi_114 E Q) ∧ modular_event_bound ((m : ℝ) / q) E (exists_uniform_adjoint_residual_bound X) ∧
      thi_100 (fun ω => X ω ≠ (((E ω).val + m * (Q ω : ℕ) : ℕ) : ZMod q)) ≤ m / q := by
  obtain ⟨E, Q, h_le_784, -, hpr⟩ := exists_uniform_indep_residue_pair hm hX (indep_const_of_loc hX.1)
  refine ⟨E, Q, h_le_784, ⟨siegel_uniformization_fst_of_prod_1 h_le_784, le_trans (event_functional_mono ?_) hpr⟩, le_trans (event_functional_mono ?_) hpr⟩
  · intro ω eva_108
    contrapose! eva_108
    show E ω = ((exists_uniform_adjoint_residual_bound X ω : ℤ) : ZMod m)
    rw [eva_108]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
    show E ω = ((((E ω).val : ℕ) : ℤ) : ZMod m)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · intro ω eva_108
    contrapose! eva_108
    have wed_100 : ((X ω).val : ℤ) = ((E ω).val : ℤ) + m * ((Q ω : ℕ) : ℤ) := eva_108
    rw [← ZMod.natCast_zmod_val (X ω)]
    congr 1
    exact_mod_cast wed_100

theorem valuation_mixed_radix_eq_pair {K : Type} [Field K] (W : NormalizedMeasureAction K) {q m : ℕ} [NeZero q] [NeZero m] (E : characteristic_locus → ZMod m)
    (Q : characteristic_locus → Fin (q / m)) :
    witt_lift_matrix_condition W (fun ω => (((E ω).val + m * (Q ω : ℕ) : ℕ) : ZMod q)) = witt_lift_matrix_condition W (exi_114 E Q) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : ∀ ω, (E ω).val + m * (Q ω : ℕ) < q := fun ω => by
    have h1 : (E ω).val < m := ZMod.val_lt _
    have h2 : (Q ω : ℕ) + 1 ≤ q / m := (Q ω).isLt
    have h3 : m * (q / m) ≤ q := Nat.mul_div_le q m
    nlinarith
  refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · simp only [exi_114, Prod.mk.injEq] at h
    rw [h.1, h.2]
  · have wed_100 := congrArg ZMod.val h
    simp only [ZMod.val_cast_of_lt (hlt ω), ZMod.val_cast_of_lt (hlt ω')] at wed_100
    have hE : (E ω).val = (E ω').val := by
      have := congrArg (· % m) wed_100
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
      exact this
    have hQ : (Q ω : ℕ) = Q ω' := by
      have := congrArg (· / m) wed_100
      simp only [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
      exact this
    simp only [exi_114, Prod.mk.injEq]
    exact ⟨ZMod.val_injective _ hE, Fin.ext hQ⟩

theorem FlatUltrafilterModel.independent_uniform_profile (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) {Δ : Type} {Z : characteristic_locus → Δ}
    (h_subset_72 : Indep E Z) : matrix_family_bilinear_form (witt_lift_matrix_condition (w.A.res P) (exi_114 E Z)) (w.con_100 P n a E) = com_125.Cone.paired_integrals_eq_diagonal P n a := by
  unfold FlatUltrafilterModel.con_100
  rw [dif_pos hP]
  have hL : Loc (exi_114 E Z) := Loc.exi_114 h_subset_72.1 h_subset_72.2.1
  rw [← (w.core P).map_valuation_matrix_of_loc hL, ((w.core P).preserves_pairing_and_invariant _ _).1]
  exact com_125.Cone.filtration_pairing_eq_diagonal (w.sys P hP) ha hE h_subset_72

theorem approximation_exponent_le_2 {τ₀ T e : ℝ} (hT : 100 ≤ T) (he : 0 < e) (he1 : e ≤ 1 / T) (h0 : 0 ≤ τ₀)
    (hτ : τ₀ ≤ (e / T) ^ 4) : exists_uniform_approximation_exponent τ₀ T ≤ 2 * e / T := by
  have adj_101 : 0 < T := by linarith
  have h_loc_6344 : e * T ≤ 1 := by rwa [le_div_iff₀ adj_101] at he1
  have hr0 : 0 ≤ e / T := by positivity
  have hr1 : e / T ≤ 1 / 100 := by
    rw [div_le_iff₀ adj_101]
    nlinarith
  have hτ2 : τ₀ ≤ 1 / 2 := by
    have : (e / T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ hr0 hr1 4
    linarith
  have hsq : √τ₀ ≤ (e / T) ^ 2 := by
    rw [show (e / T) ^ 2 = √(((e / T) ^ 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hτ)
  have hb := bin_entropy_le_three_sqrt h0 hτ2
  have h_loc_24018 : τ₀ * T ≤ (e / T) ^ 2 := by
    have h1 : τ₀ * T ≤ (e / T) ^ 4 * T := mul_le_mul_of_nonneg_right hτ adj_101.le
    have h2 : (e / T) ^ 4 * T = (e / T) ^ 2 * (e * (e / T)) := by field_simp
    have h3 : e * (e / T) ≤ 1 := by
      have : e / T ≤ 1 := by linarith
      nlinarith
    have h4 : (e / T) ^ 2 * (e * (e / T)) ≤ (e / T) ^ 2 := by
      have : 0 ≤ (e / T) ^ 2 := by positivity
      nlinarith
    linarith
  unfold exists_uniform_approximation_exponent
  rw [show 2 * e / T = √((2 * e / T) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
  apply Real.sqrt_le_sqrt
  have : (2 * e / T) ^ 2 = 4 * (e / T) ^ 2 := by ring
  rw [this]
  linarith

theorem FlatUltrafilterModel.InvariantPairApproximation.prime_pair_approximation {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a)
    {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (hQ : ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound X) →
      dist (w.A.map_105 P (J.Y X)) (w.con_100 P sc.n a E) ≤ sc.e) :
    ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), dist (w.A.map_105 P (J.Y X)) (w.con_100 P sc.n a E) ≤ sc.e ∧
      |matrix_family_bilinear_form (witt_lift_matrix_condition (w.A.res P) X) (w.con_100 P sc.n a E) - weight_family_integral sc.n a| ≤
        (isi_100 (J.Y X) + sc.e) * (4 * sc.e / sc.T) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hT := sc.hundred_le_thirtieth_power
  have he := sc.ramification_index_pos
  have he1 := sc.linear_count_le_log_cube
  have adj_101 : 0 < sc.T := by linarith
  have hτ := sc.tau_pos
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have h_le_62 : sc.lo ≤ P := (sc.exists_computable_growth_exponent P hP).1
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_mem_1963 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_loc_19448 _
  have height_bound_scaled_monomial := J.hat
  have h_le_2088 := sc.tau_eq_1
  have h_loc_6344 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ adj_101] at he1
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one adj_101]; nlinarith
    have h2 : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  have parabolic_lie_automorphism_iff_real : (P : ℕ) ^ sc.n ≤ q := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this
  obtain ⟨E, indexed_auxiliary_polynomial_1, h_le_784, h_loc_13119, h_loc_14888⟩ := exists_residue_auxiliary_space hX parabolic_lie_automorphism_iff_real
  have h_le_4907 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
    rw [div_le_iff₀ hq]; push_cast; nlinarith
  refine ⟨E, hQ E (h_loc_13119.mono h_le_4907), ?_⟩
  have h_le_1176 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
  have h_loc_4228 : Indep E indexed_auxiliary_polynomial_1 := (uniform_pair_iff.mp h_le_784).2.2
  have h_loc_3572 := w.independent_uniform_profile P h_le_1176 J.concatenate_intervals (siegel_uniformization_fst_of_prod_1 h_le_784) h_loc_4228
  rw [paired_integral_eq_weight_integral w.exists_int_of_linear_tests P J.concatenate_intervals.1 J.supp h_le_62, ← valuation_mixed_radix_eq_pair (w.A.res P) E indexed_auxiliary_polynomial_1] at h_loc_3572
  have h_loc_7266 : Loc (fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (indexed_auxiliary_polynomial_1 ω : ℕ) : ℕ) : ZMod q)) :=
    h_le_784.1.comp fun p : ZMod ((P : ℕ) ^ sc.n) × Fin (q / (P : ℕ) ^ sc.n) =>
      (((p.1.val + (P : ℕ) ^ sc.n * (p.2 : ℕ) : ℕ)) : ZMod q)
  have hcard : Real.log (Fintype.card (ZMod q)) ≤ sc.T := by rw [ZMod.card]; exact J.measure_eq_1
  have h_loc_6784 : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ adj_101]; nlinarith
  have h_loc_20398 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) h_loc_6784 4
  have h_loc_12451 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 1 / 2 := by
    have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
    linarith
  have h_analytic_41 := dist_le_of_rare_disagreement_1 (w.A.res P) hX.1 h_loc_7266 h_loc_14888 h_loc_12451 hcard
  have pairing_sub_left := approximation_exponent_le_2 hT he he1 (by positivity) (le_trans h_le_4907 h_le_2088)
  have hnc : isi_100 (w.con_100 P sc.n a E) ≤ isi_100 (J.Y X) + sc.e := by
    have h_loc_16003 := dist_triangle (w.con_100 P sc.n a E) (w.A.map_105 P (J.Y X)) 0
    have h_loc_21736 : dist (w.con_100 P sc.n a E) (w.A.map_105 P (J.Y X)) ≤ sc.e := by
      rw [dist_comm]; exact hQ E (h_loc_13119.mono h_le_4907)
    have hr : isi_100 (w.A.map_105 P (J.Y X)) = isi_100 (J.Y X) := DenseRationalPlaceSystem.integrality_test_map_residue P _
    have hc0 : isi_100 (w.con_100 P sc.n a E) = dist (w.con_100 P sc.n a E) 0 := rfl
    have hr0 : isi_100 (w.A.map_105 P (J.Y X)) = dist (w.A.map_105 P (J.Y X)) 0 := rfl
    linarith
  have habs := Ari_102.MetricCone.pairing_sub_profile_bound (w.con_100 P sc.n a E) (witt_lift_matrix_condition (w.A.res P) X)
    (witt_lift_matrix_condition (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (indexed_auxiliary_polynomial_1 ω : ℕ) : ℕ) : ZMod q))
  rw [matrix_family_pairing_comm (w.con_100 P sc.n a E), matrix_family_pairing_comm (w.con_100 P sc.n a E), h_loc_3572] at habs
  have hd : dist (witt_lift_matrix_condition (w.A.res P) X)
      (witt_lift_matrix_condition (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (indexed_auxiliary_polynomial_1 ω : ℕ) : ℕ) : ZMod q)) ≤ 4 * sc.e / sc.T := by
    have : 2 * exists_uniform_approximation_exponent ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q) sc.T ≤ 2 * (2 * sc.e / sc.T) := by linarith
    calc _ ≤ _ := h_analytic_41
      _ ≤ 2 * (2 * sc.e / sc.T) := this
      _ = 4 * sc.e / sc.T := by ring
  have h_loc_4851 : 0 ≤ isi_100 (J.Y X) + sc.e := by have := matrix_norm_nonneg (J.Y X); linarith
  calc _ ≤ isi_100 (w.con_100 P sc.n a E) * dist (witt_lift_matrix_condition (w.A.res P) X)
        (witt_lift_matrix_condition (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (indexed_auxiliary_polynomial_1 ω : ℕ) : ℕ) : ZMod q)) := habs
    _ ≤ (isi_100 (J.Y X) + sc.e) * (4 * sc.e / sc.T) :=
      mul_le_mul hnc hd dist_nonneg h_loc_4851

end com_125
