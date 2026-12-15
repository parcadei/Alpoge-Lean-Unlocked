module

public import P.CommuteOrBoundedCommonMultiple_M97925
public import P.ConcatenateIntervalsBound_M72443
public import P.MatrixFactorZero_M50049
public import P.PrimeSpecializationOfUniformizer_M14906
public import P.NonnegativeFamilyBoundZero_M16394

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticDistribution_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem lift_neg_lift {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    PrimeMeasureTheory.exists_unique_power_series_lift (-s) (PrimeMeasureTheory.exists_unique_power_series_lift s Z) = Z := by
  unfold PrimeMeasureTheory.exists_unique_power_series_lift
  rw [Matrix.mulVec_mulVec, PrimeMeasureTheory.matrix_family_mul, neg_add_cancel, PrimeMeasureTheory.matrix_factor_zero, Matrix.one_mulVec]

theorem lift_neg_cancel {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    PrimeMeasureTheory.exists_unique_power_series_lift s (PrimeMeasureTheory.exists_unique_power_series_lift (-s) Z) = Z := by
  unfold PrimeMeasureTheory.exists_unique_power_series_lift
  rw [Matrix.mulVec_mulVec, PrimeMeasureTheory.matrix_family_mul, add_neg_cancel, PrimeMeasureTheory.matrix_factor_zero, Matrix.one_mulVec]

theorem concatenate_intervals_le_one (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) : RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation g) h η j μ ≤ 1 := by
  simp only [RootEnumerationCertificate.concatenate_intervals, RootEnumerationCertificate.exists_refined_invariant_approximation]
  split_ifs <;> simp

theorem concatenate_scale_window_bound {β₀ η h : ℝ} {n : ℕ} {g : ℤ → ℕ} (hg : integer_count_condition β₀ η n g) (hη : 0 < η) (hh : 0 < h)
    (k' : ℕ) {j : ℕ} {μ : ℝ} (eva_108 : RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g k - k') h η j μ ≠ 0) :
    j < n ∧ h < μ ∧ μ ≤ h * Real.exp β₀ := by
  simp only [RootEnumerationCertificate.concatenate_intervals, RootEnumerationCertificate.exists_refined_invariant_approximation] at eva_108
  by_cases hμ : 0 < μ
  swap
  · rw [if_neg hμ] at eva_108
    exact absurd rfl eva_108
  rw [if_pos hμ] at eva_108
  set x := Real.log (μ / h) / η with hx
  set k : ℤ := ⌈x⌉ - 1 with hk
  by_cases hj : j < g k - k'
  swap
  · rw [if_neg hj] at eva_108
    exact absurd rfl eva_108
  have hgk : g k ≠ 0 := by omega
  obtain ⟨matrix_comparison_of_local_data, h_loc_24817⟩ := hg.2 k hgk
  have hgn := hg.1 k
  have hx0 : 0 < x := Int.one_le_ceil_iff.1 (by omega)
  have hx1 : x ≤ (k : ℝ) + 1 := by
    have h1 := Int.le_ceil x
    have h2 : ((⌈x⌉ : ℤ) : ℝ) = (k : ℝ) + 1 := by rw [hk]; push_cast; ring
    linarith
  have h_loc_12434 : 0 < μ / h := div_pos hμ hh
  have h_le_2154 : Real.log (μ / h) = x * η := by rw [hx]; field_simp
  have hlo_200 : 0 < Real.log (μ / h) := by rw [h_le_2154]; exact mul_pos hx0 hη
  have level_ne_one : Real.log (μ / h) ≤ β₀ := by
    have := mul_le_mul_of_nonneg_right hx1 hη.le
    rw [h_le_2154]
    linarith
  have he := Real.exp_log h_loc_12434
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : 1 < μ / h := by
      rw [← he, ← Real.exp_zero]
      exact Real.exp_lt_exp.2 hlo_200
    exact (one_lt_div hh).1 h1
  · have h1 : μ / h ≤ Real.exp β₀ := by
      rw [← he]
      exact Real.exp_le_exp.2 level_ne_one
    rw [div_le_iff₀ hh] at h1
    linarith

theorem exists_refined_affine_relation {β₀ η : ℝ} {n m : ℕ} {g : ℤ → ℕ} (hg : integer_count_condition β₀ η n g) (hη : 0 < η) (hnm : n ≤ m)
    (k' : ℕ) : (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g k - k').AffineRelationSystem m 0 (integer_scale_cutoff β₀ η) := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
    split_ifs <;> simp
  · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
    have := hg.1 k
    rw [if_neg (by omega)]
  · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation] at eva_108
    by_cases hj : j < g k - k'
    · obtain ⟨matrix_comparison_of_local_data, h_loc_24817⟩ := hg.2 k (by omega)
      refine ⟨matrix_comparison_of_local_data, ?_⟩
      unfold integer_scale_cutoff
      rw [Int.lt_ceil, lt_div_iff₀ hη]
      linarith
    · rw [if_neg hj] at eva_108
      exact absurd rfl eva_108

theorem nonnegative_family_bound_sum {m : ℕ} {ι : Type} (t : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0} (ha : ∀ i, nonnegative_function_family_bound m (a i)) :
    nonnegative_function_family_bound m (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i).add ih

section ObservableFiltrationHypotheses

variable {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)

theorem local_section_transform_apply_1 (r : ℕ) (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    local_section_transform_1 (n := n) f h η r β i j μ =
      ((r - (i : ℕ) : ℕ) : ℝ≥0) * RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f β.1 k - β.2.1) h η j μ +
        ∑ k' : Fin n, RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f β.1 k - k') h η j μ := by
  simp only [local_section_transform_1, sign_order_of_bounds, coordinate_weight_family, local_weight_1, Finset.sum_apply]

theorem local_section_transform_eval {β₀ : ℝ} (hw : ∀ t, integer_count_condition β₀ η n (f t)) (hη : 0 < η) (hh : 0 < h) (r : ℕ)
    (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) {j : ℕ} {μ : ℝ} (eva_108 : local_section_transform_1 (n := n) f h η r β i j μ ≠ 0) :
    j < n ∧ h < μ ∧ μ ≤ h * Real.exp β₀ := by
  by_contra hc
  have hz : ∀ k' : ℕ, RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f β.1 k - k') h η j μ = 0 := fun k' => by
    by_contra h'
    exact hc (concatenate_scale_window_bound (hw β.1) hη hh k' h')
  apply eva_108
  rw [local_section_transform_apply_1]
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]

theorem local_section_transform_apply (β : Fin N × Fin n × Fin M) (i : Fin (commute_or_bounded_common_multiple n + 1)) (j : ℕ) (μ : ℝ) :
    (local_section_transform_1 (n := n) f h η (commute_or_bounded_common_multiple n) β i j μ : ℝ) ≤ 51 * n := by
  rw [local_section_transform_apply_1]
  have h1 := concatenate_intervals_le_one (fun k => f β.1 k - β.2.1) h η j μ
  have h2 : ∑ k' : Fin n, RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f β.1 k - k') h η j μ ≤ n := by
    calc _ ≤ ∑ h_arg_11156 : Fin n, (1 : ℝ≥0) := Finset.sum_le_sum fun k' _ => concatenate_intervals_le_one _ h η j μ
      _ = n := by simp
  have h3 : ((commute_or_bounded_common_multiple n - (i : ℕ) : ℕ) : ℝ≥0) ≤ 50 * n := by
    have : commute_or_bounded_common_multiple n - (i : ℕ) ≤ 50 * n := by unfold commute_or_bounded_common_multiple; omega
    exact_mod_cast this
  have key : ((commute_or_bounded_common_multiple n - (i : ℕ) : ℕ) : ℝ≥0) * RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f β.1 k - β.2.1) h η j μ +
      ∑ k' : Fin n, RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f β.1 k - k') h η j μ ≤ 51 * n := by
    have h5 := add_le_add (mul_le_mul' h3 h1) h2
    have abv_100 : (50 * n : ℝ≥0) * 1 + n = 51 * n := by ring
    rw [abv_100] at h5
    exact h5
  exact_mod_cast key

theorem nonnegative_family_bound_local_section {β₀ : ℝ} {m : ℕ} (hw : ∀ t, integer_count_condition β₀ η n (f t)) (hη : 0 < η) (hnm : n ≤ m) (r : ℕ)
    (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) : nonnegative_function_family_bound m (local_section_transform_1 (n := n) f h η r β i) := by
  have e : local_section_transform_1 (n := n) f h η r β i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • coordinate_weight_family f h η β + local_weight_1 (n := n) f h η β.1 := by
    funext j μ
    rfl
  rw [e]
  refine (nonnegative_function_family_bound.smul (RootEnumerationCertificate.concatenate_intervals_bound_1 (exists_refined_affine_relation (hw β.1) hη hnm _) h η) _).add ?_
  unfold local_weight_1
  exact nonnegative_family_bound_sum _ fun k' => RootEnumerationCertificate.concatenate_intervals_bound_1 (exists_refined_affine_relation (hw β.1) hη hnm _) h η

end ObservableFiltrationHypotheses

theorem profile_self_comparison_le {Non_101 n : ℕ} {a : ℕ → ℝ → ℝ≥0} {C h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hC : ∀ m μ, (a m μ : ℝ) ≤ C) (hs : ∀ m μ, a m μ ≠ 0 → m < n ∧ h < μ ∧ μ ≤ h * Real.exp β) :
    profile_comparison Non_101 a a ≤ n * (C ^ 2 * β) := by
  set H := h * Real.exp β with hH
  have finite_place_matrix_height : h ≤ H := by rw [hH]; exact le_mul_of_one_le_right hh.le (Real.one_le_exp hβ)
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ if m < n then C ^ 2 * β else 0 := by
    intro m
    by_cases hm : m < n
    · rw [if_pos hm]
      have hg : Integrable ((Set.Ioc h H).indicator fun μ => C ^ 2 * μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
        refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
        exact ((continuousOn_const.mul (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc h H) =>
          (ne_of_gt (lt_of_lt_of_le hh hμ.1)))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      calc ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
          ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc h H).indicator (fun μ => C ^ 2 * μ⁻¹) μ := by
            refine integral_mono_of_nonneg ?_ hg ?_
            · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
              exact div_nonneg (mul_nonneg (a m μ).2 (a m μ).2) (le_of_lt hμ)
            · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
              have hμ0 : (0 : ℝ) < μ := hμ
              by_cases h0 : a m μ = 0
              · simp only [h0, NNReal.coe_zero, zero_mul, zero_div]
                exact Set.indicator_nonneg
                  (fun x hx => mul_nonneg (sq_nonneg C) (inv_nonneg.2 (lt_trans hh hx.1).le)) μ
              · obtain ⟨-, h1, h2⟩ := hs m μ h0
                show (a m μ : ℝ) * a m μ / μ ≤ (Set.Ioc h H).indicator (fun μ => C ^ 2 * μ⁻¹) μ
                rw [Set.indicator_of_mem (show μ ∈ Set.Ioc h H from ⟨h1, h2⟩), div_eq_mul_inv]
                have ha0 : (0 : ℝ) ≤ a m μ := (a m μ).2
                have complex_structure_intertwine_map := hC m μ
                have hsq : (a m μ : ℝ) * a m μ ≤ C ^ 2 := by nlinarith
                exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.2 hμ0.le)
        _ = C ^ 2 * β := by
            rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
              Set.inter_eq_left.2 (show Set.Ioc h H ⊆ Set.Ioi 0 from fun x hx => lt_trans hh hx.1), ← intervalIntegral.integral_of_le finite_place_matrix_height,
              intervalIntegral.integral_const_mul, integral_inv_of_pos hh (lt_of_lt_of_le hh finite_place_matrix_height), hH,
              mul_div_cancel_left₀ _ hh.ne', Real.log_exp]
    · rw [if_neg hm]
      have h0 : ∀ μ, a m μ = 0 := fun μ => by
        by_contra h'
        exact hm (hs m μ h').1
      simp [h0]
  unfold profile_comparison
  calc ∑ m ∈ Finset.range Non_101, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
      ≤ ∑ m ∈ Finset.range Non_101, (if m < n then C ^ 2 * β else 0) := Finset.sum_le_sum fun m _ => key m
    _ ≤ n * (C ^ 2 * β) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg C) hβ)
      have hcard : ((Finset.range Non_101).filter fun m => m < n).card ≤ n := by
        calc _ ≤ (Finset.range n).card := Finset.card_le_card fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
              exact hm.2
          _ = n := Finset.card_range n
      exact_mod_cast hcard

theorem period_shift_bound {N n M d : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {β : ℝ} (h_ne_zero_1056 : 0 ≤ β) (h_le_1699 : β ≤ 1 / 100) :
    ((N * (n * M) * (commute_or_bounded_common_multiple n + 1) * d : ℕ) : ℝ) * ((n : ℝ) * (((eventual_branched_fiber_bound N n M : ℝ) * (51 * n)) ^ 2 * β)) ≤
      2000 * d * (n : ℝ) ^ 4 := by
  rcases Nat.eq_zero_or_pos n with form_nonneg_of_mem | hnpos
  · subst form_nonneg_of_mem
    simp
  have hX : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hN hnpos) hM
  have h_loc_12586 : ((eventual_branched_fiber_bound N n M : ℝ)) ^ 2 = (((N * n * M : ℕ) : ℝ))⁻¹ := by
    unfold eventual_branched_fiber_bound
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg hX.le _), ← Real.rpow_natCast, ← Real.rpow_mul hX.le,
      show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hcast : ((N * (n * M) * (commute_or_bounded_common_multiple n + 1) * d : ℕ) : ℝ) = ((N * n * M : ℕ) : ℝ) * (50 * n + 1) * d := by
    unfold commute_or_bounded_common_multiple
    push_cast
    ring
  have h_loc_12064 : ((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hX.ne'
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  rw [hcast, mul_pow, h_loc_12586]
  calc ((N * n * M : ℕ) : ℝ) * (50 * n + 1) * d * (n * ((((N * n * M : ℕ) : ℝ))⁻¹ * (51 * n) ^ 2 * β))
      = (((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹) * ((50 * n + 1) * d * n * (51 * n) ^ 2 * β) := by
        ring
    _ = (50 * n + 1) * d * n * (51 * n) ^ 2 * β := by rw [h_loc_12064, one_mul]
    _ ≤ (50 * n + 1) * d * n * (51 * n) ^ 2 * (1 / 100) := by gcongr
    _ ≤ 2000 * d * (n : ℝ) ^ 4 := by
        have key : 0 ≤ (d : ℝ) * (n : ℝ) ^ 3 * (6995 * n - 260.1) :=
          mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio (pow_nonneg (by linarith) 3)) (by linarith)
        nlinarith [key]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticDistribution_4

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem number_field_residue_approximation (w : FlatUltrafilterModel L) (sc : RationalUltrascale) {N n M : ℕ} (f : Fin N → ℤ → ℕ) (β₀ h η : ℝ)
    (h_mem_156 : NumberFieldApproximationData sc.ω sc.n n f β₀ h η) (hN : 1 ≤ N) (hM : 1 ≤ M) (P : Nat.Primes) (hP : P ∈ sc.ω.S)
    (s : ZMod ((P : ℕ) ^ sc.n))
    (E : ((Fin N × Fin n × Fin M) × Fin (commute_or_bounded_common_multiple n + 1)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n))
    (hE : siegel_uniformization_1 (fun o i => E i o)) :
    isi_100 (galois_residue_profile w P sc.n (fun β i => eventual_branched_fiber_bound N n M • local_section_transform_1 (n := n) f h η (commute_or_bounded_common_multiple n) β i) (fun _ => s) E) ^ 2 ≤
      2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 := by
  obtain ⟨log_height_linear_family, hη, -, hnn, hwf, hβ, h_le_3732, h_le_2847⟩ := h_mem_156
  have h7 := sc.ω.seven_le_mem P hP
  set A : ((Fin N × Fin n × Fin M) × Fin (commute_or_bounded_common_multiple n + 1)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun ν => eventual_branched_fiber_bound N n M • local_section_transform_1 (n := n) f h η (commute_or_bounded_common_multiple n) ν.1.1 ν.1.2 with hA
  have hU : siegel_uniformization_1 fun o (ν : ((Fin N × Fin n × Fin M) × Fin (commute_or_bounded_common_multiple n + 1)) × (L ≃ₐ[ℚ] L)) =>
      PrimeMeasureTheory.exists_unique_power_series_lift s (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2 := by
    let Φ : ((((Fin N × Fin n × Fin M) × Fin (commute_or_bounded_common_multiple n + 1)) × (L ≃ₐ[ℚ] L)) → ZMod ((P : ℕ) ^ sc.n)) ≃
        ((((Fin N × Fin n × Fin M) × Fin (commute_or_bounded_common_multiple n + 1)) × (L ≃ₐ[ℚ] L)) → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun x ν => PrimeMeasureTheory.exists_unique_power_series_lift s (fun i => x ((ν.1.1, i), ν.2)) ν.1.2
        invFun := fun x ν => PrimeMeasureTheory.exists_unique_power_series_lift (-s) (fun i => x ((ν.1.1, i), ν.2)) ν.1.2
        left_inv := fun x => by
          funext ν
          show PrimeMeasureTheory.exists_unique_power_series_lift (-s) (PrimeMeasureTheory.exists_unique_power_series_lift s fun i => x ((ν.1.1, i), ν.2)) ν.1.2 = x ν
          rw [ArithmeticDistribution_4.lift_neg_lift]
        right_inv := fun x => by
          funext ν
          show PrimeMeasureTheory.exists_unique_power_series_lift s (PrimeMeasureTheory.exists_unique_power_series_lift (-s) fun i => x ((ν.1.1, i), ν.2)) ν.1.2 = x ν
          rw [ArithmeticDistribution_4.lift_neg_cancel] }
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv hE Φ
  have hst : ∀ ν, nonnegative_function_family_bound sc.n (A ν) := fun ν =>
    (ArithmeticDistribution_4.nonnegative_family_bound_local_section f h η hwf hη hnn (commute_or_bounded_common_multiple n) ν.1.1 ν.1.2).smul _
  have hip := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PlaceMeasure_9.prime_power_family_weight_bound w.exists_derivation_over_algebraic_extension h7 hst hst
    (E := fun ν o => PrimeMeasureTheory.exists_unique_power_series_lift s (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2) (by convert hU)
  have hsupp : ∀ ν j μ, A ν j μ ≠ 0 → j < n ∧ h < μ ∧ μ ≤ h * Real.exp (max β₀ 0) := by
    intro ν j μ eva_108
    have hne' : local_section_transform_1 (n := n) f h η (commute_or_bounded_common_multiple n) ν.1.1 ν.1.2 j μ ≠ 0 := by
      intro h0
      apply eva_108
      simp [hA, h0]
    obtain ⟨h1, h2, h3⟩ := ArithmeticDistribution_4.local_section_transform_eval f h η hwf hη log_height_linear_family (commute_or_bounded_common_multiple n) ν.1.1 ν.1.2 hne'
    exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_max_left _ _)) log_height_linear_family.le)⟩
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (max β₀ 0) < 2 := by
    calc Real.exp (max β₀ 0) ≤ Real.exp (1 / 100) := Real.exp_le_exp.2 (max_le hβ (by norm_num))
      _ < Real.exp (Real.log 2) := Real.exp_lt_exp.2 (by have := Real.log_two_gt_d9; linarith)
      _ = 2 := Real.exp_log two_pos
  have det_eq_weight_two_minor : ∀ ν j μ, A ν j μ ≠ 0 → 1 < μ ∧ μ < 2 * h := by
    intro ν j μ eva_108
    obtain ⟨-, h2, h3⟩ := hsupp ν j μ eva_108
    have h4 := mul_lt_mul_of_pos_left parabolic_lie_automorphism_exp_of_nilpotent_ad log_height_linear_family
    exact ⟨lt_of_le_of_lt h_le_3732 h2, by linarith⟩
  have com_102 : ∀ ν j μ, (A ν j μ : ℝ) ≤ (eventual_branched_fiber_bound N n M : ℝ) * (51 * n) := by
    intro ν j μ
    have h1 := ArithmeticDistribution_4.local_section_transform_apply f h η ν.1.1 ν.1.2 j μ
    simp only [hA, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left h1 (eventual_branched_fiber_bound N n M).2
  have h_loc_3952 : ∀ ν, com_125.Cone.sum_100 (P : ℕ) sc.n (A ν) (A ν) ≤
      n * (((eventual_branched_fiber_bound N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0) := by
    intro ν
    rw [ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PlaceMeasure_9.inner_product_eq_profile_comparison w.exists_int_of_linear_tests (h_le_2847 P hP) (det_eq_weight_two_minor ν) (det_eq_weight_two_minor ν)]
    exact ArithmeticDistribution_4.profile_self_comparison_le log_height_linear_family (le_max_right _ _) (com_102 ν) (hsupp ν)
  rw [← pairing_self_eq_norm_sq]
  refine (le_of_eq hip).trans ?_
  calc ∑ ν, com_125.Cone.sum_100 (P : ℕ) sc.n (A ν) (A ν)
      ≤ ∑ h_arg_4072 : ((Fin N × Fin n × Fin M) × Fin (commute_or_bounded_common_multiple n + 1)) × (L ≃ₐ[ℚ] L),
          (n : ℝ) * (((eventual_branched_fiber_bound N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0) :=
        Finset.sum_le_sum fun ν _ => h_loc_3952 ν
    _ = ((N * (n * M) * (commute_or_bounded_common_multiple n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) *
          ((n : ℝ) * (((eventual_branched_fiber_bound N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_prod, Fintype.card_fin]
    _ ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 :=
        ArithmeticDistribution_4.period_shift_bound hN hM (le_max_right _ _) (max_le hβ (by norm_num))

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
