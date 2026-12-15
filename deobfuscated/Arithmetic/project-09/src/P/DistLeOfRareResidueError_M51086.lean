module

public import P.MatrixBoundsOfEntrywiseApprox_M56830
public import P.PrimeIdealExtensionStep_M55885
import P.EventuallyOneLeScale_M11041
import P.AevalPreservesCongruence_M34102

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.PrimeResidues_4
open RealScaleEstimates
variable {R : UltrafilterScale} (S : ResidueDerivationData R) {k : ℕ}

structure AdmissibleSequenceBounds (E : ℕ → DenseRationalPlaceSystem.IntegralUnimodularTuple S.A k) (N : Fin k → ℤ) (H : ℕ) (c : ℝ≥0) : Prop where
  exists_factorial_unit_threshold_of_std : ∀ i v, (E i).exists_factorial_unit_threshold_of_std v = prime_ideal_extension_step (N v)
  adm : ∀ v, S.SmallRangeSequence fun i => (E i).z v
  range : ∀ᶠ i in (R.U : Filter ℕ), ((E i).arithmetic_compatibility_of_three_comparisons : ℝ) ≤ c * S.lam i
  bounded_weight_decomposition : ∀ i, (E i).H = H

theorem ceil_size_bounds (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [eventually_one_le_scale_1 S] with i hl
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)]

theorem lambda_is_big_o : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.bounded_basis_of_large_gap, eventually_one_le_scale R] with i hi blo_104
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_self_of_one_le blo_104 (by norm_num)).trans (le_abs_self _))

theorem cubic_weight_is_little_o : (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have sq : (fun i => (S.lam i : ℝ) ^ 2) =O[(R.U : Filter ℕ)] R.J := by
    refine .of_bound' ?_
    filter_upwards [R.hU S.bounded_basis_of_large_gap, eventually_one_le_scale R] with i hi blo_104
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_trans ?_ (le_abs_self _))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le blo_104 (by norm_num)
  have mem_of_coordinate_extension := (isLittleO_pow_pow_atTop_of_lt (by norm_num : 3 < 4)).comp_tendsto (UltrafilterScale.index_tendsto_at_top (R := R))
  exact ((lambda_is_big_o S).mul (sq.mul (isBigO_refl R.J _))).trans_isLittleO
    (mem_of_coordinate_extension.congr_left fun i => by simp only [Function.comp]; ring)

theorem pair_height_is_big_o {s₁ s₂ : prime_measure_index_1} (h₁ : R.finite_family_count_condition s₁) (h₂ : R.finite_family_count_condition s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  refine .of_bound (max (max C₁ C₂) 0) ?_
  filter_upwards [h₁, h₂, eventually_one_le_scale R] with i h₁ h₂ blo_104
  have pos : 0 ≤ R.J i := by linarith
  rw [ht, Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg pos]
  have exp : ∀ {x : ℤ} {C : ℝ}, (|x| : ℝ) ≤ Real.exp (C * R.J i) → C ≤ max C₁ C₂ →
      (x.natAbs : ℝ) ≤ Real.exp (max (max C₁ C₂) 0 * R.J i) := fun hx hC => by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hC.trans (le_max_left _ _)) pos))
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with zero | positive
  · rw [zero, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 positive), Nat.cast_max]
    exact max_le (exp h₁ (le_max_left _ _)) (exp h₂ (le_max_right _ _))

variable {S} {E : ℕ → DenseRationalPlaceSystem.IntegralUnimodularTuple S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : prime_measure_index_1}

namespace AdmissibleSequenceBounds

theorem valuation_bound_is_big_o (h : AdmissibleSequenceBounds S E N H c) :
    (fun i => ((E i).arithmetic_compatibility_of_three_comparisons : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  .of_bound c (h.range.mono fun i hi => by rwa [Real.norm_natCast, Real.norm_natCast])

theorem height_error_is_big_o (h : AdmissibleSequenceBounds S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * (E i).H * (E i).arithmetic_compatibility_of_three_comparisons)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).arithmetic_compatibility_of_three_comparisons)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_))
      ((h.valuation_bound_is_big_o.trans (lambda_is_big_o S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * H * (E i).arithmetic_compatibility_of_three_comparisons) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).arithmetic_compatibility_of_three_comparisons)
    rw [h.bounded_weight_decomposition, Real.norm_of_nonneg nonneg]
    exact (Real.log_le_self (by positivity)).trans (le_abs_self _)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add (((h.valuation_bound_is_big_o.pow 2).const_mul_left C).mul log)

theorem exists_common_exceptional_integer (h : AdmissibleSequenceBounds S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin (s₁ i, s₂ i)) :=
  ⟨fun e => Int.cast_ne_zero.2 h₂ (congrArg Prod.snd e), fun v =>
    (linear_fraction_pair_apply _ (h.exists_factorial_unit_threshold_of_std i v ▸ (E i).cast v) _ _).trans_ne (Int.cast_ne_zero.2 (sub_ne_zero.2 (h₁ v)))⟩

theorem exists_limit_model_of_coprime_sequences (h : AdmissibleSequenceBounds S E N H c) (h₁ : R.finite_family_count_condition s₁) (h₂ : R.finite_family_count_condition s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.SubmoduleLimitModel y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (s₁ i, s₂ i)) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (E i).arithmetic_compatibility_of_three_comparisons := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin (s₁ i, s₂ i)) := hs.mono fun i hi => h.exists_common_exceptional_integer hi.1 hi.2.2
  have fin := fun i => DenseRationalPlaceSystem.weight_parity_transform (E i).toData_1 (E i).fin (eventually_bounded_family_relation_of_mem_adjoin (s₁ i, s₂ i))
  have mean : (fun i => ((E i).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (s₁ i, s₂ i))).mul_volume_ball_le_lintegral_of_circle_average) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
    (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr'
      (off.mono fun i hi => by simp only [← (E i).fiber_value_eq_of_criterion hi, (E i).projection_weight_eq_sum_1 hi.1]) .rfl
  have height : (fun i => S.d.D ((E i).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound' ?_)
      ((h.height_error_is_big_o S.c₀).add ((h.valuation_bound_is_big_o.pow 2).mul (pair_height_is_big_o h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    rw [Real.norm_of_nonneg (S.d.degree_nonneg_of_rank_zero (fin i))]
    exact ((S.hA.log_bound_5 (E i) _ hi.2.1 hoff).trans_eq (add_right_comm _ _ _)).trans (le_abs_self _)
  obtain ⟨y, adm, scaled_pair_sum, sta_101⟩ := ResidueDerivationData.eventual_weight_estimate _ (fun i => (E i).arithmetic_compatibility_of_three_comparisons)
    (off.mono fun i hi => ⟨fin i, (E i).fiber_value_eq_of_criterion hi ▸ (E i).integral_filtration_at_infty hi.1⟩)
    (h.valuation_bound_is_big_o.trans (lambda_is_big_o_tenth S)) mean height
  obtain ⟨x, rep⟩ := adm.differential_cover_transform
    ⟨c, h.range.mono fun i hi => ((scaled_pair_sum i).exists_computable_growth_exponent.exists_uniform_weight_power_bound (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.DifferentialComparisonFamily c :=
    ⟨y, rep, h.range.mono fun i hi => (scaled_pair_sum i).mono (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  exact ⟨⟨x, ResidueDerivationData.DifferentialComparisonFamily.inertia_action_of_finite_order bdd⟩, y, rep, sta_101.mono fun i hi => ⟨hi, scaled_pair_sum i⟩⟩
end AdmissibleSequenceBounds

abbrev finsum_over_fiber_eq_base_add_ite (s₁ s₂ : prime_measure_index_1) (p : ℕ × Nat.Primes) : ZMod p.2 := (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)

abbrev growth_sub_sq_le_sub_dist_sq (N : Fin k → ℤ) (u : Fin k → S.local_approximation_bound) (s₁ s₂ : prime_measure_index_1) : S.local_approximation_bound := fun p =>
  perfect_field_interpolant (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => residue_point_over_closure (N v : ZMod p.2)) (fun v => u v p) (residue_point_over_closure (finsum_over_fiber_eq_base_add_ite s₁ s₂ p))

theorem eventually_ne_zero_mod_prime {u : prime_measure_index_1} (hu : R.finite_family_count_condition u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.prime_scale_filter, (u p.1 : ZMod p.2) ≠ 0 :=
  (R.eventually_prime_not_dvd u hu h0).mono fun _ hp e => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)

theorem eventually_injective_mod_prime (R : UltrafilterScale) (hN : Function.Injective N) :
    ∀ᶠ p in R.prime_scale_filter, Function.Injective fun v => (N v : ZMod p.2) := by
  have exists_uniform_weight_relation : ∀ v w, ∀ᶠ p in R.prime_scale_filter, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    by_cases e : v = w
    · exact .of_forall fun _ h => absurd e h
    · exact (eventually_ne_zero_mod_prime (UltrafilterScale.finite_family_count_const _) (.of_forall fun _ => sub_ne_zero.2 (hN.ne e))).mono fun _ h _ => h
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (exists_uniform_weight_relation v)] with p hp v w e
  by_contra eva_108
  exact hp v w eva_108 (by rw [Int.cast_sub, sub_eq_zero]; exact e)

theorem AdmissibleSequenceBounds.dist_le_of_rare_residue_error (h : AdmissibleSequenceBounds S E N H c) (hN : Function.Injective N) (h₁ : R.finite_family_count_condition s₁) (h₂ : R.finite_family_count_condition s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y} (rep : S.SubmoduleLimitModel y x.1)
    (sta_101 : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (s₁ i, s₂ i))) :
    S.CompatibleValuationFamily x (growth_sub_sq_le_sub_dist_sq N (fun v p => S.A.map_105 p.2 ((E p.1).z v)) s₁ s₂) := by
  choose eventually_common_zero_condition nonneg sum field_tower_derivation_property_of_uniformity using fun i => S.hA.goodReduction (E i)
  have total := ((h.valuation_bound_is_big_o.const_mul_left 2).mul (h.height_error_is_big_o S.c₀)).trans_isLittleO (cubic_weight_is_little_o S)
  have small := R.eventually_le_inv_scale_sq eventually_common_zero_condition (.of_forall nonneg) (total.eventuallyLE.mono fun i hi s =>
    (sum i s).trans ((le_abs_self _).trans (hi.trans_eq (Real.norm_of_nonneg (by positivity)))))
  have off : ∀ v, ∀ᶠ p in R.prime_scale_filter, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    (eventually_ne_zero_mod_prime (h₁.add ((UltrafilterScale.finite_family_count_const (N v)).mul h₂).exi_106)
      (hs.mono fun i hi => by simpa [← sub_eq_add_neg, sub_eq_zero] using hi.2 v)).mono
      fun p hp => by simpa [sub_eq_add_neg] using hp
  have linear : (fun i => 4 * ((E i).arithmetic_compatibility_of_three_comparisons : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 :=
    (h.valuation_bound_is_big_o.const_mul_left 4).trans_isLittleO
      ((isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (tendsto_lambda_at_top_1 S) |>.congr_left fun i => pow_one _)
  refine (ResidueDerivationData.compatible_residues_of_limit rep).congr (IsLittleO.of_pow (n := 2) (IsBigO.trans_isLittleO (.of_bound' ?_)
    (linear.comp_tendsto R.tendsto_fst_ultrafilter)) two_ne_zero)
  filter_upwards [small, eventually_all.2 off, eventually_injective_mod_prime R hN, eventually_ne_zero_mod_prime h₂ (hs.mono fun _ hi => hi.1),
    R.tendsto_fst_ultrafilter.eventually sta_101, R.tendsto_fst_ultrafilter.eventually (eventually_one_le_scale R)] with p small off inj unit sta_101 blo_104
  have mab_100 := residue_specialization_bound (E p.1) (h.exists_factorial_unit_threshold_of_std p.1) p.2 (fun E' red => (field_tower_derivation_property_of_uniformity p.1 p.2 E' red).2 (s₁ p.1, s₂ p.1)) inj unit off
  have le_one : eventually_common_zero_condition p.1 p.2 ≤ 1 := small.trans ((div_le_one (by positivity)).2 (one_le_pow₀ blo_104))
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), sta_101]
  exact mab_100.trans ((mul_le_of_le_one_right (by positivity) le_one).trans (le_abs_self _))

end Ari_102.number_field_zeta_condition.PrimeResidues_4
