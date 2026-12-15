module

public import P.ExistsSubsetShiftOfNormLe_M59858
public import P.ExistsCommonExceptionalInteger_M10585
import P.EventuallyLambdaPos_M18668

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.FiniteWeights_8
variable {R : UltrafilterScale} {S : ResidueDerivationData R}

def filtration_data_of_injective_cast (k : ℕ) : Fin (k + 1) → ℤ := fun v => -((v : ℕ) : ℤ)
theorem eventually_injective_mod_prime (k : ℕ) : Function.Injective (filtration_data_of_injective_cast k) := fun v w h => by
  simp only [filtration_data_of_injective_cast] at h
  exact Fin.ext (by omega)

def den : PadicComplexValuation → prime_measure_index_1
  | .fin _ => 1
  | .inf u => algebraic_relation_of_cofinite_specializations u
theorem sum_assignment_terms (𝔭 : PadicComplexValuation) (X Y : prime_residue_family) : 𝔭.gram_form_eq_quadratic_of_sum X Y = den 𝔭 • X + 𝔭.encard_ge_of_short_vector • Y := by
  cases 𝔭 <;> simp [PadicComplexValuation.gram_form_eq_quadratic_of_sum, den, PadicComplexValuation.encard_ge_of_short_vector]
theorem numerator_denominator_count_conditions {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) : R.finite_family_count_condition 𝔭.encard_ge_of_short_vector ∧ R.finite_family_count_condition (den 𝔭) := by
  cases 𝔭
  exacts [⟨h.2.1, UltrafilterScale.finite_family_count_const 1⟩, ⟨UltrafilterScale.finite_family_count_const 1, h.2.1⟩]
theorem exists_index_avoiding_fibers {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.encard_ge_of_short_vector i) (den 𝔭 i) ∧ ∀ v, 𝔭.encard_ge_of_short_vector i ≠ filtration_data_of_injective_cast k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v => ?_⟩
    change 2 ≤ u i at hi
    change (u i : ℤ) ≠ -((v : ℕ) : ℤ) * 1
    omega
  | inf u =>
    change 2 ≤ u i at hi
    refine ⟨by change (u i : ℤ) ≠ 0; omega, isCoprime_one_left, fun v => ?_⟩
    change (1 : ℤ) ≠ -((v : ℕ) : ℤ) * (u i : ℤ)
    nlinarith [mul_nonneg (Int.natCast_nonneg v) (Int.natCast_nonneg (u i))]

theorem tendsto_log_ratio_and_depth_nonneg {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) ∧ 0 ≤ 𝔭.depth R :=
  h.2.1.tendsto_log_ratio_and_nonneg

theorem limit_model_scale_bound {x c : S.X} {y z : ℕ → S.A.M.F} (hy : S.SubmoduleLimitModel y x.1) (hz : S.SubmoduleLimitModel z c.1) {L G e : ℕ → ℝ} {l g : ℝ}
    (hL : Tendsto (fun i => L i / R.J i) (R.U : Filter ℕ) (𝓝 l))
    (hG : Tendsto (fun i => G i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 g))
    (he : Tendsto (fun i => e i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0)) (k : ℝ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), L i * MetricCone.isi_100 (y i).exists_maximal_ideal_of_valuation ^ 2 -
      k * (L i * MetricCone.isi_100 (z i).exists_maximal_ideal_of_valuation * MetricCone.isi_100 (y i).exists_maximal_ideal_of_valuation) + S.d.D (y i) - (k + 1) * S.d.D (z i) - (k + 1) * e i ≤
        G i) :
    l * isi_100 x ^ 2 - k * (l * isi_100 c * isi_100 x) + S.ht y - (k + 1) * S.ht z ≤ g := by
  have ny := (ResidueDerivationData.SubmoduleLimitModel.tendsto_scaled_values_of_submodule_limit hy).2.1
  have nz := (ResidueDerivationData.SubmoduleLimitModel.tendsto_scaled_values_of_submodule_limit hz).2.1
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add
    (ResidueDerivationData.SmallRangeSequence.tendsto_height_and_nonneg hy.1).1).sub ((ResidueDerivationData.SmallRangeSequence.tendsto_height_and_nonneg hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, UltrafilterScale.index_tendsto_at_top.eventually_gt_atTop 0] with i hi blo_104
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right hi (by positivity))
  ring

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → prime_residue_family} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.PrimeResidueFamilyWitness Z α γ w (k + 1) (filtration_data_of_injective_cast k) a)

abbrev mem_adjoin_iff_exists_preimage (S : ResidueDerivationData R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊

theorem uniform_unimodular_tuple (i : ℕ) : UniformUnimodularTuple S.d (F.E i) (mem_adjoin_iff_exists_preimage S a i) (S.d.D (F.dou_100 i)) (MetricCone.isi_100 (F.dou_100 i).exists_maximal_ideal_of_valuation) where
  exists_factorial_unit_threshold_of_std v := by rw [F.exists_factorial_unit_threshold_of_std, filtration_data_of_injective_cast, neg_neg]
  range := F.range i
  height v := by rw [F.z]; exact S.d.degree_invariant_of_weight_parity _ (F.rep.1.fin i)
  norm v := by
    have exists_maximal_ideal_of_valuation : (F.g v i • F.dou_100 i).exists_maximal_ideal_of_valuation = F.g v i • (F.dou_100 i).exists_maximal_ideal_of_valuation := by
      rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, Mri_100.exists_maximal_ideal_of_valuation, NormalizedMeasureAction.projection_coloring_invariant]; rfl
    rw [F.z, exists_maximal_ideal_of_valuation, MetricCone.isi_100, MetricCone.isi_100, ← dist_smul (F.g v i) (F.dou_100 i).exists_maximal_ideal_of_valuation 0, NormalizedMeasureAction.smul_eq_left_mul_matrix _ _ 0,
      NormalizedMeasureAction.eventually_bounded_scaled_displacement]

theorem coordinate_zero_eq_locus (i : ℕ) : (F.E i).z 0 = F.dou_100 i := by
  rw [F.z, F.inner_product_bound_le_one 0 rfl, Pi.one_apply, one_smul]

theorem tendsto_model_error_zero : Tendsto (fun i => prime_measure_bound S.c₀ (k + 1) (mem_adjoin_iff_exists_preimage S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.bounded_weight_decomposition]
  exact normalized_measure_tends_to_zero _ _ _ (ceil_size_bounds S (2 * a))

variable {x : S.X} {y : ℕ → S.A.M.F}

theorem depth_quadratic_estimate {u : ℕ → ℕ} (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hy : S.SubmoduleLimitModel y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (u i, 1))) :
    (PadicComplexValuation.fin u).depth R * isi_100 x ^ 2 - k * ((PadicComplexValuation.fin u).depth R * isi_100 (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)) * isi_100 x) + S.ht y -
      (k + 1) * S.ht F.dou_100 ≤ (PadicComplexValuation.fin u).depth R * (S.exists_alg_closed_valuation_extension _).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension (.fin u)).ν (S.prime_weight_bound_of_uniform_estimate a (S.K Z w))) := by
  have zero : (PadicComplexValuation.fin 1).depth R = 0 := by
    simpa [PadicComplexValuation.depth, PadicComplexValuation.u, UltrafilterScale.hom_100] using UltrafilterScale.padic_limit_eq_of_congruent (R := R) (tendsto_const_nhds (x := (0 : ℝ)))
  have local_exponent_sum_sub_correction := S.relation_of_depth_zero_mul_pow u 1 u 1 x (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)) (by simp) hu zero (UltrafilterScale.finite_family_count_const 1) (by simp)
  rw [Nat.cast_one, one_smul] at local_exponent_sum_sub_correction
  rw [← local_exponent_sum_sub_correction]
  refine limit_model_scale_bound hy F.rep (tendsto_log_ratio_and_depth_nonneg hu).1 (S.tendsto_normalized_pairing hu.2.1 hy F.rep) (tendsto_model_error_zero F) k ?_
  filter_upwards [e, hu.1] with i e hi
  rw [e]
  simpa only [coordinate_zero_eq_locus, PadicComplexValuation.u] using (uniform_unimodular_tuple F i).fin S.hA.log_measure_condition hi

theorem depth_inf_estimate {u : ℕ → ℕ} (hu : (PadicComplexValuation.inf u).AffineRelationSystem R) (hy : S.SubmoduleLimitModel y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (1, u i)) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (F.E i).arithmetic_compatibility_of_three_comparisons) :
    (PadicComplexValuation.inf u).depth R * isi_100 x ^ 2 - k * ((PadicComplexValuation.inf u).depth R * isi_100 (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)) * isi_100 x) + S.ht y -
      (k + 1) * S.ht F.dou_100 ≤ (PadicComplexValuation.inf u).depth R * (S.exists_alg_closed_valuation_extension _).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension (.inf u)).ν (S.prime_weight_bound_of_uniform_estimate a (S.K Z w))) := by
  have log : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (u i) :=
    hu.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)
  have ranges : ∀ᶠ i in (R.U : Filter ℕ), weighted_atlas_transform.is_bounded_integral_filtration (y i) ((k + 1) * mem_adjoin_iff_exists_preimage S a i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (F.dou_100 i) (mem_adjoin_iff_exists_preimage S a i) ∧
      (((k + 1) * mem_adjoin_iff_exists_preimage S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧
      (mem_adjoin_iff_exists_preimage S a i : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧ 1 ≤ |(u i : ℚ)| := by
    filter_upwards [e, hu.1, ceil_size_bounds S (2 * a)] with i e hi hr
    have exi_138 : (((k + 1) * mem_adjoin_iff_exists_preimage S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i := by
      rw [Nat.cast_mul, Nat.cast_succ, mul_assoc]
      gcongr
    refine ⟨?_, ?_, exi_138, le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ k.succ_pos) exi_138, ?_⟩
    · simpa [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, F.range, mem_adjoin_iff_exists_preimage] using e.2
    · simpa only [coordinate_zero_eq_locus, F.range] using (F.E i).int 0
    · rw [Nat.abs_cast]
      exact_mod_cast Nat.le_of_succ_le hi
  have one : Tendsto (fun i => Real.log |((u i : ℚ) : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ((1 : ℝ≥0) : ℝ)) :=
    tendsto_const_nhds.congr' (log.mono fun i hi => by simp [hi.ne'])
  have lim := (tendsto_log_ratio_and_depth_nonneg hu).1.mul
    ((S.filtered_limit_of_affine_relation hu).leading_derivative_estimate x (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)) y F.dou_100 _ _ _ (fun i => u i) 1 hy F.rep ranges one)
  rw [one_smul] at lim
  refine limit_model_scale_bound hy F.rep (tendsto_log_ratio_and_depth_nonneg hu).1
    (G := fun i => S.d.leading_derivative_estimate (y i) (F.dou_100 i) ((k + 1) * mem_adjoin_iff_exists_preimage S a i) (mem_adjoin_iff_exists_preimage S a i) (u i)) (lim.congr' ?_)
    (tendsto_model_error_zero F) k ?_
  · filter_upwards [log] with i hi
    simp only [PadicComplexValuation.u]
    field_simp
  · filter_upwards [e, hu.1] with i e hi
    rw [e.1]
    simpa only [coordinate_zero_eq_locus, PadicComplexValuation.u] using (uniform_unimodular_tuple F i).log_quadratic_bound S.hA.log_measure_condition hi

theorem depth_quadratic_lower_bound {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) (hy : S.SubmoduleLimitModel y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (𝔭.encard_ge_of_short_vector i, den 𝔭 i)) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (F.E i).arithmetic_compatibility_of_three_comparisons) :
    𝔭.depth R * isi_100 x ^ 2 - k * (𝔭.depth R * isi_100 (S.K Z w) * isi_100 x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.exists_alg_closed_valuation_extension 𝔭).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension 𝔭).ν (S.prime_weight_bound_of_uniform_estimate a (S.K Z w))) := by
  have main : 𝔭.depth R * isi_100 x ^ 2 - k * (𝔭.depth R * isi_100 (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)) * isi_100 x) + S.ht y -
      (k + 1) * S.ht F.dou_100 ≤ 𝔭.depth R * (S.exists_alg_closed_valuation_extension 𝔭).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension 𝔭).ν (S.prime_weight_bound_of_uniform_estimate a (S.K Z w))) := by
    cases 𝔭
    exacts [depth_quadratic_estimate F h hy (e.mono fun _ => And.left), depth_inf_estimate F h hy e]
  have depth := (tendsto_log_ratio_and_depth_nonneg h).2
  refine le_trans ?_ main
  gcongr
  exacts [S.weight_transform_le a _, S.degree_le_height_of_limit_model hy, F.ht]

end Ari_102.number_field_zeta_condition.FiniteWeights_8
