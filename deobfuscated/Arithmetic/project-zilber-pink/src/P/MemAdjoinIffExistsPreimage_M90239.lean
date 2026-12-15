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
  simp only [filtration_data_of_injective_cast, neg_inj, Nat.cast_inj] at h
  exact Fin.ext h

def den : PadicComplexValuation → prime_measure_index_1
  | .fin _ => 1
  | .inf u => algebraic_relation_of_cofinite_specializations u
theorem sum_assignment_terms (𝔭 : PadicComplexValuation) (X Y : prime_residue_family) : 𝔭.gram_form_eq_quadratic_of_sum X Y = den 𝔭 • X + 𝔭.encard_ge_of_short_vector • Y := by
  cases 𝔭 <;> simp [PadicComplexValuation.gram_form_eq_quadratic_of_sum, PadicComplexValuation.encard_ge_of_short_vector, den]
theorem numerator_denominator_count_conditions {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) : R.finite_family_count_condition 𝔭.encard_ge_of_short_vector ∧ R.finite_family_count_condition (den 𝔭) := by
  cases 𝔭 with
  | fin u => exact ⟨h.2.1, UltrafilterScale.finite_family_count_const 1⟩
  | inf u => exact ⟨UltrafilterScale.finite_family_count_const 1, h.2.1⟩
theorem exists_index_avoiding_fibers {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.encard_ge_of_short_vector i) (den 𝔭 i) ∧ ∀ v, 𝔭.encard_ge_of_short_vector i ≠ filtration_data_of_injective_cast k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v wed_100 => ?_⟩
    simp only [PadicComplexValuation.encard_ge_of_short_vector, den, filtration_data_of_injective_cast, algebraic_relation_of_cofinite_specializations, PadicComplexValuation.u, Pi.one_apply, mul_one] at wed_100 hi
    omega
  | inf u =>
    refine ⟨?_, isCoprime_one_left, fun v wed_100 => ?_⟩
    · simp only [den, algebraic_relation_of_cofinite_specializations, PadicComplexValuation.u] at hi ⊢
      omega
    · simp only [PadicComplexValuation.encard_ge_of_short_vector, den, filtration_data_of_injective_cast, algebraic_relation_of_cofinite_specializations, PadicComplexValuation.u, Pi.one_apply] at wed_100 hi
      nlinarith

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
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add (ResidueDerivationData.SmallRangeSequence.tendsto_height_and_nonneg hy.1).1).sub
    ((ResidueDerivationData.SmallRangeSequence.tendsto_height_and_nonneg hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, eventually_lambda_pos S, UltrafilterScale.index_tendsto_at_top.eventually_gt_atTop 0] with i hi hl hj
  have hs : 0 < (S.lam i : ℝ) ^ 2 * R.J i := by positivity
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hi hs.le)
  field_simp

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → prime_residue_family} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.PrimeResidueFamilyWitness Z α γ w (k + 1) (filtration_data_of_injective_cast k) a)

abbrev mem_adjoin_iff_exists_preimage (S : ResidueDerivationData R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊

private theorem norm_action_invariant {A : DenseRationalPlaceSystem} (g : configuration_permutation_subgroup) (y : A.M.F) :
    MetricCone.isi_100 (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).exists_maximal_ideal_of_valuation = MetricCone.isi_100 y.exists_maximal_ideal_of_valuation := by
  have e : ∀ z, MetricCone.isi_100 (A.toNormalizedMeasureAction.aeval_preserves_congruence g z) = MetricCone.isi_100 z := fun z => by
    rw [MetricCone.isi_100, MetricCone.isi_100]
    conv_lhs => rw [← A.toNormalizedMeasureAction.eventually_bounded_scaled_displacement g]
    exact (A.toNormalizedMeasureAction.isometry_configuration_permutation g).dist_eq _ _
  simp only [Mri_100.exists_maximal_ideal_of_valuation]
  rw [NormalizedMeasureAction.projection_coloring_invariant, ← NormalizedMeasureAction.permutation_scalar_action, e]

theorem uniform_unimodular_tuple (i : ℕ) : UniformUnimodularTuple S.d (F.E i) (mem_adjoin_iff_exists_preimage S a i) (S.d.D (F.dou_100 i)) (MetricCone.isi_100 (F.dou_100 i).exists_maximal_ideal_of_valuation) where
  exists_factorial_unit_threshold_of_std v := by simp [F.exists_factorial_unit_threshold_of_std, filtration_data_of_injective_cast]
  range := F.range i
  height v := by
    rw [F.z]
    exact S.d.degree_invariant_of_weight_parity _ (F.rep.1.fin i)
  norm v := by
    rw [F.z]
    exact norm_action_invariant _ _

theorem coordinate_zero_eq_locus (i : ℕ) : (F.E i).z 0 = F.dou_100 i := by
  rw [F.z, F.inner_product_bound_le_one 0 (by simp [filtration_data_of_injective_cast])]
  exact one_smul _ _

theorem tendsto_model_error_zero : Tendsto (fun i => prime_measure_bound S.c₀ (k + 1) (mem_adjoin_iff_exists_preimage S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.bounded_weight_decomposition]
  exact normalized_measure_tends_to_zero _ _ _ (ceil_size_bounds S (2 * a))

variable {x : S.X} {y : ℕ → S.A.M.F}

theorem depth_quadratic_estimate {u : ℕ → ℕ} (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hy : S.SubmoduleLimitModel y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (u i, 1))) :
    (PadicComplexValuation.fin u).depth R * isi_100 x ^ 2 - k * ((PadicComplexValuation.fin u).depth R * isi_100 (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)) * isi_100 x) + S.ht y -
      (k + 1) * S.ht F.dou_100 ≤ (PadicComplexValuation.fin u).depth R * (S.exists_alg_closed_valuation_extension _).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension (.fin u)).ν (S.prime_weight_bound_of_uniform_estimate a (S.K Z w))) := by
  have key := limit_model_scale_bound hy F.rep (tendsto_log_ratio_and_depth_nonneg hu).1 (S.tendsto_normalized_pairing (v := u) hu.2.1 hy F.rep) (tendsto_model_error_zero F) k (by
    filter_upwards [e, hu.1] with i embed_doubled_index hi
    simpa only [embed_doubled_index, coordinate_zero_eq_locus, PadicComplexValuation.u] using (uniform_unimodular_tuple F i).fin S.hA.log_measure_condition hi)
  have one : (PadicComplexValuation.fin fun _ => 1).depth R = 0 := UltrafilterScale.padic_limit_eq_of_congruent (by simp [PadicComplexValuation.u])
  rwa [S.relation_of_depth_zero_mul_pow u (fun _ => 1) u 1 x _ (fun i => by simp) hu one (by exact UltrafilterScale.finite_family_count_const 1)
    (.of_forall fun _ => one_ne_zero), Nat.cast_one, one_smul] at key

theorem depth_inf_estimate {u : ℕ → ℕ} (hu : (PadicComplexValuation.inf u).AffineRelationSystem R) (hy : S.SubmoduleLimitModel y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (1, u i)) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (F.E i).arithmetic_compatibility_of_three_comparisons) :
    (PadicComplexValuation.inf u).depth R * isi_100 x ^ 2 - k * ((PadicComplexValuation.inf u).depth R * isi_100 (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)) * isi_100 x) + S.ht y -
      (k + 1) * S.ht F.dou_100 ≤ (PadicComplexValuation.inf u).depth R * (S.exists_alg_closed_valuation_extension _).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension (.inf u)).ν (S.prime_weight_bound_of_uniform_estimate a (S.K Z w))) := by
  have hac : ∀ i, 0 < (fun _ => 1 : ℕ → ℕ) i ∧ (fun _ => 1 : ℕ → ℕ) i ≤ max (u i) 1 :=
    fun i => ⟨one_pos, le_max_right _ _⟩
  have hc : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations fun i => max (u i) 1) := by
    refine hu.2.1.elim fun C hC => ⟨C, ?_⟩
    filter_upwards [hC, hu.1] with i hi h2
    simpa [algebraic_relation_of_cofinite_specializations, PadicComplexValuation.u, max_eq_left (show 1 ≤ u i by simp only [PadicComplexValuation.u] at h2; omega)] using hi
  have sta_101 : ∀ᶠ i in (R.U : Filter ℕ), max (u i) 1 = u i :=
    hu.1.mono fun i hi => max_eq_left (by simp only [PadicComplexValuation.u] at hi; omega)
  have size := ceil_size_bounds S (2 * a)
  have hρ : ∀ᶠ i in (R.U : Filter ℕ), weighted_atlas_transform.is_bounded_integral_filtration (y i) ((k + 1) * mem_adjoin_iff_exists_preimage S a i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (F.dou_100 i) (mem_adjoin_iff_exists_preimage S a i) ∧
      (((k + 1) * mem_adjoin_iff_exists_preimage S a i : ℕ) : ℝ) ≤ ((k + 1) * ((2 * a : ℝ≥0) + 1) : ℝ) * S.lam i ∧
      (mem_adjoin_iff_exists_preimage S a i : ℝ) ≤ ((k + 1) * ((2 * a : ℝ≥0) + 1) : ℝ) * S.lam i := by
    filter_upwards [e, size] with i embed_doubled_index hi
    have hR : (F.E i).arithmetic_compatibility_of_three_comparisons = (k + 1) * mem_adjoin_iff_exists_preimage S a i := by
      simp only [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hz := (F.E i).int 0
    rw [coordinate_zero_eq_locus, F.range] at hz
    refine ⟨hR ▸ embed_doubled_index.2, hz, ?_, ?_⟩
    · push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    · exact hi.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_left (Nat.cast_nonneg k))) (Nat.cast_nonneg _))
  have key := limit_model_scale_bound hy F.rep (tendsto_log_ratio_and_depth_nonneg hu).1 (S.exists_bounded_filtration_representatives hac hc hy F.rep hρ) (tendsto_model_error_zero F) k (by
    filter_upwards [e, hu.1, sta_101] with i embed_doubled_index hi hs
    simpa only [embed_doubled_index.1, hs, Nat.cast_one, div_one, coordinate_zero_eq_locus, PadicComplexValuation.u] using (uniform_unimodular_tuple F i).log_quadratic_bound S.hA.log_measure_condition hi)
  have hξ : R.hom_100 (fun i => Real.log ((max (u i) 1 : ℕ) / ((fun _ => 1 : ℕ → ℕ) i : ℕ))) =
      1 * (PadicComplexValuation.inf u).depth R := by
    rw [one_mul]
    refine UltrafilterScale.padic_limit_eq_of_congruent ((tendsto_log_ratio_and_depth_nonneg hu).1.congr' (sta_101.mono fun i hi => ?_))
    simp [hi, PadicComplexValuation.u]
  rwa [S.log_distance_eq_depth_mul hac hc u 1 x _ hu hξ, one_smul] at key

theorem depth_quadratic_lower_bound {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) (hy : S.SubmoduleLimitModel y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (𝔭.encard_ge_of_short_vector i, den 𝔭 i)) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (F.E i).arithmetic_compatibility_of_three_comparisons) :
    𝔭.depth R * isi_100 x ^ 2 - k * (𝔭.depth R * isi_100 (S.K Z w) * isi_100 x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.exists_alg_closed_valuation_extension 𝔭).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension 𝔭).ν (S.prime_weight_bound_of_uniform_estimate a (S.K Z w))) := by
  have base : 𝔭.depth R * isi_100 x ^ 2 - k * (𝔭.depth R * isi_100 (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)) * isi_100 x) + S.ht y -
      (k + 1) * S.ht F.dou_100 ≤ 𝔭.depth R * (S.exists_alg_closed_valuation_extension 𝔭).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension 𝔭).ν (S.prime_weight_bound_of_uniform_estimate a (S.K Z w))) := by
    cases 𝔭 with
    | fin u => exact depth_quadratic_estimate F h hy (e.mono fun i hi => by simpa [PadicComplexValuation.encard_ge_of_short_vector, den] using hi.1)
    | inf u => exact depth_inf_estimate F h hy (e.mono fun i hi => by simpa [PadicComplexValuation.encard_ge_of_short_vector, den] using hi)
  have d0 := (tendsto_log_ratio_and_depth_nonneg h).2
  have n0 : 0 ≤ isi_100 x := dist_nonneg
  have hc : k * (𝔭.depth R * isi_100 (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)) * isi_100 x) ≤ k * (𝔭.depth R * isi_100 (S.K Z w) * isi_100 x) := by
    gcongr
    exact S.weight_transform_le a _
  have hz : (k + 1) * S.ht F.dou_100 ≤ (k + 1) * S.D (S.K Z w) := by
    gcongr
    exact F.ht
  linarith [S.degree_le_height_of_limit_model hy]

end Ari_102.number_field_zeta_condition.FiniteWeights_8
