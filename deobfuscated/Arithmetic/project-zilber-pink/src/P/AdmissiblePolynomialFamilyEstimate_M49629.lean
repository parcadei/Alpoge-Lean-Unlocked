module

public import P.PairedIntegralsEqDiagonal_M43883

public import P.ChartActionReindex_M78526

import P.UniformCriterionIffCongruent_M12953

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
export _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6 (reindexed_chart_zero_off_range)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (chart_action_reindex smul_eq_move_of_eventual_residue_model filtration_pair_of_configuration residue_action_of_fin_perm chart_condition_reindex reindex_chart_apply)
export _root_.Ari_102.PrimeLocalAnalysis (rescale_invariant_form)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6

open MetricCone

variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all : ℕ ↪ ℕ := Function.Embedding.refl ℕ

def exists_polynomial_lift_with_support (g : residue_linear_subgroup p) : residue_coordinate_space := lie_representation_of_adjoint_generation p all g

theorem residue_reindex_action (g : residue_linear_subgroup p) (d : finite_coordinate_space p) : prime_power_lift_condition_reindex (exists_polynomial_lift_with_support g) (gram_form_eq_quadratic_of_sum p all d) = gram_form_eq_quadratic_of_sum p all (g.1 d) :=
  residue_coordinate_equivariance all hp.out.two_le g d

theorem mem_initial_span_of_compatible {d : finite_coordinate_space p} (h : lattice_atlas_compatible p i d) : d ∈ Submodule.span (ZMod p)
    (e p '' Set.Iio i) := by
  rw [← Finsupp.sum_single d]
  refine Submodule.sum_mem _ fun l hl => ?_
  rw [← mul_one (d l), ← smul_eq_mul, ← Finsupp.smul_single]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, Finset.mem_range.1 (h hl), rfl⟩)

theorem generated_function_algebra_of_residue_subgroup {g : residue_linear_subgroup p} (hg : finitary_linear_group.GeneratedFunctionAlgebra (R := ZMod p) g i) {d : finite_coordinate_space p}
    (h : lattice_atlas_compatible p i d) : lattice_atlas_compatible p i (g.1 d) := by
  exact PrimeMeasureEstimates_1.lattice_compatible_of_group_action hg h

structure FinitePrefixPermutation (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m

theorem FinitePrefixPermutation.nonempty_blowup_comparison (i : ℕ) (u u' : ℕ ↪ ℕ) : Nonempty (FinitePrefixPermutation i u u') := by
  induction i with
  | zero => exact ⟨⟨1, Eventually.of_forall fun _ => rfl, fun m hm => absurd hm
      (Nat.not_lt_zero m)⟩⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨⟨Equiv.swap (c.σ (u i)) (u' i) * c.σ, ?_, fun m hm => ?_⟩⟩
    · filter_upwards [c.fin, eventually_gt_atTop (c.σ (u i)), eventually_gt_atTop (u' i)]
        with n hn h₁ h₂
      rw [Equiv.Perm.mul_apply, hn, Equiv.swap_apply_of_ne_of_ne h₁.ne' h₂.ne']
    rw [Equiv.Perm.mul_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · rw [c.eq m hm]
      refine Equiv.swap_apply_of_ne_of_ne (fun he => hm.ne ?_) (fun he => hm.ne (u'.injective he))
      rw [← c.eq m hm] at he
      exact u.injective (c.σ.injective he)
    · exact Equiv.swap_apply_left _ _

def FinitePrefixPermutation.admissible_polynomial_family_estimate (c : FinitePrefixPermutation i u u') (p : ℕ) [Fact p.Prime] : residue_linear_subgroup p := residue_action_of_fin_perm c.σ c.fin

private theorem FinitePrefixPermutation.coordinate_map_eq_map_domain (c : FinitePrefixPermutation i u u') (v : finite_coordinate_space p) :
    (c.admissible_polynomial_family_estimate p).1 v = Finsupp.mapDomain c.σ v := by
  simp [FinitePrefixPermutation.admissible_polynomial_family_estimate, residue_action_of_fin_perm, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]

theorem FinitePrefixPermutation.prefix_permutation_apply (c : FinitePrefixPermutation i u u') (n : ℕ) : (c.admissible_polynomial_family_estimate p).1 (e p n) = e p (c.σ n) := by
  rw [c.coordinate_map_eq_map_domain]
  exact Finsupp.mapDomain_single

theorem FinitePrefixPermutation.rescale_form_equivariant (c : FinitePrefixPermutation i u u') {d : finite_coordinate_space p} (h : lattice_atlas_compatible p i d) : (c.admissible_polynomial_family_estimate p).1
    (rescale_invariant_form u d) = rescale_invariant_form u' d := by
  rw [c.coordinate_map_eq_map_domain]
  simp only [rescale_invariant_form, Finsupp.lmapDomain_apply]
  rw [← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_congr fun m hm => c.eq m (Finset.mem_range.1 (h hm))

private theorem chart_reindex_basis (v : ℕ ↪ ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) (m : ℕ) : chart_condition_reindex v φ (e p (v m)) = φ (e p m) := by
  simpa [rescale_invariant_form, e] using reindex_chart_apply v φ (e p m)

theorem reindexed_chart_vanishes_off_initial_image {φ : CommonFormallyEtaleHypersurfaceChart p} (h : ∀ l, i ≤ l → φ (e p l) = 0) {n : ℕ}
    (hn : ∀ m < i, u m ≠ n) :
    chart_condition_reindex u φ (e p n) = 0 := by
  by_cases hr : ∃ m, u m = n
  · obtain ⟨m, rfl⟩ := hr
    rw [chart_reindex_basis]; exact h m (not_lt.1 fun hm => hn m hm rfl)
  · exact reindexed_chart_zero_off_range φ hr

theorem FinitePrefixPermutation.chart_reindex_equivariant (c : FinitePrefixPermutation i u u') {φ : CommonFormallyEtaleHypersurfaceChart p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    chart_action_reindex (c.admissible_polynomial_family_estimate p) (chart_condition_reindex u φ) = chart_condition_reindex u' φ := by
  refine Finsupp.basisSingleOne.ext fun n => ?_
  simp only [Finsupp.coe_basisSingleOne, chart_action_reindex, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply]
  have hs : (c.admissible_polynomial_family_estimate p).1.symm (Finsupp.single n 1) = e p (c.σ.symm n) := by
    rw [LinearEquiv.symm_apply_eq, c.prefix_permutation_apply, Equiv.apply_symm_apply]; rfl
  rw [hs]
  show chart_condition_reindex u φ (e p (c.σ.symm n)) = chart_condition_reindex u' φ (e p n)
  by_cases hr : ∃ m < i, u' m = n
  · obtain ⟨m, hm, rfl⟩ := hr
    rw [← c.eq m hm, Equiv.symm_apply_apply, chart_reindex_basis, c.eq m hm, chart_reindex_basis]
  · push Not at hr
    rw [reindexed_chart_vanishes_off_initial_image h fun m hm he => hr m hm (by rw [← c.eq m hm, he, Equiv.apply_symm_apply]),
      reindexed_chart_vanishes_off_initial_image h hr]

omit hp in
theorem factorial_exp_bound_comp_injective : Function.Injective (sum_sq_norm_inner_matrix_mul_vec_eq p) := by
  intro a b hab
  simpa [sum_sq_norm_inner_matrix_mul_vec_eq] using congrArg Prod.snd hab

theorem invariant_pair_approximation_image (S : Finset ℕ) (ω ω' : characteristic_locus) :
    exists_integral_tuple_of_valuation_bound (S.image (sum_sq_norm_inner_matrix_mul_vec_eq p)) ω ω' ↔ ∀ l ∈ S, exists_geometric_bound_of_generators p l ω = exists_geometric_bound_of_generators p l ω' := by
  rw [coefficient_order_condition.invariant_pair_approximation_iff, Finset.forall_mem_image]
  exact forall₂_congr fun l _ => PrimeMeasureEstimates_1.coordinate_eq_iff.symm

private theorem FinitePrefixPermutation.prefix_permutation_generator (c : FinitePrefixPermutation i u u') (l : ℕ) (ω : characteristic_locus) :
    exists_geometric_bound_of_generators p l ((exists_polynomial_lift_with_support (c.admissible_polynomial_family_estimate p)).1.symm ω) = exists_geometric_bound_of_generators p (c.σ l) ω := by
  have hf := congrFun (residue_reindex_action (c.admissible_polynomial_family_estimate p) (e p l)) ω
  rw [c.prefix_permutation_apply] at hf
  simpa [prime_power_lift_condition_reindex, e, gram_single_eq] using hf

theorem FinitePrefixPermutation.move_prefix_image (c : FinitePrefixPermutation i u u') (S : Finset ℕ) :
    (exists_integral_tuple_of_valuation_bound (S.image (sum_sq_norm_inner_matrix_mul_vec_eq p))).move (exists_polynomial_lift_with_support (c.admissible_polynomial_family_estimate p)).1 = exists_integral_tuple_of_valuation_bound ((S.image c.σ).image (sum_sq_norm_inner_matrix_mul_vec_eq p)) := by
  ext ω ω'
  rw [coefficient_order_condition.move_iff_1, invariant_pair_approximation_image, invariant_pair_approximation_image, Finset.forall_mem_image]
  simp only [c.prefix_permutation_generator (p := p)]

theorem FinitePrefixPermutation.unimodular_lift_house_bound (c : FinitePrefixPermutation i u u') (S : Finset ℕ) :
    (exists_common_exceptional_integer (S.image (sum_sq_norm_inner_matrix_mul_vec_eq p))).move (exists_polynomial_lift_with_support (c.admissible_polynomial_family_estimate p)).1 = exists_common_exceptional_integer ((S.image c.σ).image (sum_sq_norm_inner_matrix_mul_vec_eq p)) := by
  obtain ⟨N, hN⟩ := (finitary_linear_group.eventually_finitary_condition (c.admissible_polynomial_family_estimate p)).exists
  have hT : ∀ (ω : characteristic_locus) n, (∀ l ∈ Finset.range N, sum_sq_norm_inner_matrix_mul_vec_eq p l ≠ n) → (exists_polynomial_lift_with_support (c.admissible_polynomial_family_estimate p)).1.symm ω n = ω n :=
    fun ω n hn => by
      have hx := coefficient_order_condition.uniform_criterion_iff_congruent.1 ((renaming_of_generated_algebra all hp.out.two_le hN).1 ((exists_polynomial_lift_with_support (c.admissible_polynomial_family_estimate p)).1.symm ω)) n
        (by simp only [prime_measure_indices, Finset.mem_image, not_exists, not_and]; exact fun l hl => hn l hl)
      simpa [exists_polynomial_lift_with_support] using hx.symm
  ext ω ω'
  rw [coefficient_order_condition.move_iff_1, coefficient_order_condition.uniform_criterion_iff_congruent, coefficient_order_condition.uniform_criterion_iff_congruent]
  constructor <;> intro hw n hn <;> by_cases hr : ∃ l, sum_sq_norm_inner_matrix_mul_vec_eq p l = n
  · obtain ⟨l, rfl⟩ := hr
    have e₁ := c.prefix_permutation_generator (p := p) (c.σ.symm l) ω
    have e₂ := c.prefix_permutation_generator (p := p) (c.σ.symm l) ω'
    rw [Equiv.apply_symm_apply] at e₁ e₂
    rw [← PrimeMeasureEstimates_1.coordinate_eq_iff, ← e₁, ← e₂, PrimeMeasureEstimates_1.coordinate_eq_iff]
    refine hw _ fun hm => hn (Finset.mem_image.2
        ⟨l, Finset.mem_image.2 ⟨_, ?_, Equiv.apply_symm_apply _ _⟩, rfl⟩)
    obtain ⟨y, hy, h_loc_11337⟩ := Finset.mem_image.1 hm
    rwa [← factorial_exp_bound_comp_injective h_loc_11337]
  · push Not at hr
    rw [← hT ω n fun l _ => hr l, ← hT ω' n fun l _ => hr l]
    exact hw n (by simp [hr])
  · obtain ⟨l, rfl⟩ := hr
    rw [← PrimeMeasureEstimates_1.coordinate_eq_iff, c.prefix_permutation_generator (p := p), c.prefix_permutation_generator (p := p), PrimeMeasureEstimates_1.coordinate_eq_iff]
    refine hw _ fun hm => hn ?_
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hm
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [c.σ.injective (factorial_exp_bound_comp_injective hxe)] at hy
    exact Finset.mem_image.2 ⟨l, hy, rfl⟩
  · push Not at hr
    rw [hT ω n fun l _ => hr l, hT ω' n fun l _ => hr l]
    exact hw n (by simp [hr])

theorem FinitePrefixPermutation.move (c : FinitePrefixPermutation i u u') : (exists_integral_tuple_of_valuation_bound (prime_measure_indices p u i)).move (exists_polynomial_lift_with_support (c.admissible_polynomial_family_estimate p)).1 = exists_integral_tuple_of_valuation_bound
    (prime_measure_indices p u' i) ∧
    (exists_common_exceptional_integer (prime_measure_indices p u i)).move (exists_polynomial_lift_with_support (c.admissible_polynomial_family_estimate p)).1 = exists_common_exceptional_integer (prime_measure_indices p u' i) := by
  have hn : ∀ v : ℕ ↪ ℕ, prime_measure_indices p v i = ((Finset.range i).image v).image (sum_sq_norm_inner_matrix_mul_vec_eq p) := fun v => by
    rw [Finset.image_image]; rfl
  have hσ : ((Finset.range i).image u).image c.σ = (Finset.range i).image u' := by
    rw [Finset.image_image]
    exact Finset.image_congr fun m hm => c.eq m (Finset.mem_range.1 (Finset.mem_coe.1 hm))
  rw [hn u, hn u', ← hσ]
  exact ⟨c.move_prefix_image (p := p) _, c.unimodular_lift_house_bound (p := p) _⟩

omit hp in
theorem disjoint_of_disjoint_embedding_ranges (h : Disjoint (Set.range u) (Set.range u')) : Disjoint (prime_measure_indices p u i)
    (prime_measure_indices p u' i) := by
  rw [Finset.disjoint_left]
  intro n hn hn'
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨m', -, he⟩ := Finset.mem_image.1 hn'
  exact Set.disjoint_left.1 h ⟨m, rfl⟩ ⟨m', factorial_exp_bound_comp_injective he⟩

theorem uniformization_slice (ι : ℕ ↪ ℕ) {d : finite_coordinate_space p} (hd : d ≠ 0) : siegel_uniformization_1 (gram_form_eq_quadratic_of_sum p ι d) := by
  exact PrimeMeasureEstimates_1.uniformization_slice hd

theorem depends_on_prime_measure_indices (ι : ℕ ↪ ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) : DependsOn (chart_kernel_coordinates ι i φ)
    (prime_measure_indices p ι i : Set prime_measure_index) := by
  intro ω ω' hw
  funext d
  show gram_form_eq_quadratic_of_sum p ι d.1 ω = gram_form_eq_quadratic_of_sum p ι d.1 ω'
  refine PrimeMeasureEstimates_1.gram_form_eq_of_agree fun l hl => ?_
  rw [PrimeMeasureEstimates_1.coordinate_eq_iff]
  exact hw _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, d.2.1 hl, rfl⟩))

private theorem exceptional_inf_eq_bot (I : Finset prime_measure_index) : exists_integral_tuple_of_valuation_bound I ⊓ exists_common_exceptional_integer I = ⊥ := by
  refine eq_bot_iff.2 fun ω ω' hw => ?_
  rw [Setoid.inf_iff_and, coefficient_order_condition.invariant_pair_approximation_iff, coefficient_order_condition.uniform_criterion_iff_congruent] at hw
  funext n
  by_cases hn : n ∈ I
  exacts [hw.1 n hn, hw.2 n hn]

private theorem inf_sup_reconstruction {Y : RelationTerm prime_measure_index} {I : Finset prime_measure_index}
    (hY : RelationTerm.power_series_evaluation_condition Y I) : Y ⊓ exists_common_exceptional_integer I ⊔ exists_integral_tuple_of_valuation_bound I = Y := by
  classical
  refine le_antisymm (sup_le inf_le_left hY) fun ω ω' hw => ?_
  let h_loc_16306 : local_residue_space prime_measure_index := fun n => if n ∈ I then ω' n else ω n
  have h₁ : exists_integral_tuple_of_valuation_bound I h_loc_16306 ω' := coefficient_order_condition.invariant_pair_approximation_iff.2 fun n hn => by simp [h_loc_16306, hn]
  have h₃ : (Y ⊓ exists_common_exceptional_integer I) ω h_loc_16306 := Setoid.inf_iff_and.2
    ⟨Y.iseqv.trans hw (Y.iseqv.symm (hY h₁)), coefficient_order_condition.uniform_criterion_iff_congruent.2 fun n hn => by simp [h_loc_16306, hn]⟩
  exact (Y ⊓ exists_common_exceptional_integer I ⊔ exists_integral_tuple_of_valuation_bound I).iseqv.trans (le_sup_left (b := exists_integral_tuple_of_valuation_bound I) h₃)
      (le_sup_right (a := Y ⊓ exists_common_exceptional_integer I) h₁)

private theorem lift_one_finite_family {Y : RelationTerm prime_measure_index} {I : Finset prime_measure_index} (hY : RelationTerm.power_series_evaluation_condition Y I) :
    configuration_space.lift ((1 : NNReal) : ℝ) I (configuration_space.finite_family_element Y I) = configuration_space.F Y := by
  funext t
  simp only [configuration_space.lift, configuration_space.relative_differential_annulus_bound, configuration_space.finite_family_element, configuration_space.F, NNReal.coe_one]
  rcases le_or_gt t 0 with h₀ | h₀
  · simp only [h₀, (by linarith : t - 1 ≤ -1), ↓reduceIte, bot_sup_eq, exceptional_inf_eq_bot]
  rcases le_or_gt t 1 with h₁ | h₁
  · simp only [not_le.2 h₀, h₁, not_le.2 (by linarith : -1 < t - 1), (by linarith : t - 1 ≤ 0),
      ↓reduceIte, inf_sup_reconstruction hY]
  · simp only [not_le.2 h₀, not_le.2 h₁, not_le.2 (by linarith : -1 < t - 1),
      not_le.2 (by linarith : 0 < t - 1), ↓reduceIte, top_sup_eq]

theorem finite_family_decomposition {K : Type} [Field K] {W : NormalizedMeasureAction K} {Y : RelationTerm prime_measure_index} {I : Finset prime_measure_index} (h : Y.power_series_evaluation_condition I) :
    W.F (.finite_family_element Y I) = W.F (.F Y) ⊞₂ finite_coordinate_element W I := by
  have hx := configuration_space.finite_filtration_of_relation h
  have hl := W.lift 1 I _ hx
  rw [lift_one_finite_family h, one_smul] at hl
  have hk : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition W (fin_110 I)) (finite_coordinate_element W I) (W.F (configuration_space.finite_family_element Y I)) := fun a =>
    filtration_pair_of_configuration (Fin_101.mem_divisor_data_of_generated (int_102.GeneratedSublattice.gen ⟨_, a, ⟨I, hx⟩, hx, rfl⟩))
  rw [hl, MetricCone.binary_sum_comm (W.F (configuration_space.F (exists_integral_tuple_of_valuation_bound I)))]
  exact ((finite_coordinate_compatible_pair I).double_translate_eq_self hk).symm

variable {W : prime_measure_space_2 p} (D : CommonMeasureFamily W)

theorem valuation_matrix_projection_eq {d : finite_coordinate_space p} (hd : d ≠ 0) : (D.B all).F 1 d = witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p all d) := by
  rw [D.link all 1 d PrimeMeasureEstimates_1.measurable_bounded_one hd, D.one _ (PrimeMeasureEstimates_1.uniformization_slice hd)]

theorem smul_frame_apply (g : residue_linear_subgroup p) {d : finite_coordinate_space p} (hd : d ≠ 0) : exists_polynomial_lift_with_support g • (D.B all).F 1 d =
    (D.B all).F 1 (g.1 d) := by
  have hgd : g.1 d ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hd
  rw [valuation_matrix_projection_eq D hd, valuation_matrix_projection_eq D hgd, smul_local_observable _ (PrimeMeasureEstimates_1.gram_form_local d), residue_reindex_action]

private theorem generated_function_algebra_residue {g : residue_linear_subgroup p} (hg : finitary_linear_group.GeneratedFunctionAlgebra (R := ZMod p) g i) {d : finite_coordinate_space p} (hd : lattice_atlas_compatible p i d) :
    lattice_atlas_compatible p i (g.1.symm d) := by
  let M := Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range i) : Set ℕ)
  have hM : ∀ v : finite_coordinate_space p, v ∈ M ↔ lattice_atlas_compatible p i v := fun v => by
      rw [Finsupp.mem_supported, Finset.coe_subset]; rfl
  have : Module.Finite (ZMod p) M := Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  let f : M →ₗ[ZMod p] M := g.1.toLinearMap.restrict fun v wed_100 => (hM _).2 (generated_function_algebra_of_residue_subgroup hg ((hM v).1 wed_100))
  obtain ⟨⟨w, hw⟩, hfw⟩ := (LinearMap.injective_iff_surjective.1 fun a b hab =>
    Subtype.ext (g.1.injective (congrArg Subtype.val hab)) : Function.Surjective f) ⟨d, (hM d).2 hd⟩
  rw [← show g.1 w = d from congrArg Subtype.val hfw, LinearEquiv.symm_apply_apply]
  exact (hM w).1 hw

theorem smul_chart_apply (g : residue_linear_subgroup p) {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) :
    exists_polynomial_lift_with_support g • (D.B all).H 1 φ = (D.B all).H 1 (chart_action_reindex g φ) := by
  obtain ⟨i, hi⟩ := eventually_atTop.1 (hφ.2.and (finitary_linear_group.eventually_finitary_condition g))
  have hg : finitary_linear_group.GeneratedFunctionAlgebra g i := (hi i le_rfl).2
  have h_loc_2392 : ∀ l, i ≤ l → φ (e p l) = 0 := fun l hl => (hi l hl).1
  have h_loc_9882 : ∀ v, chart_action_reindex g φ v = φ (g.1.symm v) := fun _ => rfl
  have h_le_8617 : ∀ l, i ≤ l → chart_action_reindex g φ (e p l) = 0 := fun l hl => by
    have he : g.1.symm (e p l) = e p l := by rw [LinearEquiv.symm_apply_eq]; exact (hg.1 l hl).symm
    rw [h_loc_9882, he]; exact h_loc_2392 l hl
  have complex_function_pairing : ∀ (ω : characteristic_locus) (d : finite_coordinate_space p), gram_form_eq_quadratic_of_sum p all d ((exists_polynomial_lift_with_support g).1.symm ω) = gram_form_eq_quadratic_of_sum p all (g.1 d) ω :=
    fun ω d => congrFun (residue_reindex_action g d) ω
  rw [D.finite_support_test all φ i h_loc_2392 hφ.1, D.finite_support_test all (chart_action_reindex g φ) i h_le_8617 (hφ.chart_action_reindex g).1, smul_box_add,
    PrimeMeasureEstimates_1.renaming_fixes_coordinate_element (g := exists_polynomial_lift_with_support g) (renaming_of_generated_algebra all hp.out.two_le hg), smul_local_observable _
        ⟨_, depends_on_prime_measure_indices all φ⟩]
  congr 1
  refine valuation_matrix_eq_of_same_fibers (fun ω ω' hw => ?_) (fun ω ω' hw => ?_) <;> funext d
  · have hd : lattice_atlas_compatible p i (g.1 d) ∧ chart_action_reindex g φ (g.1 d) = 0 :=
      ⟨generated_function_algebra_of_residue_subgroup hg d.2.1, by rw [h_loc_9882, LinearEquiv.symm_apply_apply]; exact d.2.2⟩
    show gram_form_eq_quadratic_of_sum p _ d.1 _ = gram_form_eq_quadratic_of_sum p _ d.1 _
    rw [complex_function_pairing, complex_function_pairing]
    exact congrFun hw ⟨_, hd⟩
  · have hd : lattice_atlas_compatible p i (g.1.symm d) ∧ φ (g.1.symm d) = 0 :=
      ⟨generated_function_algebra_residue hg d.2.1, by rw [← h_loc_9882]; exact d.2.2⟩
    have hw' := congrFun hw ⟨_, hd⟩
    simp only [prime_power_lift_condition_reindex, Function.comp_apply, chart_kernel_coordinates, complex_function_pairing, LinearEquiv.apply_symm_apply] at hw'
    exact hw'

structure PrefixEquivariantFamily (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  differential_height_data_of_coordinates_2 : ∃ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration (prime_measure_indices p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : FinitePrefixPermutation i u u'), exists_polynomial_lift_with_support (c.admissible_polynomial_family_estimate p) • y u = y u'

theorem PrefixEquivariantFamily.exists_filtration_preimage {y : (ℕ ↪ ℕ) → W.M.F} (h : PrefixEquivariantFamily i y) (u : ℕ ↪ ℕ) :
    ∃ x : configuration_space prime_measure_index, x.FiniteLeftContinuousFiltration (prime_measure_indices p u i) ∧ W.F x = y u := by
  obtain ⟨x, hx, hxy⟩ := h.differential_height_data_of_coordinates_2
  obtain ⟨c⟩ := FinitePrefixPermutation.nonempty_blowup_comparison i all u
  obtain ⟨hf, ho⟩ := c.move (p := p)
  refine ⟨configuration_space.move (exists_polynomial_lift_with_support (c.admissible_polynomial_family_estimate p)).1 x, hx.move hf ho, ?_⟩
  rw [← smul_eq_move_of_eventual_residue_model _ ⟨_, hx⟩, hxy, h.carry]

theorem eventually_prefix_equivariant_vector {d : finite_coordinate_space p} (hd : d ≠ 0) : ∀ᶠ i in atTop, PrefixEquivariantFamily i fun u => (D.B all).F 1
    (rescale_invariant_form u d) := by
  filter_upwards [eventually_gt_atTop (d.support.sup id)] with i hi
  have hdi : lattice_atlas_compatible p i d := fun l hl => Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hi)
  have height_linear_forms_le : ∀ u : ℕ ↪ ℕ, rescale_invariant_form u d ≠ 0 := fun u h0 =>
    hd (Finsupp.mapDomain_injective u.injective (h0.trans Finsupp.mapDomain_zero.symm))
  refine ⟨⟨configuration_space.F (Setoid.ker (gram_form_eq_quadratic_of_sum p all d)), configuration_space.filtration_of_evaluation_condition fun ω ω' hw => ?_, ?_⟩,
      fun u u' c => ?_⟩
  · exact PrimeMeasureEstimates_1.gram_form_eq_of_agree fun l hl =>
      PrimeMeasureEstimates_1.coordinate_eq_iff.2 (coefficient_order_condition.invariant_pair_approximation_iff.1 hw _ (Finset.mem_image.2 ⟨l, hdi hl, rfl⟩))
  · rw [show rescale_invariant_form all d = d from Finsupp.mapDomain_id, valuation_matrix_projection_eq D hd]; rfl
  · rw [smul_frame_apply D _ (height_linear_forms_le u), c.rescale_form_equivariant hdi]

theorem eventually_prefix_equivariant_covector {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) : ∀ᶠ i in atTop, PrefixEquivariantFamily i fun u =>
    (D.B all).H 1 (chart_condition_reindex u φ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop N] with i hi
  have h_loc_2392 : ∀ l, i ≤ l → φ (e p l) = 0 := fun l hl => hN l (hi.trans hl)
  have h_mem_1067 : RelationTerm.power_series_evaluation_condition (Setoid.ker (chart_kernel_coordinates all i φ)) (prime_measure_indices p all i) :=
    fun ω ω' hw => depends_on_prime_measure_indices all φ fun n hn => coefficient_order_condition.invariant_pair_approximation_iff.1 hw n hn
  have local_valuation_transfer_of_variable_family : chart_condition_reindex all φ = φ := Finsupp.basisSingleOne.ext fun n => by
    simp only [Finsupp.coe_basisSingleOne]; exact chart_reindex_basis all φ n
  refine ⟨⟨configuration_space.finite_family_element (Setoid.ker (chart_kernel_coordinates all i φ)) (prime_measure_indices p all i), configuration_space.finite_filtration_of_relation h_mem_1067, ?_⟩,
      fun u u' c => ?_⟩
  · rw [local_valuation_transfer_of_variable_family, D.finite_support_test all φ i h_loc_2392 hφ.1]
    exact finite_family_decomposition h_mem_1067
  · rw [smul_chart_apply D _ (hφ.chart_condition_reindex u), c.chart_reindex_equivariant h_loc_2392]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
