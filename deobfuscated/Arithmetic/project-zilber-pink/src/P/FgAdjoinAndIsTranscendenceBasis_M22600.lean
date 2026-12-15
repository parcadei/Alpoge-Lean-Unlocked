module
public import P.Cone_M80103
import P.ExistsExponentialCountingParameters_M52070
import P.EventuallyExistsAlgebraicModel_M21017

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101
open _root_.Ari_102
open PrimeLocalAnalysis OrthogonalIdempotentDecomposition_1

def ima_100 (p : ℕ) : Set ℝ := Set.Ioo 1 p
def InseparableResidueComparison (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := measurable_bounded_on_fundamental_interval p γ ∧ ∀ μ ∉ ima_100 p, γ μ = 0
def recursive_weight_bound (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
def nonnegative_profile (p : ℕ) : ℝ → ℝ≥0 := (ima_100 p).indicator 1
def pri_101 (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂rea_101 p
def prime_profile_value (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂rea_101 p
def summable_on_cone_of_polynomial_bound (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂rea_101 p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}
theorem InseparableResidueComparison.exists_bounded_local_ideal_expansion : InseparableResidueComparison p 0 := ⟨PrimeResidueMeasures.measurable_bounded_zero, fun _ _ => rfl⟩
theorem InseparableResidueComparison.add (h : InseparableResidueComparison p γ) (h' : InseparableResidueComparison p γ') : InseparableResidueComparison p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by simp [h.2 μ hμ, h'.2 μ hμ]⟩
theorem InseparableResidueComparison.smul (h : InseparableResidueComparison p γ) (c : ℝ≥0) : InseparableResidueComparison p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by simp [h.2 μ hμ]⟩
theorem InseparableResidueComparison.fg_adjoin_and_is_transcendence_basis (h : InseparableResidueComparison p γ) (h' : Measurable γ') : InseparableResidueComparison p (γ - γ') :=
  ⟨h.1.fg_adjoin_and_is_transcendence_basis h', fun μ hμ => by simp [h.2 μ hμ]⟩
theorem InseparableResidueComparison.pol_100 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, InseparableResidueComparison p (f i)) :
    InseparableResidueComparison p (∑ i ∈ s, f i) :=
  ⟨PrimeResidueMeasures.measurable_bounded_weighted_sum fun i hi => (h i hi).1, fun μ hμ => by
    rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i hi => (h i hi).2 μ hμ⟩
private theorem residue_comparison_indicator (h : measurable_bounded_on_fundamental_interval p γ) (hU : MeasurableSet U) (hU' : U ⊆ ima_100 p) :
    InseparableResidueComparison p (U.indicator γ) :=
  ⟨h.ind_100 hU, fun _ hμ => Set.indicator_of_notMem (fun h'' => hμ (hU' h'')) _⟩
theorem inseparable_residue_comparison : InseparableResidueComparison p (nonnegative_profile p) :=
  residue_comparison_indicator (U := ima_100 p) PrimeResidueMeasures.measurable_bounded_one measurableSet_Ioo le_rfl
theorem residue_comparison_of_window_subset (h : exists_group_factorization η l ⊆ ima_100 p) : InseparableResidueComparison p (window_indicator η l) :=
  residue_comparison_indicator (U := exists_group_factorization η l) PrimeResidueMeasures.measurable_bounded_one measurableSet_Ioo h
theorem residue_comparison_of_measurable_subset (hU : MeasurableSet U) (h : U ⊆ ima_100 p) : InseparableResidueComparison p (recursive_weight_bound U) := residue_comparison_indicator measurable_bounded_on_fundamental_interval.analytic_at_matrix_of hU h
theorem profile_distance_expansion (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') :
    summable_on_cone_of_polynomial_bound p γ γ' = pri_101 p γ γ + pri_101 p γ' γ' - 2 * pri_101 p γ γ' :=
  measurable_bounded_on_fundamental_interval.integral_sq_sub_eq OrthogonalIdempotentDecomposition_1.measure_compl_fundamental_interval h h'
theorem prime_profile_pairing_add_right_1 (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') {δ : ℝ → ℝ≥0} (hδ : measurable_bounded_on_fundamental_interval p δ) :
    pri_101 p δ (γ + γ') = pri_101 p δ γ + pri_101 p δ γ' := by
  simp only [pri_101, Pi.add_apply, NNReal.coe_add, mul_add]
  exact integral_add (by simpa using (hδ.mul h).integrable_comp_measurable OrthogonalIdempotentDecomposition_1.measure_compl_fundamental_interval)
    (by simpa using (hδ.mul h').integrable_comp_measurable OrthogonalIdempotentDecomposition_1.measure_compl_fundamental_interval)
omit [Fact p.Prime] in
private theorem integrable_sq_sub (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (rea_101 p) :=
  ((h.mem_lp_two_of_bounded_on_interval OrthogonalIdempotentDecomposition_1.measure_compl_fundamental_interval).sub (h'.mem_lp_two_of_bounded_on_interval OrthogonalIdempotentDecomposition_1.measure_compl_fundamental_interval)).integrable_sq
private theorem cone_estimate_triangle (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') {δ : ℝ → ℝ≥0} (hδ : measurable_bounded_on_fundamental_interval p δ) :
    summable_on_cone_of_polynomial_bound p γ γ' ≤ 2 * summable_on_cone_of_polynomial_bound p γ δ + 2 * summable_on_cone_of_polynomial_bound p δ γ' := by
  have ist_101 := (integrable_sq_sub h hδ).const_mul 2
  have ite_101 := (integrable_sq_sub hδ h').const_mul 2
  rw [summable_on_cone_of_polynomial_bound, summable_on_cone_of_polynomial_bound, summable_on_cone_of_polynomial_bound, ← integral_const_mul, ← integral_const_mul, ← integral_add ist_101 ite_101]
  refine integral_mono (integrable_sq_sub h h') (ist_101.add ite_101) fun μ => ?_
  dsimp only
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]
theorem exists_elimination_window_with_endpoints (hp : 7 ≤ p) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ p)
    (short : 5 * b < 6 * a) :
    ∃ η l, PrimeLocalAnalysis.HomogeneousEliminationData p η l ∧ lo η l = a ∧ specialize_at_vanishing_parameter η l = b := by
  have hs : 0 < 2 * a + b := by linarith
  have e1 : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by rw [lo]; field_simp; ring
  have e2 : specialize_at_vanishing_parameter (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by rw [specialize_at_vanishing_parameter]; field_simp; ring
  exact ⟨_, _, elimination_data_of_window_bounds hp (div_pos (by linarith) hs) ((div_lt_iff₀ hs).2 (by linarith))
    (by linarith) (by rw [e1, e2]; exact ⟨ha, hb⟩), e1, e2⟩
private theorem exists_indicator_approximation (h : InseparableResidueComparison p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ≥0, Continuous g ∧ measurable_bounded_on_fundamental_interval p g ∧ summable_on_cone_of_polynomial_bound p γ ((ima_100 p).indicator g) ≤ ε := by
  have hL := h.1.mem_lp_two_of_bounded_on_interval OrthogonalIdempotentDecomposition_1.measure_compl_fundamental_interval
  have hL2 : MemLp (fun μ => (γ μ : ℝ)) (ENNReal.ofReal 2) (rea_101 p) := by simpa using hL
  obtain ⟨f, hf, h_le_4646⟩ := hL2.exists_boundedContinuous_integral_rpow_sub_le two_pos hε
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hf
  have hf2 : MemLp f 2 (rea_101 p) := by simpa using h_le_4646
  refine ⟨fun μ => (f μ).toNNReal, continuous_real_toNNReal.comp f.continuous,
    ⟨(continuous_real_toNNReal.comp f.continuous).measurable, ‖f‖.toNNReal, ?_⟩,
    le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hL.sub hf2).integrable_sq
      (ae_of_all _ fun μ => ?_)) hf⟩
  · rintro _ ⟨μ, -, rfl⟩
    exact Real.toNNReal_le_toNNReal ((Real.le_norm_self _).trans (f.norm_coe_le_norm μ))
  · have h0 : (0 : ℝ) ≤ γ μ := (γ μ).2
    show ((γ μ : ℝ) - ((ima_100 p).indicator (fun μ => (f μ).toNNReal) μ : ℝ≥0)) ^ 2 ≤
      ((γ μ : ℝ) - f μ) ^ 2
    by_cases hμ : μ ∈ ima_100 p
    · rw [Set.indicator_of_mem hμ]
      rcases le_total 0 (f μ) with eq_zero_of_rat_mul_integral | eq_zero_of_rat_mul_integral
      · rw [Real.coe_toNNReal _ eq_zero_of_rat_mul_integral]
      · rw [Real.toNNReal_of_nonpos eq_zero_of_rat_mul_integral, NNReal.coe_zero]; nlinarith
    · rw [Set.indicator_of_notMem hμ, h.2 μ hμ, NNReal.coe_zero]; nlinarith [sq_nonneg (f μ)]
theorem exists_window_approximation (hp : 7 ≤ p) (h : InseparableResidueComparison p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0),
      (∀ i, PrimeLocalAnalysis.HomogeneousEliminationData p (η i) (l i) ∧ exists_group_factorization (η i) (l i) ⊆ ima_100 p) ∧
      summable_on_cone_of_polynomial_bound p γ (∑ i, c i • window_indicator (η i) (l i)) < ε := by
  obtain ⟨g, mem_bot_of_is_algebraic, hg, h_le_1456⟩ := exists_indicator_approximation h (ε := ε / 4) (by positivity)
  obtain ⟨η, Λ, -, hW, hsub, nonvanishing_on_closed_ball_of_frequently⟩ :=
    exists_cell_measure_of_steps hp isOpen_Ioo subset_rfl mem_bot_of_is_algebraic hg (ε := ε / 4) (by positivity)
  let e := Λ.equivFin.symm
  refine ⟨Λ.card, fun _ => η, fun i => e i, fun i => g (lo η (e i)),
    fun i => ⟨hW.par _ (e i).2, hsub _ (e i).2⟩, ?_⟩
  have hs : ∑ i, g (lo η (e i)) • window_indicator η (e i) = ∑ l ∈ Λ, g (lo η l) • window_indicator η l := by
    rw [← Finset.sum_coe_sort Λ]; exact Fintype.sum_equiv e _ _ fun _ => rfl
  have h_loc_19099 : summable_on_cone_of_polynomial_bound p ((ima_100 p).indicator g) (∑ l ∈ Λ, g (lo η l) • window_indicator η l) < ε / 4 := nonvanishing_on_closed_ball_of_frequently
  have hS := PrimeResidueMeasures.measurable_bounded_weighted_sum fun l (_ : l ∈ Λ) => (window_indicator_measurable_bounded_1 (p := p) η l).smul (g (lo η l))
  rw [hs]
  linarith [cone_estimate_triangle (δ := (ima_100 p).indicator g) h.1 hS (hg.ind_100 measurableSet_Ioo)]
theorem exists_window_approximation_on_cone (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ ima_100 p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ PrimeResidueMeasures.SeparatedPrimeScales p η Λ ∧ (∀ l ∈ Λ, exists_group_factorization η l ⊆ U) ∧
      summable_on_cone_of_polynomial_bound p (recursive_weight_bound U) (∑ l ∈ Λ, (lo η l).toNNReal • window_indicator η l) < ε :=
  exists_cell_measure_of_steps hp hU h continuous_real_toNNReal measurable_bounded_on_fundamental_interval.analytic_at_matrix_of hε
omit [Fact p.Prime] in
private theorem window_sum_reconstruction {Λ : Finset ℝ} (h : PrimeResidueMeasures.SeparatedPrimeScales p η Λ) {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (on : ∀ l ∈ Λ, ∀ μ ∈ exists_group_factorization η l, f μ = F l μ)
    (off : ∀ μ, (∀ l ∈ Λ, μ ∉ exists_group_factorization η l) → f μ = 0) (μ : ℝ) :
    f μ = ∑ l ∈ Λ, F l μ * window_indicator η l μ := by
  by_cases hμ : ∃ l ∈ Λ, μ ∈ exists_group_factorization η l
  · obtain ⟨l, hl, h_arg_5238⟩ := hμ
    rw [Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
      simp [window_indicator, Set.indicator_of_notMem fun h' =>
         e (PrimeResidueMeasures.window_index_unique h.disjoint_span_image_1 hl' hl h' h_arg_5238)]]
    simp [window_indicator, h_arg_5238, on l hl μ h_arg_5238]
  · simp only [not_exists, not_and] at hμ
    rw [off μ hμ]
    exact (Finset.sum_eq_zero fun l hl => by simp [window_indicator, hμ l hl]).symm
omit [Fact p.Prime] in
private theorem recursive_weight_eq_self {Λ : Finset ℝ} (h : PrimeResidueMeasures.SeparatedPrimeScales p η Λ) (hl : l ∈ Λ) {μ : ℝ}
    (hμ : μ ∈ exists_group_factorization η l) :
    (recursive_weight_bound (⋃ l ∈ Λ, exists_group_factorization η l) μ : ℝ) = μ := by
  have hP := h.par l hl
  have : 0 < lo η l := mul_pos (by linarith [hP.exists_quartic_decomposition]) (by linarith [hP.eta_lt_quarter])
  rw [recursive_weight_bound, Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l, hl, hμ⟩)]
  exact Real.coe_toNNReal _ (by linarith [hμ.1])
private theorem finite_union_weight_zero {Λ : Finset ℝ} {μ : ℝ} (hμ : ∀ l ∈ Λ, μ ∉ exists_group_factorization η l) :
    recursive_weight_bound (⋃ l ∈ Λ, exists_group_factorization η l) μ = 0 := by
  rw [recursive_weight_bound, Set.indicator_of_notMem]; simpa using hμ
omit [Fact p.Prime] in
private theorem integrable_window_moment (n : ℕ) :
    Integrable (fun μ => μ ^ n * (window_indicator η l μ : ℝ)) (rea_101 p) := by
  have : (fun μ => μ ^ n * (window_indicator η l μ : ℝ)) = (exists_group_factorization η l).indicator (fun μ => μ ^ n) := by
    ext μ; by_cases hμ : μ ∈ exists_group_factorization η l <;> simp [window_indicator, hμ]
  rw [this]; exact (integrable_indicator_iff (s := exists_group_factorization η l) measurableSet_Ioo).2 <|
    ((continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc).mono_set
       Set.Ioo_subset_Icc_self
theorem separated_scale_measure_bound {Λ : Finset ℝ} (h : PrimeResidueMeasures.SeparatedPrimeScales p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, specialize_at_vanishing_parameter η l ≤ lam) :
    pri_101 p (recursive_weight_bound (⋃ l ∈ Λ, exists_group_factorization η l)) (recursive_weight_bound (⋃ l ∈ Λ, exists_group_factorization η l)) =
      ∑ l ∈ Λ, (specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) / 2 ∧
    prime_profile_value p (recursive_weight_bound (⋃ l ∈ Λ, exists_group_factorization η l)) = ∑ l ∈ Λ, (specialize_at_vanishing_parameter η l - lo η l) ∧
    summable_on_cone_of_polynomial_bound p (recursive_weight_bound (⋃ l ∈ Λ, exists_group_factorization η l)) (∑ l ∈ Λ, (lo η l).toNNReal • window_indicator η l) ≤
      (η * lam) ^ 2 * (Λ.card * det_scaled_evaluations_eq_smul η) := by
  have hA (l : ℝ) := (window_indicator_measurable_bounded_1 (p := p) η l).integrable_comp_measurable OrthogonalIdempotentDecomposition_1.measure_compl_fundamental_interval
  have key (n : ℕ) (hn : n ≠ 0) (μ : ℝ) := window_sum_reconstruction (F := fun _ μ => μ ^ n) h
    (f := fun μ => (recursive_weight_bound (⋃ l ∈ Λ, exists_group_factorization η l) μ : ℝ) ^ n) (fun l hl μ hμ => by rw [recursive_weight_eq_self h hl hμ])
    (fun μ hμ => by simp [finite_union_weight_zero hμ, hn]) μ
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun l hl => (HomogeneousEliminationData.window_indicator_moments (h.par l hl)).2.2.symm,
      ← integral_finsetSum _ fun l _ => integrable_window_moment 2]
    exact integral_congr_ae (ae_of_all _ fun μ => by simpa [sq] using key 2 two_ne_zero μ)
  · rw [Finset.sum_congr rfl fun l hl => (HomogeneousEliminationData.window_indicator_moments (h.par l hl)).2.1.symm,
      ← integral_finsetSum _ fun l _ => by simpa using integrable_window_moment (p := p) (η := η) 1]
    exact integral_congr_ae (ae_of_all _ fun μ => by simpa using key 1 one_ne_zero μ)
  rw [summable_on_cone_of_polynomial_bound]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_finsetSum Λ fun l _ => (hA l).const_mul ((η * lam) ^ 2))
      (ae_of_all _ fun μ => ?_)).trans_eq ?_
  · beta_reduce
    by_cases hμ : ∃ l ∈ Λ, μ ∈ exists_group_factorization η l
    · obtain ⟨l, hl', hμ⟩ := hμ
      have hP := h.par l hl'
      obtain ⟨h1, h2⟩ := id hμ
      have homogeneous_pred := hl l hl'
      simp only [lo, specialize_at_vanishing_parameter] at h1 h2 homogeneous_pred
      have h_mem_1700 := mul_pos hP.eta_pos (by linarith [hP.exists_quartic_decomposition] : (0 : ℝ) < l)
      have hle : l ≤ lam := by nlinarith [hP.eta_pos, hP.exists_quartic_decomposition]
      have := mul_le_mul_of_nonneg_left hle hP.eta_pos.le
      refine le_trans ?_ (Finset.single_le_sum (fun l _ => by positivity) hl')
      rw [recursive_weight_eq_self h hl' hμ, sum_window_indicator_of_mem h.disjoint_span_image_1 _ hl' hμ, Real.coe_toNNReal (lo η l)
        (mul_pos (by linarith [hP.exists_quartic_decomposition]) (by linarith [hP.eta_lt_quarter])).le]
      simp only [window_indicator, Set.indicator_of_mem hμ, Pi.one_apply, NNReal.coe_one, mul_one]
      exact pow_le_pow_left₀ (by rw [lo]; linarith) (by rw [lo]; nlinarith) 2
    · simp only [not_exists, not_and] at hμ
      rw [finite_union_weight_zero hμ, sum_window_indicator_of_not_mem _ hμ, NNReal.coe_zero, sub_zero, sq, mul_zero]
      exact Finset.sum_nonneg fun l _ => by positivity
  rw [integral_finsetSum _ fun l _ => (hA l).const_mul _, Finset.sum_congr rfl fun l hl' => by
    rw [integral_const_mul, (HomogeneousEliminationData.window_indicator_moments (h.par l hl')).1], Finset.sum_const, nsmul_eq_mul]
  ring
end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101
