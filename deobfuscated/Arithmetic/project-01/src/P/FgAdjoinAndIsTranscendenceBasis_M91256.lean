module
public import P.Cone_M68587
import P.ExistsExponentialCountingParameters_M58306
import P.EventuallyExistsAlgebraicModel_M85481

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open PrimeLocalAnalysis OrthogonalIdempotentDecomposition_1

def ima_100 (p : ℕ) : Set ℝ := Set.Ioo 2 (p / 2)
def InseparableResidueComparison (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := measurable_bounded_on_fundamental_interval p γ ∧ ∀ μ ∉ ima_100 p, γ μ = 0
def recursive_weight_bound (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
def nonnegative_profile (p : ℕ) : ℝ → ℝ≥0 := (ima_100 p).indicator 1
def pri_101 (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂rea_101 p
def prime_profile_value (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂rea_101 p
def summable_on_cone_of_polynomial_bound (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂rea_101 p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}

theorem InseparableResidueComparison.exists_bounded_local_ideal_expansion : InseparableResidueComparison p 0 := ⟨PrimeResidueMeasures.measurable_bounded_zero, fun _ _ => rfl⟩
theorem InseparableResidueComparison.add (h : InseparableResidueComparison p γ) (h' : InseparableResidueComparison p γ') : InseparableResidueComparison p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by rw [Pi.add_apply, h.2 μ hμ, h'.2 μ hμ, add_zero]⟩
theorem InseparableResidueComparison.smul (h : InseparableResidueComparison p γ) (c : ℝ≥0) : InseparableResidueComparison p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by rw [Pi.smul_apply, h.2 μ hμ, smul_zero]⟩
theorem InseparableResidueComparison.fg_adjoin_and_is_transcendence_basis (h : InseparableResidueComparison p γ) (h' : Measurable γ') : InseparableResidueComparison p (γ - γ') :=
  ⟨h.1.fg_adjoin_and_is_transcendence_basis h', fun μ hμ => by rw [Pi.sub_apply, h.2 μ hμ, zero_tsub]⟩
theorem InseparableResidueComparison.pol_100 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, InseparableResidueComparison p (f i)) : InseparableResidueComparison p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => InseparableResidueComparison.add) InseparableResidueComparison.exists_bounded_local_ideal_expansion h
private theorem residue_comparison_indicator (h : measurable_bounded_on_fundamental_interval p γ) (hU : MeasurableSet U) (hU' : U ⊆ ima_100 p) : InseparableResidueComparison p (U.indicator γ) :=
  ⟨h.ind_100 hU, fun _ hμ => Set.indicator_of_notMem (fun h => hμ (hU' h)) _⟩
theorem inseparable_residue_comparison : InseparableResidueComparison p (nonnegative_profile p) := residue_comparison_indicator PrimeResidueMeasures.measurable_bounded_one measurableSet_Ioo le_rfl
theorem residue_comparison_of_window_subset (h : exists_group_factorization η l ⊆ ima_100 p) : InseparableResidueComparison p (window_indicator η l) := residue_comparison_indicator PrimeResidueMeasures.measurable_bounded_one measurableSet_Ioo h
theorem residue_comparison_of_measurable_subset (hU : MeasurableSet U) (h : U ⊆ ima_100 p) : InseparableResidueComparison p (recursive_weight_bound U) := residue_comparison_indicator measurable_bounded_on_fundamental_interval.analytic_at_matrix_of hU h
theorem profile_distance_expansion (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') : summable_on_cone_of_polynomial_bound p γ γ' = pri_101 p γ γ + pri_101 p γ' γ' - 2 * pri_101 p γ γ' :=
  h.integral_sq_sub_eq measure_compl_fundamental_interval h'
theorem prime_profile_pairing_add_right_1 (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') {δ : ℝ → ℝ≥0} (hδ : measurable_bounded_on_fundamental_interval p δ) :
    pri_101 p δ (γ + γ') = pri_101 p δ γ + pri_101 p δ γ' := by
  refine .trans ?_ (integral_add ((hδ.mul h).integrable_comp_measurable measure_compl_fundamental_interval) ((hδ.mul h').integrable_comp_measurable measure_compl_fundamental_interval))
  simp only [pri_101, Pi.add_apply, NNReal.coe_add, mul_add]

omit [Fact p.Prime] in
private theorem integrable_sq_sub (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (rea_101 p) :=
  ((h.mem_lp_two_of_bounded_on_interval measure_compl_fundamental_interval).sub (h'.mem_lp_two_of_bounded_on_interval measure_compl_fundamental_interval)).integrable_sq
private theorem cone_estimate_triangle (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') {δ : ℝ → ℝ≥0} (hδ : measurable_bounded_on_fundamental_interval p δ) :
    summable_on_cone_of_polynomial_bound p γ γ' ≤ 2 * summable_on_cone_of_polynomial_bound p γ δ + 2 * summable_on_cone_of_polynomial_bound p δ γ' := by
  have i₁ := (integrable_sq_sub h hδ).const_mul 2
  have i₂ := (integrable_sq_sub hδ h').const_mul 2
  rw [summable_on_cone_of_polynomial_bound, summable_on_cone_of_polynomial_bound, summable_on_cone_of_polynomial_bound, ← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂]
  refine integral_mono (integrable_sq_sub h h') (i₁.add i₂) fun μ => ?_
  simp only
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]

set_option linter.unusedSectionVars false in
theorem exists_elimination_window_with_endpoints (hp : 7 ≤ p) {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ p / 2) (short : 5 * b < 6 * a) :
    ∃ η l, PrimeLocalAnalysis.HomogeneousEliminationData p η l ∧ lo η l = a ∧ specialize_at_vanishing_parameter η l = b := by
  have pos : 0 < 2 * a + b := by linarith
  have h_loc_16945 : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by
    rw [lo]
    field_simp
    ring
  have h_loc_13620 : specialize_at_vanishing_parameter (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by
    rw [specialize_at_vanishing_parameter]
    field_simp
    ring
  refine ⟨_, _, elimination_data_of_window_bounds hp (div_pos (by linarith) pos) ?_ (by linarith) ⟨h_loc_16945.symm ▸ ha, h_loc_13620.symm ▸ hb⟩, h_loc_16945, h_loc_13620⟩
  rw [div_lt_iff₀ pos]
  linarith

private theorem exists_indicator_approximation (h : InseparableResidueComparison p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ≥0, Continuous g ∧ measurable_bounded_on_fundamental_interval p g ∧ summable_on_cone_of_polynomial_bound p γ ((ima_100 p).indicator g) ≤ ε := by
  have two : ENNReal.ofReal 2 = 2 := by simp
  obtain ⟨f, close, mem⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le two_pos
    (two.symm ▸ h.1.mem_lp_two_of_bounded_on_interval (measure_compl_fundamental_interval (p := p))) hε
  have cont : Continuous fun μ => (f μ).toNNReal := continuous_real_toNNReal.comp f.continuous
  have frame_vanishing_and_independence : measurable_bounded_on_fundamental_interval p fun μ => (f μ).toNNReal := ⟨cont.measurable, ‖f‖.toNNReal, by
    rintro _ ⟨μ, -, rfl⟩
    exact Real.toNNReal_le_toNNReal (f.apply_le_norm μ)⟩
  refine ⟨_, cont, frame_vanishing_and_independence, le_trans ?_ close⟩
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine integral_mono (integrable_sq_sub h.1 (frame_vanishing_and_independence.ind_100 measurableSet_Ioo))
    ((h.1.mem_lp_two_of_bounded_on_interval measure_compl_fundamental_interval).sub (two ▸ mem)).integrable_sq fun μ => ?_
  by_cases hμ : μ ∈ ima_100 p
  · simp only [Set.indicator_of_mem hμ, Real.coe_toNNReal']
    rcases le_total (f μ) 0 with neg | pos
    · rw [max_eq_right neg]
      nlinarith [(γ μ).coe_nonneg]
    · rw [max_eq_left pos]
  · simp only [Set.indicator_of_notMem hμ, h.2 μ hμ, sub_self]
    simpa using sq_nonneg (f μ)

theorem exists_window_approximation (hp : 7 ≤ p) (h : InseparableResidueComparison p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0), (∀ i, PrimeLocalAnalysis.HomogeneousEliminationData p (η i) (l i) ∧ exists_group_factorization (η i) (l i) ⊆ ima_100 p) ∧
      summable_on_cone_of_polynomial_bound p γ (∑ i, c i • window_indicator (η i) (l i)) < ε := by
  obtain ⟨g, cont, frame_vanishing_and_independence, close⟩ := exists_indicator_approximation h (ε := ε / 4) (by linarith)
  obtain ⟨η, Λ, -, product_differential_height, sub, close'⟩ :=
    exists_cell_measure_of_steps (U := ima_100 p) hp isOpen_Ioo le_rfl cont frame_vanishing_and_independence (ε := ε / 4) (by linarith)
  refine ⟨Λ.card, fun _ => η, fun i => Λ.equivFin.symm i, fun i => g (lo η (Λ.equivFin.symm i)),
    fun i => ⟨product_differential_height.par _ (Λ.equivFin.symm i).2, sub _ (Λ.equivFin.symm i).2⟩, ?_⟩
  rw [Λ.equivFin.symm.sum_comp fun l : Λ => g (lo η l) • window_indicator η l,
    Finset.sum_coe_sort Λ fun l => g (lo η l) • window_indicator η l]
  have := cone_estimate_triangle h.1 (PrimeResidueMeasures.measurable_bounded_weighted_sum (s := Λ) fun l _ => (window_indicator_measurable_bounded_1 η l).smul (g (lo η l)))
    (frame_vanishing_and_independence.ind_100 (I := ima_100 p) measurableSet_Ioo)
  change summable_on_cone_of_polynomial_bound p _ _ < _ at close'
  linarith

theorem exists_window_approximation_on_cone (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ ima_100 p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ PrimeResidueMeasures.SeparatedPrimeScales p η Λ ∧ (∀ l ∈ Λ, exists_group_factorization η l ⊆ U) ∧
      summable_on_cone_of_polynomial_bound p (recursive_weight_bound U) (∑ l ∈ Λ, (lo η l).toNNReal • window_indicator η l) < ε :=
  exists_cell_measure_of_steps hp hU h continuous_real_toNNReal measurable_bounded_on_fundamental_interval.analytic_at_matrix_of hε

omit [Fact p.Prime] in
private theorem window_sum_reconstruction {Λ : Finset ℝ} (h : PrimeResidueMeasures.SeparatedPrimeScales p η Λ) {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (on : ∀ l ∈ Λ, ∀ μ ∈ exists_group_factorization η l, f μ = F l μ) (off : ∀ μ, (∀ l ∈ Λ, μ ∉ exists_group_factorization η l) → f μ = 0) (μ : ℝ) :
    f μ = ∑ l ∈ Λ, F l μ * window_indicator η l μ := by
  by_cases hμ : ∃ l ∈ Λ, μ ∈ exists_group_factorization η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    rw [on l hl μ hμ, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
      simp [window_indicator, Set.indicator_of_notMem fun hμ' => e (PrimeResidueMeasures.window_index_unique h.disjoint_span_image_1 hl' hl hμ' hμ)]]
    simp [window_indicator, hμ]
  · rw [off μ fun l hl h => hμ ⟨l, hl, h⟩]
    exact (Finset.sum_eq_zero fun l hl => by simp [window_indicator, Set.indicator_of_notMem fun h => hμ ⟨l, hl, h⟩]).symm
private theorem recursive_weight_eq_self {Λ : Finset ℝ} (h : PrimeResidueMeasures.SeparatedPrimeScales p η Λ) (hl : l ∈ Λ) {μ : ℝ} (hμ : μ ∈ exists_group_factorization η l) :
    (recursive_weight_bound (⋃ l ∈ Λ, exists_group_factorization η l) μ : ℝ) = μ := by
  rw [recursive_weight_bound, Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l, hl, hμ⟩),
    Real.coe_toNNReal _ (zero_le_one.trans ((h.par l hl).factorization_set_subset_fundamental_interval hμ).1)]
private theorem finite_union_weight_zero {Λ : Finset ℝ} {μ : ℝ} (hμ : ∀ l ∈ Λ, μ ∉ exists_group_factorization η l) :
    recursive_weight_bound (⋃ l ∈ Λ, exists_group_factorization η l) μ = 0 := Set.indicator_of_notMem (by simpa using hμ) _
omit [Fact p.Prime] in
private theorem integrable_window_moment (n : ℕ) : Integrable (fun μ => μ ^ n * (window_indicator η l μ : ℝ)) (rea_101 p) := by
  have : (fun μ => μ ^ n * (window_indicator η l μ : ℝ)) = (exists_group_factorization η l).indicator fun μ => μ ^ n := by
    funext μ
    by_cases hμ : μ ∈ exists_group_factorization η l <;> simp [window_indicator, hμ]
  rw [this, exists_group_factorization, integrable_indicator_iff measurableSet_Ioo]
  exact (continuous_pow n).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

theorem separated_scale_measure_bound {Λ : Finset ℝ} (h : PrimeResidueMeasures.SeparatedPrimeScales p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, specialize_at_vanishing_parameter η l ≤ lam) :
    pri_101 p (recursive_weight_bound (⋃ l ∈ Λ, exists_group_factorization η l)) (recursive_weight_bound (⋃ l ∈ Λ, exists_group_factorization η l)) = ∑ l ∈ Λ, (specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) / 2 ∧
    prime_profile_value p (recursive_weight_bound (⋃ l ∈ Λ, exists_group_factorization η l)) = ∑ l ∈ Λ, (specialize_at_vanishing_parameter η l - lo η l) ∧
    summable_on_cone_of_polynomial_bound p (recursive_weight_bound (⋃ l ∈ Λ, exists_group_factorization η l)) (∑ l ∈ Λ, (lo η l).toNNReal • window_indicator η l) ≤ (η * lam) ^ 2 * (Λ.card * det_scaled_evaluations_eq_smul η) := by
  refine ⟨?_, ?_, ?_⟩
  · have parts := window_sum_reconstruction h (f := fun μ => recursive_weight_bound (⋃ l ∈ Λ, exists_group_factorization η l) μ * recursive_weight_bound (⋃ l ∈ Λ, exists_group_factorization η l) μ)
      (F := fun _ μ => μ ^ 2) (fun l hl μ hμ => by rw [recursive_weight_eq_self h hl hμ, sq]) fun μ hμ => by
        simp [finite_union_weight_zero hμ]
    rw [pri_101, funext parts, integral_finsetSum _ fun l _ => integrable_window_moment 2]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).window_indicator_moments.2.2
  · have parts := window_sum_reconstruction h (f := fun μ => recursive_weight_bound (⋃ l ∈ Λ, exists_group_factorization η l) μ) (F := fun _ μ => μ)
      (fun l hl μ hμ => recursive_weight_eq_self h hl hμ) fun μ hμ => by simp [finite_union_weight_zero hμ]
    rw [prime_profile_value, funext parts, integral_finsetSum _ fun l _ => by simpa using integrable_window_moment 1]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).window_indicator_moments.2.1
  · have int : ∀ l ∈ Λ, Integrable (fun μ => (η * lam) ^ 2 * (window_indicator η l μ : ℝ)) (rea_101 p) := fun l _ =>
      ((window_indicator_measurable_bounded_1 η l).integrable_comp_measurable measure_compl_fundamental_interval).const_mul _
    have total : ∫ μ, ∑ l ∈ Λ, (η * lam) ^ 2 * (window_indicator η l μ : ℝ) ∂rea_101 p = (η * lam) ^ 2 * (Λ.card * det_scaled_evaluations_eq_smul η) := by
      rw [integral_finsetSum _ int, Finset.sum_congr rfl fun l hl => by
        rw [integral_const_mul, (h.par l hl).window_indicator_moments.1], Finset.sum_const, nsmul_eq_mul, mul_left_comm]
    rw [← total]
    refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (integrable_finsetSum _ int)
      (.of_forall fun μ => ?_)
    have parts := window_sum_reconstruction h (F := fun l μ => (μ - (lo η l).toNNReal) ^ 2)
      (f := fun μ => (recursive_weight_bound (⋃ l ∈ Λ, exists_group_factorization η l) μ - (∑ l ∈ Λ, (lo η l).toNNReal • window_indicator η l) μ) ^ 2)
      (fun l hl μ hμ => by rw [recursive_weight_eq_self h hl hμ, sum_window_indicator_of_mem h.disjoint_span_image_1 (fun l => (lo η l).toNNReal) hl hμ])
      (fun μ hμ => by simp [finite_union_weight_zero hμ, sum_window_indicator_of_not_mem (fun l => (lo η l).toNNReal) hμ]) μ
    refine parts.trans_le (Finset.sum_le_sum fun l mem => ?_)
    by_cases hμ : μ ∈ exists_group_factorization η l
    · obtain ⟨-, eta_pos, eta_lt_quarter, exists_square_decomposition_of_quartic, -⟩ := h.par l mem
      have top := hl l mem
      obtain ⟨low, high⟩ := hμ
      rw [Real.coe_toNNReal (lo η l) (mul_nonneg (by linarith) (by linarith))]
      refine mul_le_mul_of_nonneg_right (sq_le_sq' ?_ ?_) (NNReal.coe_nonneg _)
      all_goals
        rw [specialize_at_vanishing_parameter] at top high
        rw [lo] at low ⊢
        have : η * l ≤ η * lam := mul_le_mul_of_nonneg_left (by nlinarith) eta_pos.le
        nlinarith
    · simp [window_indicator, hμ]

end Ari_102.Pri_101
