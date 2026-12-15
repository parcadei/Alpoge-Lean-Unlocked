module
public import P.Place_M18843
public import P.Bounded_M58991
public import P.IntegralZeroSetBounds_M47483
public import P.ExistsUniformValuationBoundOfIsAlgebra_M38995
public import P.PrimeWeightBoundOfUniformEstimate_M26905
public import P.IndependentSumMatrixEstimate_M99878
public import P.IntegrableOnPositiveRay_M56139
public import P.IsAlgebraicOfMemAdjoin_M49428
public import P.BoundedFiltration_M26432

@[expose] public section

noncomputable section
open scoped NNReal
open Filter Topology
namespace com_125.Field.Quantitative_1.NonnegativeScaleBounds
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem origin_mem_unit_cone_1 {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) : v.T.o ∈ v.T.C Unit := by
  simpa [Closed_1.pow_unit_1] using Closed_1.origin_mem_unit_cone_1 (T := v.T) (ι := Unit)

theorem origin_mem_lattice {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) : v.T.o ∈ v.T.L Unit := by
  simpa [Closed_1.pow_unit_1] using v.T.mem_valuation_subring_of_is_integral_2 Unit

theorem bounded_filtration_of_level_condition {𝔏 : Type} [CompleteValuedLattice 𝔏] {z : Mri_100 𝔏} {φ : ℝ} (hz : filtration_level_condition z φ) : z.BoundedFiltration φ :=
  ⟨fun _ ha => hz.siegel_generator_step_of_le ha, hz.2⟩

theorem filtration_point_le_1 {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) {z : Mri_100 𝔏} {φ : ℝ} (hz : filtration_level_condition z φ) :
    (v.filtration_point z).pt.1 ≤ v.T.exists_uniform_valuation_bound_of_is_algebraic (-φ) v.T.o := by
  refine v.filtration_point_le (bounded_filtration_of_level_condition hz) (v.T.transform_mem_of_mem _ (origin_mem_lattice v)) fun β => ?_
  by_cases hβ : φ < β
  · rw [hz.2 β hβ, v.local_image_bot, Closed_1.transform_bot_1]
    exact bot_le
  · have hp := v.pure (z.step β)
    have ho : v.disjoint_average_norm_dist_bounds (z.step β) ≤ v.T.o := by simpa [Closed_1.pow_unit_1] using hp.2.1
    calc v.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (v.disjoint_average_norm_dist_bounds (z.step β)) ≤ v.T.exists_uniform_valuation_bound_of_is_algebraic (-β) v.T.o :=
          (Closed_1.transform_le_transform_iff (-β) hp.1 (origin_mem_unit_cone_1 v)).2 ho
      _ ≤ v.T.exists_uniform_valuation_bound_of_is_algebraic (-φ) v.T.o := Closed_1.span_power_bound_antitone_1 (by linarith) (origin_mem_unit_cone_1 v)

theorem le_transition_filtration_point {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) {z : Mri_100 𝔏} {φ δ : ℝ} (hz : filtration_level_condition z φ)
    (hδ : 0 < δ) : v.T.exists_uniform_valuation_bound_of_is_algebraic (φ + δ) v.T.o ≤ (v.filtration_point (z.modular_transition δ 0 hδ)).pt.1 := by
  have h_loc_5499 := v.finite_range_condition _ (hz.finite_range_modular_transition hδ)
  have htop : (z.modular_transition δ 0 hδ).step (-(φ + δ)) = ⊤ := (hz.modular_transition hδ).siegel_generator_step_of_le le_rfl
  have := h_loc_5499.1 ⟨-(φ + δ), rfl⟩
  simpa only [htop, v.image_top_eq_power, neg_neg] using this

theorem eventually_reciprocal_succ_le {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, ∀ k ≥ K, 1 / ((k : ℝ) + 1) ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk => ?_⟩
  have : (K : ℝ) ≤ k := by exact_mod_cast hk
  calc 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ ε := hK.le

theorem le_filtration_point_add_eps {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) {z : Mri_100 𝔏} {φ ε : ℝ} (hz : filtration_level_condition z φ)
    (hε : 0 < ε) : v.T.exists_uniform_valuation_bound_of_is_algebraic (φ + ε) v.T.o ≤ (v.filtration_point z).pt.1 := by
  set c : v.T.toCommensurableSublatticeFamily.L Unit := ⟨v.T.exists_uniform_valuation_bound_of_is_algebraic (φ + ε) v.T.o, v.T.transform_mem_of_mem _ (origin_mem_lattice v)⟩
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  let w : ℕ → Mri_100 𝔏 := fun k => z.modular_transition (1 / ((k : ℝ) + 1)) 0 (hδ k)
  have hlim : Tendsto (fun k : ℕ => Con_101.is_term_conditional_prod (v.filtration_point (w k)).pt (v.filtration_point z).pt) atTop (𝓝 0) := by
    have h_loc_9124 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have height_linear_forms_le : Tendsto (fun k : ℕ => √(ShiftedValuedLattice.rank (v.T.toCommensurableSublatticeFamily.L Unit)) * (1 / ((k : ℝ) + 1)))
        atTop (𝓝 0) := by simpa using h_loc_9124.const_mul (√(ShiftedValuedLattice.rank (v.T.toCommensurableSublatticeFamily.L Unit)))
    refine squeeze_zero (fun k => Con_101.controlled_product_nonneg_1 _ _) (fun k => ?_) height_linear_forms_le
    refine (ProjectiveKobayashiChain.log_estimate_of_parameter_bounds _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    calc dist (v.filtration_point (w k)) (v.filtration_point z) ≤ dist (w k) z := by
          simpa using v.filtration_point_lipschitz.dist_le_mul (w k) z
      _ = dist z (w k) := dist_comm _ _
      _ ≤ 1 / ((k : ℝ) + 1) * √(paired_integrals_eq_diagonal 𝔏) := Mri_100.dist_discretization_le (hδ k) z
      _ = 1 / ((k : ℝ) + 1) := by rw [v.pairing_singleton_eq_integral, Real.sqrt_one, mul_one]
  have exi_115 : ∀ᶠ k : ℕ in atTop, c ≤ (v.filtration_point (w k)).pt := by
    obtain ⟨K, hK⟩ := eventually_reciprocal_succ_le hε
    filter_upwards [eventually_ge_atTop K] with k hk
    show v.T.exists_uniform_valuation_bound_of_is_algebraic (φ + ε) v.T.o ≤ (v.filtration_point (w k)).pt.1
    exact (Closed_1.span_power_bound_antitone_1 (by linarith [hK k hk]) (origin_mem_unit_cone_1 v)).trans (le_transition_filtration_point v hz (hδ k))
  exact Con_101.le_of_eventually_le_of_limits (a := fun _ => c) (x := c)
    (by simpa [Con_101.controlled_product_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    hlim exi_115

theorem le_filtration_point {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) {z : Mri_100 𝔏} {φ : ℝ} (hz : filtration_level_condition z φ) :
    v.T.exists_uniform_valuation_bound_of_is_algebraic φ v.T.o ≤ (v.filtration_point z).pt.1 := by
  have hN := (v.filtration_point z).pt.2
  refine Closed_1.le_of_forall_neg_epsilon hN fun ε hε => ?_
  have hC : v.T.exists_uniform_valuation_bound_of_is_algebraic (φ + ε) v.T.o ∈ v.T.C Unit := v.T.iterate_mem_ratio_closure _ _ (origin_mem_unit_cone_1 v)
  have h := (Closed_1.transform_le_transform_iff (-ε) hC (v.T.matrix_card_le Unit hN)).2 (le_filtration_point_add_eps v hz hε)
  rwa [← Closed_1.matrix_pow_prod_add_single _ _ (origin_mem_unit_cone_1 v), show -ε + (φ + ε) = φ by ring] at h

theorem bounded_on_fixed_point {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) {y : Mri_100 𝔏} {φ : ℝ} (hφ : 0 ≤ φ)
    (hy : filtration_level_condition y.exists_maximal_ideal_of_valuation φ) : v.T.Bounded_1 (v.exists_fixed_tripotent_of_idempotent y).pt.1 φ :=
  ⟨le_filtration_point v hy, filtration_point_le_1 v hy⟩

end com_125.Field.Quantitative_1.NonnegativeScaleBounds
