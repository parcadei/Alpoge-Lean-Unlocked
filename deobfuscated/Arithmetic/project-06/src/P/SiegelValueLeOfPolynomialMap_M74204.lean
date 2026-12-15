module

public import P.ExistsCommonNumberField_M57396

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
namespace PolynomialIntegration_1
open TranscendentalParameter
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : TranscendentalParameter Λ M}

structure Isn_100 (ξ : TranscendentalParameter Λ M) : Prop where
  fin : (Set.range ξ.step).Finite
  dg : ∀ a, (ξ.step a).coefficient_bound_of_algebraic_independence ≠ ∞

theorem Isn_100.tuple_measure_eq_of_real_integral (h : Isn_100 ξ) : ξ.ideal_tuple_condition = ENNReal.ofReal (∫ a, (ξ.step a).coefficient_bound_of_algebraic_independence.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (Mri_100.integrable_comp_step_1 h.fin (fun x => x.coefficient_bound_of_algebraic_independence.toReal) (by simp [coefficient_bound_eq_of_relations_eq]) (by simp [coefficient_bound_top_eq_zero]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h.dg _), ideal_tuple_condition]

theorem Isn_100.frobenius_scaling_of_admissible (h : Isn_100 ξ) : ξ.transcendental_parameter_condition := h.tuple_measure_eq_of_real_integral.trans_ne ENNReal.ofReal_ne_top

theorem Isn_100.growth_filtration_eq_degree (h : Isn_100 ξ) : PolynomialGrowthFiltration N z ξ = Mri_100.filtration_degree (iterate_growth_rate_1 N z) ξ := by
  have bot : (IterateGrowthBounds.coefficient_bound_of_algebraic_independence (⊥ : IterateGrowthBounds Λ M)).toReal = 0 := by simp [coefficient_bound_eq_of_relations_eq]
  have top : (IterateGrowthBounds.coefficient_bound_of_algebraic_independence (⊤ : IterateGrowthBounds Λ M)).toReal = 0 := by simp [coefficient_bound_top_eq_zero]
  unfold iterate_growth_rate_1
  rw [Mri_100.filtration_degree_sub h.fin (by simp [single_depth_weight_bot]) bot, Mri_100.filtration_degree_sum h.fin N fun v => single_depth_weight_bot v (z v),
    Mri_100.filtration_degree_eq_integral_1 h.fin bot top, PolynomialGrowthFiltration, TranscendentalParameter.coefficient_bound_of_algebraic_independence, h.tuple_measure_eq_of_real_integral,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  rfl

theorem power_class_sum_eq {x : IterateGrowthBounds Λ M} (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) : Isn_100 (Mri_100.algebraic_independent_of_adjoin_eq_top x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by rw [Mri_100.single_step_apply]; split_ifs <;> simp)
  dg a := by
    rw [Mri_100.single_step_apply]
    split_ifs <;> simp [coefficient_bound_top_eq_zero, coefficient_bound_eq_of_relations_eq, hx]

theorem growth_filtration_eq_rate {x : IterateGrowthBounds Λ M} (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) : PolynomialGrowthFiltration N z (Mri_100.algebraic_independent_of_adjoin_eq_top x) = iterate_growth_rate_1 N z x := by
  rw [(power_class_sum_eq hx).growth_filtration_eq_degree, Mri_100.filtration_degree_residual (growth_rate_bot_eq_zero N z)]

theorem nonsingular_backward_orbit (c : FixedPairDecomposition M) (f : ℕ) : Isn_100 (c.backward_orbit_parameter Λ f) where
  fin := Set.Finite.of_finite_image (f := Subtype.val) ((c.fin.image (·.at Λ f)).subset (by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, rfl⟩)) Subtype.val_injective.injOn
  dg a := generator_coefficient_bound_finite f _ (c.deg a)

def growth_sublattice (Λ : ThresholdIndexedPath K) (M : Fin_101.{0} K) : Sublattice (IterateGrowthBounds Λ M) where
  carrier := {x | x.coefficient_bound_of_algebraic_independence ≠ ∞}
  supClosed' _ hx _ hy := (sup_inf_coefficient_bounds_finite hx hy).1
  infClosed' _ hx _ hy := (sup_inf_coefficient_bounds_finite hx hy).2

theorem Isn_100.box (h : Isn_100 ξ) (h' : Isn_100 η) :
    Isn_100 (ξ ⊞₂ η) ∧ PolynomialGrowthFiltration N z ξ + PolynomialGrowthFiltration N z η ≤ PolynomialGrowthFiltration N z (ξ ⊞₂ η) := by
  obtain ⟨le, mem⟩ := Mri_100.supermodular_degree_filtration_comparison (iterate_growth_rate_1 N z) (growth_sublattice Λ M) (growth_rate_bot_eq_zero N z)
    (fun _ hx _ hy => transported_growth_rate_supermodular N z hx hy) h.fin h'.fin h.dg h'.dg
  have simple : Isn_100 (ξ ⊞₂ η) := ⟨Mri_100.finite_step_range_add h.fin h'.fin, mem⟩
  exact ⟨simple, by rwa [h.growth_filtration_eq_degree, h'.growth_filtration_eq_degree, simple.growth_filtration_eq_degree]⟩

theorem Isn_100.siegel_value_le_of_polynomial_map {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (h : Isn_100 ξ) :
    Isn_100 (ξ.siegel_value_le_of_polynomial_map d) ∧ PolynomialGrowthFiltration N z ξ ≤ PolynomialGrowthFiltration N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) (ξ.siegel_value_le_of_polynomial_map d) := by
  have simple : Isn_100 (ξ.siegel_value_le_of_polynomial_map d) :=
    ⟨Mri_100.finite_step_range_of_transfer _ _ _ h.fin, fun a => ne_top_of_le_ne_top (h.dg a) (IterateGrowthBounds.coefficient_bound_transfer_le d _)⟩
  refine ⟨simple, ?_⟩
  rw [h.growth_filtration_eq_degree, simple.growth_filtration_eq_degree, TranscendentalParameter.siegel_value_le_of_polynomial_map, Mri_100.filtration_degree_pullback]
  refine Mri_100.filtration_degree_mono h.fin (growth_rate_bot_eq_zero N z) ?_ ?_ fun a => transported_growth_rate_bound N z d (h.dg a)
  · rw [Mri_100.map_bot_eq_bot _ (IterateGrowthBounds.val_siegel_value d), growth_rate_bot_eq_zero]
  · simp only [IterateGrowthBounds.siegel_map_top, growth_rate_top, Fin_101.MeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit, Mri_100.map_filtration_value]

theorem continuous_sum_depth_weights : Continuous fun ξ : TranscendentalParameter Λ M => ∑ v ∈ N, estimate_of_single_depth_weight v (z v) ξ :=
  continuous_finsetSum N fun v _ => (LipschitzWith.of_le_add_mul' (isi_100 (z v))
    fun ξ η => sub_le_iff_le_add'.1 (depth_weight_lipschitz_bound ξ η v (z v))).continuous

theorem parameter_condition_and_growth_of_limit {x : ℕ → TranscendentalParameter Λ M} {low : ℕ → ℝ} {c : ℝ} (hx : Tendsto x atTop (𝓝 ξ))
    (fin : ∀ n, (x n).transcendental_parameter_condition) (hc : Tendsto low atTop (𝓝 c)) (le : ∀ n, low n ≤ PolynomialGrowthFiltration N z (x n)) :
    ξ.transcendental_parameter_condition ∧ c ≤ PolynomialGrowthFiltration N z ξ := by
  have lim := (((continuous_sum_depth_weights N z).tendsto ξ).comp hx).sub hc
  have index_le_of_coeff_not_dvd : ∀ n, (x n).ideal_tuple_condition.toReal ≤ ∑ v ∈ N, estimate_of_single_depth_weight v (z v) (x n) - low n := fun n => le_sub_comm.1 (le n)
  have nonneg : ∀ n, 0 ≤ ∑ v ∈ N, estimate_of_single_depth_weight v (z v) (x n) - low n := fun n => ENNReal.toReal_nonneg.trans (index_le_of_coeff_not_dvd n)
  have bound : ξ.ideal_tuple_condition ≤ ENNReal.ofReal (∑ v ∈ N, estimate_of_single_depth_weight v (z v) ξ - c) := by
    rw [← (ENNReal.tendsto_ofReal lim).liminf_eq]
    exact (ξ.ideal_tuple_le_liminf x hx).trans (liminf_le_liminf (.of_forall fun n =>
      (ENNReal.le_ofReal_iff_toReal_le (fin n) (nonneg n)).2 (index_le_of_coeff_not_dvd n)))
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound,
    le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' lim nonneg) bound)⟩

def orbit_pair_weight (Λ : ThresholdIndexedPath K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (c : FixedPairDecomposition M) : ℝ :=
  ∑ v ∈ N, estimate_of_single_depth_weight v (z v) (c.backward_orbit_parameter Λ f) - c.coefficient_bound_of_algebraic_independence / Λ.Q f

theorem orbit_bound_le_growth_filtration (f : ℕ) (c : FixedPairDecomposition M) : orbit_pair_weight Λ N z f c ≤ PolynomialGrowthFiltration N z (c.backward_orbit_parameter Λ f) :=
  sub_le_sub_left (c.orbit_coefficient_bound_le_div f).2 _

theorem exists_orbit_growth_sequence (h : ξ.transcendental_parameter_condition) : ∃ (f : ℕ → ℕ) (c : ℕ → FixedPairDecomposition M) (low : ℕ → ℝ),
    Tendsto (fun n => (c n).backward_orbit_parameter Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (PolynomialGrowthFiltration N z ξ)) ∧
      ∀ n, low n ≤ orbit_pair_weight Λ N z (f n) (c n) := by
  choose f _ c mab_100 con_105 using fun n : ℕ => ξ.exists_ratio_le_bound_add_epsilon h (Nat.one_div_pos_of_nat (n := n)) 0
  have lim : Tendsto (fun n => (c n).backward_orbit_parameter Λ (f n)) atTop (𝓝 ξ) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_comm ξ _ ▸ mab_100 n) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨f, c, _, lim, ?_, fun n => sub_le_sub_left (con_105 n) _⟩
  simpa only [add_zero, Function.comp_apply, PolynomialGrowthFiltration] using (((continuous_sum_depth_weights N z).tendsto ξ).comp lim).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_add ξ.coefficient_bound_of_algebraic_independence)

theorem growth_superadditive_of_sum (h : ξ.transcendental_parameter_condition) (h' : η.transcendental_parameter_condition) : transcendental_parameter_condition (ξ ⊞₂ η) ∧ PolynomialGrowthFiltration N z ξ + PolynomialGrowthFiltration N z η ≤ PolynomialGrowthFiltration N z (ξ ⊞₂ η) := by
  obtain ⟨f, c, low, lim, hei_109, le⟩ := exists_orbit_growth_sequence N z h
  obtain ⟨f', c', relation_of_vanishing_specialization, lim', h_loc_3292, le'⟩ := exists_orbit_growth_sequence N z h'
  have box := fun n => (nonsingular_backward_orbit (Λ := Λ) (c n) (f n)).box N z (nonsingular_backward_orbit (c' n) (f' n))
  exact parameter_condition_and_growth_of_limit N z ((continuous_pair_add.tendsto (ξ, η)).comp (lim.prodMk_nhds lim'))
    (fun n => (box n).1.frobenius_scaling_of_admissible) (hei_109.add h_loc_3292) fun n =>
      (add_le_add ((le n).trans (orbit_bound_le_growth_filtration N z _ _)) ((le' n).trans (orbit_bound_le_growth_filtration N z _ _))).trans (box n).2

theorem measure_preserving_coordinate_transport {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (h : ξ.transcendental_parameter_condition) :
    (ξ.siegel_value_le_of_polynomial_map d).transcendental_parameter_condition ∧ PolynomialGrowthFiltration N z ξ ≤ PolynomialGrowthFiltration N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) (ξ.siegel_value_le_of_polynomial_map d) := by
  obtain ⟨f, c, low, lim, hei_109, le⟩ := exists_orbit_growth_sequence N z h
  have transfer_invariant_valuation_predicate := fun n => (nonsingular_backward_orbit (Λ := Λ) (c n) (f n)).siegel_value_le_of_polynomial_map N z d
  exact parameter_condition_and_growth_of_limit N _ (((Mri_100.lipschitz_with_one_pullback _ _ _).continuous.tendsto ξ).comp lim)
    (fun n => (transfer_invariant_valuation_predicate n).1.frobenius_scaling_of_admissible) hei_109 fun n => ((le n).trans (orbit_bound_le_growth_filtration N z _ _)).trans (transfer_invariant_valuation_predicate n).2

end PolynomialIntegration_1
end weighted_atlas_transform
end Ari_102
