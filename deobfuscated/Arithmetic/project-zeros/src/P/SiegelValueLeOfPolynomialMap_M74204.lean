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
  have hi : Integrable fun a => (ξ.step a).coefficient_bound_of_algebraic_independence.toReal :=
    Mri_100.integrable_comp_step_1 h.fin (fun S : IterateGrowthBounds Λ M => S.coefficient_bound_of_algebraic_independence.toReal) (by simp [coefficient_bound_eq_of_relations_eq]) (by simp [coefficient_bound_top_eq_zero])
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun a => (ENNReal.ofReal_toReal (h.dg a)).symm

theorem Isn_100.frobenius_scaling_of_admissible (h : Isn_100 ξ) : ξ.transcendental_parameter_condition :=
  h.tuple_measure_eq_of_real_integral.trans_ne ENNReal.ofReal_ne_top

theorem Isn_100.growth_filtration_eq_degree (h : Isn_100 ξ) : PolynomialGrowthFiltration N z ξ = Mri_100.filtration_degree (iterate_growth_rate_1 N z) ξ := by
  unfold iterate_growth_rate_1
  rw [Mri_100.filtration_degree_sub h.fin (by simp [single_depth_weight_bot]) (by simp [coefficient_bound_eq_of_relations_eq]), Mri_100.filtration_degree_sum h.fin N fun v => single_depth_weight_bot v (z v),
    Mri_100.filtration_degree_eq_integral_1 h.fin (by simp [coefficient_bound_eq_of_relations_eq]) (by simp [coefficient_bound_top_eq_zero]), PolynomialGrowthFiltration, TranscendentalParameter.coefficient_bound_of_algebraic_independence, h.tuple_measure_eq_of_real_integral,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  rfl

theorem power_class_sum_eq {x : IterateGrowthBounds Λ M} (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) : Isn_100 (Mri_100.algebraic_independent_of_adjoin_eq_top x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by
    rw [Mri_100.single_step_apply]; split_ifs <;> simp)
  dg a := by rw [Mri_100.single_step_apply]; split_ifs <;> simp [coefficient_bound_top_eq_zero, coefficient_bound_eq_of_relations_eq, hx]

theorem growth_filtration_eq_rate {x : IterateGrowthBounds Λ M} (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) : PolynomialGrowthFiltration N z (Mri_100.algebraic_independent_of_adjoin_eq_top x) = iterate_growth_rate_1 N z x := by
  rw [(power_class_sum_eq hx).growth_filtration_eq_degree, Mri_100.filtration_degree_residual (growth_rate_bot_eq_zero N z)]

theorem nonsingular_backward_orbit (c : FixedPairDecomposition M) (f : ℕ) : Isn_100 (c.backward_orbit_parameter Λ f) := by
  classical
  refine ⟨(c.fin.image fun b => if h : b.polynomial_measure_principle then IterateGrowthBounds.gen Λ f b h else ⊥).subset ?_,
    fun a => generator_coefficient_bound_finite f (c.step a) (c.deg a)⟩
  exact Set.range_subset_iff.2 fun a => ⟨c.step a, ⟨a, rfl⟩, by simp [c.deg a]; rfl⟩

def growth_sublattice (Λ : ThresholdIndexedPath K) (M : Fin_101.{0} K) : Sublattice (IterateGrowthBounds Λ M) where
  carrier := {x | x.coefficient_bound_of_algebraic_independence ≠ ∞}
  supClosed' _ hx _ hy := (sup_inf_coefficient_bounds_finite hx hy).1
  infClosed' _ hx _ hy := (sup_inf_coefficient_bounds_finite hx hy).2

theorem Isn_100.box (h : Isn_100 ξ) (h' : Isn_100 η) :
    Isn_100 (ξ ⊞₂ η) ∧ PolynomialGrowthFiltration N z ξ + PolynomialGrowthFiltration N z η ≤ PolynomialGrowthFiltration N z (ξ ⊞₂ η) := by
  obtain ⟨le, mem⟩ := Mri_100.supermodular_degree_filtration_comparison (iterate_growth_rate_1 N z) (growth_sublattice Λ M) (growth_rate_bot_eq_zero N z)
    (fun _ ha _ hb => transported_growth_rate_supermodular N z ha hb) h.fin h'.fin h.dg h'.dg
  have hb : Isn_100 (ξ ⊞₂ η) := ⟨Mri_100.finite_step_range_add h.fin h'.fin, mem⟩
  rw [h.growth_filtration_eq_degree, h'.growth_filtration_eq_degree, hb.growth_filtration_eq_degree]
  exact ⟨hb, le⟩

theorem Isn_100.siegel_value_le_of_polynomial_map {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (h : Isn_100 ξ) :
    Isn_100 (ξ.siegel_value_le_of_polynomial_map d) ∧ PolynomialGrowthFiltration N z ξ ≤ PolynomialGrowthFiltration N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) (ξ.siegel_value_le_of_polynomial_map d) := by
  have hb : Isn_100 (ξ.siegel_value_le_of_polynomial_map d) := ⟨Mri_100.finite_step_range_of_transfer _ _ _ h.fin,
    fun a => ne_top_of_le_ne_top (h.dg a) (IterateGrowthBounds.coefficient_bound_transfer_le d _)⟩
  rw [h.growth_filtration_eq_degree, hb.growth_filtration_eq_degree, TranscendentalParameter.siegel_value_le_of_polynomial_map, Mri_100.filtration_degree_pullback]
  refine ⟨hb, Mri_100.filtration_degree_mono h.fin (growth_rate_bot_eq_zero N z) ?_ ?_ fun a => transported_growth_rate_bound N z d (h.dg a)⟩
  · rw [Mri_100.map_bot_eq_bot _ (IterateGrowthBounds.val_siegel_value d), growth_rate_bot_eq_zero]
  · simp only [IterateGrowthBounds.siegel_map_top, growth_rate_top, Fin_101.MeasurePreservingSubmoduleMap.projection_coloring_unit_invariant]

theorem continuous_sum_depth_weights : Continuous fun ξ : TranscendentalParameter Λ M => ∑ v ∈ N, estimate_of_single_depth_weight v (z v) ξ :=
  continuous_finsetSum N fun v _ => (LipschitzWith.of_le_add_mul' (isi_100 (z v)) fun ξ η => by
    linarith [depth_weight_lipschitz_bound ξ η v (z v)]).continuous

theorem parameter_condition_and_growth_of_limit {x : ℕ → TranscendentalParameter Λ M} {low : ℕ → ℝ} {c : ℝ} (hx : Tendsto x atTop (𝓝 ξ))
    (fin : ∀ n, (x n).transcendental_parameter_condition) (hc : Tendsto low atTop (𝓝 c)) (le : ∀ n, low n ≤ PolynomialGrowthFiltration N z (x n)) :
    ξ.transcendental_parameter_condition ∧ c ≤ PolynomialGrowthFiltration N z ξ := by
  have wed_100 := (((continuous_sum_depth_weights N z).tendsto ξ).comp hx).sub hc
  have norm_sq_mul_pow_le_sum_of_squares : ∀ n, (x n).coefficient_bound_of_algebraic_independence ≤ ∑ v ∈ N, estimate_of_single_depth_weight v (z v) (x n) - low n := fun n => le_sub_comm.1 (le n)
  have h0 := ge_of_tendsto' wed_100 fun n => ENNReal.toReal_nonneg.trans (norm_sq_mul_pow_le_sum_of_squares n)
  have lim : ξ.ideal_tuple_condition ≤ ENNReal.ofReal (∑ v ∈ N, estimate_of_single_depth_weight v (z v) ξ - c) := by
    refine (ideal_tuple_le_liminf ξ x hx).trans ((liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans_eq
      ((ENNReal.tendsto_ofReal wed_100).liminf_eq))
    rw [← ENNReal.ofReal_toReal (fin n)]
    exact ENNReal.ofReal_le_ofReal (norm_sq_mul_pow_le_sum_of_squares n)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top lim, le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal h0 lim)⟩

def orbit_pair_weight (Λ : ThresholdIndexedPath K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (c : FixedPairDecomposition M) : ℝ :=
  ∑ v ∈ N, estimate_of_single_depth_weight v (z v) (c.backward_orbit_parameter Λ f) - c.coefficient_bound_of_algebraic_independence / Λ.Q f

theorem orbit_bound_le_growth_filtration (f : ℕ) (c : FixedPairDecomposition M) : orbit_pair_weight Λ N z f c ≤ PolynomialGrowthFiltration N z (c.backward_orbit_parameter Λ f) :=
  sub_le_sub_left (FixedPairDecomposition.orbit_coefficient_bound_le_div c f).2 _

theorem exists_orbit_growth_sequence (h : ξ.transcendental_parameter_condition) : ∃ (f : ℕ → ℕ) (c : ℕ → FixedPairDecomposition M) (low : ℕ → ℝ),
    Tendsto (fun n => (c n).backward_orbit_parameter Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (PolynomialGrowthFiltration N z ξ)) ∧
      ∀ n, low n ≤ orbit_pair_weight Λ N z (f n) (c n) := by
  choose f _hf c hc using fun n : ℕ => exists_ratio_le_bound_add_epsilon ξ h (Nat.one_div_pos_of_nat (n := n) (α := ℝ)) 0
  have hξ := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (hc n).1) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hl := ((((continuous_sum_depth_weights N z).tendsto ξ).comp hξ).sub_const ξ.coefficient_bound_of_algebraic_independence).sub
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at hl
  refine ⟨f, c, _, hξ, hl, fun n => ?_⟩
  dsimp [orbit_pair_weight]
  linarith [(hc n).2]

theorem growth_superadditive_of_sum (h : ξ.transcendental_parameter_condition) (h' : η.transcendental_parameter_condition) : transcendental_parameter_condition (ξ ⊞₂ η) ∧ PolynomialGrowthFiltration N z ξ + PolynomialGrowthFiltration N z η ≤ PolynomialGrowthFiltration N z (ξ ⊞₂ η) := by
  obtain ⟨f, c, low, hc, hl, hle⟩ := exists_orbit_growth_sequence N z h
  obtain ⟨f', c', relation_of_vanishing_specialization, hc', hl', hle'⟩ := exists_orbit_growth_sequence N z h'
  have key := fun n => (nonsingular_backward_orbit (Λ := Λ) (c n) (f n)).box N z (nonsingular_backward_orbit (c' n) (f' n))
  refine parameter_condition_and_growth_of_limit N z (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => dist_translate_scaled_sum _ _ _ _) (by simpa using ((tendsto_iff_dist_tendsto_zero.1 hc).add
      (tendsto_iff_dist_tendsto_zero.1 hc'))))) (fun n => (key n).1.frobenius_scaling_of_admissible) (hl.add hl') fun n => ?_
  exact (add_le_add ((hle n).trans (orbit_bound_le_growth_filtration N z _ _)) ((hle' n).trans (orbit_bound_le_growth_filtration N z _ _))).trans (key n).2

theorem measure_preserving_coordinate_transport {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (h : ξ.transcendental_parameter_condition) :
    (ξ.siegel_value_le_of_polynomial_map d).transcendental_parameter_condition ∧ PolynomialGrowthFiltration N z ξ ≤ PolynomialGrowthFiltration N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) (ξ.siegel_value_le_of_polynomial_map d) := by
  obtain ⟨f, c, low, hc, hl, hle⟩ := exists_orbit_growth_sequence N z h
  have key := fun n => (nonsingular_backward_orbit (Λ := Λ) (c n) (f n)).siegel_value_le_of_polynomial_map N z d
  refine parameter_condition_and_growth_of_limit N _
    (((Mri_100.lipschitz_with_one_pullback (IterateGrowthBounds.siegel_value_le_of_polynomial_map d) (IterateGrowthBounds.val_siegel_value d) (IterateGrowthBounds.siegel_map_top d)).continuous.tendsto ξ).comp hc)
    (fun n => (key n).1.frobenius_scaling_of_admissible) hl fun n => (hle n).trans ((orbit_bound_le_growth_filtration N z _ _).trans (key n).2)

end PolynomialIntegration_1
end weighted_atlas_transform
end Ari_102
