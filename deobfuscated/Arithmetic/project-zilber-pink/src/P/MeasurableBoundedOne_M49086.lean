module
public import P.ArithmeticAction_M99538

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.NormalizedActionData
export _root_.Ari_102.PrimeLocalAnalysis.NormalizedActionData (valuation_matrix_projection_eq height_eq_chart_value etale_chart_induction bilinear_form_eq_integral_mul measure_eq_of_scale_le nonnegative_scale)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.NormalizedActionData
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (exists_residue_approximation)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.residue_linear_subgroup
export _root_.Ari_102.PrimeLocalAnalysis.residue_linear_subgroup (linear_independent_of_local_matrix)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.residue_linear_subgroup
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (exponent_ne_zero_1 scaled_sum_eq_interval_integral exists_separating_linear_forms bilinear_form_smul_invariant_1 ker_finite_coordinate_projection transport_along_observable)
export _root_.Ari_102.PrimeLocalAnalysis (residue_reindex_eq_smul uniformization_row_sum projective_line_vector_1 basis_add_smul_ne_zero)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
namespace PrimeMeasureEstimates_1
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {ι ι' : ℕ ↪ ℕ}

theorem gram_form_basis_expansion {n : ℕ} {d : finite_coordinate_space p} (hd : lattice_atlas_compatible p n d) :
    gram_form_eq_quadratic_of_sum p ι d = fun ω => ∑ α : Fin n, d α * exists_geometric_bound_of_generators p (ι α) ω := by
  funext ω
  exact (Finsupp.sum_of_support_subset d hd _ (by simp)).trans (Finset.sum_range _)
theorem eventually_lattice_atlas_compatible (d : finite_coordinate_space p) : ∀ᶠ n in atTop, lattice_atlas_compatible p n d :=
  ((eventually_all_finset _).2 fun l _ => eventually_gt_atTop l).mono fun _ h l hl =>
    Finset.mem_range.2 (h l hl)
omit [Fact p.Prime] in
theorem disjoint_weighted_indices {s : Finset ℕ} {I : Finset prime_measure_index} (h : ∀ l ∈ s, sum_sq_norm_inner_matrix_mul_vec_eq p (ι l) ∉ I) :
    Disjoint (extract_weighted_indices p ι s) I :=
  by simpa [extract_weighted_indices, Finset.disjoint_left] using h
omit [Fact p.Prime] in
theorem eventually_affine_not_mem_lattice (ι : ℕ ↪ ℕ) (I : Finset prime_measure_index) : ∀ᶠ l in atTop, sum_sq_norm_inner_matrix_mul_vec_eq p (ι l) ∉ I := by
  rw [← Nat.cofinite_eq_atTop]
  exact Tendsto.eventually (f := fun l => sum_sq_norm_inner_matrix_mul_vec_eq p (ι l)) (Function.Injective.tendsto_cofinite
    ((Prod.mk_right_injective _).comp ι.injective)) I.eventually_cofinite_notMem
theorem exists_commuting_unimodular_pair (ι : ℕ ↪ ℕ) {n : ℕ} {B : FilteredNilpotentGenerators} {E : Fin n → characteristic_locus → ZMod p}
    (hE : siegel_uniformization_1 fun ω α => E α ω) (hB : B.Is fun ω α => E α ω) : ∃ g : residue_coordinate_space,
      (∀ d, lattice_atlas_compatible p n d → prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p ι d) = fun ω => ∑ α : Fin n, d α * E α ω) ∧
        g • finite_coordinate_element W (extract_weighted_indices p ι (Finset.range n)) = B.exi_106 W := by
  obtain ⟨g, hg, local_orbit_comparison⟩ := FilteredNilpotentGenerators.exists_residue_approximation effective_bound_of_prime_power_window hB hE (Fin.valEmbedding.trans ι)
  refine ⟨g, fun d hd => ?_, ?_⟩
  · rw [gram_form_basis_expansion hd]
    funext ω
    exact Finset.sum_congr rfl fun α _ => congrArg (d α * ·) (congrFun (hg α) ω)
  · have : extract_weighted_indices p ι (Finset.range n) =
        Finset.univ.image fun α : Fin n => sum_sq_norm_inner_matrix_mul_vec_eq p (Fin.valEmbedding.trans ι α) := by
      ext; simp [extract_weighted_indices, Fin.exists_iff]
    rw [this]
    exact FilteredNilpotentGenerators.counterexample_condition_congr local_orbit_comparison
theorem exists_action_basis_to_nonzero {d : finite_coordinate_space p} (hd : d ≠ 0) : ∃ g : residue_linear_subgroup p, g.1 (e p 0) = d := by
  obtain ⟨φ, hφ, h⟩ := exists_separating_linear_forms ![d] (linearIndependent_unique_iff.2 hd)
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![d] φ hφ h
  exact ⟨g, by simpa using (hg 0).1⟩
theorem measurable_bounded_one : measurable_bounded_on_fundamental_interval p 1 := measurable_bounded_on_fundamental_interval.const 1
variable [W.IsDense]
def nonempty_fundamental_interval_measure (W : prime_measure_space_2 p) [W.IsDense] (ι : ℕ ↪ ℕ) : NormalizedActionData p W.M where
  M₀ := W.M
  mass := W.mass
  a := arithmeticAction_1 W ι
  X := exists_marked_curve_family W ι
  B := (scaled_sum_eq_interval_integral W.mass (exists_marked_curve_family W ι)).some
  φ := int_102.Hom.analytic_at_matrix_of _
  eta_100 _ _ _ := rfl
theorem measure_one_eq_gram_valuation {d : finite_coordinate_space p} (hd : d ≠ 0) : (nonempty_fundamental_interval_measure W ι).F 1 d = witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d) :=
  NormalizedActionData.valuation_matrix_projection_eq _ hd
theorem homotopy_one_eq_chart_value {φ : CommonFormallyEtaleHypersurfaceChart p} (h₀ : φ ≠ 0) {s : Finset ℕ} (hs : BoundedFiltration s φ) :
    (nonempty_fundamental_interval_measure W ι).H 1 φ = chart_index_value W ι s φ :=
  (NormalizedActionData.height_eq_chart_value _ (hs.etale_of_bounded_filtration h₀)).trans (chart_coordinate_eq_index_value hs)
variable {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ)
include hγ
theorem interval_measure_action_invariant (g : residue_linear_subgroup p) {d : finite_coordinate_space p} (hd : d ≠ 0) :
    exists_polynomial_lift_with_support ι g • (nonempty_fundamental_interval_measure W ι).F γ d = (nonempty_fundamental_interval_measure W ι).F γ (g.1 d) := by
  unfold NormalizedActionData.F
  rw [dif_pos hγ, dif_pos hγ]
  exact ((nonempty_fundamental_interval_measure W ι).B.frame_vanishing_and_independence ⟨γ, hγ⟩).equivariant_on_nonzero g d hd
theorem bounded_fundamental_parameter_set {d₀ : finite_coordinate_space p} (h₀ : d₀ ≠ 0) : bou_100 (gram_form_eq_quadratic_of_sum p ι d₀) ((nonempty_fundamental_interval_measure W ι).F γ d₀) := by
  intro g hg
  obtain ⟨I, hI⟩ := g.2
  obtain ⟨i, hi, nonproportional_of_distinct_unit_residues⟩ :=
    ((eventually_lattice_atlas_compatible d₀).and (eventually_forall_ge_atTop.2 (eventually_affine_not_mem_lattice ι I))).exists
  refine NormalizedActionData.etale_chart_induction _ (closed_fiber_cone_fixed_points {g}) i d₀ h₀ hi (fun c d hd hd' => ?_)
    (fun φ hφ h_loc_2392 => ?_) hγ g (Set.mem_singleton g)
  · have ne : c • d₀ + d ≠ 0 := by
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
      have h0 : d₀ l = 0 := Finsupp.notMem_support_iff.1 fun h =>
        (Finset.mem_range.1 (hi h)).not_ge (hd' l hl)
      intro h
      exact Finsupp.mem_support_iff.1 hl (by simpa [h0] using DFunLike.congr_fun h l)
    rintro g rfl
    rw [measure_one_eq_gram_valuation ne, smul_local_observable _ (gram_form_local _)]
    have h_diff_20 : ∀ ω, gram_form_eq_quadratic_of_sum p ι d (g.1.symm ω) = gram_form_eq_quadratic_of_sum p ι d ω := fun ω =>
      gram_form_eq_of_agree fun l hl => coordinate_eq_iff.2 (congrFun (hI.exi_104.1 ω) ⟨_, nonproportional_of_distinct_unit_residues l (hd' l hl)⟩)
    refine congrArg (witt_lift_matrix_condition W) (funext fun ω => ?_)
    have h₁ := congrFun hg ω
    simp only [prime_power_lift_condition_reindex, Function.comp_apply, form_add_period, gram_form_smul] at h₁ ⊢
    rw [h₁, h_diff_20]
  · obtain ⟨n, hn⟩ := (eventually_bounded_filtration hφ).exists
    have hs : BoundedFiltration (Finset.Ico i n) φ := fun l hl => (lt_or_ge l i).elim (h_loc_2392 l) fun h =>
      hn l fun h' => hl (Finset.mem_Ico.2 ⟨h, Finset.mem_range.1 h'⟩)
    rintro g rfl
    rw [homotopy_one_eq_chart_value hφ.1 hs]
    exact extracted_indices_supported _ φ g I hI
      (disjoint_weighted_indices fun l hl => nonproportional_of_distinct_unit_residues l (Finset.mem_Ico.1 hl).1)
omit hγ in
theorem tendsto_scaled_fundamental_measure (W : prime_measure_space_2 p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : ∃ g : ℕ → residue_coordinate_space,
    (∀ d, ∀ᶠ n in atTop, prime_power_lift_condition_reindex (g n) (gram_form_eq_quadratic_of_sum p ι d) = gram_form_eq_quadratic_of_sum p ι' d) ∧ ∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ d, d ≠ 0 →
      Tendsto (fun n => g n • (nonempty_fundamental_interval_measure W ι).F γ d) atTop (𝓝 ((nonempty_fundamental_interval_measure W ι').F γ d)) := by
  have hB : ∀ n, (FilteredNilpotentGenerators.extract_weighted_indices (extract_weighted_indices p ι' (Finset.range n))).Is
      fun ω (α : Fin n) => exists_geometric_bound_of_generators p (ι' α) ω := fun n => by
      show Setoid.ker _ = exists_integral_tuple_of_valuation_bound (extract_weighted_indices p ι' (Finset.range n))
      rw [← ker_finite_coordinate_projection]
      refine Setoid.ext fun ω ω' => ?_
      rw [Setoid.ker_def, Setoid.ker_def, generator_bound_congr, funext_iff]
      simp [Fin.forall_iff]
  choose g hg hneg using fun n => exists_commuting_unimodular_pair (W := W) (E := fun α ω => exists_geometric_bound_of_generators p (ι' α) ω) ι
    (uniformization_row_sum effective_bound_of_prime_power_window (Fin.valEmbedding.trans ι')) (hB n)
  have lim : ∀ d, ∀ᶠ n in atTop, prime_power_lift_condition_reindex (g n) (gram_form_eq_quadratic_of_sum p ι d) = gram_form_eq_quadratic_of_sum p ι' d := fun d =>
    (eventually_lattice_atlas_compatible d).mono fun n hn => (hg n d hn).trans (gram_form_basis_expansion hn).symm
  refine ⟨g, lim, fun γ hγ d hd => ((nonempty_fundamental_interval_measure W ι).normalized_action_pair_condition (nonempty_fundamental_interval_measure W ι') (closed_paired_box_cone_of_limit g) 1 0
    (fun d hd => ?_) (fun φ hφ _ => ?_) hγ).1 d hd⟩
  · have hd : d ≠ 0 := fun h => hd (by simp [lattice_atlas_compatible, h])
    show Tendsto (fun n => g n • (nonempty_fundamental_interval_measure W ι).F 1 d) atTop (𝓝 ((nonempty_fundamental_interval_measure W ι').F 1 d))
    rw [measure_one_eq_gram_valuation hd, measure_one_eq_gram_valuation hd]
    refine tendsto_const_nhds.congr' ((lim d).mono fun n hn => ?_)
    beta_reduce
    rw [smul_local_observable _ (gram_form_local d), hn]
  · show Tendsto (fun n => g n • (nonempty_fundamental_interval_measure W ι).H 1 φ) atTop (𝓝 ((nonempty_fundamental_interval_measure W ι').H 1 φ))
    refine tendsto_const_nhds.congr' ((eventually_bounded_filtration hφ).mono fun n hn => ?_)
    beta_reduce
    rw [homotopy_one_eq_chart_value hφ.1 hn, homotopy_one_eq_chart_value hφ.1 hn, chart_coordinate_sum, (hneg n).trans (one_smul _ _), chart_index_value]
    congr 2
    funext ω d
    exact (congrFun ((hg n d.1 d.2.1).trans (gram_form_basis_expansion d.2.1).symm) ω).symm
omit hγ in
theorem fundamental_measure_index_eq (W : prime_measure_space_2 p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : (nonempty_fundamental_interval_measure W ι).m = (nonempty_fundamental_interval_measure W ι').m := by
  obtain ⟨g, hg, -⟩ := tendsto_scaled_fundamental_measure W ι ι'
  obtain ⟨n, hn, h₀⟩ := ((eventually_all.2 fun v => hg (projective_line_vector_1 v)).and (hg (e p 0))).exists
  have move : ∀ x, x ≠ 0 → prime_power_lift_condition_reindex (g n) (gram_form_eq_quadratic_of_sum p ι x) = gram_form_eq_quadratic_of_sum p ι' x →
      (nonempty_fundamental_interval_measure W ι').F 1 x = g n • (nonempty_fundamental_interval_measure W ι).F 1 x := fun x h0 hx => by
    rw [measure_one_eq_gram_valuation h0, measure_one_eq_gram_valuation h0, smul_local_observable _ (gram_form_local x), hx]
  have line : ∀ v, projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v = projective_line_vector_1 v := fun v => by
    induction v using OnePoint.rec <;> rfl
  refine NormalizedActionData.measure_eq_of_scale_le _ _ ?_ fun l => le_of_eq ?_
  · have h := (nonempty_fundamental_interval_measure W ι').bilinear_form_eq_integral_mul measurable_bounded_one measurable_bounded_one (exponent_ne_zero_1 0)
    rw [move _ (exponent_ne_zero_1 0) h₀, bilinear_form_smul_invariant_1, NormalizedActionData.bilinear_form_eq_integral_mul _ measurable_bounded_one measurable_bounded_one (exponent_ne_zero_1 0)] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (by simpa [Measure.real] using h)
  · simp only [NormalizedActionData.nonnegative_scale, line, isi_100]
    rw [← _root_.dist_smul (g n) _ 0, pri_109, smul_real_place_factor]
    simp only [move _ (basis_add_smul_ne_zero _) (hn _), smul_comm (g n) l]
theorem gram_form_reindex (ι ι' : ℕ ↪ ℕ) {d : finite_coordinate_space p} (hd : d ≠ 0) :
    (nonempty_fundamental_interval_measure W ι').F γ d = transport_along_observable (gram_form_eq_quadratic_of_sum p ι (e p 0)) ((nonempty_fundamental_interval_measure W ι).F γ (e p 0)) (gram_form_eq_quadratic_of_sum p ι' d) := by
  obtain ⟨h, rfl⟩ := exists_action_basis_to_nonzero hd
  obtain ⟨g, hg, lim⟩ := tendsto_scaled_fundamental_measure W ι ι'
  have fix := bounded_fundamental_parameter_set (W := W) (ι := ι) hγ (exponent_ne_zero_1 0)
  obtain ⟨n, hn⟩ := (hg (e p 0)).exists
  have eq : (nonempty_fundamental_interval_measure W ι').F γ (e p 0) = g n • (nonempty_fundamental_interval_measure W ι).F γ (e p 0) := by
    refine tendsto_nhds_unique (lim γ hγ _ (exponent_ne_zero_1 0)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hg (e p 0)] with m hm
    rw [← residue_reindex_eq_smul fix, ← residue_reindex_eq_smul fix, hm, hn]
  rw [← gram_form_equivariant h (e p 0), ← hn, ← interval_measure_action_invariant hγ h (exponent_ne_zero_1 0), eq, smul_smul]
  exact (residue_reindex_eq_smul fix _).symm
end PrimeMeasureEstimates_1

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
