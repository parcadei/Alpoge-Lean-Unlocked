module

public import P.MeasurableBoundedOne_M49086

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.NormalizedActionData
export _root_.Ari_102.PrimeLocalAnalysis.NormalizedActionData (configuration_add_eq_union functional_congr map_smul_of_ne_zero invariant_under_nonzero_smul independence_condition add_independent_shear_invariant)
export _root_.Ari_102.PrimeLocalAnalysis.NormalizedActionData (independence_of_nonneg_pairings measure_compl_ico_eq_zero)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.NormalizedActionData
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.NormalizedActionData.independence_condition
export _root_.Ari_102.PrimeLocalAnalysis.NormalizedActionData.independence_condition (frame_vanishing_and_independence)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.NormalizedActionData.independence_condition
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (Eqv observable_relation joint_observable_condition admissible_point BoxCone Le)
export _root_.Ari_102.PrimeLocalAnalysis (finite_group_approximation_condition EquivariantFiltrationAssignment independent_box_cone_estimate residue_families_compatible prime_power_fiber_scaling_finset_sum box_cone_and_is_closed)
export _root_.Ari_102.PrimeLocalAnalysis (conj' weighted_matrix_condition_smul ker_le_of_observable_relation dist_of_independent_shift projective_linear_combination prime_measure_indices)
export _root_.Ari_102.PrimeLocalAnalysis (equivariant_valuation_assignment local_value_sq_eq thi_100)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
export _root_.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (weight_three_modular_form_comparison siegel_uniformization_comp_equiv)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
export _root_.Ari_102.PrimeLocalAnalysis.bou_100 (mono)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.mem_polar_cone_1
export _root_.Ari_102.PrimeLocalAnalysis.mem_polar_cone_1 (g)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.mem_polar_cone_1
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.finite_group_approximation_condition
export _root_.Ari_102.PrimeLocalAnalysis.finite_group_approximation_condition (box)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.finite_group_approximation_condition
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Renaming
export _root_.Ari_102.PrimeLocalAnalysis.Renaming (reindex_eq_self_of_depends_on)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Renaming
namespace Ari_102.CompatibleLevelOperators.Ari_102.NormalizedMeasureAction
export _root_.Ari_102.NormalizedMeasureAction (IsDense)
end Ari_102.CompatibleLevelOperators.Ari_102.NormalizedMeasureAction
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100 PrimeMeasureEstimates_1

variable {p : ℕ} [Fact p.Prime]

structure CommonMeasureFamily (W : prime_measure_space_2 p) where
  indicator_transform_at_six : (ℝ → ℝ≥0) → (characteristic_locus → ZMod p) → W.M.F
  eqv : ∀ γ, measurable_bounded_on_fundamental_interval p γ → Eqv (indicator_transform_at_six γ)
  m : Measure ℝ
  B : (ℕ ↪ ℕ) → NormalizedActionData p W.M
  multiplicity_eq_commutator_entry : ∀ ι, (B ι).m = m
  link : ∀ ι γ d, measurable_bounded_on_fundamental_interval p γ → d ≠ 0 → (B ι).F γ d = indicator_transform_at_six γ (gram_form_eq_quadratic_of_sum p ι d)
  one : ∀ e, siegel_uniformization_1 e → indicator_transform_at_six 1 e = witt_lift_matrix_condition W e
  finite_support_test : ∀ ι φ i, (∀ l, i ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
    (B ι).H 1 φ = witt_lift_matrix_condition W (chart_kernel_coordinates ι i φ) ⊞₂ finite_coordinate_element W (prime_measure_indices p ι i)

variable {W : prime_measure_space_2 p}

private theorem prime_factor_ne_zero (l : ℕ) : e p l ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

private theorem bilinear_form_smul_invariant (g : residue_coordinate_space) (x y : W.M.F) : MetricCone.matrix_family_bilinear_form (g • x) (g • y) = MetricCone.matrix_family_bilinear_form x y :=
  Fin_101.pairing_map_map _ (W.ratio_multiplier_eq g Unit) x y

private theorem exists_reindex_of_uniform {Γ : Type} [Fintype Γ] {E E' : characteristic_locus → Γ}
    (h : siegel_uniformization_1 E) (h' : siegel_uniformization_1 E') : ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

private theorem exists_residue_reindex_1 {E : characteristic_locus → ZMod p} (hE : siegel_uniformization_1 E) :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 0)) = E :=
  exists_reindex_of_uniform (PrimeMeasureEstimates_1.uniformization_slice (ι := .refl ℕ) (prime_factor_ne_zero 0)) hE

private theorem reindex_gram_form_eq_move (D : CommonMeasureFamily W) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (ι : ℕ ↪ ℕ) {d : finite_coordinate_space p}
    (hd : d ≠ 0) (g : residue_coordinate_space) :
    D.indicator_transform_at_six γ (prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p ι d)) = ((D.B ι).move g).F γ d := by
  rw [NormalizedActionData.move_map, D.link ι γ d hγ hd, D.eqv γ hγ g _ (PrimeMeasureEstimates_1.uniformization_slice hd)]

private theorem indicator_transform_eq_moved_eval (D : CommonMeasureFamily W) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) {E : characteristic_locus → ZMod p} {g : residue_coordinate_space}
    (hg : prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 0)) = E) :
    D.indicator_transform_at_six γ E = ((D.B (.refl ℕ)).move g).F γ (e p 0) := by
  rw [← hg, reindex_gram_form_eq_move D hγ _ (prime_factor_ne_zero 0)]

private theorem independent_of_support_exclusion [NormalizedMeasureAction.IsDense W] (D : CommonMeasureFamily W) {ι : ℕ ↪ ℕ} {I : Finset prime_measure_index}
    (hι : ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq p (ι l) ∉ I) {y : W.M.F} (hy : supported_on_variables I y) : (D.B ι).independence_condition y := by
  refine NormalizedActionData.independence_of_nonneg_pairings (D.B ι) (fun d hd => ?_) (fun φ hφ => ?_)
  · rw [D.link ι 1 d PrimeMeasureEstimates_1.measurable_bounded_one hd, D.one _ (PrimeMeasureEstimates_1.uniformization_slice hd), matrix_family_pairing_comm]
    exact (bilinear_eq_zero_of_disjoint_support (PrimeMeasureEstimates_1.disjoint_weighted_indices fun l _ => hι l)
      (equivariant_valuation_assignment.preserved_under_nonneg_shift _ (PrimeMeasureEstimates_1.uniformization_slice hd)) (PrimeMeasureEstimates_1.supported_of_support_subset subset_rfl) hy).ge
  · obtain ⟨i, hi⟩ := Filter.eventually_atTop.1 hφ.2
    rw [D.finite_support_test ι φ i (fun l hl => hi l hl) hφ.1, matrix_family_pairing_comm]
    exact (bilinear_eq_zero_of_disjoint_support (PrimeMeasureEstimates_1.disjoint_weighted_indices fun l _ => hι l)
      (PrimeMeasureEstimates_1.chart_index_mem_polar_cone (Finset.range i) φ) (PrimeMeasureEstimates_1.extracted_indices_supported _ _) hy).ge

private theorem independent_refl_of_admissible [W.IsDense] (D : CommonMeasureFamily W) {y : W.M.F} (hy : admissible_point y) :
    (D.B (.refl ℕ)).independence_condition y :=
  independent_of_support_exclusion D (I := ∅) (fun _ => by simp) fun g _ _ _ => hy g

private theorem indicator_transform_mem_polar [W.IsDense] (D : CommonMeasureFamily W) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ)
    {E : characteristic_locus → ZMod p} (hE : siegel_uniformization_1 E) : mem_polar_cone_1 (D.indicator_transform_at_six γ E) := by
  intro y hy
  obtain ⟨g, hg⟩ := exists_residue_reindex_1 hE
  have hK := independent_refl_of_admissible D hy
  rw [indicator_transform_eq_moved_eval D hγ hg, NormalizedActionData.move_map, ← hy g, bilinear_form_smul_invariant, MetricCone.matrix_family_pairing_comm,
    (NormalizedActionData.independence_condition.frame_vanishing_and_independence hK hγ).1 (e p 0) (prime_factor_ne_zero 0)]

private theorem gram_form_smul_2 (ι : ℕ ↪ ℕ) (c : ZMod p) (d : finite_coordinate_space p) :
    gram_form_eq_quadratic_of_sum p ι (c • d) = fun ω => c * gram_form_eq_quadratic_of_sum p ι d ω := by
  funext ω
  simp only [gram_form_eq_quadratic_of_sum]
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  simp only [smul_eq_mul, mul_assoc]

private theorem measurable_bounded_smul (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) : measurable_bounded_on_fundamental_interval p (c • γ) :=
  hγ.smul c

private theorem measurable_bounded_add {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') :
    measurable_bounded_on_fundamental_interval p (γ + γ') :=
  hγ.add hγ'

private theorem measurable_bounded_interval_sub {γ γ' : ℝ → ℝ≥0} (hγ' : measurable_bounded_on_fundamental_interval p γ') (hγ : measurable_bounded_on_fundamental_interval p γ) :
    measurable_bounded_on_fundamental_interval p (γ' - γ) :=
  hγ'.fg_adjoin_and_is_transcendence_basis hγ.1

private theorem basis_pair_add_ne_zero : e p 0 + e p 1 ≠ 0 :=
  Finsupp.ne_iff.2 ⟨0, by simp [e]⟩

private theorem gram_form_add (ι : ℕ ↪ ℕ) (d d' : finite_coordinate_space p) :
    gram_form_eq_quadratic_of_sum p ι (d + d') = fun ω => gram_form_eq_quadratic_of_sum p ι d ω + gram_form_eq_quadratic_of_sum p ι d' ω := by
  funext ω
  simp only [gram_form_eq_quadratic_of_sum]
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]

private theorem smul_metric_cone_box (g : residue_coordinate_space) (x y : W.M.F) :
    g • MetricCone.box x y = MetricCone.box (g • x) (g • y) :=
  Fin_101.map_binary_sum _ (W.ratio_multiplier_eq g Unit) x y

private theorem basis_pair_gram_relation :
    Indep (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 0)) (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 1)) :=
  (uniform_pair_iff.1 (PrimeMeasureEstimates_1.uniformization_of_pair_transform PrimeMeasureEstimates_1.linear_independent_pair)).2.2

private theorem valuation_subring_compatibility {x y : (characteristic_locus → ZMod p) → W.M.F}
    (hx : ∀ (g : residue_coordinate_space) {d : finite_coordinate_space p}, d ≠ 0 → x (prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p (.refl ℕ) d)) = g • x (gram_form_eq_quadratic_of_sum p (.refl ℕ) d))
    (hy : ∀ (g : residue_coordinate_space) {d : finite_coordinate_space p}, d ≠ 0 → y (prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p (.refl ℕ) d)) = g • y (gram_form_eq_quadratic_of_sum p (.refl ℕ) d))
    (h : MetricCone.box (x (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 0 + e p 1))) (y (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 1))) =
      MetricCone.box (x (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 0))) (y (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 1)))) :
    Le x y := by
  intro E E' h_loc_17983
  have h0 := PrimeMeasureEstimates_1.uniformization_of_pair_transform (ι := .refl ℕ) (PrimeMeasureEstimates_1.linear_independent_pair (p := p))
  obtain ⟨g, rfl, rfl⟩ := FiniteMeasureModels.weight_three_modular_form_comparison h0.1 h_loc_17983.1 fun c => (h0.2 c).trans (h_loc_17983.2 c).symm
  have hsum : (fun ω => prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 0)) ω + prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 1)) ω) =
      prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 0 + e p 1)) := by
    rw [gram_form_add]; rfl
  rw [hsum, hx g basis_pair_add_ne_zero, hx g (prime_factor_ne_zero 0), hy g (prime_factor_ne_zero 1), ← smul_metric_cone_box,
    ← smul_metric_cone_box, h]

private theorem ae_mem_prime_interval (D : CommonMeasureFamily W) : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by
  rw [ae_iff, ← D.multiplicity_eq_commutator_entry (.refl ℕ)]; exact NormalizedActionData.measure_compl_ico_eq_zero _

namespace CommonMeasureFamily

variable [W.IsDense] (D : CommonMeasureFamily W) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ')
  {e e' : characteristic_locus → ZMod p}

include hγ

theorem smul (he : siegel_uniformization_1 e) (c : ℝ≥0) : D.indicator_transform_at_six (c • γ) e = c • D.indicator_transform_at_six γ e := by
  obtain ⟨g, hg⟩ := exists_residue_reindex_1 he
  rw [indicator_transform_eq_moved_eval D (measurable_bounded_smul c hγ) hg, indicator_transform_eq_moved_eval D hγ hg, NormalizedActionData.map_smul_of_ne_zero _ hγ c (prime_factor_ne_zero 0)]

section Two

include hγ'

theorem add (he : siegel_uniformization_1 e) : D.indicator_transform_at_six (γ + γ') e = D.indicator_transform_at_six γ e ⊞₂ D.indicator_transform_at_six γ' e := by
  obtain ⟨g, hg⟩ := exists_residue_reindex_1 he
  rw [indicator_transform_eq_moved_eval D (measurable_bounded_add hγ hγ') hg, indicator_transform_eq_moved_eval D hγ hg, indicator_transform_eq_moved_eval D hγ' hg,
    NormalizedActionData.configuration_add_eq_union _ hγ hγ' (prime_factor_ne_zero 0)]

theorem independent_sum_matrix_estimate (he : siegel_uniformization_1 e) : matrix_family_bilinear_form (D.indicator_transform_at_six γ e) (D.indicator_transform_at_six γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨g, hg⟩ := exists_residue_reindex_1 he
  rw [indicator_transform_eq_moved_eval D hγ hg, indicator_transform_eq_moved_eval D hγ' hg, NormalizedActionData.bilinear_form_eq_integral_mul _ hγ hγ' (prime_factor_ne_zero 0)]
  exact congrArg (fun m => ∫ μ, (γ μ * γ' μ : ℝ) ∂m) (D.multiplicity_eq_commutator_entry _)

theorem congr (he : siegel_uniformization_1 e) (h : γ =ᵐ[D.m] γ') : D.indicator_transform_at_six γ e = D.indicator_transform_at_six γ' e := by
  obtain ⟨g, hg⟩ := exists_residue_reindex_1 he
  rw [indicator_transform_eq_moved_eval D hγ hg, indicator_transform_eq_moved_eval D hγ' hg,
    NormalizedActionData.functional_congr _ hγ hγ' ((D.multiplicity_eq_commutator_entry (.refl ℕ)).symm ▸ h) (prime_factor_ne_zero 0)]

end Two

omit hγ

theorem exists_bounded_local_ideal_expansion (he : siegel_uniformization_1 e) : D.indicator_transform_at_six 0 e = 0 := by
  rw [show (0 : ℝ → ℝ≥0) = (0 : ℝ≥0) • (1 : ℝ → ℝ≥0) from (zero_smul _ _).symm,
    D.smul PrimeMeasureEstimates_1.measurable_bounded_one he]
  exact MetricCone.zero_smul' _

end CommonMeasureFamily

private theorem indicator_transform_mono [W.IsDense] (D : CommonMeasureFamily W) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ)
    (hγ' : measurable_bounded_on_fundamental_interval p γ') (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    MetricCone.box (D.indicator_transform_at_six γ (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 0 + e p 1))) (D.indicator_transform_at_six γ' (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 1))) =
      MetricCone.box (D.indicator_transform_at_six γ (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 0))) (D.indicator_transform_at_six γ' (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 1))) := by
  have h_loc_10578 := PrimeMeasureEstimates_1.uniformization_slice (ι := .refl ℕ) (prime_factor_ne_zero (p := p) 0)
  have dedekind_valuation := PrimeMeasureEstimates_1.uniformization_slice (ι := .refl ℕ) (prime_factor_ne_zero (p := p) 1)
  have hfix : ∀ {β : ℝ → ℝ≥0}, measurable_bounded_on_fundamental_interval p β →
      PrimeLocalAnalysis.bou_100 (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 1)) (D.indicator_transform_at_six β (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 1))) :=
    fun hβ g hg => by rw [D.eqv _ hβ g _ dedekind_valuation, hg]
  have hshift : finite_group_approximation_condition 0 (D.indicator_transform_at_six γ) (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 1)) id
      (D.indicator_transform_at_six γ (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 1))) :=
    dist_of_independent_shift (D.eqv γ hγ) (hfix hγ) h_loc_10578 basis_pair_gram_relation (by
      simp only [id]
      rw [← gram_form_add, ← D.link _ γ _ hγ basis_pair_add_ne_zero,
        ← D.link _ γ _ hγ (prime_factor_ne_zero 0), ← D.link _ γ _ hγ (prime_factor_ne_zero 1),
        NormalizedActionData.add_independent_shear_invariant _ hγ PrimeMeasureEstimates_1.linear_independent_pair, dist_self])
  have hsub := measurable_bounded_interval_sub hγ' hγ
  have hsplit : D.indicator_transform_at_six γ' (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 1)) =
      MetricCone.box (D.indicator_transform_at_six γ (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 1))) (D.indicator_transform_at_six (γ' - γ) (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 1))) := by
    rw [← D.add hγ hsub dedekind_valuation,
      D.congr (measurable_bounded_add hγ hsub) hγ' dedekind_valuation
        ((ae_mem_prime_interval D).mono fun μ hμ => add_tsub_cancel_of_le (h μ hμ))]
  rw [gram_form_add, hsplit]
  exact dist_le_zero.1
    (finite_group_approximation_condition.box ⟨D.eqv γ hγ, fun _ hE => indicator_transform_mem_polar D hγ hE⟩ (hfix hγ) (hfix hsub) hshift _ h_loc_10578
      basis_pair_gram_relation)

private theorem reindex_mul {Γ : Type} (g h : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex (g * h) Z = prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex h Z) := rfl

private theorem transport_reindex_eq_smul {X Γ : Type} [MulAction residue_coordinate_space X] {E₀ : characteristic_locus → Γ} {y : X} (hy : bou_100 E₀ y) (g : residue_coordinate_space) :
    transport_along_observable E₀ y (prime_power_lift_condition_reindex g E₀) = g • y := by
  have h : ∃ k : residue_coordinate_space, prime_power_lift_condition_reindex k E₀ = prime_power_lift_condition_reindex g E₀ := ⟨g, rfl⟩
  rw [transport_along_observable, dite_eq_left h]
  have hfix : prime_power_lift_condition_reindex (g⁻¹ * h.choose) E₀ = E₀ := by
    rw [reindex_mul, h.choose_spec, ← reindex_mul, inv_mul_cancel]; rfl
  rw [← mul_inv_cancel_left g h.choose, mul_smul, hy _ hfix]

private theorem uniformization_coord {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → characteristic_locus → Γ}
    (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ) : siegel_uniformization_1 (E a) :=
  (uniform_pair_iff.1 (FiniteMeasureModels.siegel_uniformization_comp_equiv hE (Equiv.piSplitAt a fun _ => Γ))).1

private theorem joint_observable_of_uniformization {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → characteristic_locus → Γ}
    (hE : siegel_uniformization_1 fun ω α => E α ω) : joint_observable_condition E := by
  refine ⟨fun α => (uniformization_coord hE α).1, fun c => ?_⟩
  rw [show (fun ω => ∀ α, E α ω = c α) = fun ω => (fun α => E α ω) = c from
    funext fun ω => propext funext_iff.symm, hE.2 c,
    Finset.prod_congr rfl fun α _ => (uniformization_coord hE α).2 (c α)]
  simp

private theorem indep_const_of_loc {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) : Indep Z fun _ : characteristic_locus => () :=
  ⟨int_109, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [thi_100]⟩

private theorem measurable_bounded_zero {p : ℕ} : measurable_bounded_on_fundamental_interval p 0 :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩

private theorem int_101 {p : ℕ} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') :
    Integrable (fun μ => (γ μ : ℝ) * γ' μ) m := by
  obtain ⟨B, hB⟩ := hγ.2
  obtain ⟨B', hB'⟩ := hγ'.2
  refine Integrable.of_bound ((hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real).aestronglyMeasurable)
    (B * B' : ℝ≥0) ((show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from ae_iff.2 hm).mono fun μ hμ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' (hB ⟨μ, hμ, rfl⟩) (hB' ⟨μ, hμ, rfl⟩)

private theorem smul_finset_sum_character {X : Type} [MetricSpace X] [Ari_102.MetricCone X] [Ari_102.Had_100 X] {σ : Type}
    (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s fun i => c • u i := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => exact Ari_102.MetricCone.smul_zero_1 c
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, Ari_102.MetricCone.smul_metric_cone_box, ih]

private theorem depends_on_pair_union {Γ Δ : Type} {X : characteristic_locus → Γ} {Y : characteristic_locus → Δ} {J I : Set prime_measure_index}
    (hX : DependsOn X J) (hY : DependsOn Y I) : DependsOn (exi_114 X Y) (J ∪ I) :=
  fun _ _ h => Prod.ext (hX fun i hi => h i (Or.inl hi)) (hY fun i hi => h i (Or.inr hi))

private theorem loc_pair_1 {Γ Δ : Type} {X : characteristic_locus → Γ} {Y : characteristic_locus → Δ} (hX : Loc X) (hY : Loc Y) : Loc (exi_114 X Y) :=
  hX.elim fun J blo_104 => hY.elim fun I hI => ⟨J ∪ I, by simpa using depends_on_pair_union blo_104 hI⟩

private theorem supported_of_bounded_parameter {Γ : Type} {Z : characteristic_locus → Γ} {I : Finset prime_measure_index}
    (int_109 : DependsOn Z (I : Set prime_measure_index)) {y : W.M.F} (hy : bou_100 Z y) : supported_on_variables I y :=
  fun g _ hg hI => hy g (Renaming.reindex_eq_self_of_depends_on hg hI.symm int_109)

private theorem projective_combination_ne_zero (v : OnePoint (ZMod p)) : projective_linear_combination_1 p (e p 0) (e p 1) v ≠ 0 := by
  match v with
  | none => exact Finsupp.single_ne_zero.2 one_ne_zero
  | some s => exact fun h => by simpa [projective_linear_combination_1, e] using congrArg (fun d : finite_coordinate_space p => d 0) h

private theorem gram_form_linear_combination (ι : ℕ ↪ ℕ) (v : OnePoint (ZMod p)) :
    gram_form_eq_quadratic_of_sum p ι (projective_linear_combination_1 p (e p 0) (e p 1) v) = projective_linear_combination (gram_form_eq_quadratic_of_sum p ι (e p 0)) (gram_form_eq_quadratic_of_sum p ι (e p 1)) v := by
  funext ω
  match v with
  | none => rfl
  | some s =>
    simp only [projective_linear_combination_1, projective_linear_combination, ZMod.natCast_zmod_val]
    rw [PrimeMeasureEstimates_1.sum_assignment_terms, map_add, map_smul, ← PrimeMeasureEstimates_1.sum_assignment_terms, ← PrimeMeasureEstimates_1.sum_assignment_terms, smul_eq_mul]

private theorem finset_sum_character_eq_single {X σ : Type} [MetricSpace X] [Ari_102.MetricCone X] [Ari_102.Had_100 X]
    [DecidableEq σ] {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X} (hu : ∀ i, i ≠ a → u i = 0) :
    prime_power_fiber_scaling_finset_sum s u = u a := by
  have key : ∀ l : List σ, l.Nodup →
      (l.map u).foldr (fun x y => Ari_102.MetricCone.box x y) 0 = if a ∈ l then u a else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons b l ih =>
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      by_cases h : b = a
      · subst h; simp [hb, ih hl, Ari_102.MetricCone.box_zero_eq_top]
      · simp [Ne.symm h, hu b h, ih hl, Ari_102.MetricCone.zero_box_add_1]
  simpa [prime_power_fiber_scaling_finset_sum, ha] using key _ s.nodup_toList

private theorem box_cone_indicator_range {p : ℕ} [Fact (Nat.Prime p)] {W : prime_measure_space_2 p}
    [Ari_102.NormalizedMeasureAction.IsDense W] (D : CommonMeasureFamily W) {e : characteristic_locus → ZMod p} (he : siegel_uniformization_1 e) :
    BoxCone {x | ∃ γ, measurable_bounded_on_fundamental_interval p γ ∧ x = D.indicator_transform_at_six γ e} where
  zero := ⟨0, measurable_bounded_zero, (D.exists_bounded_local_ideal_expansion he).symm⟩
  smul c := by rintro _ ⟨γ, hγ, rfl⟩; exact ⟨c • γ, measurable_bounded_smul c hγ, (D.smul hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', measurable_bounded_add hγ hγ', (D.add hγ hγ' he).symm⟩

private theorem bounded_indicator_transform_of_uniformization {p : ℕ} [Fact (Nat.Prime p)] {W : prime_measure_space_2 p} (D : CommonMeasureFamily W)
    {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) {e : characteristic_locus → ZMod p} (he : siegel_uniformization_1 e) : bou_100 e (D.indicator_transform_at_six γ e) :=
  fun g hg => by rw [D.eqv γ hγ g e he, hg]

theorem exists_indep_uniform_split [W.IsDense] : Nonempty (CommonMeasureFamily W) := by
  have hU := PrimeMeasureEstimates_1.uniformization_slice (ι := .refl ℕ) (prime_factor_ne_zero (p := p) 0)
  have h_loc_17295 : ∀ γ, measurable_bounded_on_fundamental_interval p γ → bou_100 (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 0)) ((PrimeMeasureEstimates_1.nonempty_fundamental_interval_measure W (.refl ℕ)).F γ (e p 0)) :=
    fun γ hγ => PrimeMeasureEstimates_1.bounded_fundamental_parameter_set hγ (prime_factor_ne_zero 0)
  exact ⟨{
    indicator_transform_at_six := fun γ => transport_along_observable (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 0)) ((PrimeMeasureEstimates_1.nonempty_fundamental_interval_measure W (.refl ℕ)).F γ (e p 0))
    eqv := fun γ hγ g E hE => by
      obtain ⟨k, rfl⟩ := exists_reindex_of_uniform hU hE
      rw [transport_reindex_eq_smul (h_loc_17295 γ hγ), ← reindex_mul, transport_reindex_eq_smul (h_loc_17295 γ hγ), mul_smul]
    m := (PrimeMeasureEstimates_1.nonempty_fundamental_interval_measure W (.refl ℕ)).m
    B := PrimeMeasureEstimates_1.nonempty_fundamental_interval_measure W
    multiplicity_eq_commutator_entry := fun ι => PrimeMeasureEstimates_1.fundamental_measure_index_eq W ι (.refl ℕ)
    link := fun ι γ d hγ hd => PrimeMeasureEstimates_1.gram_form_reindex hγ (.refl ℕ) ι hd
    one := fun E hE => by
      obtain ⟨g, rfl⟩ := exists_reindex_of_uniform hU hE
      rw [transport_reindex_eq_smul (h_loc_17295 1 PrimeMeasureEstimates_1.measurable_bounded_one) g,
        PrimeMeasureEstimates_1.measure_one_eq_gram_valuation (prime_factor_ne_zero 0), smul_local_observable g hU.1]
    finite_support_test := fun ι φ i hφ eva_108 =>
      PrimeMeasureEstimates_1.homotopy_one_eq_chart_value eva_108 (PrimeMeasureEstimates_1.bounded_range_iff_tail_zero.2 hφ) }⟩

namespace CommonMeasureFamily

variable [W.IsDense] (D : CommonMeasureFamily W) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ')
  {e e' : characteristic_locus → ZMod p}

private def exi_110 {σ : Type} [Fintype σ] (i : σ ↪ ℕ) : (σ → ZMod p) →ₗ[ZMod p] finite_coordinate_space p :=
  Fintype.linearCombination (ZMod p) fun α => Finsupp.single (i α) 1

include hγ

theorem equivariant_filtration_assignment_of_approx : EquivariantFiltrationAssignment (D.indicator_transform_at_six γ) := ⟨D.eqv γ hγ, fun _ hE => indicator_transform_mem_polar D hγ hE⟩

theorem exists_adjoin_coeffs_of_valuation_cover (he : siegel_uniformization_1 e) {c : ZMod p} (hc : c ≠ 0) : D.indicator_transform_at_six γ (fun ω => c * e ω) = D.indicator_transform_at_six γ e := by
  obtain ⟨g, hg⟩ := exists_residue_reindex_1 he
  subst hg
  have hc' : (fun ω => c * prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p (.refl ℕ) (PrimeLocalAnalysis.e p 0)) ω) =
      prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p (.refl ℕ) (c • PrimeLocalAnalysis.e p 0)) := by
    rw [gram_form_smul_2]; rfl
  rw [hc', reindex_gram_form_eq_move D hγ _ (smul_ne_zero hc (prime_factor_ne_zero 0)),
    reindex_gram_form_eq_move D hγ _ (prime_factor_ne_zero 0), NormalizedActionData.invariant_under_nonzero_smul _ hγ hc]

section Two

include hγ'

theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le (D.indicator_transform_at_six γ) (D.indicator_transform_at_six γ') :=
  valuation_subring_compatibility (fun g _ hd => (D.eqv γ hγ g _ (PrimeMeasureEstimates_1.uniformization_slice hd)).symm)
    (fun g _ hd => (D.eqv γ' hγ' g _ (PrimeMeasureEstimates_1.uniformization_slice hd)).symm)
    (indicator_transform_mono D hγ hγ' h)

end Two

theorem paired_integrals_eq_diagonal (he : siegel_uniformization_1 e) : matrix_family_bilinear_form (witt_lift_matrix_condition W e) (D.indicator_transform_at_six γ e) = ∫ μ, (γ μ : ℝ) ∂D.m := by
  have h := D.independent_sum_matrix_estimate PrimeMeasureEstimates_1.measurable_bounded_one hγ he
  rw [D.one e he] at h
  simpa using h

theorem indicator_transform_le_smul {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : Le (D.indicator_transform_at_six γ) fun e => ϱ • witt_lift_matrix_condition W e := by
  have h_loc_1054 := measurable_bounded_smul ϱ (PrimeMeasureEstimates_1.measurable_bounded_one (p := p))
  refine valuation_subring_compatibility (fun g _ hd => (D.eqv γ hγ g _ (PrimeMeasureEstimates_1.uniformization_slice hd)).symm)
    (fun g d _ => ?_) ?_
  · rw [← smul_local_observable g (PrimeMeasureEstimates_1.gram_form_local d)]; exact (Fin_101.map_cone_smul _ (W.ratio_multiplier_eq g Unit) _ _).symm
  · have dedekind_valuation := PrimeMeasureEstimates_1.uniformization_slice (ι := .refl ℕ) (prime_factor_ne_zero (p := p) 1)
    rw [← D.one _ dedekind_valuation, ← D.smul PrimeMeasureEstimates_1.measurable_bounded_one dedekind_valuation]
    exact indicator_transform_mono D hγ h_loc_1054 fun μ hμ => by simpa using h μ hμ

omit hγ

theorem fundamental_measure_spec : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have h_loc_17422 : D.m.real Set.univ = Real.log p := by
    have hU := PrimeMeasureEstimates_1.uniformization_slice (ι := .refl ℕ) (prime_factor_ne_zero (p := p) 0)
    have h := D.independent_sum_matrix_estimate PrimeMeasureEstimates_1.measurable_bounded_one PrimeMeasureEstimates_1.measurable_bounded_one hU
    rw [D.one _ hU, MetricCone.pairing_self_eq_norm_sq, local_value_sq_eq hU.1] at h
    simp only [Pi.one_apply, NNReal.coe_one, mul_one, integral_const, smul_eq_mul] at h
    rw [← h, H, finsum_eq_sum_of_fintype]
    simp only [hU.2, ZMod.card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog,
      one_div, Real.log_inv]
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    field_simp
  refine ⟨⟨lt_top_iff_ne_top.2 fun htop => ?_⟩, D.multiplicity_eq_commutator_entry (.refl ℕ) ▸ NormalizedActionData.measure_compl_ico_eq_zero _, h_loc_17422⟩
  rw [measureReal_def, htop, ENNReal.toReal_top] at h_loc_17422
  exact (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)).ne h_loc_17422

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod p} (hE : siegel_uniformization_1 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧ (∀ γ α, measurable_bounded_on_fundamental_interval p γ → D.indicator_transform_at_six γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, mem_polar_cone_1 x ∧ bou_100 (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, measurable_bounded_on_fundamental_interval p (γ α)) ∧ x = prime_power_fiber_scaling_finset_sum Finset.univ fun α => D.indicator_transform_at_six (γ α) (E α) := by
  have hu : ∀ α, siegel_uniformization_1 (E α) := uniformization_coord hE
  obtain ⟨hfin, hsupp, -⟩ := D.fundamental_measure_spec
  have h0 : bou_100 (fun _ : characteristic_locus => ()) (0 : W.M.F) :=
    fun g _ => (fixed_points_box_cone_is_closed Set.univ).1.zero g (Set.mem_univ g)
  let S : (σ → ℝ → ℝ≥0) → W.M.F := fun γ => prime_power_fiber_scaling_finset_sum Finset.univ fun α => D.indicator_transform_at_six (γ α) (E α)
  have prod : ∀ γ γ' : σ → ℝ → ℝ≥0, (∀ α, measurable_bounded_on_fundamental_interval p (γ α)) → (∀ α, measurable_bounded_on_fundamental_interval p (γ' α)) → mem_polar_cone_1 (S γ) ∧
      matrix_family_bilinear_form (S γ) (S γ') = ∑ α, matrix_family_bilinear_form (D.indicator_transform_at_six (γ α) (E α)) (D.indicator_transform_at_six (γ' α) (E α)) ∧ S γ ⊞₂ S γ' = S (γ + γ') := by
    intro γ γ' hγ hγ'
    obtain ⟨hN, -, hip, height_bound_scaled_monomial⟩ := independent_box_cone_estimate (joint_observable_of_uniformization hE) (indep_const_of_loc hE.1)
      (fun α => box_cone_indicator_range D (hu α))
      (by rintro α _ ⟨β, hβ, rfl⟩; exact ⟨(D.equivariant_filtration_assignment_of_approx hβ).preserved_under_nonneg_shift _ (hu α), bounded_indicator_transform_of_uniformization D hβ (hu α)⟩)
      (x := fun α => D.indicator_transform_at_six (γ α) (E α)) (x' := fun α => D.indicator_transform_at_six (γ' α) (E α))
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) h0 h0
    simp only [Ari_102.MetricCone.box_zero_eq_top, Ari_102.MetricCone.bilinear_form_zero_right, add_zero] at hip
    exact ⟨hN, hip, height_bound_scaled_monomial.trans
      (congrArg _ (funext fun α => (D.add (hγ α) (hγ' α) (hu α)).symm))⟩
  refine ⟨{x | ∃ γ : σ → ℝ → ℝ≥0, (∀ α, measurable_bounded_on_fundamental_interval p (γ α)) ∧ x = S γ}, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_,
    fun x hx => hx⟩
  · refine ⟨fun _ => 0, fun _ => measurable_bounded_zero, ?_⟩
    simpa [S, D.exists_bounded_local_ideal_expansion (hu _), Ari_102.MetricCone.nnreal_zero_smul] using
      smul_finset_sum_character (0 : ℝ≥0) Finset.univ fun _ : σ => (0 : W.M.F)
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨fun α => c • γ α, fun α => measurable_bounded_smul c (hγ α), (smul_finset_sum_character _ _ _).trans
      (congrArg _ (funext fun α => (D.smul (hγ α) (hu α) c).symm))⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun α => measurable_bounded_add (hγ α) (hγ' α), (prod γ γ' hγ hγ').2.2⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨β, hβ, rfl⟩
    have hs : ∀ α, measurable_bounded_on_fundamental_interval p ((γ + γ') α) := fun α => measurable_bounded_add (hγ α) (hγ' α)
    rw [(prod γ γ' hγ hγ').2.2, (prod β _ hβ hs).2.1, (prod β γ hβ hγ).2.1, (prod β γ' hβ hγ').2.1,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [D.independent_sum_matrix_estimate (hβ α) (hs α) (hu α), D.independent_sum_matrix_estimate (hβ α) (hγ α) (hu α),
      D.independent_sum_matrix_estimate (hβ α) (hγ' α) (hu α), ← integral_add
        (int_101 hsupp (hβ α) (hγ α)) (int_101 hsupp (hβ α) (hγ' α))]
    exact integral_congr_ae
      (.of_forall fun μ => by simp only [Pi.add_apply, NNReal.coe_add, mul_add])
  · intro γ α hγ
    refine ⟨fun β => if β = α then γ else 0, fun β => by dsimp only; split_ifs; exacts [hγ, measurable_bounded_zero], ?_⟩
    simp only [S]
    rw [finset_sum_character_eq_single (Finset.mem_univ α) fun β h => by simp [h, D.exists_bounded_local_ideal_expansion (hu β)]]
    simp
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, fun g hg => (fixed_points_box_cone_is_closed {g | prime_power_lift_condition_reindex g (fun ω α => E α ω) =
      fun ω α => E α ω}).1.prime_power_fiber_scaling_finset_sum (fun α _ g hg => bou_100.mono (bounded_indicator_transform_of_uniformization D (hγ α) (hu α))
        (fun ω ω' h => congrFun h α) g hg) g hg⟩

private theorem exists_compatible_lattice_value_one {n : ℕ} {φ : CommonFormallyEtaleHypersurfaceChart p} (hn : ∀ l, n ≤ l → φ (Finsupp.single l 1) = 0)
    (h₀ : φ ≠ 0) : ∃ d, lattice_atlas_compatible p n d ∧ φ d = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, φ (Finsupp.single l 1) ≠ 0 := by
    by_contra! h
    exact h₀ (Finsupp.lhom_ext' fun a => LinearMap.ext_ring (by simpa using h a))
  refine ⟨(φ (Finsupp.single l 1))⁻¹ • Finsupp.single l 1, fun k hk => Finset.mem_range.2 ?_, by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hl]⟩
  rw [show k = l by simpa using Finsupp.support_single_subset (Finsupp.support_smul hk)]
  exact not_le.1 fun h => hl (hn l h)

private theorem gram_form_basis_expansion {n : ℕ} (φ : CommonFormallyEtaleHypersurfaceChart p) {d : finite_coordinate_space p} (hd : lattice_atlas_compatible p n d) :
    φ d = ∑ α : Fin n, d α * φ (Finsupp.single α 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => d l * φ (Finsupp.single l 1)) n]
  conv_lhs => rw [← Finsupp.sum_single d]
  rw [map_finsuppSum, Finsupp.sum_of_support_subset d hd _ (by simp)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show Finsupp.single l (d l) = d l • Finsupp.single l 1 by simp, map_smul, smul_eq_mul]

private theorem pairing_eq_smul_unit {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ)
    {ϱ : ℝ≥0} (hle : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) {d : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ)
    (hd : φ d = 1) : B.H γ φ = ϱ • B.H 1 φ ⊞₂ B.F ((fun _ => ϱ) - γ) d := by
  set r : ℝ → ℝ≥0 := (fun _ => ϱ) - γ with h_arg_1849
  have hr : measurable_bounded_on_fundamental_interval p r := (measurable_bounded_on_fundamental_interval.const ϱ).fg_adjoin_and_is_transcendence_basis hγ.1
  have hs : measurable_bounded_on_fundamental_interval p (γ + r) := hγ.add hr
  have hc : measurable_bounded_on_fundamental_interval p (ϱ • (1 : ℝ → ℝ≥0)) := PrimeMeasureEstimates_1.measurable_bounded_one.smul ϱ
  have h : (fun μ => ((γ + r) μ : ℝ)) =ᵐ[B.m] fun μ => ((ϱ • 1 : ℝ → ℝ≥0) μ : ℝ) := by
    filter_upwards [(ae_iff.2 B.measure_compl_ico_eq_zero : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p)] with μ hμ
    simp [h_arg_1849, add_tsub_cancel_of_le (hle μ hμ)]
  have hH : B.H (γ + r) φ = B.H (ϱ • 1) φ := by
    have e1 := integral_congr_ae (h.mul h)
    have e2 := integral_congr_ae (h.mul (EventuallyEq.refl _ fun μ => ((ϱ • 1 : ℝ → ℝ≥0) μ : ℝ)))
    simp only [Pi.mul_apply] at e1 e2
    refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, B.pairing_eq_integral_mul hs hs hφ, B.pairing_eq_integral_mul hc hc hφ, B.pairing_eq_integral_mul hs hc hφ]
    linarith
  obtain ⟨K, hK, hmem, -⟩ := B.exists_pairing_cone_of_dual_family (fun _ : Unit => d) (fun _ => φ) (fun _ => hφ)
    (fun _ _ => by simp [hd])
  have h_loc_8599 : B.F r d ⊞₂ B.H r φ = 0 := B.adj_100 hr hφ (by rw [hd]; exact one_ne_zero)
  rw [← B.h_smul PrimeMeasureEstimates_1.measurable_bounded_one ϱ hφ, ← hH, B.chart_measure_add hγ hr hφ,
    hK.indep_pair_reassoc (hmem γ () hγ).2 (hmem r () hr).2 (hmem r () hr).1, binary_sum_comm (B.H r φ), h_loc_8599, box_zero_eq_top]

private theorem valuation_matrix_linear_coordinates {n : ℕ} {E : Fin n → characteristic_locus → ZMod p} (φ : CommonFormallyEtaleHypersurfaceChart p)
    {Z : characteristic_locus → hyp (Finset.range n) φ → ZMod p} (int_109 : ∀ ω d, Z ω d = ∑ α : Fin n, d.1 α * E α ω) :
    witt_lift_matrix_condition W Z = witt_lift_matrix_condition W fun ω (a : {a : Fin n → ZMod p // ∑ α, a α * φ (Finsupp.single α 1) = 0}) =>
      ∑ α, a.1 α * E α ω := by
  refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => funext fun d => ?_) (fun ω ω' h => funext fun a => ?_)
  · rw [int_109, int_109]
    exact congrFun h ⟨fun α => d.1 α, (gram_form_basis_expansion φ d.2.1).symm.trans d.2.2⟩
  · set v : finite_coordinate_space p := exi_110 Fin.valEmbedding a.1 with wed_100
    have h_loc_18213 : ∀ α : Fin n, v α = a.1 α := fun α => by
      simp [wed_100, exi_110, Fintype.linearCombination_apply, Finsupp.single_apply, Fin.val_inj]
    have h_analytic_42 : lattice_atlas_compatible p n v := fun l hl => by
      rw [wed_100, exi_110, Fintype.linearCombination_apply] at hl
      obtain ⟨α, -, hα⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hl)
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hα))]
      exact Finset.mem_range.2 α.2
    simpa only [int_109, h_loc_18213] using
      congrFun h ⟨v, h_analytic_42, by rw [gram_form_basis_expansion φ h_analytic_42]; simpa only [h_loc_18213] using a.2⟩

theorem lattice_atlas_interval_bound {n : ℕ} {B : FilteredNilpotentGenerators} {E : Fin n → characteristic_locus → ZMod p} (hE : siegel_uniformization_1 fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ B' : NormalizedActionData p W.M, B'.m = D.m ∧
      (∀ γ (d : finite_coordinate_space p), measurable_bounded_on_fundamental_interval p γ → d ≠ 0 → lattice_atlas_compatible p n d → B'.F γ d = D.indicator_transform_at_six γ fun ω => ∑ α : Fin n, d α * E α ω) ∧
      (∀ φ : CommonFormallyEtaleHypersurfaceChart p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        witt_lift_matrix_condition W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
          B.exi_106 W) ∧
      ∀ γ (φ : CommonFormallyEtaleHypersurfaceChart p), measurable_bounded_on_fundamental_interval p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        mem_polar_cone_1 (B'.H γ φ) ∧ B.power_series_evaluation_condition (B'.H γ φ) := by
  obtain ⟨g, hg, hneg⟩ := exists_commuting_unimodular_pair (W := W) (.refl ℕ) hE hB
  set B' := (D.B (.refl ℕ)).move g with hB'
  have hF : ∀ γ (d : finite_coordinate_space p), measurable_bounded_on_fundamental_interval p γ → d ≠ 0 → lattice_atlas_compatible p n d →
      B'.F γ d = D.indicator_transform_at_six γ fun ω => ∑ α : Fin n, d α * E α ω := fun γ d hγ hd hdn => by
    rw [hB', NormalizedActionData.move_map, D.link _ γ d hγ hd, D.eqv γ hγ g _ (uniformization_slice hd), hg d hdn]
  have hH : ∀ φ : CommonFormallyEtaleHypersurfaceChart p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
      witt_lift_matrix_condition W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) =>
        ∑ α, d.1 α * E α ω) ⊞₂ B.exi_106 W := fun φ hn h₀ => by
    rw [hB', NormalizedActionData.move_height_eq, show (D.B (.refl ℕ)).H 1 φ = chart_index_value W (.refl ℕ) (Finset.range n) φ from
      D.finite_support_test _ φ n hn h₀, chart_coordinate_sum, hneg]
    exact congrArg (· ⊞₂ B.exi_106 W) (valuation_matrix_linear_coordinates φ fun ω d => congrFun (hg d.1 d.2.1) ω)
  have h_loc_8305 : ∀ {Γ : Type} {Z : characteristic_locus → Γ}, observable_relation Z (fun ω α => E α ω) → B.filtered_generator_condition_1 Z := fun h =>
    hB.ge.trans (ker_le_of_observable_relation h)
  have coefficient_linear_map_3 : ∀ (c : Fin n → ZMod p), observable_relation (fun ω => ∑ α, c α * E α ω) (fun ω α => E α ω) :=
    fun c ω ω' h => Finset.sum_congr rfl fun α _ => by rw [show E α ω = E α ω' from congrFun h α]
  refine ⟨B', D.multiplicity_eq_commutator_entry _, hF, hH, fun γ φ hγ hn h₀ => ⟨?_, ?_⟩⟩
  · rw [hB', NormalizedActionData.move_height_eq]
    refine mem_polar_cone_1.g (fun y hy => (matrix_family_pairing_comm _ _).trans_le ?_) g
    exact ((NormalizedActionData.independence_condition.frame_vanishing_and_independence (independent_refl_of_admissible D hy) hγ).2.1 φ ((bounded_range_iff_tail_zero.2 hn).etale_of_bounded_filtration h₀)).le
  · obtain ⟨ϱ, h_loc_1054⟩ := hγ.2
    obtain ⟨d, h_le_1245, exists_normalized_moment_derivative⟩ := exists_compatible_lattice_value_one hn h₀
    have has_matrix_derivative_at_ratio : d ≠ 0 := by rintro rfl; simp at exists_normalized_moment_derivative
    have hr : measurable_bounded_on_fundamental_interval p ((fun _ => ϱ) - γ) := (measurable_bounded_on_fundamental_interval.const ϱ).fg_adjoin_and_is_transcendence_basis hγ.1
    rw [pairing_eq_smul_unit B' hγ (fun μ hμ => h_loc_1054 ⟨μ, hμ, rfl⟩) ((bounded_range_iff_tail_zero.2 hn).etale_of_bounded_filtration h₀) exists_normalized_moment_derivative, hH φ hn h₀,
      hF _ d hr has_matrix_derivative_at_ratio h_le_1245]
    have hcone := (box_cone_and_is_closed (X := W.M.F) B).1
    refine hcone.box _ (hcone.smul ϱ _ (hcone.box _ ?_ _ B.power_series_evaluation_conditions.2)) _ ?_
    · exact (bounded_parameter_set_of_loc (hE.1.smooth_curve_pair_function fun ω ω' h => funext fun a => coefficient_linear_map_3 a.1 ω ω' h)).on
        (h_loc_8305 fun ω ω' h => funext fun a => coefficient_linear_map_3 a.1 ω ω' h)
    · exact ((D.eqv _ hr).exists_base_coordinates_of_galois_stable_line (hg d h_le_1245 ▸ (uniformization_slice has_matrix_derivative_at_ratio).prime_power_lift_condition_reindex g)).on (h_loc_8305 (coefficient_linear_map_3 fun α => d α))

theorem bounded_parameter_restriction {Δ : Type} {Z : characteristic_locus → Δ} (he : siegel_uniformization_1 (exi_114 e e')) (int_109 : Indep (exi_114 e e') Z) {γ} (hγ : measurable_bounded_on_fundamental_interval p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, bou_100 Z (y v)) (s) :
    real_place_factor p N (fun v => D.indicator_transform_at_six γ (projective_linear_combination e e' v) ⊞₂ y v) s =
      real_place_factor p N (fun v => D.indicator_transform_at_six γ (projective_linear_combination e e' v)) s ⊞₂ real_place_factor p N y s := by
  obtain ⟨I, hI⟩ := int_109.2.1
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 (PrimeMeasureEstimates_1.eventually_affine_not_mem_lattice (Function.Embedding.refl ℕ) I)
  let ι : ℕ ↪ ℕ := addRightEmbedding k
  have hι : ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq p (ι l) ∉ I := fun l => hk _ (Nat.le_add_left k l)
  have hsupp : ∀ n ∈ ({0, 1} : Finset ℕ), (PrimeLocalAnalysis.e p n).support ⊆ {0, 1} := fun n hn =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hn)
  have h_linIndep_45 : DependsOn (exi_114 (gram_form_eq_quadratic_of_sum p ι (PrimeLocalAnalysis.e p 0)) (gram_form_eq_quadratic_of_sum p ι (PrimeLocalAnalysis.e p 1)))
      (PrimeMeasureEstimates_1.extract_weighted_indices p ι {0, 1} : Set prime_measure_index) := by
    simpa using depends_on_pair_union (PrimeMeasureEstimates_1.gram_valuation_weighted_indices (ι := ι) (hsupp 0 (by simp)))
      (PrimeMeasureEstimates_1.gram_valuation_weighted_indices (ι := ι) (hsupp 1 (by simp)))
  have h_le_8549 := indep_of_disjoint_supports h_linIndep_45 hI (PrimeMeasureEstimates_1.disjoint_weighted_indices fun l _ => hι l)
  have h_loc_7251 := PrimeMeasureEstimates_1.uniformization_of_pair_transform (ι := ι) (PrimeMeasureEstimates_1.linear_independent_pair (p := p))
  have h_loc_11455 : residue_families_compatible (exi_114 (exi_114 (gram_form_eq_quadratic_of_sum p ι (PrimeLocalAnalysis.e p 0)) (gram_form_eq_quadratic_of_sum p ι (PrimeLocalAnalysis.e p 1))) Z) (exi_114 (exi_114 e e') Z) := by
    rintro ⟨a, z⟩
    simp only [Prod.mk.injEq]
    rw [h_le_8549.2.2 a z, int_109.2.2 a z, h_loc_7251.2 a, he.2 a]
  obtain ⟨g, hg, h_lt_599⟩ := FiniteMeasureModels.weight_three_modular_form_comparison (loc_pair_1 h_loc_7251.1 int_109.2.1)
    (loc_pair_1 he.1 int_109.2.1) h_loc_11455
  have hF : ∀ v, ((D.B ι).move g).F γ (projective_linear_combination_1 p (PrimeLocalAnalysis.e p 0) (PrimeLocalAnalysis.e p 1) v) = D.indicator_transform_at_six γ (projective_linear_combination e e' v) := fun v => by
    rw [NormalizedActionData.move_map, D.link ι γ _ hγ (projective_combination_ne_zero v),
      D.eqv γ hγ g _ (PrimeMeasureEstimates_1.uniformization_slice (projective_combination_ne_zero v)), gram_form_linear_combination]
    congr 1
    funext ω
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrFun hg ω)
    cases v <;> simp_all [projective_linear_combination]
  have local_derivation_defect_le : ∀ v ∈ N, ((D.B ι).move g).independence_condition (y v) := fun v wed_100 d φ hφ hd => by
    rw [NormalizedActionData.move_map, NormalizedActionData.move_height_eq, ← hy v wed_100 g h_lt_599]
    exact weighted_matrix_condition_smul g (independent_of_support_exclusion D hι (supported_of_bounded_parameter hI (hy v wed_100)) d φ hφ hd)
  simpa only [hF] using (NormalizedActionData.bounded_parameter_restriction ((D.B ι).move g) PrimeMeasureEstimates_1.linear_independent_pair hγ N y local_derivation_defect_le s).1

end CommonMeasureFamily

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
