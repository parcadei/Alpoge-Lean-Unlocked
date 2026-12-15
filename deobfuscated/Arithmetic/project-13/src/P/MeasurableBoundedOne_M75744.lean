module

public import P.ArithmeticAction_M18189

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
namespace PrimeMeasureEstimates_1
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {ι ι' : ℕ ↪ ℕ}

theorem gram_form_basis_expansion {n : ℕ} {d : finite_coordinate_space p} (hd : lattice_atlas_compatible p n d) :
    gram_form_eq_quadratic_of_sum p ι d = fun ω => ∑ α : Fin n, d α * exists_geometric_bound_of_generators p (ι α) ω := funext fun ω => by
  rw [gram_form_eq_quadratic_of_sum, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range]
theorem eventually_lattice_atlas_compatible (d : finite_coordinate_space p) : ∀ᶠ n in atTop, lattice_atlas_compatible p n d :=
  (eventually_gt_atTop (d.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)
omit [Fact p.Prime] in
theorem disjoint_weighted_indices {s : Finset ℕ} {I : Finset prime_measure_index} (h : ∀ l ∈ s, sum_sq_norm_inner_matrix_mul_vec_eq p (ι l) ∉ I) :
    Disjoint (extract_weighted_indices p ι s) I := Finset.disjoint_left.2 (Finset.forall_mem_image.2 h)
omit [Fact p.Prime] in
theorem eventually_affine_not_mem_lattice (ι : ℕ ↪ ℕ) (I : Finset prime_measure_index) : ∀ᶠ l in atTop, sum_sq_norm_inner_matrix_mul_vec_eq p (ι l) ∉ I := by
  have inj : Function.Injective fun l => sum_sq_norm_inner_matrix_mul_vec_eq p (ι l) := fun _ _ h => ι.injective (congrArg Prod.snd h)
  exact Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite.eventually I.eventually_cofinite_notMem

theorem exists_commuting_unimodular_pair (ι : ℕ ↪ ℕ) {n : ℕ} {B : FilteredNilpotentGenerators} {E : Fin n → characteristic_locus → ZMod p} (hE : siegel_uniformization_1 fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ g : residue_coordinate_space,
      (∀ d, lattice_atlas_compatible p n d → prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p ι d) = fun ω => ∑ α : Fin n, d α * E α ω) ∧
        g • finite_coordinate_element W (extract_weighted_indices p ι (Finset.range n)) = B.exi_106 W := by
  obtain ⟨g, hg, local_orbit_comparison⟩ := FilteredNilpotentGenerators.exists_residue_approximation effective_bound_of_prime_power_window hB hE (Fin.valEmbedding.trans ι)
  refine ⟨g, fun d hd => ?_, ?_⟩
  · simp only [gram_form_basis_expansion hd, ← hg]
    rfl
  · rw [← FilteredNilpotentGenerators.counterexample_condition_congr local_orbit_comparison, FilteredNilpotentGenerators.exi_106]
    congr 2
    ext m
    simp [extract_weighted_indices, Fin.exists_iff]

theorem exists_action_basis_to_nonzero {d : finite_coordinate_space p} (hd : d ≠ 0) : ∃ g : residue_linear_subgroup p, g.1 (e p 0) = d := by
  obtain ⟨φ, fin, h₁, h₂⟩ : ∃ φ : CommonFormallyEtaleHypersurfaceChart p, (∀ᶠ n in atTop, φ (e p n) = 0) ∧ φ (e p 0) = 1 ∧ φ d ≠ 0 := by
    by_cases h : d 0 = 0
    · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
      have : l ≠ 0 := fun e => hl (e ▸ h)
      refine ⟨indexed_coordinate_functional p 0 + indexed_coordinate_functional p l, (eventually_gt_atTop l).mono fun n hn => ?_, by simp [e, indexed_coordinate_functional, this],
        by simpa [indexed_coordinate_functional, h] using hl⟩
      simp [e, indexed_coordinate_functional, hn.ne, hn.ne_zero.symm]
    · exact ⟨indexed_coordinate_functional p 0, (eventually_gt_atTop 0).mono fun n hn => by simp [e, indexed_coordinate_functional, hn.ne], by simp [e, indexed_coordinate_functional], h⟩
  let f : finite_coordinate_space p →ₗ[ZMod p] finite_coordinate_space p := LinearMap.id + φ.smulRight (d - e p 0)
  let f' : finite_coordinate_space p →ₗ[ZMod p] finite_coordinate_space p := LinearMap.id - φ.smulRight ((φ d)⁻¹ • (d - e p 0))
  have inv : f ∘ₗ f' = LinearMap.id ∧ f' ∘ₗ f = LinearMap.id := by
    constructor <;>
    · refine LinearMap.ext fun x => ?_
      simp only [f, f', LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_add, map_sub, LinearMap.map_smul, h₁]
      match_scalars <;> field_simp <;> ring
  refine ⟨⟨LinearEquiv.ofLinearMap f f' inv.1 inv.2, fin.mono fun n hn => ?_⟩, ?_⟩
  · exact show f (e p n) = e p n by simp [f, hn]
  · exact show f (e p 0) = d by simp [f, h₁]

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
theorem measure_one_eq_gram_valuation {d : finite_coordinate_space p} (hd : d ≠ 0) : (nonempty_fundamental_interval_measure W ι).F 1 d = witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d) := (nonempty_fundamental_interval_measure W ι).valuation_matrix_projection_eq hd
theorem homotopy_one_eq_chart_value {φ : CommonFormallyEtaleHypersurfaceChart p} (h₀ : φ ≠ 0) {s : Finset ℕ} (hs : BoundedFiltration s φ) :
    (nonempty_fundamental_interval_measure W ι).H 1 φ = chart_index_value W ι s φ := ((nonempty_fundamental_interval_measure W ι).height_eq_chart_value (hs.etale_of_bounded_filtration h₀)).trans (chart_coordinate_eq_index_value hs)

variable {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ)
include hγ
theorem interval_measure_action_invariant (g : residue_linear_subgroup p) {d : finite_coordinate_space p} (hd : d ≠ 0) : exists_polynomial_lift_with_support ι g • (nonempty_fundamental_interval_measure W ι).F γ d = (nonempty_fundamental_interval_measure W ι).F γ (g.1 d) := by
  rw [NormalizedActionData.F, NormalizedActionData.F, dite_eq_left hγ, dite_eq_left hγ]
  exact ((nonempty_fundamental_interval_measure W ι).B.frame_vanishing_and_independence ⟨γ, hγ⟩).equivariant_on_nonzero g d hd

theorem bounded_fundamental_parameter_set {d₀ : finite_coordinate_space p} (h₀ : d₀ ≠ 0) : bou_100 (gram_form_eq_quadratic_of_sum p ι d₀) ((nonempty_fundamental_interval_measure W ι).F γ d₀) := fun g hg => by
  obtain ⟨I, hI⟩ := g.2
  obtain ⟨i, hi, nonproportional_of_distinct_unit_residues⟩ :=
    ((eventually_lattice_atlas_compatible d₀).and (eventually_forall_ge_atTop.2 (eventually_affine_not_mem_lattice (p := p) ι I))).exists
  refine (nonempty_fundamental_interval_measure W ι).etale_chart_induction (closed_fiber_cone_fixed_points {g}) i d₀ h₀ hi (fun c d hd hl => ?_) (fun φ hφ h_loc_2392 => ?_) hγ g rfl
  · rintro g rfl
    have ne : c • d₀ + d ≠ 0 := fun h => by
      obtain ⟨l, mem⟩ := Finsupp.support_nonempty_iff.2 hd
      have zero : d₀ l = 0 := Finsupp.notMem_support_iff.1 fun h => (Finset.mem_range.1 (hi h)).not_ge (hl l mem)
      exact Finsupp.mem_support_iff.1 mem (by simpa [zero] using DFunLike.congr_fun h l)
    have fix : prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum p ι d) = gram_form_eq_quadratic_of_sum p ι d :=
      Renaming.reindex_eq_self_of_depends_on hI (disjoint_weighted_indices fun l mem => nonproportional_of_distinct_unit_residues l (hl l mem)).symm (gram_valuation_weighted_indices subset_rfl)
    rw [measure_one_eq_gram_valuation ne]
    refine bounded_parameter_set_of_loc (gram_form_local _) g (funext fun ω => ?_)
    simp only [form_add_period, gram_form_smul]
    exact congrArg₂ (c * · + ·) (congrFun hg ω) (congrFun fix ω)
  · rintro g rfl
    obtain ⟨n, hn⟩ := (eventually_bounded_filtration hφ).exists
    have exists_computable_growth_exponent : BoundedFiltration (Finset.Ico i n) φ := fun l hl =>
      (lt_or_ge l i).elim (h_loc_2392 l) fun h => hn l (by simpa [h] using hl)
    rw [homotopy_one_eq_chart_value hφ.1 exists_computable_growth_exponent]
    exact extracted_indices_supported _ φ g I hI (disjoint_weighted_indices fun l hl => nonproportional_of_distinct_unit_residues l (Finset.mem_Ico.1 hl).1)

omit hγ in
theorem tendsto_scaled_fundamental_measure (W : prime_measure_space_2 p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : ∃ g : ℕ → residue_coordinate_space,
    (∀ d, ∀ᶠ n in atTop, prime_power_lift_condition_reindex (g n) (gram_form_eq_quadratic_of_sum p ι d) = gram_form_eq_quadratic_of_sum p ι' d) ∧ ∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ d, d ≠ 0 →
      Tendsto (fun n => g n • (nonempty_fundamental_interval_measure W ι).F γ d) atTop (𝓝 ((nonempty_fundamental_interval_measure W ι').F γ d)) := by
  choose g hg neg using fun n =>
    exists_commuting_unimodular_pair (W := W) ι (uniformization_row_sum effective_bound_of_prime_power_window (Fin.valEmbedding.trans ι')) (weighted_indices_spec ι' (effective_bound_of_prime_power_window (p := p)) n)
  have carry : ∀ n d, lattice_atlas_compatible p n d → prime_power_lift_condition_reindex (g n) (gram_form_eq_quadratic_of_sum p ι d) = gram_form_eq_quadratic_of_sum p ι' d := fun n d hd =>
    (hg n d hd).trans (gram_form_basis_expansion hd).symm
  refine ⟨g, fun d => (eventually_lattice_atlas_compatible d).mono fun n => carry n d, fun γ hγ => ?_⟩
  refine ((nonempty_fundamental_interval_measure W ι).normalized_action_pair_condition (nonempty_fundamental_interval_measure W ι') (closed_paired_box_cone_of_limit g) 1 0 (fun d hd => ?_) (fun φ hφ _ => ?_) hγ).1
  · have h₀ : d ≠ 0 := fun h => hd (by simp [h, lattice_atlas_compatible])
    refine tendsto_const_nhds.congr' ((eventually_lattice_atlas_compatible d).mono fun n hn => ?_)
    exact (measure_one_eq_gram_valuation h₀).trans (by simp only [measure_one_eq_gram_valuation h₀, smul_local_observable _ (gram_form_local d), carry n d hn])
  · refine tendsto_const_nhds.congr' ((eventually_bounded_filtration hφ).mono fun n hn => ?_)
    refine (homotopy_one_eq_chart_value hφ.1 hn).trans ?_
    have : prime_power_lift_condition_reindex (g n) (filtered_piece_le_homogeneous_image ι (hyp (Finset.range n) φ)) = filtered_piece_le_homogeneous_image ι' (hyp (Finset.range n) φ) :=
      funext fun ω => funext fun d => congrFun (carry n d.1 d.2.1) ω
    simp only [homotopy_one_eq_chart_value hφ.1 hn, chart_coordinate_sum, this, neg]
    exact congrArg (_ ⊞₂ ·) (one_smul _ _).symm

omit hγ in
theorem fundamental_measure_index_eq (W : prime_measure_space_2 p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : (nonempty_fundamental_interval_measure W ι).m = (nonempty_fundamental_interval_measure W ι').m := by
  obtain ⟨g, -, lim⟩ := tendsto_scaled_fundamental_measure W ι ι'
  have h₀ : e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine Measure.ext fun I hI => ?_
  have frame_vanishing_and_independence := (measurable_bounded_one (p := p)).ind_100 hI
  have sta_101 := (continuous_bilinear_form_1.tendsto _).comp ((lim _ frame_vanishing_and_independence _ h₀).prodMk_nhds (lim 1 measurable_bounded_one _ h₀))
  have mass : ∀ ι, matrix_family_bilinear_form ((nonempty_fundamental_interval_measure W ι).F (I.indicator 1) (e p 0)) ((nonempty_fundamental_interval_measure W ι).F 1 (e p 0)) = (nonempty_fundamental_interval_measure W ι).m.real I :=
    fun ι => by
      rw [NormalizedActionData.bilinear_form_eq_integral_mul _ frame_vanishing_and_independence measurable_bounded_one h₀, ← integral_indicator_one hI]
      refine integral_congr_ae (.of_forall fun μ => ?_)
      by_cases h : μ ∈ I <;> simp [h]
  simp only [Function.comp_def, bilinear_form_smul_invariant_1, mass] at sta_101
  exact (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).1
    (tendsto_nhds_unique tendsto_const_nhds sta_101)

theorem gram_form_reindex (ι ι' : ℕ ↪ ℕ) {d : finite_coordinate_space p} (hd : d ≠ 0) :
    (nonempty_fundamental_interval_measure W ι').F γ d = transport_along_observable (gram_form_eq_quadratic_of_sum p ι (e p 0)) ((nonempty_fundamental_interval_measure W ι).F γ (e p 0)) (gram_form_eq_quadratic_of_sum p ι' d) := by
  have h₀ : e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have fix := bounded_fundamental_parameter_set (W := W) (ι := ι) hγ h₀
  obtain ⟨h, rfl⟩ := exists_action_basis_to_nonzero hd
  obtain ⟨g, carry, lim⟩ := tendsto_scaled_fundamental_measure W ι ι'
  rw [← interval_measure_action_invariant hγ h h₀, ← gram_form_equivariant, ← (equivariant_extension_spec (uniformization_slice h₀) fix).1 _ _ (uniformization_slice h₀)]
  refine congrArg _ (tendsto_nhds_unique (lim γ hγ _ h₀) (tendsto_const_nhds.congr' ?_))
  filter_upwards [carry (e p 0)] with n hn
  rw [← hn, residue_reindex_eq_smul fix]
end PrimeMeasureEstimates_1

end Ari_102.PrimeLocalAnalysis
