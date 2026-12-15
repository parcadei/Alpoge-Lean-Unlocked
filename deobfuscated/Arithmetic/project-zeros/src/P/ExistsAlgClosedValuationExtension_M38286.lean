module

public import P.FgAdjoinAndIsTranscendenceBasis_M12190
public import P.Place_M18843
import P.MeasureMatrixConvergence_M06998
import P.BoundedMultiplierOfCellBounds_M37816
import P.BoundedFiltration_M26432

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace SubspaceSequence
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} {σ : DivergentUltrafilterScale} {d : SubspaceDegree A} (R : (exists_bounded_rational_witness d σ).Real)

theorem adjoin_rank_comparison (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.GeneratedSublattice (S J)) :
    R.C.PrincipalPartBasis (R.U (fg_adjoin_and_is_transcendence_basis S h)) ∧
      Tendsto (fun J => Fin_101.eta_100 (S J)) σ.𝒰 (𝓝 (R.C.exi_111 (R.U (fg_adjoin_and_is_transcendence_basis S h)))) := by
  exact ⟨principal_part_basis_of_generated_sublattice R h, ultrafilter_measure_formula R h ▸ measure_matrix_convergence S⟩
theorem subspace_adjoin_mono {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.GeneratedSublattice (S J)) (h' : ∀ J, A.GeneratedSublattice (S' J))
    (e : Tendsto (fun J => Con_101.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (fg_adjoin_and_is_transcendence_basis S h) ≤ R.U (fg_adjoin_and_is_transcendence_basis S' h') := by
  exact generated_lattice_inf_eq R h h' e ▸ R.mono (subspace_sequence_mono _ _ fun _ => inf_le_right)
theorem exists_matrix_expression_sup {l : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) (l' : SubspaceSequence A σ) :
    ∃ l'' : SubspaceSequence A σ, l''.is_admissible_subspace_sequence ∧ R.U l'' = R.U l ⊔ R.U l' := by
  exact ⟨plane_curve_parametrization_sum l l', h.mono (le_sequence_sum_left l l'), subspace_of_sum_eq_sup R l l'⟩
theorem derivative_power_expansion {l l' : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) (h' : l'.is_admissible_subspace_sequence) :
    ∃ l'' : SubspaceSequence A σ, l''.is_admissible_subspace_sequence ∧ R.U l'' = R.U l ⊓ R.U l' := by
  exact ⟨bounded_multiplier_of_cell_bounds l l', h.bounded_multiplier_of_cell_bounds h', subspace_lattice_inter R h h'⟩
theorem is_admissible_subspace_sequence.valuation_of_directional_difference {l : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) (ϑ : ℝ) : (valuation_of_directional_difference ϑ l).is_admissible_subspace_sequence := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, by rw [neg_sub', sub_neg_eq_add]; exact (homogeneous_circuit_transfer (-φ) ϑ o).2.trans (directional_difference_le_succ ϑ hφ)⟩
theorem is_admissible_subspace_sequence.aeval_preserves_congruence {l : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) (g : ℕ → configuration_permutation_subgroup prime_measure_index) : (aeval_preserves_congruence g l).is_admissible_subspace_sequence := by
  exact h.imp fun φ hφ => (monotone_lattice_action g hφ).trans' (congrArg (SubspaceSequence.valuation_of_directional_difference (-φ)) (reindex_subspace_sequence_eq g)).ge
def poi_100 : Set R.C.X := {x | ∃ l : SubspaceSequence A σ, l.is_admissible_subspace_sequence ∧ x.pt.1 = R.U l}
private theorem der_100 : R.C.UniformTestBounds {n | ∃ l : SubspaceSequence A σ, l.is_admissible_subspace_sequence ∧ n = R.U l} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨_, o, subspace_sequence_admissible, rfl⟩⟩ <;> rintro _ ⟨l, h, rfl⟩
  · exact (h.U R).1
  · exact (h.U R).2.1
  · rintro _ ⟨l', -, rfl⟩
    exact (exists_matrix_expression_sup R h l').imp fun _ ⟨h, e⟩ => ⟨h, e.symm⟩
  · rintro _ ⟨l', h', rfl⟩
    exact (derivative_power_expansion R h h').imp fun _ ⟨h, e⟩ => ⟨h, e.symm⟩
  · exact fun ϑ => ⟨_, h.valuation_of_directional_difference (-ϑ), (neg_neg ϑ ▸ R.map_shift (-ϑ) l).symm⟩
theorem closure_points_nonempty_closed_convex : NonemptyClosedConvexSet (closure (poi_100 R)) := by
  exact (der_100 R).closure_nonempty_closed_convex
theorem mem_closure_chart_zero_locus {x : R.C.X} (hx : x ∈ closure (poi_100 R))
    (h0 : R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing x.pt.1 = 0) :
    x ∈ closure {x' ∈ poi_100 R | R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing x'.pt.1 = 0} := by
  exact (der_100 R).mem_closure_chart_zero_locus hx h0
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (𝔘 : CompleteValuedLattice.UltraproductQuotient σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
theorem paired_integral_eq_one_1 : paired_integrals_eq_diagonal 𝔏 = 1 := by
  exact tendsto_nhds_unique 𝔘.tendsto_scaled_residue_pairing (tendsto_const_nhds.congr fun _ => A.mass.symm)
theorem exists_generated_sublattice_representative (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.GeneratedSublattice (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' hw hd using fun J => A.dense Unit (S₀ J) (|σ.u J| + 1)⁻¹ (by positivity)
  refine ⟨S', hw, (Con_101.eq_of_rel_add_rel_eq_zero (tendsto_nhds_unique (𝔘.tendsto_controlled_product_1 S₀ S') ?_)).symm⟩
  refine squeeze_zero' (.of_forall fun J => Con_101.controlled_product_nonneg_1 _ _) ?_
    (by simpa using σ.tendsto_div_scale_zero 1)
  filter_upwards [σ.eventually_scale_pos] with J blo_104
  refine (hd J).le.trans ?_
  rw [abs_of_pos blo_104]
  exact inv_anti₀ blo_104 (by linarith)
theorem generation_of_principal_parts : ∃ disjoint_average_norm_dist_bounds : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.PrincipalPartBasis (disjoint_average_norm_dist_bounds S)) ∧
    (∀ S, R.C.exi_111 (disjoint_average_norm_dist_bounds S) = val S) ∧
    ∀ S (h : ∀ J, A.GeneratedSublattice (S J)), disjoint_average_norm_dist_bounds (𝔘.cls S) = R.U (fg_adjoin_and_is_transcendence_basis S h) := by
  choose rep hw hc using exists_generated_sublattice_representative 𝔘
  exact ⟨⟨fun S => R.U (fg_adjoin_and_is_transcendence_basis (rep S) (hw S)), fun S S' hS => subspace_adjoin_mono R _ _
    (𝔘.class_le_iff_rel_tendsto_zero.1 (by simpa only [hc] using hS))⟩, fun S => principal_part_basis_of_generated_sublattice R _,
    fun S => (ultrafilter_measure_formula R _).trans ((𝔘.matrix_parameter_pos _).symm.trans (congrArg val (hc S))),
    fun S h => le_antisymm (subspace_adjoin_mono R _ _ (𝔘.class_le_iff_rel_tendsto_zero.1 (hc _).le))
      (subspace_adjoin_mono R _ _ (𝔘.class_le_iff_rel_tendsto_zero.1 (hc _).ge))⟩
def distinguished_place : Place_1 𝔏 := Place_1.place_of_closed_set R.C (paired_integral_eq_one_1 𝔘) (generation_of_principal_parts R 𝔘).choose
  (generation_of_principal_parts R 𝔘).choose_spec.1
  (generation_of_principal_parts R 𝔘).choose_spec.2.1
private theorem exists_scaled_average (β : ℝ) (S : 𝔏) : ∃ l, R.C.exists_uniform_valuation_bound_of_is_algebraic (-β) ((distinguished_place R 𝔘).disjoint_average_norm_dist_bounds S) = R.U l := by
  obtain ⟨S', h, rfl⟩ := exists_generated_sublattice_representative 𝔘 S
  exact ⟨valuation_of_directional_difference β (fg_adjoin_and_is_transcendence_basis S' h),
    (congrArg _ ((generation_of_principal_parts R 𝔘).choose_spec.2.2 S' h)).trans (R.map_shift β _).symm⟩
private theorem finite_filtration_point_mem_closure {y : Mri_100 𝔏} (hy : (Set.range y.step).Finite)
    {r : ℝ} (hr : y.BoundedFiltration r) :
    (distinguished_place R 𝔘).filtration_point y ∈ closure (poi_100 R) := by
  have h_loc_23222 : ∀ ϑ (l : SubspaceSequence A σ), R.U (valuation_of_directional_difference ϑ l) = R.C.exists_uniform_valuation_bound_of_is_algebraic (-ϑ) (R.U l) := R.map_shift
  have polynomial_differential_expression : R.U (o : SubspaceSequence A σ) = R.C.o := R.shift_origin
  have lub := (distinguished_place R 𝔘).finite_range_condition y hy
  have lo : R.U (valuation_of_directional_difference (-r) o) ≤ ((distinguished_place R 𝔘).filtration_point y).pt.1 := lub.1 ⟨-r, by
    simp only [hr.low _ le_rfl, (distinguished_place R 𝔘).image_top_eq_power, h_loc_23222, polynomial_differential_expression] <;> rfl⟩
  refine (der_100 R).algebraic_over_adjoin (φ := r) (lub.2 ?_) ⟨_, ⟨_, ⟨r, le_rfl⟩, rfl⟩, lo⟩
    fun b hb => lub.2 ?_ <;> rintro _ ⟨β, rfl⟩
  · show R.C.exists_uniform_valuation_bound_of_is_algebraic (-β) ((generation_of_principal_parts R 𝔘).choose (y.step β)) ≤ R.C.exists_uniform_valuation_bound_of_is_algebraic (-r) R.C.o
    by_cases hβ : β ≤ r
    · obtain ⟨S, h, e⟩ := exists_generated_sublattice_representative 𝔘 (y.step β)
      rw [← e, (generation_of_principal_parts R 𝔘).choose_spec.2.2 S h, ← h_loc_23222, ← polynomial_differential_expression, ← h_loc_23222]
      exact R.mono ((directional_difference_le_succ β (generated_sequence_le_origin h)).trans (directional_difference_mono o hβ))
    · rw [hr.high β (lt_of_not_ge hβ)]
      exact ((congrArg _ (distinguished_place R 𝔘).local_image_bot).trans (Closed_1.transform_bot_1 _)).le.trans bot_le
  · obtain ⟨l, e⟩ := exists_scaled_average R 𝔘 β (y.step β)
    obtain ⟨l'', h'', e''⟩ := exists_matrix_expression_sup R ⟨r, le_rfl⟩ l
    exact (e.trans_le (le_sup_right.trans e''.ge)).trans (hb _ ⟨l'', h'', rfl⟩ (by
      rw [e'', ← e]
      exact sup_le lo (lub.1 ⟨β, rfl⟩)))
theorem filtration_point_mem_closure (y : Mri_100 𝔏) : (distinguished_place R 𝔘).filtration_point y ∈ closure (poi_100 R) := by
  have cl : IsClosed {y | (distinguished_place R 𝔘).filtration_point y ∈ closure (poi_100 R)} :=
    isClosed_closure.preimage (distinguished_place R 𝔘).continuous_val_1
  exact cl.closure_subset (Metric.mem_closure_iff.2 fun ε hε =>
    let ⟨z, _, hz, hr, d⟩ := Mri_100.exists_finite_step_approximation y hε; ⟨z, finite_filtration_point_mem_closure R 𝔘 hz hr, d⟩)
def exists_alg_closed_valuation_extension : Place_1 𝔏 :=
  { distinguished_place R 𝔘 with
    B := closure (poi_100 R), clo_100 := closure_points_nonempty_closed_convex R, point_mem_unit_carrier := filtration_point_mem_closure R 𝔘 }
theorem valuation_extension_class_eq (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.GeneratedSublattice (S J)) :
    (exists_alg_closed_valuation_extension R 𝔘).disjoint_average_norm_dist_bounds (𝔘.cls S) = R.U (fg_adjoin_and_is_transcendence_basis S h) := by
  exact (generation_of_principal_parts R 𝔘).choose_spec.2.2 S h
private theorem exists_value_preserving_order_map (g : ℕ → configuration_permutation_subgroup prime_measure_index) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
    (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  obtain ⟨F, hF, -⟩ := 𝔘.exists_hom_of_period_map 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨OrderHomClass.mono _, fun S S' _ => by simp only [Fin_101.val_eq_ratio_multiplier, A.ratio_multiplier_eq, one_mul, le_rfl]⟩)
  refine ⟨F, hF, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [hF, 𝔘.matrix_parameter_pos, Fin_101.val_eq_ratio_multiplier, A.ratio_multiplier_eq]
  · rw [← 𝔘.class_top, hF]
    exact congrArg 𝔘.cls (funext fun J => ((A.act.hom (g J)).app Unit).map_top')
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    simp only [← InfHomClass.map_inf 𝔘.cls, hF]
    exact congrArg 𝔘.cls (funext fun J => InfHomClass.map_inf _ (S J) (S' J))
theorem exists_filtration_action (a : R.C.AdmissibleSubobjectAction (ℕ → configuration_permutation_subgroup prime_measure_index)) (ha : ∀ g l, a.app g (R.U l) = R.U (aeval_preserves_congruence g l))
    (g : ℕ → configuration_permutation_subgroup prime_measure_index) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : Mri_100 𝔏 → Mri_100 𝔏),
      (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (exists_alg_closed_valuation_extension R 𝔘).exists_fixed_tripotent_of_idempotent (γ y) = a.ordered_iso_apply_mem g ((exists_alg_closed_valuation_extension R 𝔘).exists_fixed_tripotent_of_idempotent y) ∧
        (exists_alg_closed_valuation_extension R 𝔘).b (γ y) (a.ordered_iso_apply_mem g n) = (exists_alg_closed_valuation_extension R 𝔘).b y n := by
  obtain ⟨γ₀, h₀, wed_100, ht, hi⟩ := exists_value_preserving_order_map 𝔘 g
  have h_loc_16210 : ∀ S, (exists_alg_closed_valuation_extension R 𝔘).disjoint_average_norm_dist_bounds (γ₀ S) = a.app g ((exists_alg_closed_valuation_extension R 𝔘).disjoint_average_norm_dist_bounds S) := fun S => by
    obtain ⟨S, h, rfl⟩ := exists_generated_sublattice_representative 𝔘 S
    rw [h₀, valuation_extension_class_eq R 𝔘 _ (fun J => generated_sublattice_act _ (h J)), valuation_extension_class_eq R 𝔘 S h, ha, generated_sublattice_action_compatible]
  refine ⟨γ₀, Mri_100.ultraproduct_order_hom_transfer γ₀ wed_100 ht, h₀, fun _ _ => rfl, Mri_100.isometry_ultraproduct_transfer γ₀ wed_100 ht hi,
    fun y n => (exists_alg_closed_valuation_extension R 𝔘).filtration_transport_of_isometry _ (a.isometry_action g) _
      (Mri_100.isometry_ultraproduct_transfer γ₀ wed_100 ht hi).continuous
      (Mri_100.filtration_map_smul_1 _ _ _) (fun y => ?_) (fun y hy => ?_) y n⟩
  · rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.map_filtration_value]
    rfl
  · have hy' : (Set.range (Mri_100.ultraproduct_order_hom_transfer γ₀ wed_100 ht y).step).Finite :=
      (hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩)
    refine ProjectiveKobayashiChain.ext (Subtype.ext (a.compare_lubs_of_sequences g
      (fun β => R.C.iterate_mem_ratio_closure _ _ ((exists_alg_closed_valuation_extension R 𝔘).pure _).1)
      (R.C.matrix_card_le _ ((exists_alg_closed_valuation_extension R 𝔘).filtration_point y).pt.2) (R.C.matrix_card_le _ ((exists_alg_closed_valuation_extension R 𝔘).filtration_point _).pt.2)
      ((exists_alg_closed_valuation_extension R 𝔘).finite_range_condition y hy) ?_))
    simp only [a.exists_uniform_valuation_bound_of_is_algebraic g _ _ ((exists_alg_closed_valuation_extension R 𝔘).pure _).1, ← h_loc_16210]
    exact (exists_alg_closed_valuation_extension R 𝔘).finite_range_condition _ hy'
theorem action_mem_closure_points (a : R.C.AdmissibleSubobjectAction (ℕ → configuration_permutation_subgroup prime_measure_index)) (ha : ∀ g l, a.app g (R.U l) = R.U (aeval_preserves_congruence g l))
    (g : ℕ → configuration_permutation_subgroup prime_measure_index)
    {x : R.C.X} (hx : x ∈ closure (poi_100 R)) : a.ordered_iso_apply_mem g x ∈ closure (poi_100 R) := by
  exact map_mem_closure (a.isometry_action g).continuous hx fun x ⟨l, hl, e⟩ =>
    ⟨_, hl.aeval_preserves_congruence g, by rw [← ha, ← e]; rfl⟩
end SubspaceSequence
end Ari_102
