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
    R.C.PrincipalPartBasis (R.U (fg_adjoin_and_is_transcendence_basis S h)) ∧ Tendsto (fun J => Fin_101.eta_100 (S J)) σ.𝒰 (𝓝 (R.C.exi_111 (R.U (fg_adjoin_and_is_transcendence_basis S h)))) :=
  ⟨principal_part_basis_of_generated_sublattice R h, ultrafilter_measure_formula R h ▸ measure_matrix_convergence S⟩
theorem subspace_adjoin_mono {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.GeneratedSublattice (S J)) (h' : ∀ J, A.GeneratedSublattice (S' J))
    (e : Tendsto (fun J => Con_101.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) : R.U (fg_adjoin_and_is_transcendence_basis S h) ≤ R.U (fg_adjoin_and_is_transcendence_basis S' h') :=
  (generated_lattice_inf_eq R h h' e).ge.trans (R.mono (subspace_sequence_mono _ _ fun _ => inf_le_right))
theorem exists_matrix_expression_sup {l : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) (l' : SubspaceSequence A σ) :
    ∃ l'' : SubspaceSequence A σ, l''.is_admissible_subspace_sequence ∧ R.U l'' = R.U l ⊔ R.U l' :=
  ⟨plane_curve_parametrization_sum l l', h.mono (le_sequence_sum_left l l'), subspace_of_sum_eq_sup R l l'⟩
theorem derivative_power_expansion {l l' : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) (h' : l'.is_admissible_subspace_sequence) :
    ∃ l'' : SubspaceSequence A σ, l''.is_admissible_subspace_sequence ∧ R.U l'' = R.U l ⊓ R.U l' :=
  ⟨bounded_multiplier_of_cell_bounds l l', h.bounded_multiplier_of_cell_bounds h', subspace_lattice_inter R h h'⟩
theorem is_admissible_subspace_sequence.valuation_of_directional_difference {l : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) (ϑ : ℝ) : (valuation_of_directional_difference ϑ l).is_admissible_subspace_sequence := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, (directional_difference_mono o (by linarith)).trans ((homogeneous_circuit_transfer (-φ) ϑ o).2.trans (directional_difference_le_succ ϑ hφ))⟩
theorem is_admissible_subspace_sequence.aeval_preserves_congruence {l : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) (g : ℕ → configuration_permutation_subgroup prime_measure_index) : (aeval_preserves_congruence g l).is_admissible_subspace_sequence := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, reindex_subspace_sequence_eq (A := A) (σ := σ) g ▸ monotone_lattice_action g hφ⟩

def poi_100 : Set R.C.X := {x | ∃ l : SubspaceSequence A σ, l.is_admissible_subspace_sequence ∧ x.pt.1 = R.U l}
private theorem der_100 : R.C.UniformTestBounds {n | ∃ l : SubspaceSequence A σ, l.is_admissible_subspace_sequence ∧ n = R.U l} where
  mem := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).1
  bdd := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).2.1
  sup := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', -, rfl⟩; exact (exists_matrix_expression_sup R h l').imp fun _ e => ⟨e.1, e.2.symm⟩
  inf := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', h', rfl⟩; exact (derivative_power_expansion R h h').imp fun _ e => ⟨e.1, e.2.symm⟩
  exists_uniform_valuation_bound_of_is_algebraic := by rintro _ ⟨l, h, rfl⟩ ϑ; exact ⟨_, h.valuation_of_directional_difference (-ϑ), (neg_neg ϑ ▸ R.map_shift (-ϑ) l :).symm⟩
  ne := ⟨_, o, subspace_sequence_admissible, rfl⟩
theorem closure_points_nonempty_closed_convex : NonemptyClosedConvexSet (closure (poi_100 R)) := (der_100 R).closure_nonempty_closed_convex
theorem mem_closure_chart_zero_locus {x : R.C.X} (hx : x ∈ closure (poi_100 R)) (h0 : R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing x.pt.1 = 0) :
    x ∈ closure {x' ∈ poi_100 R | R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing x'.pt.1 = 0} :=
  (der_100 R).mem_closure_chart_zero_locus hx h0

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (𝔘 : CompleteValuedLattice.UltraproductQuotient σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
theorem paired_integral_eq_one_1 : paired_integrals_eq_diagonal 𝔏 = 1 := by
  rw [paired_integrals_eq_diagonal, ← 𝔘.class_top]
  exact tendsto_nhds_unique (𝔘.tendsto_val_of_error_tendsto_zero ⊤) (tendsto_const_nhds.congr fun _ => A.mass.symm)
theorem exists_generated_sublattice_representative (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.GeneratedSublattice (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' word mab_100 using fun J : ℕ => A.dense Unit (S₀ J) (1 / ((J : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨S', word, (Con_101.eq_of_rel_add_rel_eq_zero (tendsto_nhds_unique (𝔘.tendsto_controlled_product_1 S₀ S') ?_)).symm⟩
  exact squeeze_zero (fun _ => Con_101.controlled_product_nonneg_1 _ _) (fun J => (mab_100 J).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left σ.le)
theorem generation_of_principal_parts : ∃ disjoint_average_norm_dist_bounds : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.PrincipalPartBasis (disjoint_average_norm_dist_bounds S)) ∧ (∀ S, R.C.exi_111 (disjoint_average_norm_dist_bounds S) = val S) ∧
    ∀ S (h : ∀ J, A.GeneratedSublattice (S J)), disjoint_average_norm_dist_bounds (𝔘.cls S) = R.U (fg_adjoin_and_is_transcendence_basis S h) := by
  choose rep word cls using exists_generated_sublattice_representative 𝔘
  refine ⟨⟨fun S => R.U (fg_adjoin_and_is_transcendence_basis (rep S) (word S)), fun S S' le => ?_⟩, fun S => (adjoin_rank_comparison R _ _).1, fun S => ?_,
    fun S h => le_antisymm ?_ ?_⟩
  · exact subspace_adjoin_mono R _ _ (𝔘.class_le_iff_rel_tendsto_zero.1 (by rwa [cls, cls]))
  · exact (tendsto_nhds_unique (adjoin_rank_comparison R _ (word S)).2 (𝔘.tendsto_val_of_error_tendsto_zero (rep S))).trans (congrArg val (cls S))
  · exact subspace_adjoin_mono R _ _ (𝔘.class_le_iff_rel_tendsto_zero.1 (cls _).le)
  · exact subspace_adjoin_mono R _ _ (𝔘.class_le_iff_rel_tendsto_zero.1 (cls _).ge)
def distinguished_place : Place_1 𝔏 := Place_1.place_of_closed_set R.C (paired_integral_eq_one_1 𝔘) (generation_of_principal_parts R 𝔘).choose (generation_of_principal_parts R 𝔘).choose_spec.1
  (generation_of_principal_parts R 𝔘).choose_spec.2.1
private theorem exists_scaled_average (β : ℝ) (S : 𝔏) : ∃ l, R.C.exists_uniform_valuation_bound_of_is_algebraic (-β) ((distinguished_place R 𝔘).disjoint_average_norm_dist_bounds S) = R.U l := by
  obtain ⟨S, h, rfl⟩ := exists_generated_sublattice_representative 𝔘 S
  exact ⟨valuation_of_directional_difference β (fg_adjoin_and_is_transcendence_basis S h), (congrArg (R.C.exists_uniform_valuation_bound_of_is_algebraic (-β)) ((generation_of_principal_parts R 𝔘).choose_spec.2.2 S h)).trans (R.map_shift β _).symm⟩
private theorem finite_filtration_point_mem_closure {y : Mri_100 𝔏} (hy : (Set.range y.step).Finite) {r : ℝ} (hr : y.BoundedFiltration r) :
    (distinguished_place R 𝔘).filtration_point y ∈ closure (poi_100 R) := by
  have lub := (distinguished_place R 𝔘).finite_range_condition y hy
  have low : R.U (valuation_of_directional_difference (-r) o) ≤ ((distinguished_place R 𝔘).filtration_point y).pt.1 := by
    refine le_of_eq_of_le ?_ (lub.1 ⟨-r, rfl⟩)
    simp only [hr.low _ le_rfl, Place_1.image_top_eq_power]
    exact (R.map_shift (-r) o).trans (congrArg _ R.shift_origin)
  refine (der_100 R).algebraic_over_adjoin (φ := r) (lub.2 ?_) ⟨_, ⟨_, subspace_sequence_admissible.valuation_of_directional_difference _, rfl⟩, low⟩ fun b hb => lub.2 ?_
  · rintro _ ⟨β, rfl⟩
    rcases le_or_gt β r with h | h
    · have pure := (distinguished_place R 𝔘).pure (y.step β)
      exact ((Closed_1.transform_le_transform_iff _ pure.1 Closed_1.base_mem_unit).2 (pure.2.1.trans_eq (Closed_1.pow_unit_1 _))).trans
        (Closed_1.span_power_bound_antitone_1 (neg_le_neg h) Closed_1.base_mem_unit)
    · simp only [hr.high _ h, Place_1.local_image_bot, Closed_1.transform_bot_1]
      exact bot_le
  · rintro _ ⟨β, rfl⟩
    obtain ⟨l, e⟩ := exists_scaled_average R 𝔘 β (y.step β)
    obtain ⟨l', h', e'⟩ := exists_matrix_expression_sup R (subspace_sequence_admissible.valuation_of_directional_difference (-r)) l
    exact (e.le.trans (le_sup_right.trans e'.ge)).trans
      (hb _ ⟨l', h', rfl⟩ (e'.le.trans (sup_le low (e.ge.trans (lub.1 ⟨β, rfl⟩)))))
theorem filtration_point_mem_closure (y : Mri_100 𝔏) : (distinguished_place R 𝔘).filtration_point y ∈ closure (poi_100 R) := by
  have dense : y ∈ closure {y : Mri_100 𝔏 | (distinguished_place R 𝔘).filtration_point y ∈ closure (poi_100 R)} :=
    Metric.mem_closure_iff.2 fun ε hε =>
      let ⟨y', _, fin, hr, mab_100⟩ := y.exists_finite_step_approximation hε
      ⟨y', finite_filtration_point_mem_closure R 𝔘 fin hr, mab_100⟩
  exact (isClosed_closure.preimage (distinguished_place R 𝔘).continuous_val_1).closure_subset dense
def exists_alg_closed_valuation_extension : Place_1 𝔏 :=
  { distinguished_place R 𝔘 with
    B := closure (poi_100 R), clo_100 := closure_points_nonempty_closed_convex R, point_mem_unit_carrier := filtration_point_mem_closure R 𝔘 }
theorem valuation_extension_class_eq (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.GeneratedSublattice (S J)) : (exists_alg_closed_valuation_extension R 𝔘).disjoint_average_norm_dist_bounds (𝔘.cls S) = R.U (fg_adjoin_and_is_transcendence_basis S h) :=
  (generation_of_principal_parts R 𝔘).choose_spec.2.2 S h

private theorem exists_value_preserving_order_map (g : ℕ → configuration_permutation_subgroup prime_measure_index) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧ (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  have eta_100 : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S : A.M.Sub Unit) = val S :=
    fun J => A.ratio_multiplier_eq (g J) Unit
  obtain ⟨γ₀, cls, -⟩ := 𝔘.exists_hom_of_period_map 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [eta_100, eta_100, one_mul]⟩)
  refine ⟨γ₀, cls, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [cls, 𝔘.matrix_parameter_pos, eta_100]
  · rw [← 𝔘.class_top, cls]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).app_top)
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    rw [← InfHomClass.map_inf, cls, cls, cls, ← InfHomClass.map_inf]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).app_inf _ _)

theorem exists_filtration_action (a : R.C.AdmissibleSubobjectAction (ℕ → configuration_permutation_subgroup prime_measure_index)) (ha : ∀ g l, a.app g (R.U l) = R.U (aeval_preserves_congruence g l)) (g : ℕ → configuration_permutation_subgroup prime_measure_index) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : Mri_100 𝔏 → Mri_100 𝔏), (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (exists_alg_closed_valuation_extension R 𝔘).exists_fixed_tripotent_of_idempotent (γ y) = a.ordered_iso_apply_mem g ((exists_alg_closed_valuation_extension R 𝔘).exists_fixed_tripotent_of_idempotent y) ∧
        (exists_alg_closed_valuation_extension R 𝔘).b (γ y) (a.ordered_iso_apply_mem g n) = (exists_alg_closed_valuation_extension R 𝔘).b y n := by
  obtain ⟨γ₀, cls, wed_100, ht, hi⟩ := exists_value_preserving_order_map 𝔘 g
  have iso : Isometry (Mri_100.ultraproduct_order_hom_transfer γ₀ wed_100 ht) := .of_dist_eq (Mri_100.dist_ultraproduct_transfer γ₀ wed_100 ht hi)
  have disjoint_average_norm_dist_bounds : ∀ S, (exists_alg_closed_valuation_extension R 𝔘).disjoint_average_norm_dist_bounds (γ₀ S) = a.app g ((exists_alg_closed_valuation_extension R 𝔘).disjoint_average_norm_dist_bounds S) := fun S => by
    obtain ⟨S, h, rfl⟩ := exists_generated_sublattice_representative 𝔘 S
    rw [cls, valuation_extension_class_eq R 𝔘 S h, valuation_extension_class_eq R 𝔘 _ fun J => generated_sublattice_act _ (h J), ha, generated_sublattice_action_compatible]
  refine ⟨γ₀, Mri_100.ultraproduct_order_hom_transfer γ₀ wed_100 ht, cls, fun _ _ => rfl, iso, (exists_alg_closed_valuation_extension R 𝔘).filtration_transport_of_isometry _ (a.isometry_action g) _
    iso.continuous (Mri_100.filtration_map_smul_1 γ₀ wed_100 ht) (fun y => ?_) fun y hy => ?_⟩
  · rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.map_filtration_value]
    rfl
  · have lub := (exists_alg_closed_valuation_extension R 𝔘).finite_range_condition (Mri_100.ultraproduct_order_hom_transfer γ₀ wed_100 ht y)
      ((hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩))
    simp only [Mri_100.map_filtration_step, disjoint_average_norm_dist_bounds] at lub
    refine ProjectiveKobayashiChain.ext (Subtype.ext (a.compare_lubs_of_sequences g (fun β => R.C.iterate_mem_ratio_closure _ _ ((exists_alg_closed_valuation_extension R 𝔘).pure _).1)
      (R.C.matrix_card_le _ ((exists_alg_closed_valuation_extension R 𝔘).filtration_point y).pt.2) (R.C.matrix_card_le _ ((exists_alg_closed_valuation_extension R 𝔘).filtration_point _).pt.2) ((exists_alg_closed_valuation_extension R 𝔘).finite_range_condition y hy) ?_))
    simp only [a.exists_uniform_valuation_bound_of_is_algebraic g _ _ ((exists_alg_closed_valuation_extension R 𝔘).pure _).1]
    exact lub
theorem action_mem_closure_points (a : R.C.AdmissibleSubobjectAction (ℕ → configuration_permutation_subgroup prime_measure_index)) (ha : ∀ g l, a.app g (R.U l) = R.U (aeval_preserves_congruence g l)) (g : ℕ → configuration_permutation_subgroup prime_measure_index)
    {x : R.C.X} (hx : x ∈ closure (poi_100 R)) : a.ordered_iso_apply_mem g x ∈ closure (poi_100 R) :=
  map_mem_closure (a.isometry_action g).continuous hx fun _ ⟨l, h, e⟩ =>
    ⟨aeval_preserves_congruence g l, h.aeval_preserves_congruence g, (congrArg (a.app g) e).trans (ha g l)⟩

end SubspaceSequence
end Ari_102
