module

public import P.ExistsFactorialUnitThresholdOfStd_M20796

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1
open MetricCone Had_100 Fin_101 Submodule

section h_arg_1654
variable {K : Type} [Field K] {N : Fin_101.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem analytic_coordinate_split_sup (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (x y : ι → N.F) (α : ι → ℝ) :
    auxiliary_analytic_coordinate t (fun i => if c i then x i else y i) α =
      auxiliary_analytic_coordinate (fun k i => if c i then t k i else 0) x α ⊔ auxiliary_analytic_coordinate (fun k i => if c i then 0 else t k i) y α := by
  have zero : ∀ U : N.Sub Unit, int_102.Sub.homogeneous_gradient_estimate (fun _ : κ => (0 : K)) U = ⊥ := fun U => int_102.Sub.map_zero_matrix U
  simp only [auxiliary_analytic_coordinate, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  by_cases hc : c i <;> simp [hc, zero]

theorem submodule_hom_comparison_of_bounds (ψ : N.toint_102.Hom N.toint_102)
    (hψ : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), eta_100 (M := N) (ψ.app ι S) = eta_100 S) {a b : N.F} (o : Mri_100.compatible_ring_filtrations a b)
    (ha : map_mem_cone_of_maps_generators ψ (hψ Unit) a = a) {x y x' y' : ι → N.F} (hx : ∀ i, map_mem_cone_of_maps_generators ψ (hψ Unit) (x i) = x' i)
    (hy : ∀ i, map_mem_cone_of_maps_generators ψ (hψ Unit) (y i) = y' i) (k : ∀ i, Mri_100.weighted_witt_matrix_condition a b (x i) ∧ Mri_100.weighted_witt_matrix_condition a b (y i))
    (k' : ∀ i, Mri_100.weighted_witt_matrix_condition a b (x' i) ∧ Mri_100.weighted_witt_matrix_condition a b (y' i)) (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K)
    (α : ι → ℝ) : eta_100 (auxiliary_analytic_coordinate t (fun i => if c i then x' i else y' i ⊞₂ b) α) =
      eta_100 (auxiliary_analytic_coordinate t (fun i => if c i then x i else y i ⊞₂ b) α) := by
  have o' : Mri_100.compatible_ring_filtrations a (map_mem_cone_of_maps_generators ψ (hψ Unit) b) := by simpa only [ha] using (compatible_pair_map_iff_1 ψ (hψ Unit)).2 o
  have exists_full_root_presentation : ∀ {z}, Mri_100.weighted_witt_matrix_condition a b z → Mri_100.weighted_witt_matrix_condition a (map_mem_cone_of_maps_generators ψ (hψ Unit) b) (map_mem_cone_of_maps_generators ψ (hψ Unit) z) := fun hz => by
    simpa only [ha] using Fin_101.map_weighted_matrix_condition ψ (hψ Unit) o hz
  rw [← hψ κ (auxiliary_analytic_coordinate t (fun i => if c i then x i else y i ⊞₂ b) α), rank_preserving_hom_transfer ψ (hψ Unit)]
  simp only [apply_ite (map_mem_cone_of_maps_generators ψ (hψ Unit)), Fin_101.map_binary_sum, hx, hy, analytic_coordinate_split_sup]
  exact compatible_pair_matrix_comparison o o' x' y' (fun i => ⟨(k' i).1, hx i ▸ exists_full_root_presentation (k i).1⟩) (fun i => ⟨(k' i).2, hy i ▸ exists_full_root_presentation (k i).2⟩)
    _ _ α α
end h_arg_1654

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

theorem generated_function_algebra_mono {R : Type} [CommRing R] {g : finitary_linear_group R} {d d' : ℕ} (h : finitary_linear_group.GeneratedFunctionAlgebra g d) (hd : d ≤ d') : finitary_linear_group.GeneratedFunctionAlgebra g d' := by
  refine ⟨fun i hi => h.1 i (hd.trans hi), fun i hi => ?_⟩
  rcases lt_or_ge i d with hlt | has_independent_restrictions
  · exact (h.2 i hlt).trans (Finset.range_mono hd)
  · rw [h.1 i has_independent_restrictions]
    exact Finsupp.support_single_subset.trans (by simpa using hi)
theorem map_absolute_bound_le {g : finitary_linear_group (ZMod p)} {d : ℕ} (h : finitary_linear_group.GeneratedFunctionAlgebra g d) : (period_map_absolute_value_bound p d).map g.1.toLinearMap ≤ period_map_absolute_value_bound p d := by
  nth_rw 1 [period_map_absolute_value_bound]
  rw [Finsupp.supported_eq_span_single, map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact mem_coordinate_space_iff_support_subset.2 (h.2 i (by simpa using hi))
theorem map_residue_subspace_eq_self {g : finitary_linear_group (ZMod p)} {d : ℕ} (h : finitary_linear_group.GeneratedFunctionAlgebra g d) (h' : finitary_linear_group.GeneratedFunctionAlgebra g⁻¹ d) :
    (period_map_absolute_value_bound p d).map g.1.toLinearMap = period_map_absolute_value_bound p d :=
  le_antisymm (map_absolute_bound_le h) fun v wed_100 => ⟨_, map_absolute_bound_le h' (mem_map_of_mem wed_100), g.1.apply_symm_apply v⟩

theorem common_measure_projective_identity (d d' : finite_coordinate_space p) :
    span (ZMod p) {d + d'} ⊔ span (ZMod p) {d'} = span (ZMod p) {d} ⊔ span (ZMod p) {d'} := by
  have right : ∀ v : finite_coordinate_space p, d' ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_right (mem_span_singleton_self _)
  have left : ∀ v : finite_coordinate_space p, v ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_left (mem_span_singleton_self _)
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [span_singleton_le_iff_mem]
  · exact add_mem (left d) (right d)
  · simpa using sub_mem (left (d + d')) (right (d + d'))

def Tag.fg_adjoin_and_is_transcendence_basis (d₀ : ℕ) : Tag p → Submodule (ZMod p) (finite_coordinate_space p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ period_map_absolute_value_bound p d₀
def Tag.rooted_direction_relation (d₀ : ℕ) : Tag p → Prop
  | .inl d => d ∈ period_map_absolute_value_bound p d₀
  | .inr φ => ∀ i, d₀ ≤ i → φ.1 (Finsupp.single i 1) = 0
theorem Tag.eventually_filtered_model_lift : ∀ τ : Tag p, ∀ᶠ d₀ in atTop, τ.rooted_direction_relation d₀
  | .inl d => eventually_mem_coordinate_bound d
  | .inr φ => eventually_forall_ge_atTop.2 φ.2.2
theorem Tag.rooted_direction_relation.functional_sub_le_of_replacement {d₀ : ℕ} : ∀ {τ : Tag p}, τ.rooted_direction_relation d₀ → τ.fg_adjoin_and_is_transcendence_basis d₀ ≤ period_map_absolute_value_bound p d₀
  | .inl _, h => (span_singleton_le_iff_mem _ _).2 h
  | .inr _, _ => inf_le_right
theorem Tag.tag_action_preserves_span {d₀ : ℕ} {g : residue_linear_subgroup p} (hg : (period_map_absolute_value_bound p d₀).map g.1.toLinearMap = period_map_absolute_value_bound p d₀) :
    ∀ τ : Tag p, (τ.move g).fg_adjoin_and_is_transcendence_basis d₀ = (τ.fg_adjoin_and_is_transcendence_basis d₀).map g.1.toLinearMap
  | .inl d => by simp [Tag.move, Tag.fg_adjoin_and_is_transcendence_basis, map_span]
  | .inr φ => by
    rw [Tag.move, Tag.fg_adjoin_and_is_transcendence_basis, Tag.fg_adjoin_and_is_transcendence_basis, map_inf _ g.1.injective, hg, LinearMap.ker_comp, map_equiv_eq_comap_symm]

variable {G : ReductionCompatible W j} (T : MeasureUltralimitData (fiber_subobject_action W j) (lifting_coefficient_condition G)) [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l)
  (hG : Num_100 D η l j G)
include h hG

theorem finite_coordinate_submodule_bound {d₀ : ℕ} {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d₀) {g' : finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p}
    (lift : ∀ a, g' (reduce_finsupp_mod_prime a) = reduce_finsupp_mod_prime (g.1 a)) {AnalyticParametrization h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)} (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀)
    (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (e : h_arg_12193 = AnalyticParametrization.map g'.toLinearMap) :
    T.b.adjoint_sub_eq_smul_imaginary_unit g (residue_subspace_element T AnalyticParametrization) = residue_subspace_element T h_arg_12193 ∧ T.b.adjoint_sub_eq_smul_imaginary_unit g (exists_factorial_unit_threshold_of_std T d₀ AnalyticParametrization) = exists_factorial_unit_threshold_of_std T d₀ h_arg_12193 := by
  have move : ∀ d, d₀ ≤ d → (fiber_subobject_action W j).adjoint_sub_eq_smul_imaginary_unit g (projective_reduction_family G AnalyticParametrization d) = projective_reduction_family G h_arg_12193 d := fun d hd => by
    rw [fiber_action_eq_lie_smul]
    refine smul_projective_reduction_family h hG (hB.trans (absolute_value_bound_mono hd)) (generated_function_algebra_mono hg hd) fun a => ?_
    rw [← lift, e, mem_map_equiv, g'.symm_apply_apply]
  refine ⟨?_, by rw [exists_factorial_unit_threshold_of_std, T.smul_transfer_eq_transfer_smul, move d₀ le_rfl, exists_factorial_unit_threshold_of_std]⟩
  rw [residue_subspace_element, T.map_low_of_small_range g _ (small_range_of_absolute_value_bound h hG hB), residue_subspace_element,
    T.low_congr_eventually (small_range_of_absolute_value_bound h hG hB') ((eventually_ge_atTop d₀).mono fun d hd => (move d hd).symm)]

theorem factorial_threshold_of_tag {d₀ : ℕ} : ∀ {τ : Tag p}, τ.rooted_direction_relation d₀ →
    Sum.elim (fun d => residue_subspace_element T (span (ZMod p) {d})) (fun φ => T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (chart_measure_element D η l G φ.1)) τ =
      if τ.isLeft then residue_subspace_element T (τ.fg_adjoin_and_is_transcendence_basis d₀) else exists_factorial_unit_threshold_of_std T d₀ (τ.fg_adjoin_and_is_transcendence_basis d₀) ⊞₂ common_measure_element T D η l d₀
  | .inl _, _ => rfl
  | .inr φ, hφ => filtration_eq_kernel_add_tail T h hG φ.2 hφ

theorem action_on_indexed_lifts : equivariant_family_condition_1 (Sum.elim (fun d => residue_subspace_element T (span (ZMod p) {d})) fun φ => T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (chart_measure_element D η l G φ.1))
    (Tag.move (p := p)) := by
  intro g ι κ _ _ t a α
  let g₀ : finitary_linear_group (ZMod p) := ⟨g.1, g.2⟩
  obtain ⟨d₀, ⟨in₁, in₂⟩, below⟩ := (((finitary_linear_group.eventually_finitary_condition g₀).and (finitary_linear_group.eventually_finitary_condition g₀⁻¹)).and
    (eventually_all.2 fun i => (Tag.eventually_filtered_model_lift (a i)).and (Tag.eventually_filtered_model_lift (Tag.move g (a i))))).exists
  obtain ⟨disjoint_average_norm_dist_bounds, -, h_loc_16210, lift⟩ := exists_surjective_reduction_mod_prime (p := p) (n := j)
  obtain ⟨g₁, e, hg₁⟩ := lift g₀ d₀ in₁
  have iterate_upper_bound_add : ∀ v, g.1 (reduce_finsupp_mod_prime v) = reduce_finsupp_mod_prime (g₁.1 v) := fun v => by rw [← h_loc_16210, e]
  have mapA : (period_map_absolute_value_bound p d₀).map g.1.toLinearMap = period_map_absolute_value_bound p d₀ := map_residue_subspace_eq_self in₁ in₂
  have move := fun i => finite_coordinate_submodule_bound T h hG hg₁ iterate_upper_bound_add (below i).1.functional_sub_le_of_replacement (below i).2.functional_sub_le_of_replacement (Tag.tag_action_preserves_span mapA (a i))
  have left : ∀ τ : Tag p, (τ.move g).isLeft = τ.isLeft := by rintro (_ | _) <;> rfl
  simp only [fun i => factorial_threshold_of_tag T h hG (below i).1, fun i => factorial_threshold_of_tag T h hG (below i).2, left]
  exact submodule_hom_comparison_of_bounds (T.b.hom g₁) (T.b.eta_100 g₁) (common_measure_element_compatible T h hG d₀)
    (finite_coordinate_submodule_bound T h hG hg₁ iterate_upper_bound_add le_rfl le_rfl mapA.symm).2 (fun i => (move i).1) (fun i => (move i).2)
    (fun i => ⟨common_measure_residue_comparison T h hG (below i).1.functional_sub_le_of_replacement, factorial_threshold_bound T h hG (below i).1.functional_sub_le_of_replacement⟩)
    (fun i => ⟨common_measure_residue_comparison T h hG (below i).2.functional_sub_le_of_replacement, factorial_threshold_bound T h hG (below i).2.functional_sub_le_of_replacement⟩) _ t α

theorem transferred_chart_measure_bound {d : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hd : φ d ≠ 0) :
    Mri_100.compatible_ring_filtrations (residue_subspace_element T (span (ZMod p) {d})) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (chart_measure_element D η l G φ)) := by
  obtain ⟨d₀, h₁, h₂⟩ := ((eventually_mem_coordinate_bound d).and (eventually_forall_ge_atTop.2 hφ.2)).exists
  have hB := (span_singleton_le_iff_mem _ _).2 h₁
  rw [filtration_eq_kernel_add_tail T h hG hφ h₂]
  refine threshold_common_measure_bound T h hG hB inf_le_right ?_ (sup_ker_inf_eq_coordinate_space hB (mem_span_singleton_self d) hd)
  refine ((disjoint_span_singleton' (by rintro rfl; simp at hd)).2 fun hm => hd ?_).symm.eq_bot
  exact (mem_inf.1 hm).1

theorem invariant_local_rank_map_of_chart : InvariantLocalRankMap (fun d => residue_subspace_element T (span (ZMod p) {d})) fun φ => T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (chart_measure_element D η l G φ) := by
  have e₀ := coordinate_functional_condition (p := p) 0
  have e₁ := coordinate_functional_condition (p := p) 1
  have s₀ : ∀ i, 2 ≤ i → indexed_coordinate_functional p 0 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have s₁ : ∀ i, 2 ≤ i → indexed_coordinate_functional p 1 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have m₀ : e p 0 ∈ period_map_absolute_value_bound p 2 := basis_mem_abs_bound (by omega)
  have m₁ : e p 1 ∈ period_map_absolute_value_bound p 2 := basis_mem_abs_bound (by omega)
  have line : ∀ {v}, v ∈ period_map_absolute_value_bound p 2 → span (ZMod p) {v} ≤ period_map_absolute_value_bound p 2 := (span_singleton_le_iff_mem _ _).2
  have geometric_reduction_of_scalar_tower : ∀ {v : finite_coordinate_space p}, indexed_coordinate_functional p 0 v ≠ 0 → span (ZMod p) {v} ⊓ span (ZMod p) {e p 1} = ⊥ := fun {v} wed_100 => by
    refine ((disjoint_span_singleton' (by rintro rfl; simp at wed_100)).2 fun hm => wed_100 ?_).symm.eq_bot
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hm
    simp [indexed_coordinate_functional, e]
  have h_loc_17075 := geometric_reduction_of_scalar_tower (v := e p 0) (by simp [indexed_coordinate_functional, e])
  have sup : ∀ {φ : CommonFormallyEtaleHypersurfaceChart p}, φ (e p 0) ≠ 0 →
      LinearMap.ker φ ⊓ period_map_absolute_value_bound p 2 ⊔ LinearMap.ker (indexed_coordinate_functional p 1) ⊓ period_map_absolute_value_bound p 2 = period_map_absolute_value_bound p 2 := fun hφ => by
    rw [sup_comm]
    exact sup_ker_inf_eq_coordinate_space inf_le_right (v := e p 0) ⟨by simp [indexed_coordinate_functional, e], m₀⟩ hφ
  have h_loc_9695 := sup (φ := indexed_coordinate_functional p 0) (by simp [indexed_coordinate_functional, e])
  have residue_eq := residue_bilinear_form_zero T h hG (line m₀) (line m₁) h_loc_17075
  refine ⟨by simpa using residue_element_bot T h hG, action_on_indexed_lifts T h hG, fun c d hc => ?_, fun c φ hc hφ => ?_,
    residue_projection_zero T h hG (line m₀), transferred_chart_measure_bound T h hG e₀ (by simp [indexed_coordinate_functional, e]), residue_eq, le_antisymm ?_ ?_, ?_, ?_, ?_⟩
  · rw [span_singleton_smul_eq hc.isUnit]
  · obtain ⟨d₀, hd⟩ := (eventually_forall_ge_atTop.2 hφ.2).exists
    rw [filtration_eq_kernel_add_tail T h hG hφ hd, filtration_eq_kernel_add_tail T h hG ((etale_chart_smul_iff_1 hc).2 hφ) (d₀ := d₀) fun i hi => by
      rw [LinearMap.smul_apply, show φ (Finsupp.single i 1) = 0 from hd i hi, _root_.smul_zero],
      LinearMap.ker_smul _ _ hc]
  · simpa only [residue_eq, zero_add] using
      (transferred_chart_measure_bound T h hG e₁ (d := e p 1) (by simp [indexed_coordinate_functional, e])).bilinear_le_adjoint_transform (residue_subspace_element T (span (ZMod p) {e p 0}))
  · rw [filtration_eq_kernel_add_tail T h hG e₁ s₁]
    exact threshold_common_measure_comparison T h hG ((span_singleton_le_iff_mem _ _).2 ⟨by simp [indexed_coordinate_functional, e], m₀⟩) inf_le_right
  · rw [filtration_eq_kernel_add_tail T h hG e₀ s₀, filtration_eq_kernel_add_tail T h hG e₁ s₁]
    exact bilinear_form_average_bound T h hG inf_le_right inf_le_right h_loc_9695
  · rw [residue_add_eq_sup T h hG (line (add_mem m₀ m₁)) (line m₁) (geometric_reduction_of_scalar_tower (by simp [indexed_coordinate_functional, e])),
      residue_add_eq_sup T h hG (line m₀) (line m₁) h_loc_17075, common_measure_projective_identity]
  · rw [filtration_eq_kernel_add_tail T h hG e₀ s₀, filtration_eq_kernel_add_tail T h hG e₁ s₁, filtration_eq_kernel_add_tail T h hG etale_chart_add (d₀ := 2) fun i hi => by
      rw [LinearMap.add_apply, s₀ i hi, s₁ i hi, add_zero], projective_reduction_sup T h hG inf_le_right inf_le_right,
      projective_reduction_sup T h hG inf_le_right inf_le_right, h_loc_9695, sup (by simp [indexed_coordinate_functional, e])]
    congr 5
    ext v
    simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, -⟩ <;> simp_all

end Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1
