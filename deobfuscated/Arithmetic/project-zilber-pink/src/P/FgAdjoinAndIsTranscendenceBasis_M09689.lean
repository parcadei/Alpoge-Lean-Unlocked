module

public import P.ExistsFactorialUnitThresholdOfStd_M73537

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.MeasureUltralimitData
export _root_.Ari_102.PrimeLocalAnalysis.MeasureUltralimitData (smul_transfer_eq_transfer_smul)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.MeasureUltralimitData
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1
export _root_.Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1 (InvariantLocalRankMap Tag equivariant_family_condition_1 rank_preserving_hom_transfer coordinate_functional_condition etale_chart_add)
export _root_.Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1 (etale_chart_smul_iff_1 auxiliary_analytic_coordinate)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1.Tag
export _root_.Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1.Tag (move)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1.Tag
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (coordinate_functional_apply_basis coordinate_functional_condition compatible_pair_matrix_comparison)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1

open MetricCone Had_100 Fin_101 Submodule

section h_arg_1654

variable {K : Type} [Field K] {N : Fin_101.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem analytic_coordinate_split_sup (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (x y : ι → N.F)
    (α : ι → ℝ) : auxiliary_analytic_coordinate t (fun i => if c i then x i else y i) α =
      auxiliary_analytic_coordinate (fun k i => if c i then t k i else 0) x α ⊔
        auxiliary_analytic_coordinate (fun k i => if c i then 0 else t k i) y α := by
  simp only [auxiliary_analytic_coordinate, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  split_ifs <;> simp only [int_102.Sub.homogeneous_gradient_estimate] <;>
    rw [show Matrix.of (fun _ _ => (0 : K)) = (0 : Matrix κ Unit K) by ext; rfl,
      int_102.Sub.map_zero_matrix] <;> simp

theorem submodule_hom_comparison_of_bounds (ψ : N.toint_102.Hom N.toint_102)
    (hψ : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), eta_100 (M := N) (ψ.app ι S) = eta_100 S) {a b : N.F}
    (o : Mri_100.compatible_ring_filtrations a b) (ha : map_mem_cone_of_maps_generators ψ (hψ Unit) a = a) {x y x' y' : ι → N.F}
    (hx : ∀ i, map_mem_cone_of_maps_generators ψ (hψ Unit) (x i) = x' i) (hy : ∀ i, map_mem_cone_of_maps_generators ψ (hψ Unit) (y i) = y' i)
    (k : ∀ i, Mri_100.weighted_witt_matrix_condition a b (x i) ∧ Mri_100.weighted_witt_matrix_condition a b (y i))
    (k' : ∀ i, Mri_100.weighted_witt_matrix_condition a b (x' i) ∧ Mri_100.weighted_witt_matrix_condition a b (y' i)) (c : ι → Prop) [DecidablePred c]
    (t : Matrix κ ι K) (α : ι → ℝ) : eta_100 (auxiliary_analytic_coordinate t (fun i => if c i then x' i else y' i ⊞₂ b) α) =
      eta_100 (auxiliary_analytic_coordinate t (fun i => if c i then x i else y i ⊞₂ b) α) := by
  have o' : Mri_100.compatible_ring_filtrations a (map_mem_cone_of_maps_generators ψ (hψ Unit) b) := ha ▸ Fin_101.compatible_pair_map_iff ψ _ o
  have admissible_of_bounded_matrix_tests := fun i => Fin_101.map_weighted_matrix_condition ψ (hψ Unit) o (k i).1
  have eventually_residue_span_bound := fun i => Fin_101.map_weighted_matrix_condition ψ (hψ Unit) o (k i).2
  simp only [ha, hx, hy] at admissible_of_bounded_matrix_tests eventually_residue_span_bound
  rw [← hψ κ (auxiliary_analytic_coordinate t (fun i => if c i then x i else y i ⊞₂ b) α), rank_preserving_hom_transfer ψ (hψ Unit)]
  have e : (fun i => map_mem_cone_of_maps_generators ψ (hψ Unit) (if c i then x i else y i ⊞₂ b)) =
      fun i => if c i then x' i else y' i ⊞₂ map_mem_cone_of_maps_generators ψ (hψ Unit) b :=
    funext fun i => by split_ifs <;> simp [Fin_101.map_binary_sum, hx, hy]
  rw [e, analytic_coordinate_split_sup, analytic_coordinate_split_sup]
  exact compatible_pair_matrix_comparison o o' x' y' (fun i => ⟨(k' i).1, admissible_of_bounded_matrix_tests i⟩) (fun i => ⟨(k' i).2, eventually_residue_span_bound i⟩) _ _ α α

end h_arg_1654

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

theorem generated_function_algebra_mono {R : Type} [CommRing R] {g : finitary_linear_group R} {d d' : ℕ} (h : finitary_linear_group.GeneratedFunctionAlgebra g d) (hd : d ≤ d') :
    finitary_linear_group.GeneratedFunctionAlgebra g d' := by
  refine ⟨fun l hl => h.1 l (hd.trans hl), fun l hl => ?_⟩
  rcases lt_or_ge l d with hl' | hl'
  · exact (h.2 l hl').trans (Finset.range_subset_range.2 hd)
  · rw [h.1 l hl']
    exact Finsupp.support_single_subset.trans (by simpa using hl)

theorem map_absolute_bound_le {g : finitary_linear_group (ZMod p)} {d : ℕ} (h : finitary_linear_group.GeneratedFunctionAlgebra g d) :
    (period_map_absolute_value_bound p d).map g.1.toLinearMap ≤ period_map_absolute_value_bound p d := by
  conv_lhs => rw [period_map_absolute_value_bound, Finsupp.supported_eq_span_single]
  rw [Submodule.map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact mem_coordinate_space_iff_support_subset.2 (h.2 i (by simpa using hi))

theorem map_residue_subspace_eq_self {g : finitary_linear_group (ZMod p)} {d : ℕ} (h : finitary_linear_group.GeneratedFunctionAlgebra g d) (h' : finitary_linear_group.GeneratedFunctionAlgebra g⁻¹ d) :
    (period_map_absolute_value_bound p d).map g.1.toLinearMap = period_map_absolute_value_bound p d := by
  exact le_antisymm (map_absolute_bound_le h) fun v wed_100 =>
    ⟨(g⁻¹).1 v, map_absolute_bound_le h' ⟨v, wed_100, rfl⟩, g.1.apply_symm_apply v⟩

theorem common_measure_projective_identity (d d' : finite_coordinate_space p) :
    span (ZMod p) {d + d'} ⊔ span (ZMod p) {d'} = span (ZMod p) {d} ⊔ span (ZMod p) {d'} := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [span_singleton_le_iff_mem]
  · exact add_mem (mem_sup_left (mem_span_singleton_self d))
      (mem_sup_right (mem_span_singleton_self d'))
  · simpa using sub_mem (mem_sup_left (mem_span_singleton_self (d + d')))
      (mem_sup_right (mem_span_singleton_self d'))

private theorem span_inf_eq_bot_of_separation {u v : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hu : φ u ≠ 0) (wed_100 : φ v = 0) :
    span (ZMod p) {u} ⊓ span (ZMod p) {v} = ⊥ := by
  refine eq_bot_iff.2 fun w ⟨hw, hw'⟩ => ?_
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hw
  obtain ⟨c', hc⟩ := mem_span_singleton.1 hw'
  have e := congrArg φ hc
  rw [map_smul, map_smul, wed_100, _root_.smul_zero, smul_eq_mul] at e
  simp [(mul_eq_zero.1 e.symm).resolve_right hu]

def Tag.fg_adjoin_and_is_transcendence_basis (d₀ : ℕ) : Tag p → Submodule (ZMod p) (finite_coordinate_space p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ period_map_absolute_value_bound p d₀

def Tag.rooted_direction_relation (d₀ : ℕ) : Tag p → Prop
  | .inl d => d ∈ period_map_absolute_value_bound p d₀
  | .inr φ => ∀ i, d₀ ≤ i → φ.1 (Finsupp.single i 1) = 0

theorem Tag.eventually_filtered_model_lift : ∀ τ : Tag p, ∀ᶠ d₀ in atTop, τ.rooted_direction_relation d₀ := by
  rintro (d | ⟨φ, hφ⟩)
  · exact eventually_mem_coordinate_bound d
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
    filter_upwards [eventually_ge_atTop N] with d₀ hd i hi using hN i (hd.trans hi)

theorem Tag.rooted_direction_relation.functional_sub_le_of_replacement {d₀ : ℕ} : ∀ {τ : Tag p}, τ.rooted_direction_relation d₀ → τ.fg_adjoin_and_is_transcendence_basis d₀ ≤ period_map_absolute_value_bound p d₀ := by
  rintro (d | φ) h
  · exact (span_singleton_le_iff_mem _ _).2 h
  · exact inf_le_right

theorem Tag.tag_action_preserves_span {d₀ : ℕ} {g : residue_linear_subgroup p} (hg : (period_map_absolute_value_bound p d₀).map g.1.toLinearMap = period_map_absolute_value_bound p d₀) :
    ∀ τ : Tag p, (τ.move g).fg_adjoin_and_is_transcendence_basis d₀ = (τ.fg_adjoin_and_is_transcendence_basis d₀).map g.1.toLinearMap := by
  rintro (d | φ)
  · simp [Tag.move, Tag.fg_adjoin_and_is_transcendence_basis, Submodule.map_span]
  · rw [Tag.move, Tag.fg_adjoin_and_is_transcendence_basis, Tag.fg_adjoin_and_is_transcendence_basis, Submodule.map_inf _ g.1.injective, hg,
      Submodule.map_equiv_eq_comap_symm, LinearMap.ker_comp]

variable {G : ReductionCompatible W j} (T : MeasureUltralimitData (fiber_subobject_action W j) (lifting_coefficient_condition G)) [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ}
  (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)

include h hG

theorem finite_coordinate_submodule_bound {d₀ : ℕ} {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d₀) {g' : finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p}
    (lift : ∀ a, g' (reduce_finsupp_mod_prime a) = reduce_finsupp_mod_prime (g.1 a)) {AnalyticParametrization h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)}
    (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (e : h_arg_12193 = AnalyticParametrization.map g'.toLinearMap) :
    T.b.adjoint_sub_eq_smul_imaginary_unit g (residue_subspace_element T AnalyticParametrization) = residue_subspace_element T h_arg_12193 ∧ T.b.adjoint_sub_eq_smul_imaginary_unit g (exists_factorial_unit_threshold_of_std T d₀ AnalyticParametrization) = exists_factorial_unit_threshold_of_std T d₀ h_arg_12193 := by
  have hρ : ∀ d, d₀ ≤ d → (fiber_subobject_action W j).adjoint_sub_eq_smul_imaginary_unit g (projective_reduction_family G AnalyticParametrization d) = projective_reduction_family G h_arg_12193 d := fun d hd => by
    rw [fiber_action_eq_lie_smul]
    exact smul_projective_reduction_family h hG (hB.trans (absolute_value_bound_mono hd)) (generated_function_algebra_mono hg hd) fun a => by
      rw [← lift, e]; simp [mem_map_equiv]
  have ev := (eventually_ge_atTop d₀).mono hρ
  refine ⟨?_, by rw [exists_factorial_unit_threshold_of_std, exists_factorial_unit_threshold_of_std, MeasureUltralimitData.smul_transfer_eq_transfer_smul, hρ d₀ le_rfl]⟩
  rw [residue_subspace_element, residue_subspace_element, T.map_low_of_small_range g _ (small_range_of_absolute_value_bound h hG hB)]
  exact T.low_congr_eventually ((small_range_of_absolute_value_bound h hG hB').congr (ev.mono fun _ e => e.symm)) ev

theorem factorial_threshold_of_tag {d₀ : ℕ} : ∀ {τ : Tag p}, τ.rooted_direction_relation d₀ →
    Sum.elim (fun d => residue_subspace_element T (span (ZMod p) {d})) (fun φ => T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (chart_measure_element D η l G φ.1)) τ =
      if τ.isLeft then residue_subspace_element T (τ.fg_adjoin_and_is_transcendence_basis d₀) else exists_factorial_unit_threshold_of_std T d₀ (τ.fg_adjoin_and_is_transcendence_basis d₀) ⊞₂ common_measure_element T D η l d₀ := by
  rintro (d | φ) hb
  · rfl
  · exact filtration_eq_kernel_add_tail T h hG φ.2 hb

theorem action_on_indexed_lifts :
    equivariant_family_condition_1 (Sum.elim (fun d => residue_subspace_element T (span (ZMod p) {d})) fun φ => T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (chart_measure_element D η l G φ.1))
      (Tag.move (p := p)) := by
  intro g ι κ _ _ t a α
  obtain ⟨d₀, ha, ha', hi, hi'⟩ := ((eventually_all.2 fun i => Tag.eventually_filtered_model_lift (a i)).and
    ((eventually_all.2 fun i => Tag.eventually_filtered_model_lift (Tag.move g (a i))).and
    ((finitary_linear_group.eventually_finitary_condition (⟨g.1, g.2⟩ : finitary_linear_group (ZMod p))).and
      (finitary_linear_group.eventually_finitary_condition (⟨g.1, g.2⟩ : finitary_linear_group (ZMod p))⁻¹)))).exists
  have valuation_test_element := map_residue_subspace_eq_self hi hi'
  obtain ⟨b, -, hb, hl⟩ := exists_surjective_reduction_mod_prime (p := p) (n := j)
  obtain ⟨G', hG', combine_arithmetic_bounds⟩ := hl _ d₀ hi
  have lift : ∀ a, g.1 (reduce_finsupp_mod_prime a) = reduce_finsupp_mod_prime (G'.1 a) := fun a => by rw [← hb, hG']
  have s := fun i => Tag.rooted_direction_relation.functional_sub_le_of_replacement (ha i)
  have s' := fun i => Tag.rooted_direction_relation.functional_sub_le_of_replacement (ha' i)
  have mv := fun i => finite_coordinate_submodule_bound T h hG combine_arithmetic_bounds lift (s i) (s' i) (Tag.tag_action_preserves_span valuation_test_element (a i))
  have left : ∀ τ : Tag p, (τ.move g).isLeft = τ.isLeft := by rintro (_ | _) <;> rfl
  have pe' := fun i => factorial_threshold_of_tag T h hG (ha' i)
  simp only [left] at pe'
  simp only [fun i => factorial_threshold_of_tag T h hG (ha i), pe']
  exact submodule_hom_comparison_of_bounds (T.b.hom G') (T.b.eta_100 G') (common_measure_element_compatible T h hG d₀)
    (finite_coordinate_submodule_bound T h hG combine_arithmetic_bounds lift le_rfl le_rfl valuation_test_element.symm).2 (fun i => (mv i).1) (fun i => (mv i).2)
    (fun i => ⟨common_measure_residue_comparison T h hG (s i), factorial_threshold_bound T h hG (s i)⟩)
    (fun i => ⟨common_measure_residue_comparison T h hG (s' i), factorial_threshold_bound T h hG (s' i)⟩)
    (fun i => (a i).isLeft = true) t α

theorem transferred_chart_measure_bound {d : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hd : φ d ≠ 0) :
    Mri_100.compatible_ring_filtrations (residue_subspace_element T (span (ZMod p) {d})) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (chart_measure_element D η l G φ)) := by
  obtain ⟨d₀, hd₀, hb⟩ := ((eventually_mem_coordinate_bound d).and (Tag.eventually_filtered_model_lift (.inr ⟨φ, hφ⟩))).exists
  have hB := (span_singleton_le_iff_mem _ _).2 hd₀
  rw [filtration_eq_kernel_add_tail T h hG hφ hb]
  refine threshold_common_measure_bound T h hG hB inf_le_right (eq_bot_iff.2 ?_)
    (sup_ker_inf_eq_coordinate_space hB (mem_span_singleton_self d) hd)
  rintro v ⟨wed_100, hv', -⟩
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 wed_100
  simp_all [LinearMap.mem_ker]

theorem invariant_local_rank_map_of_chart :
    InvariantLocalRankMap (fun d => residue_subspace_element T (span (ZMod p) {d})) fun φ => T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (chart_measure_element D η l G φ) := by
  have z : (0 : ℕ) < 2 := two_pos
  have w : (1 : ℕ) < 2 := one_lt_two
  have hb : ∀ k, k < 2 → ∀ i, 2 ≤ i → indexed_coordinate_functional p k (Finsupp.single i 1) = 0 :=
    fun k hk i hi => (coordinate_functional_apply_basis k i).trans (if_neg (by omega))
  have H0 := filtration_eq_kernel_add_tail T h hG (coordinate_functional_condition 0) (hb 0 z)
  have H1 := filtration_eq_kernel_add_tail T h hG (coordinate_functional_condition 1) (hb 1 w)
  have h_le_6448 := filtration_eq_kernel_add_tail T h hG etale_chart_add (d₀ := 2) fun i hi => by
    simp [hb 0 z i hi, hb 1 w i hi]
  have m : ∀ i, i < 2 → span (ZMod p) {e p i} ≤ period_map_absolute_value_bound p 2 :=
    fun i hi => (span_singleton_le_iff_mem _ _).2 (basis_mem_abs_bound hi)
  have map_affine_points : ∀ i k, i ≠ k → k < 2 → e p k ∈ LinearMap.ker (indexed_coordinate_functional p i) ⊓ period_map_absolute_value_bound p 2 :=
    fun i k hik hk => ⟨by simp [LinearMap.mem_ker, coordinate_functional_apply_basis, hik], basis_mem_abs_bound hk⟩
  have extend_matrix_subspace := sup_ker_inf_eq_coordinate_space inf_le_right (map_affine_points 0 1 zero_ne_one w) (φ := indexed_coordinate_functional p 1) (by simp [coordinate_functional_apply_basis])
  have geometric_reduction_of_scalar_tower := span_inf_eq_bot_of_separation (φ := indexed_coordinate_functional p 0) (u := e p 0) (v := e p 1) (by simp [coordinate_functional_apply_basis])
    (by simp [coordinate_functional_apply_basis])
  have admissible_weight_valuation_bound_1 := residue_bilinear_form_zero T h hG (m 0 z) (m 1 w) geometric_reduction_of_scalar_tower
  refine ⟨?_, action_on_indexed_lifts T h hG, fun c d hc => ?_, fun c φ hc hφ => ?_, residue_projection_zero T h hG (m 0 z),
    transferred_chart_measure_bound T h hG (coordinate_functional_condition 0) (by simp [coordinate_functional_apply_basis]), admissible_weight_valuation_bound_1, ?_, ?_, ?_, ?_⟩
  · rw [span_singleton_eq_bot.2 rfl, residue_element_bot T h hG]
  · rw [span_singleton_smul_eq (isUnit_iff_ne_zero.2 hc)]
  · obtain ⟨d₀, hd⟩ := (Tag.eventually_filtered_model_lift (.inr ⟨φ, hφ⟩ : Tag p)).exists
    have hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0 := hd
    rw [filtration_eq_kernel_add_tail T h hG ((etale_chart_smul_iff_1 hc).2 hφ) (fun i hi => by simp [hd i hi]), filtration_eq_kernel_add_tail T h hG hφ hd,
      LinearMap.ker_smul _ _ hc]
  · have o := transferred_chart_measure_bound T h hG (coordinate_functional_condition 1) (d := e p 1) (by simp [coordinate_functional_apply_basis])
    have n0 : 0 ≤ matrix_family_bilinear_form (residue_subspace_element T (span (ZMod p) {e p 0})) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (chart_measure_element D η l G (indexed_coordinate_functional p 1))) := by
      rw [H1]
      exact threshold_common_measure_comparison T h hG
        ((span_singleton_le_iff_mem _ _).2 (map_affine_points 1 0 one_ne_zero z)) inf_le_right
    linarith [Mri_100.compatible_ring_filtrations.bilinear_le_adjoint_transform o (residue_subspace_element T (span (ZMod p) {e p 0}))]
  · rw [H0, H1]
    exact bilinear_form_average_bound T h hG inf_le_right inf_le_right extend_matrix_subspace
  · have h_loc_15901 : span (ZMod p) {e p 0 + e p 1} ≤ period_map_absolute_value_bound p 2 :=
      (span_singleton_le_iff_mem _ _).2 (add_mem (basis_mem_abs_bound z) (basis_mem_abs_bound w))
    rw [residue_add_eq_sup T h hG h_loc_15901 (m 1 w) (span_inf_eq_bot_of_separation (φ := indexed_coordinate_functional p 0) (by simp [coordinate_functional_apply_basis]) (by simp [coordinate_functional_apply_basis])),
      residue_add_eq_sup T h hG (m 0 z) (m 1 w) geometric_reduction_of_scalar_tower, common_measure_projective_identity]
  · have weighted_bounds_indicator := (sup_comm _ _).trans (sup_ker_inf_eq_coordinate_space inf_le_right (map_affine_points 1 0 one_ne_zero z)
      (φ := indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) (by simp [coordinate_functional_apply_basis]))
    have h_loc_18379 : LinearMap.ker (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) ⊓ period_map_absolute_value_bound p 2 ⊓ (LinearMap.ker (indexed_coordinate_functional p 1) ⊓ period_map_absolute_value_bound p 2)
        = LinearMap.ker (indexed_coordinate_functional p 0) ⊓ period_map_absolute_value_bound p 2 ⊓ (LinearMap.ker (indexed_coordinate_functional p 1) ⊓ period_map_absolute_value_bound p 2) := by
      ext v
      simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> simp_all
    rw [h_le_6448, H1, H0, projective_reduction_sup T h hG inf_le_right inf_le_right,
      projective_reduction_sup T h hG inf_le_right inf_le_right, weighted_bounds_indicator, extend_matrix_subspace, h_loc_18379]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1
