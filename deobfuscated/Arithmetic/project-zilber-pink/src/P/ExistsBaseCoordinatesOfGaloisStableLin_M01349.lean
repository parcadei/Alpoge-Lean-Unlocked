module

public import P.TwoPointTestFunction_M37203

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.AdmissibleSubobjectAction
export _root_.Ari_102.PrimeLocalAnalysis.AdmissibleSubobjectAction (adjoint_sub_eq_smul_imaginary_unit)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.AdmissibleSubobjectAction
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (power_series_evaluation_condition)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
export _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures (orbit_preserving_action_fixed uniform_polynomial_criterion_iff eval_condition_iff_supported)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (dist_translate_and_assoc)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {η l : ℝ} {D : CommonMeasureFamily W} {G : ReductionCompatible W j}

section NormalizedActionData
variable {M : Fin_101.{0} (padic_matrix_set_transform p)} {B : NormalizedActionData p M} {γ : ℝ → ℝ≥0} {y y' : M.F} {d d' : finite_coordinate_space p}
theorem coordinate_projection_condition_2 (i : ℕ) : etale_chart_condition p (Finsupp.lapply i) := by
  refine ⟨fun h => ?_, (eventually_ne_atTop i).mono fun n hn => ?_⟩
  · simpa using LinearMap.congr_fun h (Finsupp.single i 1)
  · simp [e, Finsupp.single_apply, hn.symm]
theorem elimination_of_coord_ne_zero (hγ : measurable_bounded_on_fundamental_interval p γ) (hy : B.independence_condition y) {i : ℕ} (hd : d i ≠ 0) :
    MetricCone.HomogeneousEliminationData (B.F γ d) (B.H γ (Finsupp.lapply i)) y :=
  ((B.adj_100 hγ (coordinate_projection_condition_2 i) hd).filtration_split_iff y).1 ((hy.frame_vanishing_and_independence hγ).2.2 d _ (coordinate_projection_condition_2 i) hd)
theorem add_frame_right_comm (hγ : measurable_bounded_on_fundamental_interval p γ) (hy : B.independence_condition y) (hy' : B.independence_condition y') (hd : d ≠ 0) :
    (y ⊞₂ B.F γ d) ⊞₂ y' = (y ⊞₂ y') ⊞₂ B.F γ d := by
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h0
    exact hd (Finsupp.ext h0)
  have o := B.adj_100 hγ (coordinate_projection_condition_2 i) hi
  rw [binary_sum_comm _ y', ← MetricCone.HomogeneousEliminationData.indep_pair_reassoc o (elimination_of_coord_ne_zero hγ hy' hi) (elimination_of_coord_ne_zero hγ hy hi),
    binary_sum_comm y' y]
theorem mixed_sum_interchange (hγ : measurable_bounded_on_fundamental_interval p γ) (hy : B.independence_condition y) (hy' : B.independence_condition y')
    (ind : LinearIndependent (ZMod p) ![d, d']) {i : ℕ} (hd : d i ≠ 0) (hd' : d' i = 0) :
    (y ⊞₂ B.F γ d) ⊞₂ (y' ⊞₂ B.F γ d') = (y ⊞₂ y') ⊞₂ (B.F γ d ⊞₂ B.F γ d') := by
  have h_ne_zero_37 : d' ≠ 0 := by simpa using ind.ne_zero 1
  have o := B.adj_100 hγ (coordinate_projection_condition_2 i) hd
  have q : MetricCone.HomogeneousEliminationData (B.F γ d) (B.H γ (Finsupp.lapply i)) (B.F γ d') := by
    rw [MetricCone.HomogeneousEliminationData, matrix_family_pairing_comm, B.bilinear_eq_zero_of_linear_independent hγ hγ ind,
      B.pairing_zero_of_chart_vanishes hγ hγ (coordinate_projection_condition_2 i) h_ne_zero_37 (by simpa using hd'), add_zero]
  have hz := MetricCone.HomogeneousEliminationData.box o (elimination_of_coord_ne_zero hγ hy' hd) q
  have h_loc_7969 := MetricCone.HomogeneousEliminationData.box o (elimination_of_coord_ne_zero hγ hy' hd) (elimination_of_coord_ne_zero hγ hy hd)
  rw [binary_sum_comm (y ⊞₂ B.F γ d), ← MetricCone.HomogeneousEliminationData.indep_pair_reassoc o hz (elimination_of_coord_ne_zero hγ hy hd),
    add_frame_right_comm hγ hy' hy h_ne_zero_37, MetricCone.HomogeneousEliminationData.indep_pair_reassoc o h_loc_7969 q, binary_sum_comm y' y, binary_sum_comm (B.F γ d')]
end NormalizedActionData

private theorem exceptional_set_iff_eq_outside {I : Finset prime_measure_index} {a b : characteristic_locus} : exists_common_exceptional_integer I a b ↔ ∀ n ∉ I, a n = b n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩
private theorem tuple_agreement_iff {I : Finset prime_measure_index} {a b : characteristic_locus} : exists_integral_tuple_of_valuation_bound I a b ↔ ∀ n ∈ I, a n = b n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

private theorem renaming_union {γ : residue_coordinate_space} {J : Finset prime_measure_index} (hγ : Renaming γ.1 J) (I : Finset prime_measure_index) :
    Renaming γ.1 (J ∪ I) := by
  refine ⟨fun ω => exceptional_set_iff_eq_outside.2 fun n hn =>
    exceptional_set_iff_eq_outside.1 (hγ.1 ω) n fun h => hn (Finset.mem_union_left _ h),
    fun ω ω' e => tuple_agreement_iff.2 fun n hn => ?_⟩
  by_cases blo_104 : n ∈ J
  · exact tuple_agreement_iff.1 (hγ.2 ω ω' (tuple_agreement_iff.2 fun m hm =>
      tuple_agreement_iff.1 e m (Finset.mem_union_left _ hm))) n blo_104
  · rw [exceptional_set_iff_eq_outside.1 (hγ.1 ω) n blo_104, exceptional_set_iff_eq_outside.1 (hγ.1 ω') n blo_104]
    exact tuple_agreement_iff.1 e n hn

omit [Fact p.Prime] in
theorem exceptional_relation_invariance {γ : residue_coordinate_space} {I J : Finset prime_measure_index} (hγ : Renaming γ.1 I) (hd : Disjoint J I)
    {a b : characteristic_locus}
    (h : exists_common_exceptional_integer J a b) : exists_common_exceptional_integer J (γ.1 a) (γ.1 b) := by
  rw [exceptional_set_iff_eq_outside] at h ⊢
  intro n hn
  by_cases hI : n ∈ I
  · have hf : exists_integral_tuple_of_valuation_bound I a b := tuple_agreement_iff.2 fun m hm => h m (Finset.disjoint_right.1 hd hm)
    exact tuple_agreement_iff.1 (hγ.2 a b hf) n hI
  · rw [exceptional_set_iff_eq_outside.1 (hγ.1 a) n hI, exceptional_set_iff_eq_outside.1 (hγ.1 b) n hI]
    exact h n hn
private theorem even_coordinate_form_add (a b : weighted_polynomial_submodule_of_lattice_pairs p j) : even_coordinate_form (a + b) = fun ω => even_coordinate_form a ω + even_coordinate_form b ω := form_add_period even_embedding a b
private theorem fiber_index_product_fraction (i : ℕ) : exists_fraction_of_adjoin_eq (fiber_index_right p j i * fiber_index_left p j i) 0 = lie_preservation_equations 0 + lie_preservation_equations (2 * i + 2) ∧
    exists_fraction_of_adjoin_eq (fiber_index_right p j i * fiber_index_left p j i) 1 = lie_preservation_equations 1 + lie_preservation_equations (2 * i + 3) ∧
    exists_fraction_of_adjoin_eq (fiber_index_right p j i * fiber_index_left p j i) (2 * i + 2) = lie_preservation_equations 0 ∧ exists_fraction_of_adjoin_eq (fiber_index_right p j i * fiber_index_left p j i) (2 * i + 3) = lie_preservation_equations 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → exists_fraction_of_adjoin_eq (fiber_index_right p j i * fiber_index_left p j i) l = lie_preservation_equations l := by
  rw [normalize_nsmul, normalize_nsmul, normalize_nsmul, normalize_nsmul, (swap_coordinate_pairs_spec i).1, (swap_coordinate_pairs_spec i).2.1, (swap_coordinate_pairs_spec i).2.2.1,
    (swap_coordinate_pairs_spec i).2.2.2.1]
  exact ⟨(paired_coordinate_update i).1, (paired_coordinate_update i).2.1, (paired_coordinate_update i).2.2 0 (by omega) (by omega),
    (paired_coordinate_update i).2.2 1 (by omega) (by omega), fun l a b c d => by
      rw [normalize_nsmul, (swap_coordinate_pairs_spec i).2.2.2.2 l a b c d]
      exact (paired_coordinate_update i).2.2 l c d⟩
variable [W.IsDense] {O : PrimeLinearModel D η l G} (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {u Φ : W.M.F}
omit h hG in
theorem TwoPointTestFunction.preserved_under_nonneg_shift (hΦ : TwoPointTestFunction O u Φ) : mem_polar_cone_1 Φ := by
  obtain ⟨Ξ, h_arg_3910, R⟩ := exists_invariant_orthogonality_data W j 2
  have zero : measurable_bounded_on_fundamental_interval p 0 := measurable_bounded_on_fundamental_interval.const 0
  have n₀ := residue_profile_equivariant (D := D) (j := j + 1)
    (measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := RationalSymplecticTransport η l) (measurable_bounded_interval_profile η l))
  have n₁ := residue_profile_equivariant (D := D) (j := j + 1)
    (measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := RationalSymplecticTransport η l) zero)
  have u₀ := (prime_power_residues_general_position (p := p) (j := j) 0).eventually_norm_sub_fderiv_le_second_variable
  have u₁ := (prime_power_residues_general_position (p := p) (j := j) 1).eventually_norm_sub_fderiv_le_second_variable
  have on : supported_on_variables (prime_index_block p j 0 1) (scale_transition_filtration D η l j) :=
    (supported_box_cone_and_closed _).1.box _ (((prime_power_residues_general_position 0).supported_on_of_depends_on (n₀.eqv.exists_base_coordinates_of_galois_stable_line u₀)).mono Finset.subset_union_left) _
      (((prime_power_residues_general_position 1).supported_on_of_depends_on (n₁.eqv.exists_base_coordinates_of_galois_stable_line u₁)).mono Finset.subset_union_right)
  have mab_100 : SquareCornerBounds Ξ Φ (scale_transition_filtration D η l j) := by
    rw [SquareCornerBounds, R.two 0 (by norm_num) 1 (by norm_num) zero_ne_one Φ _ hΦ.on on]
    exact hΦ.mab_100
  have local_derivation_defect_le : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (scale_transition_filtration D η l j) :=
    (box_cone_of_compatible_pair R.adj_100).box _
      (R.residue_profile_orthogonality D (measurable_bounded_transform (measurable_bounded_interval_profile η l)) (a := 0) (by norm_num)) _
      (R.residue_profile_orthogonality D (measurable_bounded_transform zero) (a := 1) (by norm_num))
  have := SquareCornerBounds.preserved_under_nonneg_shift R.adj_100 local_derivation_defect_le mab_100 (polar_cone_add n₀ n₁ (general_position_of_ne_1 zero_ne_one).eventually_norm_sub_fderiv_le_second_variable) R.inv 0
  simpa using this
include h hG
theorem adjoint_equivariant_1 (g : fib_100 p j) {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) :
    O.T.b.adjoint_sub_eq_smul_imaginary_unit g (O.G' a) = O.G' (g.1 a) := by
  rw [PrimeLinearModel.G', PrimeLinearModel.G', PrimeLinearModel.transfer_invariant_valuation_predicate, PrimeLinearModel.transfer_invariant_valuation_predicate, O.T.smul_transfer_eq_transfer_smul, fiber_action_eq_lie_smul,
    (equivariant_filtration_up_succ h hG).eqv.smul_even_coordinate g ha]
theorem TwoPointTestFunction.move (hΦ : TwoPointTestFunction O u Φ) (g : fib_100 p j) : lie_representation_of_adjoint_generation _ even_embedding g • Φ ∈ reduction_fiber_set G g {0, 1} (RationalSymplecticTransport η l) ∧
    O.transfer_invariant_valuation_predicate (lie_representation_of_adjoint_generation _ even_embedding g • Φ) = prime_model_pair O (exists_fraction_of_adjoin_eq g 0) (exists_fraction_of_adjoin_eq g 1) ∧ (fiber_nilpotent_generators g 0 1).power_series_evaluation_condition (lie_representation_of_adjoint_generation _ even_embedding g • Φ) := by
  refine ⟨by simpa using reduction_fiber_set.move h hG hΦ.eventually_one_le_weighted_norm_sq g, ?_, ?_⟩
  · have hb : ∀ x y, O.T.b.adjoint_sub_eq_smul_imaginary_unit g (x ⊞₂ y) = O.T.b.adjoint_sub_eq_smul_imaginary_unit g x ⊞₂ O.T.b.adjoint_sub_eq_smul_imaginary_unit g y := fun x y => by
      simp only [AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_binary_sum]
    have hs : ∀ (c : ℝ≥0) x, O.T.b.adjoint_sub_eq_smul_imaginary_unit g (c • x) = c • O.T.b.adjoint_sub_eq_smul_imaginary_unit g x := fun c x => by
      simp only [AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_cone_smul]
    simp only [PrimeLinearModel.transfer_invariant_valuation_predicate]
    rw [← fiber_action_eq_lie_smul, ← O.T.smul_transfer_eq_transfer_smul, ← PrimeLinearModel.transfer_invariant_valuation_predicate, hΦ.transfer_invariant_valuation_predicate, prime_model_pair, prime_model_pair, hb, hs, hb,
      adjoint_equivariant_1 h hG g (reduce_lie_equations_ne_zero 0), adjoint_equivariant_1 h hG g (reduce_lie_equations_ne_zero 1),
      O.map_step_move h hG (measurable_bounded_interval_profile η l) g (reduce_lie_equations_ne_zero 0)]
  · simp only [FilteredNilpotentGenerators.power_series_evaluation_condition, fiber_nilpotent_generators, inv_smul_smul]
    exact hΦ.on
theorem lift_mem_prime_fiber (O : PrimeLinearModel D η l G) (g : fib_100 p j) (a : ℕ) :
    G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g a)) ∈ local_model_submodule_2 G g :=
  mem_fiber_of_witness (PrimeLinearModel.single_weight_up h hG g a)
theorem lift_even_coordinate_sum (g : fib_100 p j) (a b c d : ℕ) :
    (O.G' (exists_fraction_of_adjoin_eq g a) ⊞₂ O.G' (exists_fraction_of_adjoin_eq g b)) ⊞₂ (O.G' (exists_fraction_of_adjoin_eq g c) ⊞₂ O.G' (exists_fraction_of_adjoin_eq g d)) =
    O.transfer_invariant_valuation_predicate ((G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g a)) ⊞₂ G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g b))) ⊞₂
      (G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g c)) ⊞₂ G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g d)))) := by
  have m := lift_mem_prime_fiber h hG O g
  have k := (fiber_closed_box_cone h hG g).1
  simp only [PrimeLinearModel.G', PrimeLinearModel.transfer_invariant_valuation_predicate]
  rw [(fiber_map_dist_and_add h hG O.T (k.box _ (m a) _ (m b)) (k.box _ (m c) _ (m d))).2.1,
    (fiber_map_dist_and_add h hG O.T (m a) (m b)).2.1, (fiber_map_dist_and_add h hG O.T (m c) (m d)).2.1]
private theorem exists_pairing_cone_containing_lifts (g : fib_100 p j) (s : Finset ℕ) :
    ∃ K : Set W.M.F, AdditivePairingCone K ∧ ∀ l ∈ s, G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g l)) ∈ K := by
  obtain ⟨K, f, m, -⟩ := exists_pairing_cone_subset_polar (PrimeMeasureTheory_1.linear_independent_reduced_pair g s)
    (x := fun i : s => G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) fun i =>
      ⟨(equivariant_filtration_up_succ h hG).preserved_under_nonneg_shift _ (PrimeMeasureIndependence.even_coordinate_uniformization g i), (equivariant_filtration_up_succ h hG).eqv.exists_base_coordinates_of_galois_stable_line (PrimeMeasureIndependence.even_coordinate_uniformization g i)⟩
  exact ⟨K, f, fun l hl => m ⟨l, hl⟩⟩
theorem prime_model_pair_decomposition (i : ℕ) :
    prime_model_pair O (lie_preservation_equations 0 + lie_preservation_equations (2 * i + 2)) (lie_preservation_equations 1 + lie_preservation_equations (2 * i + 3)) ⊞₂
      prime_model_pair O (lie_preservation_equations (2 * i + 2)) (lie_preservation_equations (2 * i + 3)) =
      prime_model_pair O (lie_preservation_equations 0) (lie_preservation_equations 1) ⊞₂ prime_model_pair O (lie_preservation_equations (2 * i + 2)) (lie_preservation_equations (2 * i + 3)) := by
  have hψ := measurable_bounded_interval_profile (p := p) η l
  have b₂ : exists_fraction_of_adjoin_eq (fiber_index_of_nat p j i) (2 * i + 2) = lie_preservation_equations (2 * i + 2) := (paired_shear_apply i).2.2 _ (by omega) (by omega)
  have b₃ : exists_fraction_of_adjoin_eq (fiber_index_of_nat p j i) (2 * i + 3) = lie_preservation_equations (2 * i + 3) := (paired_shear_apply i).2.2 _ (by omega) (by omega)
  have eventually_weighted_matrix_condition : ∀ {a b : weighted_polynomial_submodule_of_lattice_pairs p j}, reduce_finsupp_mod_prime a ≠ 0 → reduce_finsupp_mod_prime b ≠ 0 → O.Z.independence_condition (RationalSymplecticTransport η l • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.admissible_locus_structure.cone.smul _ _ (pair_add_of_nonzero_reductions O h hG ha hb)
  have k₂ := eventually_weighted_matrix_condition (reduce_lie_equations_ne_zero (2 * i + 2)) (reduce_lie_equations_ne_zero (2 * i + 3))
  have h_linIndep_54 : LinearIndependent (ZMod p) ![reduce_finsupp_mod_prime (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j), reduce_finsupp_mod_prime (lie_preservation_equations (2 * i + 2) : weighted_polynomial_submodule_of_lattice_pairs p j)] :=
    linear_independent_reduced_pair 1 (show 0 ≠ 2 * i + 2 by omega)
  have li : LinearIndependent (ZMod p)
      ![reduce_finsupp_mod_prime (lie_preservation_equations 0 + lie_preservation_equations (2 * i + 2) : weighted_polynomial_submodule_of_lattice_pairs p j), reduce_finsupp_mod_prime (lie_preservation_equations (2 * i + 2) : weighted_polynomial_submodule_of_lattice_pairs p j)] := by
    simpa only [(paired_shear_apply i).1, b₂] using linear_independent_reduced_pair (fiber_index_of_nat p j i) (show 0 ≠ 2 * i + 2 by omega)
  have hB : reduce_finsupp_mod_prime (lie_preservation_equations 1 + lie_preservation_equations (2 * i + 3) : weighted_polynomial_submodule_of_lattice_pairs p j) ≠ 0 := (paired_shear_apply i).2.1 ▸ reduce_fiber_coordinate_ne_zero (fiber_index_of_nat p j i) 1
  obtain ⟨K, f, m⟩ := exists_pairing_cone_containing_lifts h hG (fiber_index_of_nat p j i) {0, 1, 2 * i + 2, 2 * i + 3}
  obtain ⟨K₀, f₀, m₀⟩ := exists_pairing_cone_containing_lifts h hG 1 {0, 1, 2 * i + 2, 2 * i + 3}
  have le := (hG.lifted_filtration_properties h j.le_succ).2.1
  have e₁ := lift_even_coordinate_sum h hG (O := O) (fiber_index_of_nat p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have e₀ := lift_even_coordinate_sum h hG (O := O) 1 0 1 (2 * i + 2) (2 * i + 3)
  rw [AdditivePairingCone.cone_add_add_swap f (m 0 (by simp)) (m 1 (by simp)) (m (2 * i + 2) (by simp))
      (m (2 * i + 3) (by simp)),
    (paired_shear_apply i).1, (paired_shear_apply i).2.1, b₂, b₃, even_coordinate_form_add, even_coordinate_form_add,
    le _ _ (general_position_of_ne_1 (p := p) (j := j) (a := 0) (b := 2 * i + 2) (by omega)).eventually_norm_sub_fderiv_le_second_variable,
    le _ _ (general_position_of_ne_1 (p := p) (j := j) (a := 1) (b := 2 * i + 3) (by omega)).eventually_norm_sub_fderiv_le_second_variable] at e₁
  rw [AdditivePairingCone.cone_add_add_swap f₀ (m₀ 0 (by simp)) (m₀ 1 (by simp)) (m₀ (2 * i + 2) (by simp))
    (m₀ (2 * i + 3) (by simp))] at e₀
  simp only [prime_model_pair]
  rw [mixed_sum_interchange hψ (eventually_weighted_matrix_condition (by simpa using li.ne_zero 0) hB) k₂ li (i := 0)
      (by simp [reduce_finsupp_mod_prime_add, reduce_lie_equation])
      (by simp [reduce_lie_equation, Finsupp.single_apply]),
    mixed_sum_interchange hψ (eventually_weighted_matrix_condition (reduce_lie_equations_ne_zero 0) (reduce_lie_equations_ne_zero 1)) k₂ h_linIndep_54 (i := 0) (by simp [reduce_lie_equation])
      (by simp [reduce_lie_equation, Finsupp.single_apply]),
    reduce_finsupp_mod_prime_add, O.Z.add_independent_shear_invariant hψ h_linIndep_54, ← smul_metric_cone_box, ← smul_metric_cone_box, e₁.trans e₀.symm]
  rfl
theorem TwoPointTestFunction.flat (hΦ : TwoPointTestFunction O u Φ) (i : ℕ) :
    lie_representation_of_adjoint_generation _ even_embedding (fiber_index_right p j i * fiber_index_left p j i) • Φ ⊞₂ lie_representation_of_adjoint_generation _ even_embedding (fiber_index_left p j i) • Φ =
    Φ ⊞₂ lie_representation_of_adjoint_generation _ even_embedding (fiber_index_left p j i) • Φ := by
  have f := fiber_index_product_fraction (p := p) (j := j) i
  have b₂ : exists_fraction_of_adjoin_eq (fiber_index_of_nat p j i) (2 * i + 2) = lie_preservation_equations (2 * i + 2) := (paired_shear_apply i).2.2 _ (by omega) (by omega)
  have b₃ : exists_fraction_of_adjoin_eq (fiber_index_of_nat p j i) (2 * i + 3) = lie_preservation_equations (2 * i + 3) := (paired_shear_apply i).2.2 _ (by omega) (by omega)
  have image_mem_of_dual_frames := hΦ.move h hG (fiber_index_right p j i * fiber_index_left p j i)
  have polynomial_scale_index := hΦ.move h hG (fiber_index_left p j i)
  rw [f.1, f.2.1] at image_mem_of_dual_frames
  rw [(swap_coordinate_pairs_spec i).1, (swap_coordinate_pairs_spec i).2.1] at polynomial_scale_index
  have hd : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    omega
  have xA :=
    reduction_fiber_set.map_aeval_eq_zero_of_ker_le h hG (germ_pair_congr (f.1.trans (paired_shear_apply i).1.symm) (f.2.1.trans (paired_shear_apply i).2.1.symm)) image_mem_of_dual_frames.1
  have xC := reduction_fiber_set.map_aeval_eq_zero_of_ker_le h hG (germ_pair_congr ((swap_coordinate_pairs_spec i).1.trans b₂.symm) ((swap_coordinate_pairs_spec i).2.1.trans b₃.symm)) polynomial_scale_index.1
  have h_loc_3718 := reduction_fiber_set.map_aeval_eq_zero_of_ker_le h hG (g' := 1) (germ_pair_congr (swap_coordinate_pairs_spec i).1 (swap_coordinate_pairs_spec i).2.1) polynomial_scale_index.1
  have s₄ : GermExpressionBound 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) =
      GermExpressionBound (fiber_index_of_nat p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have m := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => exists_finite_eval_expansion (fiber_index_of_nat p j i) hl
    have m₁ := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) =>
      exists_finite_eval_expansion (1 : fib_100 p j) hl
    refine germ_span_eq_of_mutual_mem (fun l hl => ?_) (fun l hl => ?_) <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl <;>
      rcases hl with (rfl | rfl) | (rfl | rfl)
    · have := sub_mem (m 0 (by simp)) (m (2 * i + 2) (by simp))
      rwa [(paired_shear_apply i).1, b₂, add_sub_cancel_right] at this
    · have := sub_mem (m 1 (by simp)) (m (2 * i + 3) (by simp))
      rwa [(paired_shear_apply i).2.1, b₃, add_sub_cancel_right] at this
    · exact (show lie_preservation_equations (2 * i + 2) ∈ _ from b₂ ▸ m (2 * i + 2) (by simp))
    · exact (show lie_preservation_equations (2 * i + 3) ∈ _ from b₃ ▸ m (2 * i + 3) (by simp))
    · rw [(paired_shear_apply i).1]
      exact add_mem (m₁ 0 (by simp)) (m₁ (2 * i + 2) (by simp))
    · rw [(paired_shear_apply i).2.1]
      exact add_mem (m₁ 1 (by simp)) (m₁ (2 * i + 3) (by simp))
    · rw [b₂]
      exact m₁ _ (by simp)
    · rw [b₃]
      exact m₁ _ (by simp)
  apply dist_eq_zero.1
  rw [← (fiber_map_dist_and_add h hG O.T (reduction_fiber_set.mem_fiber_of_mem_restriction (reduction_fiber_set.box h hG hd xA xC))
      (reduction_fiber_set.mem_fiber_of_mem_restriction (reduction_fiber_set.map_aeval_eq_zero_of_ker_le h hG s₄ (reduction_fiber_set.box h hG hd hΦ.eventually_one_le_weighted_norm_sq h_loc_3718)))).1,
    (fiber_map_dist_and_add h hG O.T (reduction_fiber_set.mem_fiber_of_mem_restriction xA) (reduction_fiber_set.mem_fiber_of_mem_restriction xC)).2.1,
    (fiber_map_dist_and_add h hG O.T (reduction_fiber_set.mem_fiber_of_mem_restriction hΦ.eventually_one_le_weighted_norm_sq) (reduction_fiber_set.mem_fiber_of_mem_restriction h_loc_3718)).2.1,
    show O.T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit _ = _ from image_mem_of_dual_frames.2.1, show O.T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit _ = _ from polynomial_scale_index.2.1,
    show O.T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit _ = _ from hΦ.transfer_invariant_valuation_predicate,
    prime_model_pair_decomposition h hG i,
    dist_self]

omit h hG in
private theorem even_form_of_lie_equations {γ : residue_coordinate_space} {I : Finset prime_measure_index} (hγ : Renaming γ.1 I) {l : ℕ}
    (hl : prime_power_coordinate_2 p j l ∉ I)
    (ω : characteristic_locus) : even_coordinate_form (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p j) (γ.1 ω) = even_coordinate_form (lie_preservation_equations l) ω := by
  have := (coordinate_eq_iff (two_le_prime_pow_succ p j) (even_embedding l) (γ.1 ω) ω).2 (exceptional_set_iff_eq_outside.1 (hγ.1 ω) _ hl)
  rw [← even_embedding_generator_bound] at this
  exact this
theorem TwoPointTestFunction.exists_base_coordinates_of_galois_stable_line (hΦ : TwoPointTestFunction O u Φ) : bou_100 (relation_term_family p j 0 1) Φ := by
  intro γ hγ
  have wed_100 : ∀ ω, relation_term_family p j 0 1 (γ.1 ω) = relation_term_family p j 0 1 ω := fun ω => by
    simpa using (congrFun hγ (γ.1 ω)).symm
  obtain ⟨J, blo_104⟩ := γ.2
  obtain ⟨m, hm⟩ := exists_translate_dist_sq (p := p) (j := j) (J ∪ prime_index_block p j 0 1)
  have h_loc_871 := hm m le_rfl
  have nonproportional_of_distinct_unit_residues := Finset.disjoint_union_right.1 h_loc_871
  have f := fiber_index_product_fraction (p := p) (j := j) m
  have mem₂ : prime_power_coordinate_2 p j (2 * m + 2) ∈ prime_index_block p j (2 * m + 2) (2 * m + 3) := by simp [prime_index_block]
  have h_mem_1275 : prime_power_coordinate_2 p j (2 * m + 3) ∈ prime_index_block p j (2 * m + 2) (2 * m + 3) := by simp [prime_index_block]
  have h_loc_22547 : ∀ (δ : residue_coordinate_space) (I : Finset prime_measure_index), Renaming δ.1 I →
      Disjoint (prime_index_block p j (2 * m + 2) (2 * m + 3)) I →
      ∀ (g : fib_100 p j) {y : W.M.F}, (fiber_nilpotent_generators g 0 1).power_series_evaluation_condition y →
      (fiber_nilpotent_generators g 0 1).local_orbit_comparison = exists_common_exceptional_integer (prime_index_block p j (2 * m + 2) (2 * m + 3)) →
      (∀ ω, even_coordinate_form (exists_fraction_of_adjoin_eq g 0) (δ.1 ω) = even_coordinate_form (exists_fraction_of_adjoin_eq g 0) ω) → (∀ ω, even_coordinate_form (exists_fraction_of_adjoin_eq g 1) (δ.1 ω) = even_coordinate_form (exists_fraction_of_adjoin_eq g 1) ω) →
      δ • y = y := by
    intro δ I hδ hd g y hy hc e₀ e₁
    refine orbit_preserving_action_fixed hy (fun ω => ?_) (fun a b hab => ?_)
    · have e := even_form_action_compatible g (zero_ne_one (α := ℕ))
      rw [FilteredNilpotentGenerators.Is] at e
      rw [← e]
      show exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) (δ.1 ω) = exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) ω
      simp only [exi_114, e₀, e₁]
    · rw [hc] at hab ⊢
      exact exceptional_relation_invariance hδ hd hab
  have w₂ := even_form_of_lie_equations blo_104 (fun h => Finset.disjoint_left.1 nonproportional_of_distinct_unit_residues.1 mem₂ h)
  have w₃ := even_form_of_lie_equations blo_104 (fun h => Finset.disjoint_left.1 nonproportional_of_distinct_unit_residues.1 h_mem_1275 h)
  have automorphism_fixes : γ • lie_representation_of_adjoint_generation _ even_embedding (fiber_index_right p j m * fiber_index_left p j m) • Φ = lie_representation_of_adjoint_generation _ even_embedding (fiber_index_right p j m * fiber_index_left p j m) • Φ :=
    h_loc_22547 γ J blo_104 nonproportional_of_distinct_unit_residues.1 _ (hΦ.move h hG _).2.2
      (orbit_comparison_eq ⟨by omega, by omega⟩ f.2.2.1 f.2.2.2.1 f.2.2.2.2)
      (fun ω => by
        rw [f.1, even_coordinate_form_add]
        exact congrArg₂ (· + ·) (congrArg Prod.fst (wed_100 ω)) (w₂ ω))
      (fun ω => by
        rw [f.2.1, even_coordinate_form_add]
        exact congrArg₂ (· + ·) (congrArg Prod.snd (wed_100 ω)) (w₃ ω))
  have h_loc_15023 := orbit_comparison_eq (g := fiber_index_left p j m) ⟨by omega, by omega⟩ (swap_coordinate_pairs_spec m).2.2.1 (swap_coordinate_pairs_spec m).2.2.2.1
    (swap_coordinate_pairs_spec m).2.2.2.2
  have h_loc_17459 : supported_on_variables (prime_index_block p j (2 * m + 2) (2 * m + 3)) (lie_representation_of_adjoint_generation _ even_embedding (fiber_index_left p j m) • Φ) :=
    fun δ I hδ hd =>
    h_loc_22547 δ I hδ hd _ (hΦ.move h hG _).2.2 h_loc_15023
      (fun ω => by
        rw [(swap_coordinate_pairs_spec m).1]
        exact even_form_of_lie_equations hδ (fun h => Finset.disjoint_left.1 hd mem₂ h) ω)
      (fun ω => by
        rw [(swap_coordinate_pairs_spec m).2.1]
        exact even_form_of_lie_equations hδ (fun h => Finset.disjoint_left.1 hd h_mem_1275 h) ω)
  have exists_cartan_fixed_pointwise : γ • lie_representation_of_adjoint_generation _ even_embedding (fiber_index_left p j m) • Φ = lie_representation_of_adjoint_generation _ even_embedding (fiber_index_left p j m) • Φ :=
    h_loc_17459 γ J blo_104 nonproportional_of_distinct_unit_residues.1
  have fl := hΦ.flat h hG m
  have e : γ • Φ ⊞₂ lie_representation_of_adjoint_generation _ even_embedding (fiber_index_left p j m) • Φ = Φ ⊞₂ lie_representation_of_adjoint_generation _ even_embedding (fiber_index_left p j m) • Φ := by
    have := congrArg (γ • ·) fl
    simp only [smul_box_add, automorphism_fixes, exists_cartan_fixed_pointwise] at this
    rw [← this, fl]
  have h_loc_14861 : finite_prime_integrable_all_steps W (prime_index_block p j (2 * m + 2) (2 * m + 3)) (γ • Φ) :=
    ((hΦ.on.mono (Finset.subset_union_right (s₁ := J))).renaming (renaming_union blo_104 _)).exists_common_exceptional_integer h_loc_871
  have := (dist_translate_and_assoc (B := FilteredNilpotentGenerators.extract_weighted_indices _) ((TwoPointTestFunction.preserved_under_nonneg_shift hΦ).g _) (eval_condition_iff_supported.2 h_loc_17459) (uniform_polynomial_criterion_iff.2 h_loc_14861)
    (uniform_polynomial_criterion_iff.2 (hΦ.on.exists_common_exceptional_integer nonproportional_of_distinct_unit_residues.2))).1
  rw [binary_sum_comm _ (γ • Φ), binary_sum_comm _ Φ, e, dist_self] at this
  exact dist_eq_zero.1 this.symm
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
