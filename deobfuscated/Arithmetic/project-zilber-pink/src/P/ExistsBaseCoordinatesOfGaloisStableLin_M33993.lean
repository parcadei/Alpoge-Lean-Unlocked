module

public import P.TwoPointTestFunction_M99884

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.IndependentPrimeMeasures
open _root_.Ari_102
open MetricCone Had_100 PrimeLocalAnalysis PrimeLocalAnalysis.PrimeIndexedMeasures
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {η l η' l' : ℝ} {D : CommonMeasureFamily W}
  {G : ReductionCompatible W j}

variable [W.IsDense] {O : PrimeLinearModel D η l G} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
  {u Φ : W.M.F}
omit h hG in
theorem TwoPointTestFunction.preserved_under_nonneg_shift (hΦ : TwoPointTestFunction O η' l' u Φ) : mem_polar_cone_1 Φ := by
  obtain ⟨Ξ, h_arg_3910, R⟩ := exists_invariant_orthogonality_data W j 2
  have a := measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := RationalSymplecticTransport η' l') (measurable_bounded_interval_profile (p := p) η' l')
  have b := measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := RationalSymplecticTransport η' l') (measurable_bounded_on_fundamental_interval.const (p := p) 0)
  have two := general_position_of_ne_1 (p := p) (j := j) zero_ne_one
  have mab_100 : SquareCornerBounds Ξ Φ _ := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (two.supported_on_of_depends_on (joint_parameter_comparison (residue_profile_equivariant a).eqv (residue_profile_equivariant b).eqv two.eventually_norm_sub_fderiv_le_second_variable))).trans hΦ.mab_100
  simpa using mab_100.preserved_under_nonneg_shift R.adj_100 ((box_cone_of_compatible_pair R.adj_100).box _ (R.residue_profile_orthogonality D a two_pos) _
    (R.residue_profile_orthogonality D b one_lt_two)) (polar_cone_add (residue_profile_equivariant a) (residue_profile_equivariant b) two.eventually_norm_sub_fderiv_le_second_variable) R.inv 0
private theorem fiber_index_product_fraction (i : ℕ) : exists_fraction_of_adjoin_eq (fiber_index_right p j i * fiber_index_left p j i) 0 = lie_preservation_equations 0 + lie_preservation_equations (2 * i + 2) ∧
    exists_fraction_of_adjoin_eq (fiber_index_right p j i * fiber_index_left p j i) 1 = lie_preservation_equations 1 + lie_preservation_equations (2 * i + 3) := by
  rw [normalize_nsmul, normalize_nsmul, (swap_coordinate_pairs_spec i).1, (swap_coordinate_pairs_spec i).2.1]
  exact ⟨(paired_coordinate_update i).1, (paired_coordinate_update i).2.1⟩
include h hG
theorem TwoPointTestFunction.move (hΦ : TwoPointTestFunction O η' l' u Φ) (g : fib_100 p j) :
    lie_representation_of_adjoint_generation _ even_embedding g • Φ ∈ reduction_fiber_set G g {0, 1} (RationalSymplecticTransport η' l') ∧
    O.transfer_invariant_valuation_predicate (lie_representation_of_adjoint_generation _ even_embedding g • Φ) = prime_model_pair O η' l' (exists_fraction_of_adjoin_eq g 0) (exists_fraction_of_adjoin_eq g 1) ∧
      (fiber_nilpotent_generators g 0 1).power_series_evaluation_condition (lie_representation_of_adjoint_generation _ even_embedding g • Φ) := by
  refine ⟨by simpa using reduction_fiber_set.move h hG hΦ.eventually_one_le_weighted_norm_sq g, ?_, by simpa [FilteredNilpotentGenerators.power_series_evaluation_condition, fiber_nilpotent_generators] using hΦ.on⟩
  rw [PrimeLinearModel.transfer_invariant_valuation_predicate, ← fiber_action_eq_lie_smul, ← O.T.smul_transfer_eq_transfer_smul, ← PrimeLinearModel.transfer_invariant_valuation_predicate, hΦ.transfer_invariant_valuation_predicate, prime_model_pair, prime_model_pair,
    ← adjoint_equivariant_1 h hG g (reduce_lie_equations_ne_zero 0), ← adjoint_equivariant_1 h hG g (reduce_lie_equations_ne_zero 1),
    ← O.map_step_move h hG (measurable_bounded_interval_profile η' l') g (reduce_lie_equations_ne_zero 0)]
  simp only [AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, Fin_101.map_binary_sum, Fin_101.map_cone_smul]
theorem prime_model_pair_decomposition (i : ℕ) :
    prime_model_pair O η' l' (lie_preservation_equations 0 + lie_preservation_equations (2 * i + 2)) (lie_preservation_equations 1 + lie_preservation_equations (2 * i + 3)) ⊞₂
            prime_model_pair O η' l' (lie_preservation_equations (2 * i + 2)) (lie_preservation_equations (2 * i + 3)) =
      prime_model_pair O η' l' (lie_preservation_equations 0) (lie_preservation_equations 1) ⊞₂ prime_model_pair O η' l' (lie_preservation_equations (2 * i + 2)) (lie_preservation_equations (2 * i + 3)) := by
  have hψ := measurable_bounded_interval_profile (p := p) η' l'
  have local_derivation_defect_le : ∀ {a b : weighted_polynomial_submodule_of_lattice_pairs p j}, reduce_finsupp_mod_prime a ≠ 0 → reduce_finsupp_mod_prime b ≠ 0 →
      O.Z.independence_condition (RationalSymplecticTransport η' l' • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.admissible_locus_structure.cone.smul _ _ (pair_add_of_nonzero_reductions O h hG ha hb)
  obtain ⟨b₀, b₁, b₂⟩ := paired_shear_apply (p := p) (j := j) i
  have base : LinearIndependent (ZMod p)
      ![reduce_finsupp_mod_prime (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j), reduce_finsupp_mod_prime (lie_preservation_equations (2 * i + 2) : weighted_polynomial_submodule_of_lattice_pairs p j)] := linear_independent_reduced_pair 1 (by omega)
  have finite_polynomial_system_estimate := linear_independent_reduced_pair (fiber_index_of_nat p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have sh := lift_even_coordinate_sum (O := O) h hG (fiber_index_of_nat p j i) 0 1 (2 * i + 2) (2 * i + 3)
  rw [b₀, b₂ _ (by omega) (by omega)] at finite_polynomial_system_estimate
  rw [b₀, b₁, b₂ _ (by omega) (by omega), b₂ _ (by omega) (by omega), even_coordinate_form, even_coordinate_form, form_add_period,
    form_add_period] at sh
  rw [prime_model_pair, prime_model_pair, prime_model_pair, mixed_sum_interchange hψ (local_derivation_defect_le (b₀ ▸ reduce_fiber_coordinate_ne_zero _ 0) (b₁ ▸ reduce_fiber_coordinate_ne_zero _ 1))
      (local_derivation_defect_le (reduce_lie_equations_ne_zero _) (reduce_lie_equations_ne_zero _)) finite_polynomial_system_estimate (i := 0) (by simp [reduce_finsupp_mod_prime_add, reduce_lie_equation])
      (by simp [reduce_lie_equation]),
    mixed_sum_interchange hψ (local_derivation_defect_le (reduce_lie_equations_ne_zero _) (reduce_lie_equations_ne_zero _)) (local_derivation_defect_le (reduce_lie_equations_ne_zero _) (reduce_lie_equations_ne_zero _))
      base (i := 0) (by simp [reduce_lie_equation]) (by simp [reduce_lie_equation]), reduce_finsupp_mod_prime_add, O.Z.add_independent_shear_invariant hψ base,
    ← smul_metric_cone_box, ← smul_metric_cone_box, sh]
  have up := (hG.lifted_filtration_properties h j.le_succ).2.1
  have e := bilinear_sum_mono (equivariant_filtration_up_succ h hG) (equivariant_filtration_up_succ h hG) (equivariant_filtration_up_succ h hG).eqv (equivariant_filtration_up_succ h hG).eqv up up _ _
    ((general_position_of_ne_1 zero_ne_one).exi_114 (general_position_of_ne_1 (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
      (disjoint_of_pairwise_ne (by omega))).eventually_norm_sub_fderiv_le_second_variable
  congr 2
  exact (congrArg O.transfer_invariant_valuation_predicate e).trans (lift_even_coordinate_sum h hG 1 0 1 (2 * i + 2) (2 * i + 3)).symm
theorem TwoPointTestFunction.flat (hΦ : TwoPointTestFunction O η' l' u Φ) (i : ℕ) :
    lie_representation_of_adjoint_generation _ even_embedding (fiber_index_right p j i * fiber_index_left p j i) • Φ ⊞₂ lie_representation_of_adjoint_generation _ even_embedding (fiber_index_left p j i) • Φ =
      Φ ⊞₂ lie_representation_of_adjoint_generation _ even_embedding (fiber_index_left p j i) • Φ := by
  obtain ⟨b₀, b₁, b₂⟩ := paired_shear_apply (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := swap_coordinate_pairs_spec (p := p) (j := j) i
  obtain ⟨f₀, f₁⟩ := fiber_index_product_fraction (p := p) (j := j) i
  have B₂ := b₂ (2 * i + 2) (by omega) (by omega)
  have B₃ := b₂ (2 * i + 3) (by omega) (by omega)
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (fiber_index_right p j i * fiber_index_left p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (fiber_index_left p j i)
  have pB := reduction_fiber_set.map_aeval_eq_zero_of_ker_le h hG (germ_pair_congr (f₀.trans b₀.symm) (f₁.trans b₁.symm)) m₁
  have power_bounds_of_rank_le := reduction_fiber_set.map_aeval_eq_zero_of_ker_le h hG (germ_pair_congr (c₀.trans B₂.symm) (c₁.trans B₃.symm)) m₂
  have n₁ := reduction_fiber_set.map_aeval_eq_zero_of_ker_le h hG (germ_pair_congr (g' := 1) c₀ c₁) m₂
  set s : Finset ℕ := {0, 1} ∪ {2 * i + 2, 2 * i + 3}
  have z₀ : 0 ∈ s := by simp [s]
  have z₁ : 1 ∈ s := by simp [s]
  have w₀ : 2 * i + 2 ∈ s := by simp [s]
  have w₁ : 2 * i + 3 ∈ s := by simp [s]
  have sp : GermExpressionBound (fiber_index_of_nat p j i) s = GermExpressionBound 1 s := by
    refine germ_span_eq_of_mutual_mem (fun l hl => ?_) (fun l hl => ?_) <;>
      simp only [s, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl <;>
      rcases hl with (rfl | rfl) | rfl | rfl
    · rw [b₀]; exact add_mem (exists_finite_eval_expansion 1 z₀) (exists_finite_eval_expansion 1 w₀)
    · rw [b₁]; exact add_mem (exists_finite_eval_expansion 1 z₁) (exists_finite_eval_expansion 1 w₁)
    · rw [B₂]; exact exists_finite_eval_expansion 1 w₀
    · rw [B₃]; exact exists_finite_eval_expansion 1 w₁
    · have m := sub_mem (exists_finite_eval_expansion (fiber_index_of_nat p j i) z₀) (exists_finite_eval_expansion _ w₀)
      rwa [b₀, B₂, add_sub_cancel_right] at m
    · have m := sub_mem (exists_finite_eval_expansion (fiber_index_of_nat p j i) z₁) (exists_finite_eval_expansion _ w₁)
      rwa [b₁, B₃, add_sub_cancel_right] at m
    · exact (B₂ ▸ exists_finite_eval_expansion (fiber_index_of_nat p j i) w₀ :)
    · exact (B₃ ▸ exists_finite_eval_expansion (fiber_index_of_nat p j i) w₁ :)
  have L := reduction_fiber_set.mem_fiber_of_mem_restriction (reduction_fiber_set.map_aeval_eq_zero_of_ker_le h hG sp (reduction_fiber_set.box h hG (by simp) pB power_bounds_of_rank_le))
  rw [← dist_eq_zero, ← (fiber_map_dist_and_add h hG O.T L (reduction_fiber_set.mem_fiber_of_mem_restriction (reduction_fiber_set.box h hG (by simp) hΦ.eventually_one_le_weighted_norm_sq n₁))).1,
    (fiber_map_dist_and_add h hG O.T (reduction_fiber_set.mem_fiber_of_mem_restriction pB) (reduction_fiber_set.mem_fiber_of_mem_restriction power_bounds_of_rank_le)).2.1,
    (fiber_map_dist_and_add h hG O.T (reduction_fiber_set.mem_fiber_of_mem_restriction hΦ.eventually_one_le_weighted_norm_sq) (reduction_fiber_set.mem_fiber_of_mem_restriction n₁)).2.1, dist_eq_zero]
  change O.transfer_invariant_valuation_predicate _ ⊞₂ O.transfer_invariant_valuation_predicate _ = O.transfer_invariant_valuation_predicate _ ⊞₂ O.transfer_invariant_valuation_predicate _
  rw [g₁, g₂, hΦ.transfer_invariant_valuation_predicate, f₀, f₁, c₀, c₁, prime_model_pair_decomposition h hG]
theorem TwoPointTestFunction.exists_base_coordinates_of_galois_stable_line (hΦ : TwoPointTestFunction O η' l' u Φ) : bou_100 (relation_term_family p j 0 1) Φ := by
  intro γ hγ
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, h_le_8549⟩ := exists_translate_dist_sq (p := p) (j := j) I
  have nonproportional_of_distinct_unit_residues := h_le_8549 i le_rfl
  obtain ⟨-, -, a₂⟩ := paired_coordinate_update (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := swap_coordinate_pairs_spec (p := p) (j := j) i
  obtain ⟨f₀, f₁⟩ := fiber_index_product_fraction (p := p) (j := j) i
  have inv_mem_and_exists_lift := general_position_of_ne_1 (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : characteristic_locus → Γ}, prime_power_lift_condition_reindex γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have h_loc_10895 := keep hγ
  have exists_parity_witness := keep (Renaming.reindex_eq_self_of_depends_on hI nonproportional_of_distinct_unit_residues.symm inv_mem_and_exists_lift.exists_polynomial_relation_of_finrank_lt)
  have h_loc_22296 := even_form_action_compatible (fiber_index_left p j i) zero_ne_one
  rw [c₀, c₁] at h_loc_22296
  have h_loc_17459 : supported_on_variables (prime_index_block p j (2 * i + 2) (2 * i + 3)) (lie_representation_of_adjoint_generation _ even_embedding (fiber_index_left p j i) • Φ) :=
    eval_condition_iff_supported.1 ((FilteredNilpotentGenerators.relation_congr (h_loc_22296.symm.trans inv_mem_and_exists_lift.is) (orbit_comparison_eq (by omega) c₂ c₃ c₄) _).1
      (hΦ.move h hG _).2.2)
  have h_loc_13469 := even_form_action_compatible (fiber_index_right p j i * fiber_index_left p j i) zero_ne_one
  rw [f₀, f₁, even_coordinate_form, even_coordinate_form, form_add_period, form_add_period] at h_loc_13469
  have h_loc_1681 := orbit_comparison_eq (g := fiber_index_right p j i * fiber_index_left p j i) (m := 2 * i + 2) (m' := 2 * i + 3)
    (by omega) (by rw [normalize_nsmul, c₂]; exact a₂ 0 (by omega) (by omega))
    (by rw [normalize_nsmul, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [normalize_nsmul, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have automorphism_fixes := orbit_preserving_action_fixed (hΦ.move h hG _).2.2 (fun ω => h_loc_13469 ▸ Prod.ext
      (congrArg₂ (· + ·) (congrArg Prod.fst (h_loc_10895 ω)) (congrArg Prod.fst (exists_parity_witness ω)))
      (congrArg₂ (· + ·) (congrArg Prod.snd (h_loc_10895 ω)) (congrArg Prod.snd (exists_parity_witness ω))))
    fun a b e => h_loc_1681 ▸ exceptional_relation_invariance hI nonproportional_of_distinct_unit_residues (h_loc_1681 ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [smul_box_add] at e
  rw [automorphism_fixes, h_loc_17459 γ I hI nonproportional_of_distinct_unit_residues, hΦ.flat h hG i] at e
  have off := hΦ.on.exists_common_exceptional_integer (W := W) (disjoint_of_pairwise_ne (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  have c := (dist_translate_and_assoc (hΦ.preserved_under_nonneg_shift.g _) (eval_condition_iff_supported.2 h_loc_17459) (uniform_polynomial_criterion_iff.2 (off.g hI nonproportional_of_distinct_unit_residues))
    (uniform_polynomial_criterion_iff.2 off)).1
  rw [binary_sum_comm _ (γ • Φ), binary_sum_comm _ Φ, ← e, dist_self] at c
  exact dist_eq_zero.1 c.symm
end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.IndependentPrimeMeasures
