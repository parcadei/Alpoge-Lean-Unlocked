module

public import P.FunctionalSubLeOfReplacement_M70853
import P.IntegrableMulOnFundamentalInterval_M82066
import P.PlaneInterpolationBound_M69555
import P.GaloisFamilyEstimate_M64012

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {Q : configuration_space N → Prop} {J f : prime_measure_space_type N} {Δ : ℕ → prime_measure_space_type N}

namespace ClosedConfigurationModel
variable (R : ClosedConfigurationModel Q f)
variable (hQ : ConfigurationCone Q) (hf : EquivariantRadialContraction Q f) (hp : configuration_measure_condition_2 Q f) {x : configuration_space N}

include hQ in
private theorem mem_valuation_subring_of_is_integral_2 : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
include hQ in
private theorem configuration_piece_mem (hx : Q x) (β t : ℝ) : R.configuration_filtration_piece x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.mem_valuation_subring_of_is_integral_2 hQ) (R.T.iterate_mem_ratio_closure _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))

include hQ hf hp
theorem antitone_configuration_filtration (hx : Q x) (β : ℝ) : Antitone (R.configuration_filtration_piece x β) := fun t _ h =>
  le_inf inf_le_left (R.scaled_evaluation_subobject hQ hf hp hx (Real.exp_pos t) (Real.exp_le_exp.2 h) β)
private theorem filtration_piece_range_bound (hx : Q x) (β : ℝ) : R.T.subspace_family_condition (Set.range (R.configuration_filtration_piece x β)) (R.difference_eq_sum_self_pairings x β) :=
  (Closed_1.relative_measure_tendsto_zero (R.configuration_piece_mem hQ hx β) (R.antitone_configuration_filtration hQ hf hp hx β)).1
private theorem self_pairing_difference_mem_ideal (hx : Q x) (β : ℝ) : R.difference_eq_sum_self_pairings x β ∈ R.T.C Unit := (R.filtration_piece_range_bound hQ hf hp hx β).1
private theorem pairing_difference_le_filtration (hx : Q x) (β t : ℝ) : R.difference_eq_sum_self_pairings x β ≤ R.configuration_filtration_piece x β t := (R.filtration_piece_range_bound hQ hf hp hx β).2.1 _ ⟨t, rfl⟩
private theorem filtration_factorization (hx : Q x) (β φ : ℝ) :
    R.T.toRelativeSubmoduleMeasure.SquareCornerBounds atTop (R.configuration_filtration_piece x β) fun _ => R.T.exists_group_factorization φ (R.difference_eq_sum_self_pairings x β) :=
  (Closed_1.relative_measure_tendsto_zero (R.configuration_piece_mem hQ hx β) (R.antitone_configuration_filtration hQ hf hp hx β)).2 φ
private theorem pairing_scale_eq_mul (hx : Q x) (β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.exists_monic_annihilator_of_commute (R.difference_eq_sum_self_pairings x β) φ = φ * matrix_scale_bound x.norm β := by
  refine tendsto_nhds_unique
    (Closed_1.tendsto_subobject_functional (R.self_pairing_difference_mem_ideal hQ hf hp hx β) (R.pairing_difference_le_filtration hQ hf hp hx β) (R.filtration_factorization hQ hf hp hx β φ))
    (((tendsto_scale_threshold_difference x.norm β hφ).comp Real.tendsto_exp_atTop).congr fun t => ?_)
  rw [configuration_filtration_piece, R.scaled_measure_eq_threshold_difference hQ hf hp (hQ.scale hx (Real.exp_pos t)) _ hφ, (hQ.plus hx).norm_scale_1 (Real.exp_pos t),
    Function.comp_apply]
theorem principal_part_basis_and_rank (hx : Q x) (β : ℝ) :
    R.T.PrincipalPartBasis (R.difference_eq_sum_self_pairings x β) ∧ R.T.exi_111 (R.difference_eq_sum_self_pairings x β) = matrix_scale_bound x.norm β := by
  have rk : R.T.exi_111 (R.difference_eq_sum_self_pairings x β) = matrix_scale_bound x.norm β := (R.pairing_scale_eq_mul hQ hf hp hx β zero_le_one).trans (one_mul _)
  have ho : R.difference_eq_sum_self_pairings x β ≤ R.T.o.pow Unit := (R.pairing_difference_le_filtration hQ hf hp hx β 0).trans (inf_le_left.trans (int_102.Sub.pow_unit_1 _).ge)
  exact ⟨(Closed_1.nonneg_separator_eq_mul (R.self_pairing_difference_mem_ideal hQ hf hp hx β) ho).2 fun φ hφ => rk ▸ R.pairing_scale_eq_mul hQ hf hp hx β hφ, rk⟩
theorem antitone_self_pairings (hx : Q x) : Antitone (R.difference_eq_sum_self_pairings x) := fun β β' h => by
  refine (R.filtration_piece_range_bound hQ hf hp hx β).2.2 _ (R.self_pairing_difference_mem_ideal hQ hf hp hx β') ?_
  rintro _ ⟨t, rfl⟩
  exact (R.pairing_difference_le_filtration hQ hf hp hx β' t).trans (inf_le_inf_left _ (Closed_1.span_power_bound_antitone_1
    (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t)))))
set_option linter.unusedVariables false in
theorem pairing_scale_invariant (hx : Q x) {ξ : ℝ} (hξ : 0 < ξ) (β : ℝ) : R.difference_eq_sum_self_pairings (x.eval_weighted_homogeneous_scale ξ) (ξ * β) = R.difference_eq_sum_self_pairings x β := by
  have e : R.configuration_filtration_piece (x.eval_weighted_homogeneous_scale ξ) (ξ * β) = R.configuration_filtration_piece x β ∘ fun t => t + Real.log ξ := by
    funext t
    simp only [configuration_filtration_piece, Function.comp_apply, Real.exp_add, Real.exp_log hξ, configuration_space.weighted_scale_mul_1, mul_assoc]
  rw [difference_eq_sum_self_pairings, difference_eq_sum_self_pairings, e, (add_right_surjective _).range_comp]
theorem difference_eq_threshold (β : ℝ) : R.difference_eq_sum_self_pairings configuration_space.exists_bounded_local_ideal_expansion β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨pure, rk⟩ := R.principal_part_basis_and_rank hQ hf hp hQ.zero β
  rw [(hQ.plus hQ.zero).place_norm_eq_zero_iff.2 rfl, matrix_scale_bound_zero] at rk
  split_ifs with h
  · rw [ite_eq_left h] at rk
    refine (pure.eq_of_le_of_coatom Closed_1.principal_part_basis_pow.1 pure.2.1 ?_).trans (int_102.Sub.pow_unit_1 _)
    rw [Closed_1.principal_part_basis_pow.2, rk, Fintype.card_unit, Nat.cast_one]
  · rw [ite_eq_right h] at rk
    exact (Closed_1.bot_basis_and_rank.1.eq_of_le_of_coatom pure bot_le (rk.trans Closed_1.bot_basis_and_rank.2.symm).le).symm
theorem local_pairing_abs_bound (hx : Q x) : R.T.subobject_family_condition (Set.range fun β => R.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (R.difference_eq_sum_self_pairings x β)) (R.U x) := by
  have hC := R.mem x hx
  have rk := fun β => (R.principal_part_basis_and_rank hQ hf hp hx β).2
  obtain ⟨n, hn, sup, compact_chart_density_gluing⟩ := Closed_1.exists_shifted_subobject_family (fun β => (R.principal_part_basis_and_rank hQ hf hp hx β).1)
    (R.antitone_self_pairings hQ hf hp hx) (by simpa only [rk, Fintype.card_unit, Nat.cast_one] using integrable_scale_sub_indicator _)
  simp only [rk, Fintype.card_unit, Nat.cast_one, integral_scale_bound_sub_indicator] at compact_chart_density_gluing
  obtain ⟨-, -, h_arg_2227⟩ := R.exists_configuration_point_lift hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) hx
  have le : n ≤ R.U x := sup.2.2 _ hC <| by
    rintro _ ⟨β, rfl⟩
    have h : R.difference_eq_sum_self_pairings x β ≤ R.T.exists_uniform_valuation_bound_of_is_algebraic β (R.U x) := by
      simpa only [Real.exp_zero, one_mul, configuration_space.weighted_scale_one] using (R.pairing_difference_le_filtration hQ hf hp hx β 0).trans inf_le_right
    have := (Closed_1.transform_le_transform_iff (-β) (R.self_pairing_difference_mem_ideal hQ hf hp hx β) (R.T.iterate_mem_ratio_closure _ _ hC)).2 h
    rwa [← Closed_1.matrix_pow_prod_add_single _ _ hC, neg_add_cancel, Closed_1.zero_stage_eq_self hC] at this
  exact Closed_1.eq_of_chart_density_le hn (R.first_component_mem_matrix_space hx) le (h_arg_2227.trans compact_chart_density_gluing.symm).le ▸ sup
theorem self_pairing_move (a : R.T.AdmissibleSubobjectAction (configuration_permutation_subgroup N)) (ha : ∀ (g : configuration_permutation_subgroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    (g : configuration_permutation_subgroup N) (hx : Q x) (β : ℝ) : a.app g (R.difference_eq_sum_self_pairings x β) = R.difference_eq_sum_self_pairings (x.move g.1) β := by
  have e : ∀ t, a.app g (R.configuration_filtration_piece x β t) = R.configuration_filtration_piece (x.move g.1) β t := fun t => by
    have hs := hQ.scale hx (Real.exp_pos t)
    have ho := a.o g Unit
    rw [int_102.Sub.pow_unit_1] at ho
    rw [configuration_filtration_piece, a.log_quadratic_bound g (R.mem_valuation_subring_of_is_integral_2 hQ) (R.T.iterate_mem_ratio_closure _ _ (R.mem _ hs)), ho, a.exists_uniform_valuation_bound_of_is_algebraic g _ _ (R.mem _ hs), ha g _ hs,
      configuration_space.exists_uniform_ultrafilter_bound, configuration_filtration_piece]
  have := a.action_preserves_measure_condition g (Set.forall_mem_range.2 (R.configuration_piece_mem hQ hx β)) (R.filtration_piece_range_bound hQ hf hp hx β)
  rw [← Set.range_comp, show a.app g ∘ R.configuration_filtration_piece x β = _ from funext e] at this
  exact this.plane_interpolation_bound (R.filtration_piece_range_bound hQ hf hp (hQ.move hx g.2) β)
private theorem tendsto_filtration_matrix_functional {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {y : κ → configuration_space N}
    (hy : ∀ i, Q (y i)) (b : κ → ℝ) (φ : ℝ) :
    Tendsto (fun t => R.T.exists_monic_annihilator_of_commute (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.configuration_filtration_piece (y i) (b i) t) φ) atTop
      (𝓝 (R.T.exists_monic_annihilator_of_commute (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.difference_eq_sum_self_pairings (y i) (b i)) φ)) :=
  Closed_1.tendsto_subobject_functional (Closed_1.block_subobject_mem v fun i => R.self_pairing_difference_mem_ideal hQ hf hp (hy i) _)
    (fun t => Finset.sup_mono_fun fun i _ => int_102.Sub.gradient_estimate_mono _ (R.pairing_difference_le_filtration hQ hf hp (hy i) _ t))
    (Closed_1.square_corner_bounds_specialization_1 v fun i => R.filtration_factorization hQ hf hp (hy i) _ φ)
set_option linter.unusedVariables false in
theorem local_ideal_uniform_estimate {infinite_place_bounds_1 : Type} (x x' : infinite_place_bounds_1 → configuration_space N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = configuration_space.exists_bounded_local_ideal_expansion ∧ x' a = configuration_space.exists_bounded_local_ideal_expansion) (c : ℝ) (hc : 0 < c)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinite_place_bounds_1) (ξ β : κ → ℝ),
      (∀ i, 0 < ξ i) → integer_matrix_condition_4 v → f ⟨v, fun i => (x' (a i)).eval_weighted_homogeneous_scale (ξ i), fun i => c * β i⟩ =
        c * f ⟨v, fun i => (x (a i)).eval_weighted_homogeneous_scale (ξ i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinite_place_bounds_1) (b : κ → ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.exists_monic_annihilator_of_commute (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.difference_eq_sum_self_pairings (x' (a i)) (c * b i)) (c * φ) =
      c * R.T.exists_monic_annihilator_of_commute (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.difference_eq_sum_self_pairings (x (a i)) (b i)) φ := by
  obtain ⟨a₀, h₀, h₀'⟩ := z
  refine tendsto_nhds_unique (R.tendsto_filtration_matrix_functional hQ hf hp v (fun i => hx' (a i)) _ _)
    (((R.tendsto_filtration_matrix_functional hQ hf hp v (fun i => hx (a i)) _ _).const_mul c).congr fun t => ?_)
  let y (x : infinite_place_bounds_1 → configuration_space N) (p : infinite_place_bounds_1 × Set.Ioi (0 : ℝ)) : configuration_space N := (x p.1).eval_weighted_homogeneous_scale p.2
  let U (p : (infinite_place_bounds_1 × Set.Ioi (0 : ℝ)) × ℝ) := R.T.exists_uniform_valuation_bound_of_is_algebraic p.2 (R.U (y x p.1))
  let U' (p : (infinite_place_bounds_1 × Set.Ioi (0 : ℝ)) × ℝ) := R.T.exists_uniform_valuation_bound_of_is_algebraic (c * p.2) (R.U (y x' p.1))
  have hy : ∀ p, Q (y x p) := fun p => hQ.scale (hx _) p.2.2
  have hy' : ∀ p, Q (y x' p) := fun p => hQ.scale (hx' _) p.2.2
  let p₀ : infinite_place_bounds_1 × Set.Ioi (0 : ℝ) := (a₀, ⟨1, one_pos⟩)
  have z : y x p₀ = configuration_space.exists_bounded_local_ideal_expansion ∧ y x' p₀ = configuration_space.exists_bounded_local_ideal_expansion := by simp only [y, p₀, configuration_space.weighted_scale_one, h₀, h₀', and_self]
  have ho := R.mem_valuation_subring_of_is_integral_2 hQ
  obtain ⟨B, hB⟩ := MatrixExpression.exists_unit_factorization_at_simple_root.{0} (R := ℤ) (p₀, φ) ρ
  obtain ⟨E, hE⟩ := MatrixExpression.exists_specialized_evaluation.{0} v (fun i => (MatrixExpression.gen (p₀, 0)).presentation_condition_combine 1
    (.gen ((a i, ⟨Real.exp t, Real.exp_pos t⟩), Real.exp t * b i))) B
  have key := (MatrixExpression.matrix_relation_of_equal_tests R.T.toCommensurableSublatticeFamily R.T.toCommensurableSublatticeFamily U U' (fun p => Closed_1.transform_mem_of_mem _ (R.first_component_mem_matrix_space (hy _)))
    (fun p => Closed_1.transform_mem_of_mem _ (R.first_component_mem_matrix_space (hy' _))) ⟨c, hc.le⟩
    (fun v α wed_100 => R.matrix_expansion_comparison hQ (y x) (y x') hy hy' ⟨p₀, z⟩ c
      (fun v a β wed_100 => e v (fun i => (a i).1) (fun i => (a i).2) β (fun i => (a i).2.2) wed_100) hc v wed_100
      (fun i => (α i).1) fun i => (α i).2) E B).2
  simp only [hE, hB, MatrixExpression.eval, RelativeSubmoduleMeasure.rel_sup_right_1, U, U', z.1, z.2, R.U_zero, mul_zero, Closed_1.zero_stage_eq_self ho,
    int_102.Sub.comap_valuation_eq_one_iff_3, ← Closed_1.transform_pow _ ho, mul_left_comm c] at key
  simp only [Closed_1.exists_monic_annihilator_of_commute, configuration_filtration_piece]
  rw [key, ENNReal.toReal_mul]
  rfl
end ClosedConfigurationModel

end Ari_102
