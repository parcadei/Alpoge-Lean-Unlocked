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

include hQ hf hp
private theorem mem_valuation_subring_of_is_integral_2 : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
private theorem configuration_piece_mem (hx : Q x) (β t : ℝ) : R.configuration_filtration_piece x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.mem_valuation_subring_of_is_integral_2 hQ hf hp) (R.T.iterate_mem_ratio_closure _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))
theorem antitone_configuration_filtration (hx : Q x) (β : ℝ) : Antitone (R.configuration_filtration_piece x β) := fun s _ hst =>
  le_inf inf_le_left (R.scaled_evaluation_subobject hQ hf hp hx (Real.exp_pos s) (Real.exp_le_exp.2 hst) β)
private theorem factorization_on_difference_piece (hx : Q x) (β : ℝ) : R.T.subspace_family_condition (Set.range (R.configuration_filtration_piece x β)) (R.difference_eq_sum_self_pairings x β) ∧
    ∀ φ, R.T.toRelativeSubmoduleMeasure.SquareCornerBounds atTop (R.configuration_filtration_piece x β) fun _ => R.T.exists_group_factorization φ (R.difference_eq_sum_self_pairings x β) :=
  Closed_1.relative_measure_tendsto_zero (R.configuration_piece_mem hQ hf hp hx β) (R.antitone_configuration_filtration hQ hf hp hx β)
private theorem self_pairing_difference_mem_ideal (hx : Q x) (β : ℝ) : R.difference_eq_sum_self_pairings x β ∈ R.T.C Unit := (R.factorization_on_difference_piece hQ hf hp hx β).1.1
private theorem pairing_difference_le_filtration (hx : Q x) (β t : ℝ) : R.difference_eq_sum_self_pairings x β ≤ R.configuration_filtration_piece x β t :=
  (R.factorization_on_difference_piece hQ hf hp hx β).1.2.1 _ ⟨t, rfl⟩
private theorem pairing_scale_eq_mul (hx : Q x) (β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.exists_monic_annihilator_of_commute (R.difference_eq_sum_self_pairings x β) φ = φ * matrix_scale_bound x.norm β := by
  refine tendsto_nhds_unique (Closed_1.tendsto_subobject_functional (R.self_pairing_difference_mem_ideal hQ hf hp hx β) (R.pairing_difference_le_filtration hQ hf hp hx β)
    ((R.factorization_on_difference_piece hQ hf hp hx β).2 φ)) (((tendsto_scale_threshold_difference x.norm β hφ).comp
      Real.tendsto_exp_atTop).congr fun t => ?_)
  rw [Function.comp_apply, configuration_filtration_piece, R.scaled_measure_eq_threshold_difference hQ hf hp (hQ.scale hx (Real.exp_pos t)) _ hφ,
    (hQ.plus hx).norm_scale_1 (Real.exp_pos t)]
theorem principal_part_basis_and_rank (hx : Q x) (β : ℝ) :
    R.T.PrincipalPartBasis (R.difference_eq_sum_self_pairings x β) ∧ R.T.exi_111 (R.difference_eq_sum_self_pairings x β) = matrix_scale_bound x.norm β := by
  have e : R.T.exi_111 (R.difference_eq_sum_self_pairings x β) = matrix_scale_bound x.norm β := (R.pairing_scale_eq_mul hQ hf hp hx β zero_le_one).trans
      (one_mul _)
  refine ⟨(Closed_1.nonneg_separator_eq_mul (R.self_pairing_difference_mem_ideal hQ hf hp hx β) ?_).2 fun φ hφ => by
    rw [e, R.pairing_scale_eq_mul hQ hf hp hx β hφ], e⟩
  rw [Closed_1.pow_unit_1]
  exact (R.pairing_difference_le_filtration hQ hf hp hx β 0).trans inf_le_left
theorem antitone_self_pairings (hx : Q x) : Antitone (R.difference_eq_sum_self_pairings x) := fun β β' h =>
  (R.factorization_on_difference_piece hQ hf hp hx β).1.2.2 _ (R.self_pairing_difference_mem_ideal hQ hf hp hx β') (by
    rintro _ ⟨t, rfl⟩
    exact (R.pairing_difference_le_filtration hQ hf hp hx β' t).trans (inf_le_inf_left _ (Closed_1.span_power_bound_antitone_1
      (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t))))))
set_option linter.unusedVariables false in
theorem pairing_scale_invariant (hx : Q x) {ξ : ℝ} (hξ : 0 < ξ) (β : ℝ) : R.difference_eq_sum_self_pairings (x.eval_weighted_homogeneous_scale ξ) (ξ * β) = R.difference_eq_sum_self_pairings x β := by
  have e : R.configuration_filtration_piece (x.eval_weighted_homogeneous_scale ξ) (ξ * β) = R.configuration_filtration_piece x β ∘ fun t => t + Real.log ξ := by
    funext t
    simp only [Function.comp_apply, configuration_filtration_piece, configuration_space.weighted_scale_mul_1, Real.exp_add, Real.exp_log hξ,
        mul_assoc]
  simp only [difference_eq_sum_self_pairings, e, (add_right_surjective (Real.log ξ)).range_comp]
theorem difference_eq_threshold (β : ℝ) : R.difference_eq_sum_self_pairings configuration_space.exists_bounded_local_ideal_expansion β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨hP, hr⟩ := R.principal_part_basis_and_rank hQ hf hp hQ.zero β
  rw [configuration_space.base_configuration_norm_zero, matrix_scale_bound_zero] at hr
  split_ifs at hr ⊢
  · refine (hP.eq_of_le_of_coatom Closed_1.principal_part_basis_pow.1 ?_ ?_).trans (Closed_1.pow_unit_1 _)
    · rw [Closed_1.pow_unit_1]; exact (R.pairing_difference_le_filtration hQ hf hp hQ.zero β 0).trans inf_le_left
    · rw [hr, Closed_1.principal_part_basis_pow.2]; simp
  · exact (Closed_1.bot_basis_and_rank.1.eq_of_le_of_coatom hP bot_le (by rw [hr, Closed_1.bot_basis_and_rank.2])).symm
theorem local_pairing_abs_bound (hx : Q x) : R.T.subobject_family_condition (Set.range fun β => R.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (R.difference_eq_sum_self_pairings x β)) (R.U x) := by
  have hr := R.principal_part_basis_and_rank hQ hf hp hx
  have hi : ∀ b, R.T.exi_111 (R.difference_eq_sum_self_pairings x b) - (if b < 0 then (Fintype.card Unit : ℝ) else 0) =
      matrix_scale_bound x.norm b - if b < 0 then 1 else 0 := fun b => by simp [(hr b).2]
  obtain ⟨n, hn, hs, wed_100⟩ := Closed_1.exists_shifted_subobject_family (fun b => (hr b).1) (R.antitone_self_pairings hQ hf hp hx)
    ((integrable_scale_sub_indicator x.norm).congr (.of_forall fun b => (hi b).symm))
  have hU := R.mem x hx
  have le : n ≤ R.U x := hs.2.2 _ hU (by
    rintro _ ⟨b, rfl⟩
    have h1 : R.difference_eq_sum_self_pairings x b ≤ R.T.exists_uniform_valuation_bound_of_is_algebraic b (R.U x) := by
      simpa [configuration_filtration_piece, configuration_space.weighted_scale_one] using (R.pairing_difference_le_filtration hQ hf hp hx b 0).trans inf_le_right
    calc R.T.exists_uniform_valuation_bound_of_is_algebraic (-b) (R.difference_eq_sum_self_pairings x b) ≤ R.T.exists_uniform_valuation_bound_of_is_algebraic (-b) (R.T.exists_uniform_valuation_bound_of_is_algebraic b (R.U x)) :=
          (Closed_1.transform_le_transform_iff _ (R.self_pairing_difference_mem_ideal hQ hf hp hx b) (R.T.iterate_mem_ratio_closure _ _ hU)).2 h1
      _ = R.U x := by rw [← Closed_1.matrix_pow_prod_add_single _ _ hU, neg_add_cancel, Closed_1.zero_stage_eq_self hU])
  have h0 := (R.exists_configuration_point_lift hQ hf (fun I y y' ϑ h h' h'' => (hp I y y' ϑ h h' h'').le)
      hx).choose_spec.2
  have height_cons_one_le_sum : R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing n = 0 := by
    rw [wed_100]; exact (integral_congr_ae (.of_forall hi)).trans (integral_scale_bound_sub_indicator _)
  obtain rfl : n = R.U x := by
    by_contra eva_108
    exact (R.T.toCommensurableSublatticeFamily.chart_density_strict_mono Unit (show (⟨n, hn⟩ : R.T.L Unit) < ⟨R.U x, R.first_component_mem_matrix_space hx⟩ from
      lt_of_le_of_ne le fun h => eva_108 (congrArg Subtype.val h))).ne (height_cons_one_le_sum.trans h0.symm)
  exact hs
theorem self_pairing_move (a : R.T.AdmissibleSubobjectAction (configuration_permutation_subgroup N)) (ha : ∀ (g : configuration_permutation_subgroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    (g : configuration_permutation_subgroup N) (hx : Q x) (β : ℝ) : a.app g (R.difference_eq_sum_self_pairings x β) = R.difference_eq_sum_self_pairings (x.move g.1) β := by
  have ho : a.app g R.T.o = R.T.o := by simpa [Closed_1.pow_unit_1] using a.o g Unit
  have e : a.app g '' Set.range (R.configuration_filtration_piece x β) = Set.range (R.configuration_filtration_piece (x.move g.1) β) := by
    rw [← Set.range_comp]; congr 1; funext t
    have hs := hQ.scale hx (Real.exp_pos t)
    rw [Function.comp_apply, configuration_filtration_piece, configuration_filtration_piece, a.log_quadratic_bound g (R.mem_valuation_subring_of_is_integral_2 hQ hf hp) (R.T.iterate_mem_ratio_closure _ _ (R.mem _ hs)),
      a.exists_uniform_valuation_bound_of_is_algebraic _ _ _ (R.mem _ hs), ha g _ hs, configuration_space.exists_uniform_ultrafilter_bound, ho]
  have h := a.action_preserves_measure_condition g (by rintro _ ⟨t, rfl⟩; exact R.configuration_piece_mem hQ hf hp hx β t) (R.factorization_on_difference_piece hQ hf
      hp hx β).1
  rw [e] at h
  refine h.plane_interpolation_bound ?_
  rw [difference_eq_sum_self_pairings, Closed_1.subspace_sup]
  split_ifs with hc
  exacts [hc.choose_spec, absurd ⟨_, h⟩ hc]
private theorem tendsto_filtration_matrix_functional {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {y : κ → configuration_space N}
    (hy : ∀ i, Q (y i)) (b : κ → ℝ) (φ : ℝ) :
    Tendsto (fun t => R.T.exists_monic_annihilator_of_commute (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.configuration_filtration_piece (y i) (b i) t) φ) atTop
      (𝓝 (R.T.exists_monic_annihilator_of_commute (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.difference_eq_sum_self_pairings (y i) (b i)) φ)) :=
  Closed_1.tendsto_subobject_functional (Closed_1.block_subobject_mem v fun i => R.self_pairing_difference_mem_ideal hQ hf hp (hy i) (b i))
    (fun t => Finset.sup_mono_fun fun i _ => int_102.Sub.gradient_estimate_mono _ (R.pairing_difference_le_filtration hQ hf hp (hy i) (b i) t))
    (Closed_1.square_corner_bounds_specialization_1 v fun i => (R.factorization_on_difference_piece hQ hf hp (hy i) (b i)).2 φ)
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
  have ho := R.mem_valuation_subring_of_is_integral_2 hQ hf hp
  have hs : ∀ {y : configuration_space N}, Q y → ∀ t, Q (y.eval_weighted_homogeneous_scale (Real.exp t)) := fun hy t => hQ.scale hy
      (Real.exp_pos t)
  let V : (infinite_place_bounds_1 × ℝ) × ℝ → R.T.Sub Unit := fun p => R.T.exists_uniform_valuation_bound_of_is_algebraic p.2 (R.U ((x p.1.1).eval_weighted_homogeneous_scale (Real.exp
      p.1.2)))
  let V' : (infinite_place_bounds_1 × ℝ) × ℝ → R.T.Sub Unit := fun p => R.T.exists_uniform_valuation_bound_of_is_algebraic (c * p.2) (R.U ((x' p.1.1).eval_weighted_homogeneous_scale (Real.exp
      p.1.2)))
  have hvol := fun {ι : Type} [Fintype ι] (E P : MatrixExpression ℤ _ ι) => MatrixExpression.matrix_relation_of_equal_tests R.T.toCommensurableSublatticeFamily
      R.T.toCommensurableSublatticeFamily V V'
    (fun p => Closed_1.transform_mem_of_mem _ (R.first_component_mem_matrix_space (hs (hx _) _))) (fun p => Closed_1.transform_mem_of_mem _ (R.first_component_mem_matrix_space (hs
        (hx' _) _)))
    (⟨c, hc.le⟩ : ℝ≥0) (fun v α wed_100 =>
    R.matrix_expansion_comparison hQ (fun p : infinite_place_bounds_1 × ℝ => (x p.1).eval_weighted_homogeneous_scale (Real.exp p.2)) (fun p => (x' p.1).eval_weighted_homogeneous_scale
        (Real.exp p.2))
      (fun p => hs (hx _) _) (fun p => hs (hx' _) _) ⟨(a₀, 0), by simp [h₀, h₀', configuration_space.weighted_scale_one]⟩ c
      (fun v a β wed_100 => e v (fun i => (a i).1) (fun i => Real.exp (a i).2) β (fun i => Real.exp_pos
          _) wed_100) hc v wed_100
      (fun j => (α j).1) (fun j => (α j).2)) E P
  have key : ∀ t, R.T.exists_monic_annihilator_of_commute (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.configuration_filtration_piece (x' (a i)) (c * b i) t) (c * φ) =
      c * R.T.exists_monic_annihilator_of_commute (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.configuration_filtration_piece (x (a i)) (b i) t) φ := fun t => by
    obtain ⟨P, hP⟩ := MatrixExpression.exists_unit_factorization_at_simple_root (R := ℤ) (((a₀, 0), φ) : (infinite_place_bounds_1 × ℝ) × ℝ) ρ
    obtain ⟨E, hE⟩ := MatrixExpression.exists_specialized_evaluation v
      (fun i => .presentation_condition_combine 1 (.gen (((a₀, 0), 0) : (infinite_place_bounds_1 × ℝ) × ℝ)) (.gen ((a i, t), Real.exp t * b
          i))) P
    have h := (hvol E P).2
    have hm : ∀ i, Real.exp t * (c * b i) = c * (Real.exp t * b i) := fun i => mul_left_comm _ _ _
    rw [hE, hE, hP, hP] at h
    simp only [V, V', MatrixExpression.eval, int_102.Sub.comap_valuation_eq_one_iff_3, h₀, h₀', Real.exp_zero, configuration_space.weighted_scale_one, R.U_zero,
      mul_zero, Closed_1.zero_stage_eq_self ho, RelativeSubmoduleMeasure.rel_sup_right_1] at h
    simp only [Closed_1.exists_monic_annihilator_of_commute, configuration_filtration_piece, hm, Closed_1.transform_pow _ ho]
    rw [h, ENNReal.toReal_mul]
    exact congrArg (· * _) (ENNReal.coe_toReal _)
  exact tendsto_nhds_unique (R.tendsto_filtration_matrix_functional hQ hf hp v (fun i => hx' (a i)) (fun i => c * b i)
      (c * φ))
    (((R.tendsto_filtration_matrix_functional hQ hf hp v (fun i => hx (a i)) b φ).const_mul c).congr fun t => (key
        t).symm)
end ClosedConfigurationModel

end Ari_102
