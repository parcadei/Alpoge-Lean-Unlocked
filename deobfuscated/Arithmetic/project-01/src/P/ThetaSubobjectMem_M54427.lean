module

public import P.MemValuationSubringOfIsIntegral_M60130
import P.IntegrableMulOnFundamentalInterval_M82066
import P.InfTruncationMem_M00142
import P.MemValuationSubringOfIsIntegral_M23512
import P.ExistsLubMemOfBounded_M42445
import P.MatrixSubspaceMono_M53546

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace Ari_102
open MatrixIntegral Closed_1

theorem MatrixIntegral.integrable_sq_positive_tail (d β : ℝ) :
    Integrable fun b => matrix_scale_bound d (b - β) - if b < 0 then (1 : ℝ) else 0 := by
  have box : Integrable ((Set.Icc (-|β|) |β|).indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have steps : Integrable fun b => (if b - β < 0 then (1 : ℝ) else 0) - if b < 0 then (1 : ℝ) else 0 := by
    refine box.mono' (Measurable.sub
      (Antitone.measurable fun _ _ h => antitone_negative_indicator zero_le_one (sub_le_sub_right h β))
      (antitone_negative_indicator zero_le_one).measurable).aestronglyMeasurable (.of_forall fun b => ?_)
    have h₁ := le_abs_self β
    have h₂ := neg_abs_le β
    by_cases hb : b ∈ Set.Icc (-|β|) |β|
    · rw [Set.indicator_of_mem hb]
      split_ifs <;> simp
    · rw [Set.indicator_of_notMem hb]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hb
      split_ifs <;> simp <;> rcases hb with hb | hb <;> linarith
  simpa only [Pi.add_def, sub_add_sub_cancel] using ((integrable_scale_sub_indicator d).comp_sub_right β).add steps

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {Q : configuration_space N → Prop} {f : prime_measure_space_type N}

namespace ClosedConfigurationModel
variable (R : ClosedConfigurationModel Q f) (hQ : ConfigurationCone Q) (hf : EquivariantRadialContraction Q f) (hp : configuration_measure_condition_2 Q f)
  {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : DerivationEmbeddingInvariance N ρ κ} (hs : s.theta_value_entry_nonvanishing Q)
include hQ hf hp hs

theorem theta_subobject_mem (b : ℝ) : R.theta_subobject s b ∈ R.T.C ρ := block_subobject_mem _ fun i => (R.principal_part_basis_and_rank hQ hf hp (hs.1 i) _).1.1

theorem theta_subobject_le_pow (b : ℝ) : R.theta_subobject s b ≤ R.T.o.pow ρ := specialized_block_le_power fun i => (R.principal_part_basis_and_rank hQ hf hp (hs.1 i) _).1

theorem theta_subobject_antitone : Antitone (R.theta_subobject s) := fun _ _ h =>
  MeasuredSubspaces.matrix_subspace_mono _ fun i => R.antitone_self_pairings hQ hf hp (hs.1 i) (sub_le_sub_right h _)

theorem theta_subobject_scale {ξ : ℝ} (hξ : 0 < ξ) (b : ℝ) : R.theta_subobject (s.eval_weighted_homogeneous_scale ξ) b = R.theta_subobject s (b / ξ) := by
  refine congrArg (int_102.Sub.is_unit_of_specialized_block_matrix s.v) (funext fun i => ?_)
  rw [← R.pairing_scale_invariant hQ hf hp (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']
  rfl

theorem integrable_theta_error {g : ℝ → ℝ} (anti : Antitone g) {φ : ℝ} (hφ : 0 < φ)
    (low : ∀ b, R.T.exists_monic_annihilator_of_commute (R.theta_subobject s b) φ / φ ≤ g b) (high : ∀ b, g b ≤ R.T.exi_111 (R.T.exists_nsmul_mem_lattice_span (R.theta_subobject s b))) :
    Integrable fun b => g b - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
  choose c hc using hs.2
  have pure := fun i b => (R.principal_part_basis_and_rank hQ hf hp (hs.1 i) b).1
  have rk := fun i b => (R.principal_part_basis_and_rank hQ hf hp (hs.1 i) b).2
  refine integrable_of_le_of_le
    (anti.measurable.sub (antitone_negative_indicator (Nat.cast_nonneg _)).measurable).aestronglyMeasurable
    (.of_forall fun b => ?_) (.of_forall fun b => ?_)
    (integrable_finsetSum Finset.univ fun j _ => integrable_sq_positive_tail (s.x (c j)).norm (s.β (c j)))
    (integrable_finsetSum Finset.univ fun i _ => (integrable_sq_positive_tail (s.x i).norm (s.β i)).abs)
  · have h := (sum_selected_le_div (fun i => pure i (b - s.β i)) hc hφ).trans (low b)
    simp only [rk] at h
    simp only [Finset.sum_sub_distrib]
    refine sub_le_sub h (le_of_eq ?_)
    split_ifs <;> simp
  · by_cases hb : b < 0
    · simp only [hb, ite_true]
      exact (sub_nonpos.2 ((high b).trans (rank_le_card_of_minor (principal_part_basis_limit (R.theta_subobject_mem hQ hf hp hs b)
        (R.theta_subobject_le_pow hQ hf hp hs b)).1.2.1))).trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · simp only [hb, ite_false, sub_zero]
      exact (high b).trans ((sum_weight_le_sum fun i => pure i (b - s.β i)).trans
        (Finset.sum_le_sum fun i _ => (rk i _).le.trans (le_abs_self _)))

theorem theta_span_antitone : Antitone fun b => R.T.exists_nsmul_mem_lattice_span (R.theta_subobject s b) := fun x y h =>
  lattice_span_value_mono (R.theta_subobject_mem hQ hf hp hs y) (R.theta_subobject_mem hQ hf hp hs x) (R.theta_subobject_le_pow hQ hf hp hs x)
    (R.theta_subobject_antitone hQ hf hp hs h)

theorem theta_centered_integral :
    Integrable fun b => R.T.exi_111 (R.T.exists_nsmul_mem_lattice_span (R.theta_subobject s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_theta_error hQ hf hp hs
    (fun x _ h => valuation_descent.scale_transform_mono (principal_part_basis_limit (R.theta_subobject_mem hQ hf hp hs x) (R.theta_subobject_le_pow hQ hf hp hs x)).1.2.1
      (R.theta_span_antitone hQ hf hp hs h) zero_le_one) one_pos
    (fun b => quotient_le_lattice_minor (R.theta_subobject_mem hQ hf hp hs b) (R.theta_subobject_le_pow hQ hf hp hs b) one_pos) fun _ => le_rfl

theorem integrable_theta_correction {φ : ℝ} (hφ : 0 < φ) :
    Integrable fun b => R.T.exists_monic_annihilator_of_commute (R.theta_subobject s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_theta_error hQ hf hp hs
    (fun x _ h => div_le_div_of_nonneg_right
      (valuation_descent.scale_transform_mono (R.theta_subobject_le_pow hQ hf hp hs x) (R.theta_subobject_antitone hQ hf hp hs h) hφ.le) hφ.le) hφ
    (fun _ => le_rfl) fun b => quotient_le_lattice_minor (R.theta_subobject_mem hQ hf hp hs b) (R.theta_subobject_le_pow hQ hf hp hs b) hφ

omit hQ hf hp in
private theorem specialized_block_mem : int_102.Sub.is_unit_of_specialized_block_matrix s.v (fun i => R.T.exists_uniform_valuation_bound_of_is_algebraic (-s.β i) (R.U (s.x i))) ∈ R.T.L ρ :=
  R.T.toCommensurableSublatticeFamily.matrix_image_mem (row_condition_of_integer_matrix_condition hs.2) fun i => transform_mem_of_mem _ (R.first_component_mem_matrix_space (hs.1 i))

theorem theta_rank_sum_lower_bound {φ : ℝ} (hφ : 0 < φ) :
    (∫ b, (R.T.exists_monic_annihilator_of_commute (R.theta_subobject s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) - Fintype.card ρ * φ ≤ f s := by
  rw [← R.value s hs]
  refine integral_bound_of_antitone (R.specialized_block_mem hs) (R.theta_subobject_mem hQ hf hp hs) (R.theta_subobject_le_pow hQ hf hp hs)
    (R.theta_subobject_antitone hQ hf hp hs) (fun b => ?_) hφ (R.integrable_theta_correction hQ hf hp hs hφ)
  have mem := fun i b => (R.principal_part_basis_and_rank hQ hf hp (hs.1 i) b).1.1
  rw [theta_subobject, span_power_bound_preserves_units _ _ fun i => mem i _]
  refine MeasuredSubspaces.matrix_subspace_mono _ fun i => ?_
  rw [show -b = -s.β i + -(b - s.β i) by ring, matrix_pow_prod_add_single _ _ (mem i _)]
  exact (transform_le_transform_iff _ (R.T.iterate_mem_ratio_closure _ _ (mem i _)) (R.mem _ (hs.1 i))).2 ((R.local_pairing_abs_bound hQ hf hp (hs.1 i)).2.1 _ ⟨_, rfl⟩)

theorem theta_lattice_rank_estimate :
    f s ≤ ∫ b, (R.T.exi_111 (R.T.exists_nsmul_mem_lattice_span (R.theta_subobject s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have sat := fun b => principal_part_basis_limit (R.theta_subobject_mem hQ hf hp hs b) (R.theta_subobject_le_pow hQ hf hp hs b)
  have mem := fun i b => (R.principal_part_basis_and_rank hQ hf hp (hs.1 i) b).1.1
  obtain ⟨n, hn, sup, compact_chart_density_gluing⟩ := exists_shifted_subobject_family (fun b => (sat b).1) (R.theta_span_antitone hQ hf hp hs)
    (R.theta_centered_integral hQ hf hp hs)
  rw [← R.value s hs, ← compact_chart_density_gluing]
  refine valuation_descent.chart_density_mono_1 hn (R.specialized_block_mem hs) (Finset.sup_le fun i _ => ?_)
  have hU := R.mem _ (hs.1 i)
  have hn' := R.T.iterate_mem_ratio_closure (s.β i) n sup.1
  have le : (R.U (s.x i)).homogeneous_gradient_estimate (fun j => s.v j i) ≤ R.T.exists_uniform_valuation_bound_of_is_algebraic (s.β i) n := by
    refine homogenization_le_of_bounds (mem i) (R.local_pairing_abs_bound hQ hf hp (hs.1 i)) _ hn' fun b => ?_
    have col : (R.difference_eq_sum_self_pairings (s.x i) b).homogeneous_gradient_estimate (fun j => s.v j i) ≤ R.T.exists_nsmul_mem_lattice_span (R.theta_subobject s (b + s.β i)) := by
      refine le_trans ?_ (sat _).2.1
      simpa only [add_sub_cancel_right, theta_subobject] using
        MeasuredSubspaces.gradient_estimate_le_matrix_bound s.v (fun i' => R.difference_eq_sum_self_pairings (s.x i') (b + s.β i - s.β i')) i
    refine ((transform_le_transform_iff _ (R.T.matrix_mem_1 _ _ (mem i b)) (sat _).1.1).2 col).trans ?_
    rw [show -b = s.β i + -(b + s.β i) by ring, matrix_pow_prod_add_single _ _ (sat _).1.1]
    exact (transform_le_transform_iff _ (R.T.iterate_mem_ratio_closure _ _ (sat _).1.1) sup.1).2 (sup.2.1 _ ⟨_, rfl⟩)
  have exists_uniform_model_threshold := (transform_le_transform_iff (-s.β i) (R.T.matrix_mem_1 _ _ hU) hn').2 le
  rw [← matrix_pow_prod_add_single _ _ sup.1, neg_add_cancel, zero_stage_eq_self sup.1] at exists_uniform_model_threshold
  exact (gradient_estimate_of_mem_span _ _ hU).ge.trans exists_uniform_model_threshold
end ClosedConfigurationModel

end Ari_102
