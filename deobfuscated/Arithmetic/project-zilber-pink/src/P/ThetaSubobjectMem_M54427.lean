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
  have hI : ∀ a c : ℝ, Integrable ((Set.Ico a c).indicator fun _ => (1 : ℝ)) := fun a c =>
    (((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).integrableOn_Icc (μ := volume) (a := a) (b := c)).mono_set
      Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  refine (((integrable_scale_sub_indicator d).comp_sub_right β).add ((hI 0 β).sub (hI β 0))).congr
    (Eventually.of_forall fun b => ?_)
  rcases lt_or_ge b 0 with h0 | h0 <;> rcases lt_or_ge b β with hb | hb <;>
    simp [sub_neg, h0, hb, not_le_of_gt, not_lt_of_ge]
  all_goals ring

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {Q : configuration_space N → Prop} {f : prime_measure_space_type N}

namespace ClosedConfigurationModel
variable (R : ClosedConfigurationModel Q f) (hQ : ConfigurationCone Q) (hf : EquivariantRadialContraction Q f) (hp : configuration_measure_condition_2 Q f)
  {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : DerivationEmbeddingInvariance N ρ κ} (hs : s.theta_value_entry_nonvanishing Q)
include hQ hf hp hs

theorem theta_subobject_mem (b : ℝ) : R.theta_subobject s b ∈ R.T.C ρ :=
  block_subobject_mem s.v fun i => (R.principal_part_basis_and_rank hQ hf hp (hs.1 i) _).1.1

theorem theta_subobject_le_pow (b : ℝ) : R.theta_subobject s b ≤ R.T.o.pow ρ :=
  specialized_block_le_power fun i => (R.principal_part_basis_and_rank hQ hf hp (hs.1 i) _).1

theorem theta_subobject_antitone : Antitone (R.theta_subobject s) := fun _ _ h =>
  MeasuredSubspaces.matrix_subspace_mono s.v fun i => R.antitone_self_pairings hQ hf hp (hs.1 i) (sub_le_sub_right h _)

theorem theta_subobject_scale {ξ : ℝ} (hξ : 0 < ξ) (b : ℝ) : R.theta_subobject (s.eval_weighted_homogeneous_scale ξ) b = R.theta_subobject s (b / ξ) := by
  refine congrArg (int_102.Sub.is_unit_of_specialized_block_matrix s.v) (funext fun i => ?_)
  rw [← R.pairing_scale_invariant hQ hf hp (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']; rfl

theorem integrable_theta_error {g : ℝ → ℝ} (anti : Antitone g) {φ : ℝ} (hφ : 0 < φ)
    (low : ∀ b, R.T.exists_monic_annihilator_of_commute (R.theta_subobject s b) φ / φ ≤ g b) (high : ∀ b, g b ≤ R.T.exi_111 (R.T.exists_nsmul_mem_lattice_span (R.theta_subobject s b))) :
    Integrable fun b => g b - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
  choose c hc using hs.2
  set st : ℝ → ℝ := fun b => if b < 0 then 1 else 0
  set t : κ → ℝ → ℝ := fun i b => matrix_scale_bound (s.x i).norm (b - s.β i)
  have h_loc_18940 : ∀ i b, R.T.exi_111 (R.difference_eq_sum_self_pairings (s.x i) (b - s.β i)) = t i b := fun i b =>
    (R.principal_part_basis_and_rank hQ hf hp (hs.1 i) _).2
  have pure : ∀ b i, R.T.PrincipalPartBasis (R.difference_eq_sum_self_pairings (s.x i) (b - s.β i)) := fun b i => (R.principal_part_basis_and_rank hQ hf hp (hs.1 i) _).1
  have lo : ∀ b, ∑ j, t (c j) b ≤ g b := fun b => by
    simpa only [h_loc_18940] using (sum_selected_le_div (pure b) hc hφ).trans (low b)
  have hi : ∀ b, g b ≤ ∑ i, t i b := fun b => by
    simpa only [h_loc_18940] using (high b).trans (sum_weight_le_sum (pure b))
  have card : ∀ b, g b ≤ Fintype.card ρ := fun b => (high b).trans <| by
    simpa only [MeasuredSubspaces.rank_lattice_power_eq_card] using MeasuredSubspaces.lattice_rank_mono (R.theta_subobject_mem hQ hf hp hs b) origin_mem_unit_cone_1 le_rfl
      (R.theta_subobject_le_pow hQ hf hp hs b)
  have bound : Integrable fun b => ∑ j, |t (c j) b - st b| + ∑ i, |t i b - st b| :=
    (integrable_finsetSum _ fun j _ => (integrable_sq_positive_tail _ _).abs).add
      (integrable_finsetSum _ fun i _ => (integrable_sq_positive_tail _ _).abs)
  refine bound.mono' ((anti.measurable.sub (antitone_negative_indicator (Nat.cast_nonneg _)).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun b => ?_)
  have h₁ := Finset.abs_sum_le_sum_abs (fun j => t (c j) b - st b) Finset.univ
  have h₂ := Finset.abs_sum_le_sum_abs (fun i => t i b - st b) Finset.univ
  have h₃ : 0 ≤ ∑ i, |t i b - st b| := Finset.sum_nonneg fun i _ => abs_nonneg _
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  by_cases hb : b < 0 <;> simp only [st, hb, ↓reduceIte, mul_one, mul_zero, sub_zero] at h₁ h₂ ⊢ <;>
    constructor <;> linarith [lo b, hi b, card b, abs_le.1 h₁, abs_le.1 h₂]

theorem theta_span_antitone : Antitone fun b => R.T.exists_nsmul_mem_lattice_span (R.theta_subobject s b) := fun _ _ h =>
  lattice_span_value_mono (R.theta_subobject_mem hQ hf hp hs _) (R.theta_subobject_mem hQ hf hp hs _) (R.theta_subobject_le_pow hQ hf hp hs _) (R.theta_subobject_antitone hQ hf hp hs h)

theorem theta_centered_integral :
    Integrable fun b => R.T.exi_111 (R.T.exists_nsmul_mem_lattice_span (R.theta_subobject s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_theta_error hQ hf hp hs (fun _ _ h => MeasuredSubspaces.lattice_rank_mono (R.theta_subobject_mem hQ hf hp hs _)
    (R.theta_subobject_mem hQ hf hp hs _) (R.theta_subobject_le_pow hQ hf hp hs _) (R.theta_subobject_antitone hQ hf hp hs h)) one_pos
    (fun b => quotient_le_lattice_minor (R.theta_subobject_mem hQ hf hp hs b) (R.theta_subobject_le_pow hQ hf hp hs b) one_pos) fun _ => le_rfl

theorem integrable_theta_correction {φ : ℝ} (hφ : 0 < φ) :
    Integrable fun b => R.T.exists_monic_annihilator_of_commute (R.theta_subobject s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_theta_error hQ hf hp hs (fun _ _ h => div_le_div_of_nonneg_right
    (MeasuredSubspaces.scale_transform_mono (R.theta_subobject_le_pow hQ hf hp hs _) (R.theta_subobject_antitone hQ hf hp hs h) φ) hφ.le) hφ (fun _ => le_rfl)
    fun b => quotient_le_lattice_minor (R.theta_subobject_mem hQ hf hp hs b) (R.theta_subobject_le_pow hQ hf hp hs b) hφ

private theorem specialized_block_matrix_eq (b : ℝ) :
    R.T.exists_uniform_valuation_bound_of_is_algebraic (-b) (R.theta_subobject s b) ≤ int_102.Sub.is_unit_of_specialized_block_matrix s.v fun i => R.T.exists_uniform_valuation_bound_of_is_algebraic (-s.β i) (R.U (s.x i)) := by
  have mem : ∀ i, R.difference_eq_sum_self_pairings (s.x i) (b - s.β i) ∈ R.T.C Unit := fun i => (R.principal_part_basis_and_rank hQ hf hp (hs.1 i) _).1.1
  rw [ClosedConfigurationModel.theta_subobject, span_power_bound_preserves_units _ _ mem]
  refine MeasuredSubspaces.matrix_subspace_mono s.v fun i => ?_
  rw [show -b = -s.β i + -(b - s.β i) by ring, matrix_pow_prod_add_single _ _ (mem i),
    transform_le_transform_iff _ (R.T.iterate_mem_ratio_closure _ _ (mem i)) (R.mem _ (hs.1 i))]
  exact (R.local_pairing_abs_bound hQ hf hp (hs.1 i)).2.1 _ ⟨b - s.β i, rfl⟩

private theorem specialized_block_mem : int_102.Sub.is_unit_of_specialized_block_matrix s.v (fun i => R.T.exists_uniform_valuation_bound_of_is_algebraic (-s.β i) (R.U (s.x i))) ∈ R.T.L ρ := by
  have hC := block_subobject_mem s.v fun i => R.T.iterate_mem_ratio_closure (-s.β i) _ (R.mem _ (hs.1 i))
  exact mem_lattice_of_uniform_bound hC fun φ => integral_bound_of_antitone (transform_mem_of_mem_1 φ hC) (R.theta_subobject_mem hQ hf hp hs)
    (R.theta_subobject_le_pow hQ hf hp hs) (R.theta_subobject_antitone hQ hf hp hs)
    (fun b => (R.specialized_block_matrix_eq hQ hf hp hs b).trans (le_factorized_value φ _)) one_pos (R.integrable_theta_correction hQ hf hp hs one_pos)

theorem theta_rank_sum_lower_bound {φ : ℝ} (hφ : 0 < φ) :
    (∫ b, (R.T.exists_monic_annihilator_of_commute (R.theta_subobject s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) - Fintype.card ρ * φ ≤ f s :=
  R.value s hs ▸ integral_bound_of_antitone (R.specialized_block_mem hQ hf hp hs) (R.theta_subobject_mem hQ hf hp hs) (R.theta_subobject_le_pow hQ hf hp hs)
    (R.theta_subobject_antitone hQ hf hp hs) (R.specialized_block_matrix_eq hQ hf hp hs) hφ (R.integrable_theta_correction hQ hf hp hs hφ)

theorem theta_lattice_rank_estimate :
    f s ≤ ∫ b, (R.T.exi_111 (R.T.exists_nsmul_mem_lattice_span (R.theta_subobject s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have hS := fun b => principal_part_basis_limit (R.theta_subobject_mem hQ hf hp hs b) (R.theta_subobject_le_pow hQ hf hp hs b)
  obtain ⟨n, four_mul_sq_le_size, hn, compact_chart_density_gluing⟩ := Closed_1.exists_shifted_subobject_family (fun b => (hS b).1) (R.theta_span_antitone hQ hf hp hs)
    (R.theta_centered_integral hQ hf hp hs)
  have twice_const_le : n ∈ R.T.C ρ := hn.1
  have up : ∀ {X : R.T.Sub ρ}, X ∈ R.T.C ρ → ∀ t, R.T.exists_uniform_valuation_bound_of_is_algebraic (-t) X ≤ n ↔ X ≤ R.T.exists_uniform_valuation_bound_of_is_algebraic t n := fun hX t => by
    rw [← transform_le_transform_iff (-t) hX (R.T.iterate_mem_ratio_closure t n twice_const_le), ← matrix_pow_prod_add_single _ _ twice_const_le, neg_add_cancel, zero_stage_eq_self twice_const_le]
  rw [← R.value s hs, ← compact_chart_density_gluing]
  refine valuation_descent.chart_density_mono_1 four_mul_sq_le_size (R.specialized_block_mem hQ hf hp hs) (Finset.sup_le fun i _ => ?_)
  have h_mem_2089 : ∀ b, R.difference_eq_sum_self_pairings (s.x i) b ∈ R.T.C Unit := fun b => (R.principal_part_basis_and_rank hQ hf hp (hs.1 i) b).1.1
  have h_mem_1464 : ∀ {V}, V ∈ R.T.C Unit → int_102.Sub.homogeneous_gradient_estimate (fun j => s.v j i) V ∈ R.T.C ρ := fun h => R.T.matrix_mem_1 _ _ h
  rw [← gradient_estimate_of_mem_span _ _ (R.mem _ (hs.1 i))]
  refine (up (h_mem_1464 (R.mem _ (hs.1 i))) _).2 (homogenization_le_of_bounds h_mem_2089 (R.local_pairing_abs_bound hQ hf hp (hs.1 i)) _
    (R.T.iterate_mem_ratio_closure _ n twice_const_le) fun b => (up (R.T.iterate_mem_ratio_closure _ _ (h_mem_1464 (h_mem_2089 b))) _).1 ?_)
  rw [← matrix_pow_prod_add_single _ _ (h_mem_1464 (h_mem_2089 b)), show -s.β i + -b = -(b + s.β i) by ring]
  refine le_trans ((transform_le_transform_iff _ (h_mem_1464 (h_mem_2089 b)) (hS _).1.1).2 (le_trans ?_ (hS _).2.1)) (hn.2.1 _ ⟨b + s.β i, rfl⟩)
  have := MeasuredSubspaces.gradient_estimate_le_matrix_bound s.v (fun k => R.difference_eq_sum_self_pairings (s.x k) (b + s.β i - s.β k)) i
  simp only [add_sub_cancel_right] at this
  exact this
end ClosedConfigurationModel

end Ari_102
