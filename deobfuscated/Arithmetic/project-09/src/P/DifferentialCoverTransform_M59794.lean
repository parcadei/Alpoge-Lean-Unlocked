module

public import P.MemValuationSubringOfIsIntegral_M60130
import P.ThetaSubobjectMem_M54427
import P.MemValuationSubringOfIsIntegral_M23512
import P.ScaleThresholdMul_M04161
import P.IntegrableOnWeightedTail_M82246

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {Q : configuration_space N → Prop} {J f : prime_measure_space_type N} {Δ : ℕ → prime_measure_space_type N}

namespace ClosedConfigurationModel
variable (R : ClosedConfigurationModel Q f)
variable (hQ : ConfigurationCone Q) (hf : EquivariantRadialContraction Q f) (hp : configuration_measure_condition_2 Q f) {x : configuration_space N}
include hQ hf hp
theorem theta_subobject_integral_estimate {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ) (hs : s.theta_value_entry_nonvanishing Q) :
    Integrable (fun b => R.T.exi_111 (R.T.exists_nsmul_mem_lattice_span (R.theta_subobject s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
    ∀ φ ξ : ℝ, 0 < φ → 0 < ξ →
      Integrable (fun b => R.T.exists_monic_annihilator_of_commute (R.theta_subobject s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
      ξ * (∫ b, (R.T.exists_monic_annihilator_of_commute (R.theta_subobject s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) -
        Fintype.card ρ * φ ≤ f (s.eval_weighted_homogeneous_scale ξ) ∧
      f (s.eval_weighted_homogeneous_scale ξ) ≤ ξ * ∫ b, (R.T.exi_111 (R.T.exists_nsmul_mem_lattice_span (R.theta_subobject s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  refine ⟨R.theta_centered_integral hQ hf hp hs, fun φ ξ hφ hξ => ⟨R.integrable_theta_correction hQ hf hp hs hφ, ?_⟩⟩
  have hs' : (s.eval_weighted_homogeneous_scale ξ).theta_value_entry_nonvanishing Q := ⟨fun i => hQ.scale (hs.1 i) hξ, hs.2⟩
  have rescale : ∀ g : R.T.Sub ρ → ℝ,
      ∫ b, (g (R.theta_subobject (s.eval_weighted_homogeneous_scale ξ) b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) =
        ξ * ∫ b, (g (R.theta_subobject s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := fun g => by
    have e := Measure.integral_comp_div (fun b => g (R.theta_subobject s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ξ
    simpa only [R.theta_subobject_scale hQ hf hp hs hξ, div_lt_iff₀ hξ, zero_mul, abs_of_pos hξ, smul_eq_mul] using e
  exact ⟨rescale (fun S => R.T.exists_monic_annihilator_of_commute S φ / φ) ▸ R.theta_rank_sum_lower_bound hQ hf hp hs' hφ,
    rescale (fun S => R.T.exi_111 (R.T.exists_nsmul_mem_lattice_span S)) ▸ R.theta_lattice_rank_estimate hQ hf hp hs'⟩
end ClosedConfigurationModel

namespace ClosedConfigurationModel
variable (R : ClosedConfigurationModel Q J) (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {s : DerivationEmbeddingInvariance N ρ κ} {x : configuration_space N}
include hQ h

private theorem principal_part_basis_theta_subobject (hs : s.theta_value_entry_nonvanishing Q) (b : ℝ) : R.T.PrincipalPartBasis (R.theta_subobject s b) := by
  have ho := R.theta_subobject_le_pow hQ h.exists_bihomogeneous_coordinates h.pair hs b
  refine (Closed_1.nonneg_separator_eq_mul (R.theta_subobject_mem hQ h.exists_bihomogeneous_coordinates h.pair hs b) ho).2 fun c hc => ?_
  rcases hc.eq_or_lt with rfl | hc
  · rw [Closed_1.exists_monic_annihilator_of_commute, Closed_1.zero_stage_eq_self Closed_1.origin_mem_unit_cone_1, R.T.ree_100 ho, ENNReal.toReal_zero, zero_mul]
  have e := R.local_ideal_uniform_estimate hQ h.exists_bihomogeneous_coordinates h.pair (fun p : {x // Q x} => p.1) (fun p => p.1.eval_weighted_homogeneous_scale c) (fun p => p.2)
    (fun p => hQ.scale p.2 hc) ⟨⟨_, hQ.zero⟩, rfl, configuration_space.eval_weighted_scale_eq_self hc⟩ c hc
    (fun v a ξ β hξ wed_100 => by
      rw [← h.scale ⟨v, fun i => (a i).1.eval_weighted_homogeneous_scale (ξ i), β⟩ c hc ⟨fun i => hQ.scale (a i).2 (hξ i), wed_100⟩]
      simp only [DerivationEmbeddingInvariance.eval_weighted_homogeneous_scale, configuration_space.weighted_scale_mul_1, mul_comm c (ξ _)])
    s.v (fun i => ⟨s.x i, hs.1 i⟩) (fun i => b - s.β i) zero_le_one
  simp only [R.pairing_scale_invariant hQ h.exists_bihomogeneous_coordinates h.pair (hs.1 _) hc, mul_one] at e
  exact e

private theorem theta_subobject_rank_correction (hs : s.theta_value_entry_nonvanishing Q) :
    J s = ∫ b, (R.T.exi_111 (R.theta_subobject s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have absolute_value_extension_estimate := fun ξ hξ => ((R.theta_subobject_integral_estimate hQ h.exists_bihomogeneous_coordinates h.pair s hs).2 1 ξ one_pos hξ).2
  simp only [MatrixIntegral.lattice_span_eq_of_principal_basis (R.principal_part_basis_theta_subobject hQ h hs _), div_one] at absolute_value_extension_estimate
  refine le_antisymm ?_ (MeasuredSubspaces.le_of_scaled_le_add_const fun ξ hξ => (absolute_value_extension_estimate ξ hξ).1.trans (h.scale s ξ hξ hs).le)
  simpa only [h.scale s 1 one_pos hs, one_mul] using (absolute_value_extension_estimate 1 one_pos).2

variable (r : R.T.GradedCoefficientSystem ℚ)

private theorem complete_filtration_of_mem (hx : Q x) : IsCompleteFiltration (L := r.M.Sub Unit) fun b => r.ρ (R.difference_eq_sum_self_pairings x b) := by
  have mea_102 : Measurable fun z : ℝ => x.norm * z := by fun_prop
  refine ExtendedMeasureBounds.antitone_second_moment_bound (fun _ _ le => r.ρ.mono (R.antitone_self_pairings hQ h.exists_bihomogeneous_coordinates h.pair hx le))
    ((ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z) ?_ (fun b => ?_) ?_
  · exact (memLp_map_measure_iff (by fun_prop) mea_102.aemeasurable).2
      ((ProbabilityTheory.memLp_id_gaussianReal 2).const_mul _)
  · obtain ⟨pure, rk⟩ := R.principal_part_basis_and_rank hQ h.exists_bihomogeneous_coordinates h.pair hx b
    rw [Fin_101.val_eq_ratio_multiplier, r.measure_eq_minor_rank _ pure.1 pure.2.1, rk, map_measureReal_apply mea_102 measurableSet_Ici]
    rfl
  · rw [Fin_101.weight_integral_eq_double_sum, r.mass, map_measureReal_apply mea_102 .univ, Set.preimage_univ, probReal_univ]

end ClosedConfigurationModel

theorem ClosedConfigurationModel.differential_cover_transform (R : ClosedConfigurationModel Q J) (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ) :
    ∃ (M : Fin_101.{0} ℚ) (F : configuration_space N → M.F), SubmoduleLimitModel Q J M F := by
  classical
  obtain ⟨r⟩ := R.T.exists_rational_graded_system (R.projective_family_criterion hQ h)
  let F : configuration_space N → r.M.F := fun x => if hx : Q x then Mri_100.reindex_bounded_family _ (R.complete_filtration_of_mem hQ h r hx) else 0
  have step : ∀ {x}, Q x → ∀ b, (F x).step b = r.ρ (R.difference_eq_sum_self_pairings x b) := fun hx b => by simp only [F, dite_eq_left hx]
  refine ⟨r.M, F, r.mass, Mri_100.ext (funext fun b => ?_), fun s hs => ?_⟩
  · rw [step hQ.zero, R.difference_eq_threshold hQ h.exists_bihomogeneous_coordinates h.pair, Mri_100.zero_step]
    split_ifs
    · rw [← int_102.Sub.pow_unit_1 R.T.o, r.rho_power_eq_top]
    · exact CompleteValuedLattice.eq_bot_of_val_nonpos_1 ((r.measure_eq_minor_rank _ Closed_1.bot_basis_and_rank.1.1 bot_le).trans Closed_1.bot_basis_and_rank.2).le
  · have pure := fun i b => (R.principal_part_basis_and_rank hQ h.exists_bihomogeneous_coordinates h.pair (hs.1 i) b).1
    rw [theta_functional_eq, differentiable_at_jacobian_det, R.theta_subobject_rank_correction hQ h hs]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp only [weighted_matrix_bound_1, integral_matrix_block_compatibility, step (hs.1 _)]
    rw [← r.specialized_block_unit_of_reduction _ fun i => ⟨(pure i _).1, (pure i _).2.1⟩,
      ← r.measure_eq_minor_rank _ (R.theta_subobject_mem hQ h.exists_bihomogeneous_coordinates h.pair hs b) (R.theta_subobject_le_pow hQ h.exists_bihomogeneous_coordinates h.pair hs b)]
    rfl
theorem IntegralProjectiveFamily.differential_cover_transform (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ) :
    ∃ (M : Fin_101.{0} ℚ) (F : configuration_space N → M.F), SubmoduleLimitModel Q J M F ∧
      ∀ (ι : Type) [Fintype ι], M.SubspaceDivisorData (configuration_submodules Q F) ι = Set.univ :=
  let ⟨R⟩ := exists_closed_configuration_model hQ h h.combine_projector_height_bounds
  let ⟨_, _, r⟩ := R.differential_cover_transform hQ h
  r.exists_witt_coefficients_of_support_bound hQ h

end Ari_102
