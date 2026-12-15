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
  refine ⟨R.theta_centered_integral hQ hf hp hs, fun φ ξ hφ hξ => ?_⟩
  have h_ne_zero_865 : (s.eval_weighted_homogeneous_scale ξ).theta_value_entry_nonvanishing Q := ⟨fun i => hQ.scale (hs.1 i) hξ, hs.2⟩
  have sub : ∀ g : ℝ → ℝ, ∫ b, g (b / ξ) = ξ * ∫ b, g b := fun g => by
    simpa [abs_of_pos hξ] using Measure.integral_comp_div g ξ
  have lo := R.theta_rank_sum_lower_bound hQ hf hp h_ne_zero_865 hφ
  have up := R.theta_lattice_rank_estimate hQ hf hp h_ne_zero_865
  simp only [R.theta_subobject_scale hQ hf hp hs hξ, ← sub, div_lt_iff₀ hξ, zero_mul] at lo up ⊢
  exact ⟨R.integrable_theta_correction hQ hf hp hs hφ, lo, up⟩
end ClosedConfigurationModel

namespace ClosedConfigurationModel
variable (R : ClosedConfigurationModel Q J) (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {s : DerivationEmbeddingInvariance N ρ κ} {x : configuration_space N}
include hQ h
variable (r : R.T.GradedCoefficientSystem ℚ)

private theorem principal_part_basis_theta_subobject (hs : s.theta_value_entry_nonvanishing Q) (b : ℝ) : R.T.PrincipalPartBasis (R.theta_subobject s b) := by
  have hf := h.exists_bihomogeneous_coordinates
  have hp := h.pair
  have hx : ∀ o : Option κ, Q (o.elim configuration_space.exists_bounded_local_ideal_expansion s.x) := fun o => by cases o <;> simp [hQ.zero,
      hs.1]
  have hom : ∀ c, 0 < c → ∀ φ, 0 ≤ φ → R.T.exists_monic_annihilator_of_commute (R.theta_subobject s b) (c * φ) = c * R.T.exists_monic_annihilator_of_commute (R.theta_subobject s b) φ :=
    fun c hc φ hφ => by
    have e := R.local_ideal_uniform_estimate hQ hf hp (fun o => o.elim configuration_space.exists_bounded_local_ideal_expansion s.x)
      (fun o => (o.elim configuration_space.exists_bounded_local_ideal_expansion s.x).eval_weighted_homogeneous_scale c) hx (fun o => hQ.scale (hx o) hc)
      ⟨none, rfl, configuration_space.eval_weighted_scale_eq_self hc⟩ c hc (by
        intro ρ' κ' _ _ _ v a ξ β hξ wed_100
        rw [← h.scale ⟨v, fun i => (a i).elim configuration_space.exists_bounded_local_ideal_expansion s.x |>.eval_weighted_homogeneous_scale (ξ i), β⟩ c hc
          ⟨fun i => hQ.scale (hx _) (hξ i), wed_100⟩]
        simp only [DerivationEmbeddingInvariance.eval_weighted_homogeneous_scale, configuration_space.weighted_scale_mul_1, mul_comm])
      s.v some (fun i => b - s.β i) hφ
    simp only [Option.elim_some, fun i β => R.pairing_scale_invariant hQ hf hp (hs.1 i) hc β] at e
    exact e
  refine (Closed_1.nonneg_separator_eq_mul (R.theta_subobject_mem hQ hf hp hs b) (R.theta_subobject_le_pow hQ hf hp hs b)).2 fun φ hφ => ?_
  rcases hφ.lt_or_eq with hφ | rfl
  · rw [← mul_one φ, hom φ hφ 1 zero_le_one, mul_one]; rfl
  · simpa [two_mul] using hom 2 two_pos 0 le_rfl

private theorem theta_subobject_rank_correction (hs : s.theta_value_entry_nonvanishing Q) :
    J s = ∫ b, (R.T.exi_111 (R.theta_subobject s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have hb := (R.theta_subobject_integral_estimate hQ h.exists_bihomogeneous_coordinates h.pair s hs).2 1
  refine le_antisymm ?_ (MeasuredSubspaces.le_of_scaled_le_add_const (C := Fintype.card ρ * 1) fun ξ hξ => ?_)
  · simpa only [h.scale s 1 one_pos hs, one_mul,
    fun b => MatrixIntegral.lattice_span_eq_of_principal_basis (R.principal_part_basis_theta_subobject hQ h hs b)] using (hb 1 one_pos one_pos).2.2
  · simpa only [h.scale s ξ hξ hs, div_one, Closed_1.exists_monic_annihilator_of_commute, Closed_1.exi_111] using (hb ξ one_pos hξ).2.1

private theorem complete_filtration_of_mem (hx : Q x) : IsCompleteFiltration (L := r.M.Sub Unit) fun b => r.ρ (R.difference_eq_sum_self_pairings x b) := by
  have hm : Measurable fun z : ℝ => x.norm * z := measurable_id.const_mul _
  refine ExtendedMeasureBounds.antitone_second_moment_bound (fun a b hab => r.ρ.monotone (R.antitone_self_pairings hQ h.exists_bihomogeneous_coordinates h.pair hx hab))
    ((ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z) ?_ (fun a => ?_) ?_
  · show MemLp id 2 _
    rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable hm.aemeasurable]
    exact (by exact_mod_cast ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2 :
      MemLp id 2 _).const_mul x.norm
  · have hr := R.principal_part_basis_and_rank hQ h.exists_bihomogeneous_coordinates h.pair hx a
    rw [map_measureReal_apply hm measurableSet_Ici]
    exact (r.measure_eq_minor_rank _ hr.1.1 hr.1.2.1).trans hr.2
  · exact r.mass.trans probReal_univ.symm

end ClosedConfigurationModel

theorem ClosedConfigurationModel.differential_cover_transform (R : ClosedConfigurationModel Q J) (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ) :
    ∃ (M : Fin_101.{0} ℚ) (F : configuration_space N → M.F), SubmoduleLimitModel Q J M F := by
  classical
  have hf := h.exists_bihomogeneous_coordinates
  have hp := h.pair
  obtain ⟨r⟩ := Closed_1.exists_rational_graded_system R.T (R.projective_family_criterion hQ h)
  let F : configuration_space N → r.M.F := fun x => if hx : Q x then Mri_100.reindex_bounded_family _ (R.complete_filtration_of_mem hQ h r hx) else 0
  refine ⟨r.M, F, r.mass, Mri_100.ext (funext fun b => ?_), ?_⟩
  · simp only [F, hQ.zero, dite_true, R.difference_eq_threshold hQ hf hp]
    show r.ρ (if b ≤ 0 then R.T.o else ⊥) = if b ≤ 0 then ⊤ else ⊥
    split_ifs
    · exact top_unique (r.rho_power_eq_top.ge.trans (r.ρ.monotone fun y hy => int_102.Sub.aeval_mem_submodule_pow.1 hy ()))
    · exact CompleteValuedLattice.eq_bot_of_val_nonpos_1 ((r.measure_eq_minor_rank _ Closed_1.bot_basis_and_rank.1.1 Closed_1.bot_basis_and_rank.1.2.1).trans Closed_1.bot_basis_and_rank.2).le
  · intro ρ κ _ _ _ s hs
    rw [R.theta_subobject_rank_correction hQ h hs]
    simp only [configuration_measure, Finite.of_fintype ρ, ↓reduceDIte]
    congr! 3 with b
    rw [← r.measure_eq_minor_rank _ (R.theta_subobject_mem hQ hf hp hs b) (R.theta_subobject_le_pow hQ hf hp hs b), ClosedConfigurationModel.theta_subobject,
      r.specialized_block_unit_of_reduction s.v fun i => (R.principal_part_basis_and_rank hQ hf hp (hs.1 i) _).1.imp_right And.left]
    simp only [F, hs.1, dite_true, matrix_subspace, int_102.Sub.is_unit_of_specialized_block_matrix, Finset.sup_univ_eq_iSup]
    all_goals congr!
theorem IntegralProjectiveFamily.differential_cover_transform (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ) :
    ∃ (M : Fin_101.{0} ℚ) (F : configuration_space N → M.F), SubmoduleLimitModel Q J M F ∧
      ∀ (ι : Type) [Fintype ι], M.SubspaceDivisorData (configuration_submodules Q F) ι = Set.univ := by
  obtain ⟨R⟩ := exists_closed_configuration_model hQ h h.combine_projector_height_bounds
  obtain ⟨M, F, hR⟩ := R.differential_cover_transform hQ h
  exact SubmoduleLimitModel.exists_witt_coefficients_of_support_bound hR hQ h

end Ari_102
