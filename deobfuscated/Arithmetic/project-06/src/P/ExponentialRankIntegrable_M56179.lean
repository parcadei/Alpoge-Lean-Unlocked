module

public import P.PairedIntegralsEqDiagonal_M76592
import P.NonemptyMonotoneSubspacePair_M65924
import P.MatrixSubmoduleJoinEstimate_M64606
import P.TendstoLogRatioAndNonneg_M72930

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations
open MeasureTheory
variable {r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ]

theorem exponential_rank_integrable (h : MatrixMoveCompatibility r) {ρ : MonotoneSubspacePair r} (m : ConfigurationQuotientModel ρ) {I : Finset indexed_three_by_three_matrix} (A : ConfigurationFieldModel r I)
    (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix σ κ) (hs : s.theta_value_entry_nonvanishing (configuration_constraint I)) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun β => Real.exp (a * β) * Fin_101.eta_100 (matrix_subspace s.v fun i => (m.F (s.x i)).step (β - s.β i)))
      Set.univ ∧
    theta_scale r s a = ∫ β, a * Real.exp (a * β) * Fin_101.eta_100 (matrix_subspace s.v fun i => (m.F (s.x i)).step (β - s.β i)) := by
  obtain ⟨ρ'⟩ := A.r.nonempty_monotone_subspace_pair
  obtain ⟨hi, e⟩ := MatrixIntegration_1.value_eq_sum_over_extensions ρ' (s.v.map (↑)) s.β h hs.1 ha
  simp only [MatrixIntegration_1.quotient_step_rank_formula m ρ' s.v hs.1]
  refine ⟨integrableOn_univ.2 ((hi.const_mul a⁻¹).congr (.of_forall fun β => ?_)), Eq.trans ?_ e⟩
  · simp only [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  · exact congrArg NNReal.toReal (A.agree _ (fun i => ⟨configuration_condition_transform (s.x i) a, a * s.β i⟩) _ (fun _ => configuration_constraint_local_ideal_expansion I)
      fun i => (hs.1 i).configuration_condition_transform a).symm

theorem log_cardinality_limit (h : MatrixMoveCompatibility r) {ρ : MonotoneSubspacePair r} (m : ConfigurationQuotientModel ρ) {I : Finset indexed_three_by_three_matrix} (A : ConfigurationFieldModel r I)
    (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix σ κ) (hs : s.theta_value_entry_nonvanishing (configuration_constraint I)) :
    Tendsto (fun L : ℕ => (Fintype.card σ : ℝ) * (L * (Real.log (theta_scale r s (1 / L)) - Real.log (Fintype.card σ))))
      atTop (𝓝 (configuration_measure m.F s)) := by
  set f := fun β => Fin_101.eta_100 (matrix_subspace s.v fun i => (m.F (s.x i)).step (β - s.β i)) with hf
  have deg : configuration_measure m.F s = ∫ β, (f β - if β < 0 then (Fintype.card σ : ℝ) else 0) := by
    rw [configuration_measure, dite_eq_left (Finite.of_fintype σ), Subsingleton.elim (Fintype.ofFinite σ) ‹_›]
  have top : Fin_101.eta_100 (⊤ : m.W.N.Sub σ) = Fintype.card σ := by rw [Fin_101.rank_top_eq_card, h.paired_integrals_eq_diagonal m, mul_one]
  have anti : Antitone f := fun β β' hβ =>
    Fin_101.ratio_multiplier_mono (iSup_mono fun i => MatrixIntegration_1.gradient_estimate_mono _ ((m.F (s.x i)).anti (sub_le_sub_right hβ _)))
  have le : ∀ β, f β ≤ Fintype.card σ := fun β => top ▸ Fin_101.ratio_multiplier_mono le_top
  choose e he using hs.2
  rw [deg]
  refine MatrixIntegration_1.exponential_integral_comparison anti.measurable (fun _ => Fin_101.subspace_measure_nonneg_1 _) le
    (fun a ha => (exponential_rank_integrable h m A s hs ha).imp_left integrableOn_univ.1) ?_
  have tail : ∀ j, IntegrableOn (fun β => m.W.N.paired_integrals_eq_diagonal - Fin_101.eta_100 ((m.F (s.x (e j))).step (β - s.β (e j))))
      (Set.Iio 0) := fun j => by
    have := (MatrixIntegration_1.step_codimension_integrable (m.F (s.x (e j))) (-s.β (e j))).integrable_indicator measurableSet_Iio
    refine (integrable_indicator_iff measurableSet_Iio).1 ((this.comp_sub_right (s.β (e j))).congr
      (.of_forall fun β => ?_))
    simp only [Set.indicator, Set.mem_Iio, sub_lt_iff_lt_add, neg_add_cancel]
    rfl
  refine (integrable_finsetSum univ fun j _ => tail j).mono' (measurable_const.sub anti.measurable).aestronglyMeasurable
    (.of_forall fun β => ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.2 (le β)), ← top]
  exact MatrixIntegration_1.matrix_step_codimension_estimate s.v _ e he

end Ari_102.FiniteConfigurations
