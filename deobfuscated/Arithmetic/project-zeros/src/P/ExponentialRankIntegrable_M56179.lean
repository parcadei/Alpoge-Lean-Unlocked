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

theorem exponential_rank_integrable (h : MatrixMoveCompatibility r) {ρ : MonotoneSubspacePair r} (m : ConfigurationQuotientModel ρ) {I : Finset indexed_three_by_three_matrix}
    (A : ConfigurationFieldModel r I) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix σ κ) (hs : s.theta_value_entry_nonvanishing (configuration_constraint I)) {a : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun β => Real.exp (a * β) * Fin_101.eta_100 (matrix_subspace s.v fun i => (m.F (s.x i)).step (β - s.β i)))
      Set.univ ∧
    theta_scale r s a = ∫ β, a * Real.exp (a * β) *
      Fin_101.eta_100 (matrix_subspace s.v fun i => (m.F (s.x i)).step (β - s.β i)) := by
  obtain ⟨ρ'⟩ := FilteredMatrixGauge.nonempty_monotone_subspace_pair A.r
  have hx : ∀ i, configuration_constraint I (s.x i) := hs.1
  obtain ⟨hi, wed_100⟩ := MatrixIntegration_1.value_eq_sum_over_extensions ρ' (s.v.map (↑)) s.β h hx ha
  simp only [MatrixIntegration_1.quotient_step_rank_formula m ρ' s.v hx]
  refine ⟨integrableOn_univ.2 ?_, ?_⟩
  · simpa [← mul_assoc, ha.ne'] using hi.const_mul a⁻¹
  · rw [theta_scale, ← A.agree (fun _ : σ => (⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩ : Tag (configuration_space indexed_three_by_three_matrix)))
      (fun i => ⟨configuration_condition_transform (s.x i) a, a * s.β i⟩) _ (fun _ => configuration_constraint_local_ideal_expansion I) fun i => (hx i).configuration_condition_transform a]
    exact wed_100

theorem log_cardinality_limit (h : MatrixMoveCompatibility r) {ρ : MonotoneSubspacePair r} (m : ConfigurationQuotientModel ρ) {I : Finset indexed_three_by_three_matrix}
    (A : ConfigurationFieldModel r I) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix σ κ) (hs : s.theta_value_entry_nonvanishing (configuration_constraint I)) :
    Tendsto (fun L : ℕ => (Fintype.card σ : ℝ) *
        (L * (Real.log (theta_scale r s (1 / L)) - Real.log (Fintype.card σ))))
      atTop (𝓝 (configuration_measure m.F s)) := by
  set f := fun β => Fin_101.eta_100 (matrix_subspace s.v fun i => (m.F (s.x i)).step (β - s.β i)) with hf
  have anti : Antitone f := fun b b' hb => Fin_101.ratio_multiplier_mono <| iSup_mono fun i =>
    int_102.Sub.gradient_estimate_mono _ ((m.F _).anti (by linarith))
  have top : Fin_101.eta_100 (⊤ : m.W.N.Sub σ) = Fintype.card σ := by rw [Fin_101.rank_top_eq_card, h.paired_integrals_eq_diagonal m, mul_one]
  have shift (x : m.W.N.F) (t : ℝ) :
      IntegrableOn (fun β => m.W.N.paired_integrals_eq_diagonal - Fin_101.eta_100 (x.step (β - t))) (Set.Iio 0) := by
    have := ((MatrixIntegration_1.step_codimension_integrable x (-t)).integrable_indicator
      measurableSet_Iio).comp_sub_right t
    refine (integrable_indicator_iff measurableSet_Iio).1
      (this.congr (Eventually.of_forall fun β => ?_))
    simp only [Set.indicator, Set.mem_Iio, sub_lt_iff_lt_add, neg_add_cancel]
    split_ifs <;> rfl
  choose e he using hs.2
  have low : IntegrableOn (fun β => (Fintype.card σ : ℝ) - f β) (Set.Iio 0) := by
    refine Integrable.mono'
      (integrable_finsetSum univ fun j _ => shift (m.F (s.x (e j))) (s.β (e j)))
      (measurable_const.sub anti.measurable).aestronglyMeasurable (Eventually.of_forall fun β => ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.2 (top ▸ Fin_101.ratio_multiplier_mono le_top)), ← top]
    exact MatrixIntegration_1.matrix_step_codimension_estimate s.v _ e he
  convert MatrixIntegration_1.exponential_integral_comparison anti.measurable (fun β => Fin_101.subspace_measure_nonneg_1 _)
    (fun β => top ▸ Fin_101.ratio_multiplier_mono le_top) (fun a ha => (exponential_rank_integrable h m A s hs ha).imp_left
      integrableOn_univ.1) low using 2
  simp only [configuration_measure, Finite.of_fintype, dite_true, hf]
  congr!

end Ari_102.FiniteConfigurations
