module
public import P.ErrorBoundTransform_M77087
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ProfileSequenceBound_M29175
public import P.ObservableRelationPrimePowerZeroOne_M54326

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone

variable {Γ : Type} [Fintype Γ]

theorem uniform_single_coordinate {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) : siegel_uniformization_1 fun o (_ : Unit) => E o :=
  siegel_uniformization_comp_equiv h (Equiv.funUnique Unit Γ).symm

theorem uniform_sum_pair {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 E E')) :
    siegel_uniformization_1 fun o (α : Unit ⊕ Unit) => Sum.elim (fun _ => E) (fun _ => E') α o := by
  have := siegel_uniformization_comp_equiv h (((Equiv.funUnique Unit Γ).symm.prodCongr (Equiv.funUnique Unit Γ).symm).trans
      (Equiv.sumArrowEquivProdArrow Unit Unit Γ).symm)
  convert this using 1
  funext o α
  cases α <;> rfl

theorem constant_family_bound {m : ℕ} [NeZero m] {τ : ℝ} {E : characteristic_locus → ZMod m} {V : characteristic_locus → ℤ} (h : modular_event_bound τ E V) :
    prime_power_residue_condition_1 τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨uniform_single_coordinate h.1, fun _ => h.2⟩

theorem residue_condition_sum {m : ℕ} [NeZero m] {τ : ℝ} {E E' : characteristic_locus → ZMod m} {V V' : characteristic_locus → ℤ} (h : modular_event_bound τ E V)
    (h' : modular_event_bound τ E' V') (hp : siegel_uniformization_1 (exi_114 E E')) :
    prime_power_residue_condition_1 τ (Sum.elim (fun _ : Unit => E) (fun _ : Unit => E')) (Sum.elim (fun _ => V) (fun _ => V')) := by
  refine ⟨uniform_sum_pair hp, fun α => ?_⟩
  cases α with
  | inl _ => exact h.2
  | inr _ => exact h'.2

theorem FlatUltrafilterModel.indicator_transform_le_sqrt_log (w : FlatUltrafilterModel) (P : Nat.Primes) {γ : ℝ → ℝ≥0} (h_le_3720 : Measurable γ)
    (hγ : ∀ μ, γ μ ≤ 1) {e : characteristic_locus → ZMod (P : ℕ)} (he : siegel_uniformization_1 e) :
    isi_100 (w.indicator_transform_at_six P γ e) ≤ Real.sqrt (Real.log P) := by
  have hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B := ⟨1, hγ⟩
  have h_loc_1352 : measurable_bounded_on_fundamental_interval (P : ℕ) (mat_100 P γ) := by
    have := Cone.PrimeBilinearForms.measurable_bounded_of_family_bound (p := (P : ℕ)) (profile_sequence_bound h_le_3720 hb) 0
    simpa [profile_sequence] using this
  have h_loc_11894 : ∀ μ, (mat_100 P γ μ : ℝ) ≤ 1 := by
    intro μ
    unfold mat_100
    by_cases hμ : μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ)
    · rw [Set.indicator_of_mem hμ]
      exact_mod_cast hγ μ
    · rw [Set.indicator_of_notMem hμ]
      simp
  unfold FlatUltrafilterModel.indicator_transform_at_six
  rw [((w.core P).preserves_pairing_and_invariant ((w.digits P).indicator_transform_at_six (mat_100 P γ) e) ((w.digits P).indicator_transform_at_six (mat_100 P γ) e)).2]
  have hip := (w.digits P).independent_sum_matrix_estimate h_loc_1352 h_loc_1352 he
  have hsq : isi_100 ((w.digits P).indicator_transform_at_six (mat_100 P γ) e) ^ 2 = matrix_family_bilinear_form ((w.digits P).indicator_transform_at_six (mat_100 P γ) e) ((w.digits P).indicator_transform_at_six (mat_100 P γ) e) := by
    unfold matrix_family_bilinear_form
    rw [dist_self]
    ring
  obtain ⟨hfin, -, h_loc_18941⟩ := (w.digits P).fundamental_measure_spec
  have hle : ∫ μ, ((mat_100 P γ μ : ℝ) * (mat_100 P γ μ : ℝ)) ∂(w.digits P).m ≤ Real.log P := by
    rw [← h_loc_18941]
    have : ∫ μ, ((mat_100 P γ μ : ℝ) * (mat_100 P γ μ : ℝ)) ∂(w.digits P).m ≤ ∫ _μ, (1 : ℝ) ∂(w.digits P).m := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
      · exact integrable_const 1
      · exact Filter.Eventually.of_forall fun μ => by
          have h1 := h_loc_11894 μ
          have h0 : (0 : ℝ) ≤ mat_100 P γ μ := NNReal.coe_nonneg _
          nlinarith
    simpa [Measure.real] using this
  rw [← Real.sqrt_sq (matrix_norm_nonneg _)]
  exact Real.sqrt_le_sqrt (by rw [hsq, hip]; exact hle)

end com_125
