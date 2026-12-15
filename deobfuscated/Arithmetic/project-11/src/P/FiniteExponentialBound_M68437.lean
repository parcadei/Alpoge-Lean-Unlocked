import P.SiegelFamilyBounds_M63113
import P.ExistsUniformAdjointResidualBound_M84161
import P.ExistsUniformTraceBound_M17797
import P.IsProbabilityMeasureOfOneLe_M74467
import P.MemBoxOfWeightGap_M66599
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Topology.UniformSpace.Uniformizable

open MeasureTheory
noncomputable section
namespace ExplicitBounds_1
open Ari_102 Ari_102.number_field_zeta_condition

def finite_measure_growth_condition_1 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → residue_measure)
  (z : σ → ℝ) (π : ℝ), modular_profile_condition Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    modular_profile_condition (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z
      (π + 2 * N / Real.exp (z α))

def finite_measure_decay_condition : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → residue_measure)
  (z : σ → ℝ) (π : ℝ), modular_profile_condition Z z π → ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ,
  modular_profile_condition (residue_pair_transform Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))

private theorem weighted_valuation_bound_le_map {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B] (μ ν : Measure A)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : A ≃ B) :
    valuation_bound_weighted_family μ ν ≤ valuation_bound_weighted_family (μ.map e) (ν.map e) := by
  simpa [Measure.map_map Measurable.of_discrete Measurable.of_discrete] using
    weight_distance_map_le (μ.map e) (ν.map e) e.symm

private theorem pi_measure_split_coordinate {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → ℝ)
    (α : σ) : (Measure.pi fun β => exists_threshold_for_log_bound (z β)).map (Equiv.funSplitAt α ℤ) =
      (exists_threshold_for_log_bound (z α)).prod (Measure.pi fun b : {b // b ≠ α} => exists_threshold_for_log_bound (z b)) := by
  have h := valuation_extension_hypothesis_4.map_pi_split_eq_prod (fun β => exists_threshold_for_log_bound (z β)) α (Subtype.val : {b // b ≠ α} → σ)
    fun b => b.2
  have h' : (Measure.pi fun β => exists_threshold_for_log_bound (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => exists_threshold_for_log_bound (z b) :=
    valuation_extension_hypothesis_4.map_pi_embedding _ (Function.Embedding.subtype _)
  rw [(measurePreserving_eval (fun β => exists_threshold_for_log_bound (z β)) α).map_eq, h'] at h
  exact h

private theorem measure_exp_threshold_exceeded_eq_zero {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => exists_threshold_for_log_bound (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => exists_threshold_for_log_bound (w b)) (valuation_extension_hypothesis_4.tail_mass_eq_zero (w b))]
  simp

theorem finite_measure_exponential_bound : finite_measure_growth_condition_1 := by
  intro σ _ _ Z z π h α f hf N hN
  have lie_103 : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  set P := Measure.pi fun β => exists_threshold_for_log_bound (z β)
  set s := Equiv.funSplitAt α ℤ
  set g : (σ → ℤ) → σ → ℤ := fun v => Function.update v α (v α + f v)
  refine ⟨fun β => ?_, ?_⟩
  · rcases eq_or_ne β α with rfl | hβ
    · rw [Function.update_self]
      exact (PrimeLocalAnalysis.Loc.wei_100 h.1).comp fun v : σ → ℤ => v β + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have hl := measurable_of_locally_constant_coords h.1
  have h_loc_11455 : integer_tuple_measure (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) =
      (integer_tuple_measure Z).map g := by
    rw [integer_tuple_measure, integer_tuple_measure, Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    rcases eq_or_ne β α with rfl | hβ <;> simp [g, *]
  have hshift : valuation_bound_weighted_family (P.map g) P ≤ 2 * N / Real.exp (z α) := by
    have hsg : (P.map g).map s = (P.map s).map fun c => (c.1 + f (s.symm (0, c.2)), c.2) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      funext v
      refine Prod.ext ?_ (funext fun b => ?_)
      · simp only [Function.comp_apply, g, s, Equiv.funSplitAt_apply, Function.update_self]
        congr 1
        refine hf fun β hβ => ?_
        simp [Set.mem_compl_singleton_iff.mp hβ]
      · simp [g, s, Function.update_of_ne b.2]
    refine (weighted_valuation_bound_le_map _ _ s).trans ?_
    rw [hsg, pi_measure_split_coordinate]
    have hs := probability_comparison_bound (exists_threshold_for_log_bound (z α)) (exists_threshold_for_log_bound (z α))
      (Measure.pi fun b : {b // b ≠ α} => exists_threshold_for_log_bound (z b)) (fun w x => x + f (s.symm (0, w)))
      {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) fun w hw => by
        refine (translation_distance_le_exp_ratio (z α) _).trans ?_
        gcongr
        refine hN _ fun β => ?_
        rcases eq_or_ne β α with rfl | hβ
        · simp [s, (Real.exp_pos _).le]
        · simpa [s, hβ] using not_lt.1 fun hb => hw ⟨⟨β, hβ⟩, hb⟩
    rwa [measure_exp_threshold_exceeded_eq_zero, add_zero] at hs
  have : IsProbabilityMeasure (integer_tuple_measure Z) := by unfold integer_tuple_measure; infer_instance
  rw [h_loc_11455]
  exact (valuation_bound_triangle _ _ _).trans (add_le_add ((weight_distance_map_le _ _ _).trans h.2) hshift)

theorem finite_exponential_bound_3 : finite_measure_decay_condition := by
  intro σ _ _ Z z π h α γ eva_108 χ
  have key := finite_measure_exponential_bound Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr eva_108.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) fun v wed_100 => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (wed_100 γ) (abs_nonneg _)
  rw [Real.exp_sub, ← mul_div_assoc, mul_assoc]
  simpa [residue_pair_transform] using key

end ExplicitBounds_1
