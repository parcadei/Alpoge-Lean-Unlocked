import P.ResidueMeasureCondition_M94441
import P.FiniteMeasureSpec_M51753
import P.ExistsUniformTraceBound_M17797

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RelationTerm
open Ari_102 Ari_102.number_field_zeta_condition w_arith.E

namespace row_add_invariant
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def update_integer_coordinate (α : σ) (f : (σ → ℤ) → ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + f v)
def fin_sum_sub_equiv (α : σ) (x : σ → ℤ) : ℤ × ({b // b ≠ α} → ℤ) := (x α, fun b => x b)
def seven_index_lattice_pairs (α : σ) (c : ℤ × ({b // b ≠ α} → ℤ)) : σ → ℤ :=
  fun β => if hβ : β = α then c.1 else c.2 ⟨β, hβ⟩
def gal_200 (α : σ) (f : (σ → ℤ) → ℤ) (c : ℤ × ({b // b ≠ α} → ℤ)) : ℤ × ({b // b ≠ α} → ℤ) :=
  (c.1 + f (seven_index_lattice_pairs α (0, c.2)), c.2)

theorem integer_coordinate_split_left_inverse (α : σ) (x : σ → ℤ) : seven_index_lattice_pairs α (fin_sum_sub_equiv α x) = x := by
  funext β
  by_cases hβ : β = α
  · subst hβ
    simp [seven_index_lattice_pairs, fin_sum_sub_equiv]
  · simp [seven_index_lattice_pairs, fin_sum_sub_equiv, hβ]

theorem split_update_integer_coordinate (α : σ) (f : (σ → ℤ) → ℤ) (hf : DependsOn f ({α}ᶜ : Set σ)) (x : σ → ℤ) :
    fin_sum_sub_equiv α (update_integer_coordinate α f x) = gal_200 α f (fin_sum_sub_equiv α x) := by
  refine Prod.ext ?_ ?_
  · show update_integer_coordinate α f x α = x α + f (seven_index_lattice_pairs α (0, fun b => x b))
    rw [update_integer_coordinate, Function.update_self]
    congr 1
    refine hf fun i hi => ?_
    have hi' : i ≠ α := by simpa using hi
    simp [seven_index_lattice_pairs, hi']
  · funext b
    show update_integer_coordinate α f x b = x b
    rw [update_integer_coordinate, Function.update_of_ne b.2]

theorem measure_comparison_map_split (α : σ) (μ ν : Measure (σ → ℤ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    valuation_bound_weighted_family μ ν ≤ valuation_bound_weighted_family (μ.map (fin_sum_sub_equiv α)) (ν.map (fin_sum_sub_equiv α)) := by
  haveI : IsProbabilityMeasure (μ.map (fin_sum_sub_equiv α)) :=
      is_probability_measure_map_1 Measurable.of_discrete
  haveI : IsProbabilityMeasure (ν.map (fin_sum_sub_equiv α)) :=
      is_probability_measure_map_1 Measurable.of_discrete
  have h := weight_distance_map_le (μ.map (fin_sum_sub_equiv α)) (ν.map (fin_sum_sub_equiv α)) (seven_index_lattice_pairs α)
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  have e : seven_index_lattice_pairs α ∘ fin_sum_sub_equiv α = id := funext fun x => integer_coordinate_split_left_inverse α x
  rwa [e, Measure.map_id, Measure.map_id] at h

theorem map_split_eq_product (z : σ → ℝ) (α : σ) :
    (Measure.pi fun β => exists_threshold_for_log_bound (z β)).map (fin_sum_sub_equiv α) =
      (exists_threshold_for_log_bound (z α)).prod (Measure.pi fun b : {b // b ≠ α} => exists_threshold_for_log_bound (z b)) := by
  have h := valuation_extension_hypothesis_4.map_pi_split_eq_prod (fun β => exists_threshold_for_log_bound (z β)) α
      (Subtype.val : {b // b ≠ α} → σ) fun b => b.2
  have h1 : (Measure.pi fun β => exists_threshold_for_log_bound (z β)).map (fun x => x α) = exists_threshold_for_log_bound (z α) :=
    (measurePreserving_eval (fun β => exists_threshold_for_log_bound (z β)) α).map_eq
  have h2 : (Measure.pi fun β => exists_threshold_for_log_bound (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => exists_threshold_for_log_bound (z b) :=
    valuation_extension_hypothesis_4.map_pi_embedding (fun β => exists_threshold_for_log_bound (z β)) (Function.Embedding.subtype _)
  rw [h1, h2] at h
  exact h

theorem measure_outside_box_zero {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => exists_threshold_for_log_bound (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => exists_threshold_for_log_bound (w b)) (valuation_extension_hypothesis_4.tail_mass_eq_zero (w b))]
  simp

end row_add_invariant
open row_add_invariant

theorem finite_exponential_result : residue_measure_condition_1 := by
  intro σ _ _ Z z π h α f hf N hN
  have hl := measurable_of_locally_constant_coords h.1
  have lie_103 : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  refine ⟨fun β => ?_, ?_⟩
  · by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact (PrimeLocalAnalysis.Loc.wei_100 h.1).comp fun v : σ → ℤ => v α + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have h_loc_11455 : exists_computable_theta_level (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) =
      (exists_computable_theta_level Z).map (update_integer_coordinate α f) := by
    unfold exists_computable_theta_level
    rw [Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    by_cases hβ : β = α
    · subst hβ
      simp [update_integer_coordinate]
    · simp [update_integer_coordinate, Function.update_of_ne hβ]
  haveI : IsProbabilityMeasure (exists_computable_theta_level Z) := is_probability_measure_map_1 hl
  haveI : IsProbabilityMeasure ((exists_computable_theta_level Z).map (update_integer_coordinate α f)) :=
    is_probability_measure_map_1 Measurable.of_discrete
  haveI : IsProbabilityMeasure ((Measure.pi fun β => exists_threshold_for_log_bound (z β)).map (update_integer_coordinate α f)) :=
    is_probability_measure_map_1 Measurable.of_discrete
  rw [h_loc_11455]
  have h1 : valuation_bound_weighted_family ((exists_computable_theta_level Z).map (update_integer_coordinate α f)) ((Measure.pi fun β => exists_threshold_for_log_bound (z β)).map (update_integer_coordinate α f)) ≤ π :=
    (weight_distance_map_le _ _ _).trans h.2
  have h2 : valuation_bound_weighted_family ((Measure.pi fun β => exists_threshold_for_log_bound (z β)).map (update_integer_coordinate α f))
      (Measure.pi fun β => exists_threshold_for_log_bound (z β)) ≤
      2 * N / Real.exp (z α) := by
    refine (measure_comparison_map_split α _ _).trans ?_
    have e : ((Measure.pi fun β => exists_threshold_for_log_bound (z β)).map (update_integer_coordinate α f)).map (fin_sum_sub_equiv α) =
        ((Measure.pi fun β => exists_threshold_for_log_bound (z β)).map (fin_sum_sub_equiv α)).map (gal_200 α f) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      exact funext (split_update_integer_coordinate α f hf)
    rw [e, map_split_eq_product]
    have hb : (Measure.pi fun b : {b // b ≠ α} => exists_threshold_for_log_bound (z b)).real
        {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|} = 0 :=
            measure_outside_box_zero _
    have hs := probability_comparison_bound (exists_threshold_for_log_bound (z α)) (exists_threshold_for_log_bound (z α))
        (Measure.pi fun b : {b // b ≠ α} => exists_threshold_for_log_bound (z b))
      (fun w x => x + f (seven_index_lattice_pairs α (0, w))) {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) (by
        intro w hw
        have hw' : ∀ b : {b // b ≠ α}, |(w b : ℝ)| ≤ Real.exp (z b) :=
            fun b => not_lt.1 fun hb => hw ⟨b, hb⟩
        have hfw := hN (seven_index_lattice_pairs α (0, w)) fun β => by
          by_cases hβ : β = α
          · subst hβ
            simp [seven_index_lattice_pairs, (Real.exp_pos _).le]
          · simpa [seven_index_lattice_pairs, hβ] using hw' ⟨β, hβ⟩
        refine (translation_distance_le_exp_ratio (z α) (f (seven_index_lattice_pairs α (0, w)))).trans ?_
        gcongr)
    rw [hb, add_zero] at hs
    exact hs
  exact (valuation_bound_triangle _ _ _).trans (add_le_add h1 h2)

end w_arith.E.RelationTerm
