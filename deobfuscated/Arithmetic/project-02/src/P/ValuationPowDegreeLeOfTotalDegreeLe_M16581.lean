module

public import P.ResiduePointMul_M01207
public import P.ExistsResidueSpecialization_M57832
public import P.FinitePolynomialSystemEstimate_M29879
import P.ScaledFiltrationEquivariantLe_M61727
import P.JointLawEqProduct_M64699

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.Pri_101.FiniteSetMeasure_6
open number_field_zeta_condition number_field_zeta_condition.UltrafilterScale

section Frames
variable {n : ℕ}

theorem translate_zero_1 (Z : NormalizedWeightCoordinates n → prime_residue_family) : exists_fraction_of_adjoin_eq (0 : WittCoordinateLift prime_measure_index_1) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [exists_fraction_of_adjoin_eq]

def valuation_specialization_of_finite_generation (s : Finset (FilteredNilpotentGenerators n)) (y : WittCoordinateLift prime_measure_index_1) (Z : NormalizedWeightCoordinates n → prime_residue_family) : NormalizedWeightCoordinates n → prime_residue_family
  | (β, false) => if β ∈ s then Z (β, false) + y β.matrix_evaluations_eq_on_domain • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem specialize_empty (y : WittCoordinateLift prime_measure_index_1) (Z : NormalizedWeightCoordinates n → prime_residue_family) : valuation_specialization_of_finite_generation ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [valuation_specialization_of_finite_generation]

theorem specialize_univ (y : WittCoordinateLift prime_measure_index_1) (Z : NormalizedWeightCoordinates n → prime_residue_family) : valuation_specialization_of_finite_generation Finset.univ y Z = exists_fraction_of_adjoin_eq y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [valuation_specialization_of_finite_generation, exists_fraction_of_adjoin_eq]

theorem specialize_insert {s : Finset (FilteredNilpotentGenerators n)} {β : FilteredNilpotentGenerators n} (hβ : β ∉ s) (y : WittCoordinateLift prime_measure_index_1) (Z : NormalizedWeightCoordinates n → prime_residue_family) :
    valuation_specialization_of_finite_generation (insert β s) y Z = FiniteMeasures.finite_polynomial_system_estimate (β, false) (β, true) (y β.matrix_evaluations_eq_on_domain) (valuation_specialization_of_finite_generation s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [valuation_specialization_of_finite_generation, FiniteMeasures.finite_polynomial_system_estimate, hγ, hβ]
    · simp [valuation_specialization_of_finite_generation, FiniteMeasures.finite_polynomial_system_estimate, hγ]
  · simp [valuation_specialization_of_finite_generation, FiniteMeasures.finite_polynomial_system_estimate]

theorem fraction_property_of_adjoin {P : (NormalizedWeightCoordinates n → prime_residue_family) → Prop} {y : WittCoordinateLift prime_measure_index_1} {Z : NormalizedWeightCoordinates n → prime_residue_family} (base : P Z)
    (step : ∀ V β, P V → P (FiniteMeasures.finite_polynomial_system_estimate (β, false) (β, true) (y β.matrix_evaluations_eq_on_domain) V)) : P (exists_fraction_of_adjoin_eq y Z) := by
  rw [← specialize_univ]
  induction (Finset.univ : Finset (FilteredNilpotentGenerators n)) using Finset.induction_on with
  | empty => rwa [specialize_empty]
  | insert β s hβ ih => exact specialize_insert hβ y Z ▸ step _ β ih

def witt_coordinate_hom {A : Type} [CommRing A] (y : WittCoordinateLift A) : (NormalizedWeightCoordinates n → A) →+ (NormalizedWeightCoordinates n → A) where
  toFun := exists_fraction_of_adjoin_eq y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [exists_fraction_of_adjoin_eq]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [exists_fraction_of_adjoin_eq, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem witt_coordinate_hom_surjective {A : Type} [CommRing A] (y : WittCoordinateLift A) : Function.Surjective (witt_coordinate_hom (n := n) y) := fun v =>
  ⟨exists_fraction_of_adjoin_eq (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [witt_coordinate_hom, exists_fraction_of_adjoin_eq]⟩

end Frames

section Weights
variable {n : ℕ}

theorem generator_index_eq_six_iff_none {β : FilteredNilpotentGenerators n} : β.matrix_evaluations_eq_on_domain = 6 ↔ β = none := by
  rcases β with _ | ⟨l, j⟩
  · simp [FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain]
  · simpa [FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain] using (Fin.castSucc_lt_last l).ne

theorem generator_depth_lt (hn : 0 < n) (β : FilteredNilpotentGenerators n) : β.mul_mem_of_compatible_extension < n := by
  rcases β with _ | ⟨l, j⟩
  exacts [hn, j.2]

def valuation_pow_degree_le_of_total_degree_le (hn : 0 < n) (β : FilteredNilpotentGenerators n) : Fin n := ⟨β.mul_mem_of_compatible_extension, generator_depth_lt hn β⟩

def exists_independent_subfamily_span_eq (s t : FilteredNilpotentGenerators n → ℝ≥0) (α : NormalizedWeightCoordinates n) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem weight_eq_coordinate_expression (hn : 0 < n) (s t : FilteredNilpotentGenerators n → ℝ≥0) : wt s t = indexed_coordinate_pair_weight (fun α => valuation_pow_degree_le_of_total_degree_le hn α.1) (exists_independent_subfamily_span_eq s t) := by
  funext q
  simp [wt, indexed_coordinate_pair_weight, exists_character_of_lie_compatibility, valuation_pow_degree_le_of_total_degree_le, exists_independent_subfamily_span_eq, Fin.ext_iff]

theorem generator_weight_estimate (hn : 0 < n) (s t : FilteredNilpotentGenerators n → ℝ≥0) (β : FilteredNilpotentGenerators n) (j : Fin n) :
    wt s t ((β, false), j) = exists_character_of_lie_compatibility (valuation_pow_degree_le_of_total_degree_le hn β) (s β) j := by
  simp [weight_eq_coordinate_expression hn, indexed_coordinate_pair_weight, exists_independent_subfamily_span_eq]

theorem generator_character_apply (hn : 0 < n) (s t : FilteredNilpotentGenerators n → ℝ≥0) (β : FilteredNilpotentGenerators n) (j : Fin n) :
    wt s t ((β, true), j) = exists_character_of_lie_compatibility (valuation_pow_degree_le_of_total_degree_le hn β) (t β) j := by
  simp [weight_eq_coordinate_expression hn, indexed_coordinate_pair_weight, exists_independent_subfamily_span_eq]

theorem ad_bracket_eigenvalue_add (s s' t t' : FilteredNilpotentGenerators n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem weight_smul_of_ne_zero (ξ : ℝ≥0) (s t : FilteredNilpotentGenerators n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem weight_eq_zero_iff_1 (hn : 0 < n) {s t : FilteredNilpotentGenerators n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [generator_weight_estimate hn, exists_character_of_lie_compatibility] using congrFun h ((β, false), valuation_pow_degree_le_of_total_degree_le hn β)
  · simpa [generator_character_apply hn, exists_character_of_lie_compatibility] using congrFun h ((β, true), valuation_pow_degree_le_of_total_degree_le hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

theorem character_sum_conditional_formula (hn : 0 < n) {s : FilteredNilpotentGenerators n → ℝ≥0} (hs : ∀ β, s β = if FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then exists_character_of_lie_compatibility (valuation_pow_degree_le_of_total_degree_le hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = none <;> simp [generator_weight_estimate hn, hs, generator_index_eq_six_iff_none, hβ, exists_character_of_lie_compatibility]
  · simp [wt]

end Weights

theorem eq_zero_of_invariant_kernel {R : UltrafilterScale} (W : EquivariantCone R) {σ : Type} [Fintype σ] {Z : σ → prime_residue_family} (h : EquivariantCone.Inv_100 R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  have sum := W.bilinear_form_eq_sum_min h a a
  rw [e, MetricConeWithPairing.bilinear_form_zero_right_2, eq_comm] at sum
  have κ := W.quadratic_bound
  funext ⟨α, j⟩
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 sum α (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₁ j (Finset.mem_univ _)
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₂ j (Finset.mem_univ _)
  have h₄ := (mul_eq_zero.1 h₃).resolve_right (by positivity)
  simpa using h₄

variable {R : UltrafilterScale}

theorem tendsto_scale_div_index_zero : Tendsto (fun i => R.ultrafilter_scale_value i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp index_tendsto_at_top

theorem tendsto_mul_div_self (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [index_tendsto_at_top.eventually_gt_atTop 0] with i blo_104
  rw [mul_div_cancel_right₀ _ blo_104.ne']

theorem ultrafilter_scale_vanishing : R.max_valuation_eq_pow_mul_max_valuation R.ultrafilter_scale_value ∧ R.hom_100 R.ultrafilter_scale_value = 0 :=
  valuation_and_vanishing_of_limit (Eventually.of_forall fun _ => le_rfl) two_pos tendsto_scale_div_index_zero

theorem scaled_coordinates_and_bound {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.max_valuation_eq_pow_mul_max_valuation (fun i => t * R.J i) ∧ R.hom_100 (fun i => t * R.J i) = t := by
  refine valuation_and_vanishing_of_limit ?_ h2 (tendsto_mul_div_self t)
  filter_upwards [tendsto_scale_div_index_zero.eventually_le_const h0, index_tendsto_at_top.eventually_gt_atTop 0] with i hi blo_104
  rwa [div_le_iff₀ blo_104] at hi

theorem tendsto_log_height {u : prime_measure_index_1} (h : R.finite_family_count_condition u) : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.hom_100 fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  have e : ∀ i, Real.log (max 1 |(u i : ℝ)|) = Real.log ((u i).natAbs : ℕ) := fun i => by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rcases (u i).natAbs.eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [max_eq_right (by exact_mod_cast h0)]
  simp only [e]
  obtain ⟨C, hC⟩ := h
  exact (finite_family_count_condition.tendsto_log_ratio_and_nonneg ⟨C, hC.mono fun i hi => by simpa using hi⟩).1

theorem tendsto_log_int_div_scale (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop index_tendsto_at_top

theorem eventually_weighted_exp_le {u : prime_measure_index_1} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r)) (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.ultrafilter_scale_value i) ≤ Real.exp (t * R.J i) := by
  have lim := (FiniteMeasureSpaces.tendsto_log_div_scale.add h).add tendsto_scale_div_index_zero
  rw [zero_add, add_zero] at lim
  filter_upwards [lim.eventually_le_const ht, index_tendsto_at_top.eventually_gt_atTop 0] with i hi blo_104
  rw [← add_div, ← add_div, div_le_iff₀ blo_104] at hi
  refine le_trans ?_ (Real.exp_le_exp.2 hi)
  rw [Real.exp_add, Real.exp_add, Real.exp_log blo_104, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  gcongr
  exact le_max_right _ _

theorem projective_condition_int_smul {X : prime_residue_family} (h : R.locus_weight_bound X R.ultrafilter_scale_value) (c : ℤ) : R.projective_point_field_condition ((c : prime_measure_index_1) • X) := fun ε hε => by
  refine FiniteMeasures.filtered_lift_smul h.rank_preserving_evaluation_bound _ ?_
  filter_upwards [eventually_weighted_exp_le (u := c) (tendsto_log_int_div_scale c) hε, index_tendsto_at_top.eventually_ge_atTop 1] with i hi blo_104
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) blo_104

theorem joint_law_smul_1 {σ : Type} [Fintype σ] {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) {α γ : σ} (eva_108 : γ ≠ α)
    (u : prime_measure_index_1) : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((IntegralFieldRealization.map (Z α i)).prod (IntegralFieldRealization.map ((u • Z γ) i))) :=
  FiniteCountingMeasure_1.joint_law_eq_product (V := fun _ : Unit => u • Z γ) (h.1 α) (fun _ i => (h.1 γ i).comp (u i * ·))
    ((h.residue_condition_of_avoiding_index α (fun _ : Unit => γ) fun _ => eva_108).comp (h.1 α) (fun _ => h.1 γ) fun _ i x => u i * x ()) ()

end Ari_102.Pri_101.FiniteSetMeasure_6
