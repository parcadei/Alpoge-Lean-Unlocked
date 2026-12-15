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
  funext ⟨α, b⟩
  cases b
  · by_cases h : α = β
    · subst h
      simp [valuation_specialization_of_finite_generation, FiniteMeasures.finite_polynomial_system_estimate, hβ]
    · simp [valuation_specialization_of_finite_generation, FiniteMeasures.finite_polynomial_system_estimate, h]
  · simp [valuation_specialization_of_finite_generation, FiniteMeasures.finite_polynomial_system_estimate]

theorem fraction_property_of_adjoin {P : (NormalizedWeightCoordinates n → prime_residue_family) → Prop} {y : WittCoordinateLift prime_measure_index_1} {Z : NormalizedWeightCoordinates n → prime_residue_family} (base : P Z)
    (step : ∀ V β, P V → P (FiniteMeasures.finite_polynomial_system_estimate (β, false) (β, true) (y β.matrix_evaluations_eq_on_domain) V)) : P (exists_fraction_of_adjoin_eq y Z) := by
  have key : ∀ s : Finset (FilteredNilpotentGenerators n), P (valuation_specialization_of_finite_generation s y Z) := by
    intro s
    refine Finset.induction_on s (by simpa [specialize_empty] using base) ?_
    intro β s hβ ih
    rw [specialize_insert hβ]
    exact step _ _ ih
  simpa [specialize_univ] using key Finset.univ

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

theorem witt_coordinate_hom_surjective {A : Type} [CommRing A] (y : WittCoordinateLift A) :
    Function.Surjective (witt_coordinate_hom (n := n) y) := by
  intro v
  refine ⟨exists_fraction_of_adjoin_eq (-y) v, ?_⟩
  funext ⟨β, b⟩
  cases b
  · show exists_fraction_of_adjoin_eq y (exists_fraction_of_adjoin_eq (-y) v) (β, false) = v (β, false)
    simp only [exists_fraction_of_adjoin_eq, Pi.neg_apply, smul_eq_mul]
    ring
  · rfl

end Frames

section Weights
variable {n : ℕ}

theorem generator_index_eq_six_iff_none {β : FilteredNilpotentGenerators n} : β.matrix_evaluations_eq_on_domain = 6 ↔ β = none := by
  rcases β with _ | ⟨a, j⟩
  · simp [FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain]
  · have : a.castSucc ≠ (6 : Fin 7) := by fin_cases a <;> decide
    simp [FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain, this]

theorem generator_depth_lt (hn : 0 < n) (β : FilteredNilpotentGenerators n) : β.mul_mem_of_compatible_extension < n := by
  rcases β with _ | ⟨a, j⟩
  · simpa [FilteredNilpotentGenerators.mul_mem_of_compatible_extension] using hn
  · simp [FilteredNilpotentGenerators.mul_mem_of_compatible_extension]

def valuation_pow_degree_le_of_total_degree_le (hn : 0 < n) (β : FilteredNilpotentGenerators n) : Fin n := ⟨β.mul_mem_of_compatible_extension, generator_depth_lt hn β⟩

def exists_independent_subfamily_span_eq (s t : FilteredNilpotentGenerators n → ℝ≥0) (α : NormalizedWeightCoordinates n) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem weight_eq_coordinate_expression (hn : 0 < n) (s t : FilteredNilpotentGenerators n → ℝ≥0) :
    wt s t = indexed_coordinate_pair_weight (fun α => valuation_pow_degree_le_of_total_degree_le hn α.1) (exists_independent_subfamily_span_eq s t) := by
  funext ⟨⟨β, b⟩, j⟩
  simp [wt, indexed_coordinate_pair_weight, exists_character_of_lie_compatibility, valuation_pow_degree_le_of_total_degree_le, exists_independent_subfamily_span_eq, Fin.ext_iff]

theorem generator_weight_estimate (hn : 0 < n) (s t : FilteredNilpotentGenerators n → ℝ≥0) (β : FilteredNilpotentGenerators n) (j : Fin n) :
    wt s t ((β, false), j) = exists_character_of_lie_compatibility (valuation_pow_degree_le_of_total_degree_le hn β) (s β) j := by
  simp [wt, exists_character_of_lie_compatibility, valuation_pow_degree_le_of_total_degree_le, Fin.ext_iff]

theorem generator_character_apply (hn : 0 < n) (s t : FilteredNilpotentGenerators n → ℝ≥0) (β : FilteredNilpotentGenerators n) (j : Fin n) :
    wt s t ((β, true), j) = exists_character_of_lie_compatibility (valuation_pow_degree_le_of_total_degree_le hn β) (t β) j := by
  simp [wt, exists_character_of_lie_compatibility, valuation_pow_degree_le_of_total_degree_le, Fin.ext_iff]

theorem ad_bracket_eigenvalue_add (s s' t t' : FilteredNilpotentGenerators n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem weight_smul_of_ne_zero (ξ : ℝ≥0) (s t : FilteredNilpotentGenerators n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem weight_eq_zero_iff_1 (hn : 0 < n) {s t : FilteredNilpotentGenerators n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    refine ⟨funext fun β => ?_, funext fun β => ?_⟩
    · simpa [generator_weight_estimate hn, exists_character_of_lie_compatibility] using congrFun h ((β, false), valuation_pow_degree_le_of_total_degree_le hn β)
    · simpa [generator_character_apply hn, exists_character_of_lie_compatibility] using congrFun h ((β, true), valuation_pow_degree_le_of_total_degree_le hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

theorem character_sum_conditional_formula (hn : 0 < n) {s : FilteredNilpotentGenerators n → ℝ≥0} (hs : ∀ β, s β = if FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then exists_character_of_lie_compatibility (valuation_pow_degree_le_of_total_degree_le hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · rw [generator_weight_estimate hn, hs β]
    rcases β with _ | ⟨a, k⟩
    · simp [FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain]
    · have : a.castSucc ≠ (6 : Fin 7) := by fin_cases a <;> decide
      simp [FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain, this, exists_character_of_lie_compatibility]
  · simp [wt]

end Weights

theorem eq_zero_of_invariant_kernel {R : UltrafilterScale} (W : EquivariantCone R) {σ : Type} [Fintype σ] {Z : σ → prime_residue_family}
    (h : EquivariantCone.Inv_100 R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq Z h.1 h.2
  have hs := c.dist_comb_sq_eq_gram_sum a 0
  rw [hc, e, ← hc, c.valuation_witness_zero, dist_self, residue_quadratic_form_bound] at hs
  simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero] at hs
  have nn : ∀ α (j j' : Fin R.n), 0 ≤ (a (α, j) : ℝ) * a (α, j') * ((min (j : ℕ) j' + 1) * W.κ) :=
    fun _ _ _ => by have := W.quadratic_bound; positivity
  have hS : ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (a (α, j) : ℝ) * a (α, j') * ((min (j : ℕ) j' + 1) * W.κ) = 0 := by simpa using hs.symm
  funext ⟨α, j⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun α _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun j' _ => nn α j j').1 hS α (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun j' _ =>
    nn α j j').1 h1 j (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => nn α j j').1 h2 j (Finset.mem_univ _)
  have hp : (0 : ℝ) < (min (j : ℕ) j + 1) * W.κ := by have := W.quadratic_bound; positivity
  have : (a (α, j) : ℝ) = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact mul_self_eq_zero.1 h
    · exact absurd h hp.ne'
  simpa using this

variable {R : UltrafilterScale}

theorem tendsto_scale_div_index_zero : Tendsto (fun i => R.ultrafilter_scale_value i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    (number_field_zeta_condition.UltrafilterScale.index_tendsto_at_top (R := R))
  refine h.congr fun i => ?_
  simp [Function.comp, UltrafilterScale.ultrafilter_scale_value]

theorem tendsto_mul_div_self (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(number_field_zeta_condition.UltrafilterScale.index_tendsto_at_top (R := R)).eventually_gt_atTop 0] with i hi
  rw [mul_div_assoc, div_self hi.ne', mul_one]

theorem ultrafilter_scale_vanishing : R.max_valuation_eq_pow_mul_max_valuation R.ultrafilter_scale_value ∧ R.hom_100 R.ultrafilter_scale_value = 0 := by
  exact number_field_zeta_condition.UltrafilterScale.valuation_and_vanishing_of_limit (Eventually.of_forall fun _ => le_rfl) (by norm_num)
    tendsto_scale_div_index_zero

theorem scaled_coordinates_and_bound {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.max_valuation_eq_pow_mul_max_valuation (fun i => t * R.J i) ∧ R.hom_100 (fun i => t * R.J i) = t := by
  refine number_field_zeta_condition.UltrafilterScale.valuation_and_vanishing_of_limit ?_ h2 (tendsto_mul_div_self t)
  filter_upwards [(tendsto_scale_div_index_zero (R := R)).eventually (gt_mem_nhds h0),
    (number_field_zeta_condition.UltrafilterScale.index_tendsto_at_top (R := R)).eventually_gt_atTop 0] with i h1 blo_104
  rw [div_lt_iff₀ blo_104] at h1
  exact h1.le

theorem tendsto_log_height {u : prime_measure_index_1} (h : R.finite_family_count_condition u) :
    Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.hom_100 fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  obtain ⟨C, hC⟩ := h
  refine number_field_zeta_condition.UltrafilterScale.tendsto_ultrafilter_of_bounded (C := |C|) ?_
  filter_upwards [hC, (number_field_zeta_condition.UltrafilterScale.index_tendsto_at_top (R := R)).eventually_gt_atTop 0] with i hi blo_104
  have hlo_200 : 0 ≤ Real.log (max 1 |(u i : ℝ)|) := Real.log_nonneg (le_max_left _ _)
  have hl : Real.log (max 1 |(u i : ℝ)|) ≤ |C| * R.J i := by
    rcases le_total 1 |(u i : ℝ)| with h1 | h1
    · rw [max_eq_right h1]
      calc Real.log |(u i : ℝ)| ≤ C * R.J i := by
            rw [Real.log_le_iff_le_exp (by linarith)]; exact hi
        _ ≤ |C| * R.J i := mul_le_mul_of_nonneg_right (le_abs_self C) blo_104.le
    · rw [max_eq_left h1, Real.log_one]; positivity
  rw [abs_div, abs_of_nonneg hlo_200, abs_of_pos blo_104, div_le_iff₀ blo_104]
  exact hl

theorem tendsto_log_int_div_scale (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (number_field_zeta_condition.UltrafilterScale.index_tendsto_at_top (R := R))

theorem eventually_weighted_exp_le {u : prime_measure_index_1} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r))
    (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.ultrafilter_scale_value i) ≤ Real.exp (t * R.J i) := by
  have hA := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (number_field_zeta_condition.UltrafilterScale.index_tendsto_at_top (R := R))
  have h2 : Tendsto (fun i => (Real.log (R.J i) + R.ultrafilter_scale_value i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have := hA.add (tendsto_scale_div_index_zero (R := R))
    rw [add_zero] at this
    refine this.congr fun i => ?_
    simp [Function.comp, add_div]
  have h1 := h.eventually (gt_mem_nhds (show r < r + (t - r) / 2 by linarith))
  have h3 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < (t - r) / 2 by linarith))
  filter_upwards [h1, h3, (number_field_zeta_condition.UltrafilterScale.index_tendsto_at_top (R := R)).eventually_gt_atTop 0] with i h1 h3 blo_104
  rw [div_lt_iff₀ blo_104] at h1 h3
  have hm : 0 < max 1 |(u i : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc R.J i * |(u i : ℝ)| * Real.exp (R.ultrafilter_scale_value i)
      ≤ R.J i * max 1 |(u i : ℝ)| * Real.exp (R.ultrafilter_scale_value i) := by gcongr; exact le_max_right _ _
    _ = Real.exp (Real.log (R.J i) + Real.log (max 1 |(u i : ℝ)|) + R.ultrafilter_scale_value i) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log blo_104, Real.exp_log hm]
    _ ≤ Real.exp (t * R.J i) := Real.exp_le_exp.2 (by linarith)

theorem projective_condition_int_smul {X : prime_residue_family} (h : R.locus_weight_bound X R.ultrafilter_scale_value) (c : ℤ) : R.projective_point_field_condition ((c : prime_measure_index_1) • X) := by
  intro ε hε
  refine FiniteMeasures.filtered_lift_smul h.rank_preserving_evaluation_bound _ ?_
  filter_upwards [eventually_weighted_exp_le (u := fun _ => c) (tendsto_log_int_div_scale c) hε,
    (number_field_zeta_condition.UltrafilterScale.index_tendsto_at_top (R := R)).eventually_ge_atTop 1] with i hi blo_104
  have e : |((c : prime_measure_index_1) i : ℝ)| = |(c : ℝ)| := by simp
  rw [e]
  calc |(c : ℝ)| * Real.exp (R.ultrafilter_scale_value i) ≤ R.J i * |(c : ℝ)| * Real.exp (R.ultrafilter_scale_value i) := by
        rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) blo_104
    _ ≤ _ := hi

theorem joint_law_smul_1 {σ : Type} [Fintype σ] {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z)
    {α γ : σ} (eva_108 : γ ≠ α)
    (u : prime_measure_index_1) : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((IntegralFieldRealization.map (Z α i)).prod (IntegralFieldRealization.map ((u • Z γ) i))) := by
  classical
  obtain ⟨hl, -, hn⟩ := h
  refine (hn.expansion_const_mul 3).mono (fun i => measure_weight_nonneg_1 _ _) fun i => ?_
  have hg : Measurable fun ω α => Z α i ω := measurable_of_locally_constant_coords fun α => hl α i
  set P := IntegralFieldRealization.map fun ω α => Z α i ω
  set Q := Measure.pi fun α => exists_threshold_for_log_bound (z α i)
  let f : (σ → ℤ) → ℤ × ℤ := fun v => (v α, u i * v γ)
  let fa : (σ → ℤ) → ℤ := fun v => v α
  let trace_mul_nilpotent_eq_zero : (σ → ℤ) → ℤ := fun v => u i * v γ
  have matrix_coordinate_polynomial_of_nondegenerate : Measurable f := Measurable.of_discrete
  have h_measurable_36 : Measurable fa := Measurable.of_discrete
  have h_measurable_12 : Measurable trace_mul_nilpotent_eq_zero := Measurable.of_discrete
  have e1 : IntegralFieldRealization.map (fun ω => (Z α i ω, (u • Z γ) i ω)) = P.map f := by
    rw [Measure.map_map matrix_coordinate_polynomial_of_nondegenerate hg]; rfl
  have e2 : IntegralFieldRealization.map (Z α i) = P.map fa := by rw [Measure.map_map h_measurable_36 hg]; rfl
  have spe_100 : IntegralFieldRealization.map ((u • Z γ) i) = P.map trace_mul_nilpotent_eq_zero := by rw [Measure.map_map h_measurable_12 hg]; rfl
  have mm : Measurable fun x : ℤ => u i * x := Measurable.of_discrete
  have finite_prime_condition_of_max_valuation_diff : Q.map f = (Q.map fa).prod (Q.map trace_mul_nilpotent_eq_zero) := by
    have hf : f = Prod.map id (fun x : ℤ => u i * x) ∘ fun v => (v α, v γ) := rfl
    have hc : trace_mul_nilpotent_eq_zero = (fun x : ℤ => u i * x) ∘ Function.eval γ := rfl
    rw [hf, ← Measure.map_map (measurable_id.prodMap mm) Measurable.of_discrete,
      number_field_zeta_condition.FiniteMeasureSpaces.map_pair_eq_prod_of_ne _ eva_108.symm, ← Measure.map_prod_map _ _ measurable_id mm, hc,
      ← Measure.map_map mm (measurable_pi_apply γ)]
    simp [Q, fa, Measure.pi_map_eval]
  rw [e1, e2, spe_100]
  have t1 : valuation_bound_weighted_family (P.map f) (Q.map f) ≤ valuation_bound_weighted_family P Q := weight_distance_map_le P Q f
  have t2 : valuation_bound_weighted_family (Q.map fa) (P.map fa) ≤ valuation_bound_weighted_family Q P := weight_distance_map_le Q P fa
  have matrix_submodule_bound_combined : valuation_bound_weighted_family (Q.map trace_mul_nilpotent_eq_zero) (P.map trace_mul_nilpotent_eq_zero) ≤ valuation_bound_weighted_family Q P := weight_distance_map_le Q P trace_mul_nilpotent_eq_zero
  have integral_base_of_positive_level := measure_distance_prod_le (Q.map fa) (P.map fa) (Q.map trace_mul_nilpotent_eq_zero) (P.map trace_mul_nilpotent_eq_zero)
  have valuation_of_lie_reduction_1 := valuation_bound_triangle (P.map f) (Q.map f) ((P.map fa).prod (P.map trace_mul_nilpotent_eq_zero))
  rw [finite_prime_condition_of_max_valuation_diff] at t1 valuation_of_lie_reduction_1
  rw [measure_pair_bound_comm Q P] at t2 matrix_submodule_bound_combined
  linarith

end Ari_102.Pri_101.FiniteSetMeasure_6
