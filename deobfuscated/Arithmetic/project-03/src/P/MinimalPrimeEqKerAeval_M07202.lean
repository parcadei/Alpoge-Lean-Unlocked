module

public import P.CompareLocalMeasureProfiles_M60476
public import P.ExistsResidueSpecialization_M57832
import P.ValuationPowDegreeLeOfTotalDegreeLe_M16581

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

noncomputable section

namespace Ari_102.Pri_101
open number_field_zeta_condition FiniteSetMeasure_6

def prod_pow_le_of_coordinate_bounds (R : UltrafilterScale) (τ : Fin 7 → ℝ≥0) : NormalizedWeightCoordinates R.n → ℕ → ℝ
  | (β, false) => fun i => τ β.matrix_evaluations_eq_on_domain * R.J i
  | (_, true) => R.ultrafilter_scale_value

variable {R : UltrafilterScale} {τ : Fin 7 → ℝ≥0} {Z : NormalizedWeightCoordinates R.n → prime_residue_family} {y : WittCoordinateLift prime_measure_index_1}

private theorem normalized_action_zero_bound (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : NormalizedWeightCoordinates R.n) :
    R.max_valuation_eq_pow_mul_max_valuation (prod_pow_le_of_coordinate_bounds R τ α) ∧ R.hom_100 (prod_pow_le_of_coordinate_bounds R τ α) = exists_independent_subfamily_span_eq (fun β => τ β.matrix_evaluations_eq_on_domain) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [scaled_coordinates_and_bound (hτ β.matrix_evaluations_eq_on_domain).1 (hτ β.matrix_evaluations_eq_on_domain).2, ultrafilter_scale_vanishing]

theorem exists_generating_lie_word_extension (R : UltrafilterScale) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z, R.prime_residue_bounds Z (prod_pow_le_of_coordinate_bounds R τ) := by
  obtain ⟨Z, int_109, -⟩ := UltrafilterScale.exists_residue_family_realization (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (normalized_action_zero_bound hτ α).1
  exact ⟨Z, int_109⟩

theorem small_range_integer_lift (hτ : ∀ l, 0 < τ l) (y : WittCoordinateLift ℤ) : SmallRangeSequence R τ fun l => (y l : prime_measure_index_1) := by
  refine fun l => ⟨UltrafilterScale.finite_family_count_const _, ?_⟩
  exact (UltrafilterScale.padic_limit_eq_of_congruent (tendsto_log_int_div_scale (y l))).trans_lt (hτ l)

theorem bounded_adjoint_lattice_zero (hτ : ∀ l, 0 < τ l) : SmallRangeSequence R τ 0 := small_range_integer_lift hτ 0

private theorem bounded_lattice_estimate (hy : SmallRangeSequence R τ y) {V : NormalizedWeightCoordinates R.n → prime_residue_family} (h : R.prime_residue_bounds V (prod_pow_le_of_coordinate_bounds R τ)) (β : FilteredNilpotentGenerators R.n) :
    R.prime_residue_bounds (FiniteMeasures.finite_polynomial_system_estimate (β, false) (β, true) (y β.matrix_evaluations_eq_on_domain) V) (prod_pow_le_of_coordinate_bounds R τ) :=
  FiniteMeasures.prime_residue_bounds_update h (by simp) (eventually_weighted_exp_le (tendsto_log_height (hy β.matrix_evaluations_eq_on_domain).1) (hy β.matrix_evaluations_eq_on_domain).2)

theorem preserved_by_adjoint_translation (h : R.prime_residue_bounds Z (prod_pow_le_of_coordinate_bounds R τ)) (hy : SmallRangeSequence R τ y) : R.prime_residue_bounds (exists_fraction_of_adjoin_eq y Z) (prod_pow_le_of_coordinate_bounds R τ) :=
  fraction_property_of_adjoin (P := fun V => R.prime_residue_bounds V (prod_pow_le_of_coordinate_bounds R τ)) h fun _ β hV => bounded_lattice_estimate hy hV β

theorem residue_condition_map {E} (h : R.prime_power_residue_family_condition Z E) : R.prime_power_residue_family_condition (exists_fraction_of_adjoin_eq y Z) fun p => exists_fraction_of_adjoin_eq (exists_residue_specialization p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := FinitePrimeMeasures.prime_scale_of_eventually_surjective h (Z' := exists_fraction_of_adjoin_eq y Z) (fun p => witt_coordinate_hom (exists_residue_specialization p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => witt_coordinate_hom_surjective _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [witt_coordinate_hom, exists_fraction_of_adjoin_eq, exists_residue_specialization]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl

variable {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c)

def minimal_prime_eq_ker_aeval (Z : NormalizedWeightCoordinates R.n → prime_residue_family) (y : WittCoordinateLift prime_measure_index_1) (s t : FilteredNilpotentGenerators R.n → ℝ≥0) : W.X := W.K (exists_fraction_of_adjoin_eq y Z) (wt s t)

def quotient_curve_label (τ : Fin 7 → ℝ≥0) (Z : NormalizedWeightCoordinates R.n → prime_residue_family) (y : WittCoordinateLift prime_measure_index_1) : W.X := minimal_prime_eq_ker_aeval W Z y (fun β => τ β.matrix_evaluations_eq_on_domain) 0

variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.prime_residue_bounds Z (prod_pow_le_of_coordinate_bounds R τ)) (hy : SmallRangeSequence R τ y)
include hn hτ h

section
include hy

theorem weighted_pair_add (s s' t t' : FilteredNilpotentGenerators R.n → ℝ≥0) : minimal_prime_eq_ker_aeval W Z y (s + s') (t + t') = minimal_prime_eq_ker_aeval W Z y s t ⊞ minimal_prime_eq_ker_aeval W Z y s' t' := by
  rw [minimal_prime_eq_ker_aeval, ad_bracket_eigenvalue_add, W.toEquivariantCone.kernel_add_eq_convolution (.invariant_siegel_family_of_specialization (preserved_by_adjoint_translation h hy)), minimal_prime_eq_ker_aeval, minimal_prime_eq_ker_aeval]

theorem weighted_pair_smul (ξ : ℝ≥0) (s t : FilteredNilpotentGenerators R.n → ℝ≥0) : minimal_prime_eq_ker_aeval W Z y (ξ • s) (ξ • t) = ξ • minimal_prime_eq_ker_aeval W Z y s t := by
  rw [minimal_prime_eq_ker_aeval, weight_smul_of_ne_zero, W.toEquivariantCone.kernel_smul (.invariant_siegel_family_of_specialization (preserved_by_adjoint_translation h hy)), minimal_prime_eq_ker_aeval]

theorem eq_zero_iff_both_zero {s t : FilteredNilpotentGenerators R.n → ℝ≥0} : minimal_prime_eq_ker_aeval W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← weight_eq_zero_iff_1 hn]
  refine ⟨eq_zero_of_invariant_kernel W.toEquivariantCone (.invariant_siegel_family_of_specialization (preserved_by_adjoint_translation h hy)), fun e => ?_⟩
  rw [minimal_prime_eq_ker_aeval, e, W.toEquivariantCone.kernel_zero (.invariant_siegel_family_of_specialization (preserved_by_adjoint_translation h hy))]

theorem weighted_pair_eq_zero_weight_of_le {s t : FilteredNilpotentGenerators R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.matrix_evaluations_eq_on_domain = 0) : minimal_prime_eq_ker_aeval W Z y s t = minimal_prime_eq_ker_aeval W Z 0 s t := by
  rw [minimal_prime_eq_ker_aeval, minimal_prime_eq_ker_aeval, translate_zero_1]
  refine (fraction_property_of_adjoin (P := fun V => R.prime_residue_bounds V (prod_pow_le_of_coordinate_bounds R τ) ∧ W.K V (wt s t) = W.K Z (wt s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨bounded_lattice_estimate hy hV β, ?_⟩).2
  rw [← e, FiniteMeasures.finite_polynomial_system_estimate]
  rcases hst β with le | zero
  · have size := (bounded_lattice_estimate hy hV β).specialization_add_smul (β, false)
    rw [FiniteMeasures.finite_polynomial_system_estimate, Function.update_self] at size
    have := W.distinct_residue_family_estimate V (β, false) (β, true) 1 (y β.matrix_evaluations_eq_on_domain) (wt s t) (by simp) (EquivariantCone.Inv_100.invariant_siegel_family_of_specialization hV).1 hV.residue_family_of_bounds
      (UltrafilterScale.finite_family_count_const 1) (hy β.matrix_evaluations_eq_on_domain).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [generator_weight_estimate hn, generator_character_apply hn] using character_weight_mono _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]

theorem degree_weighted_pair_eq_pairing (s t : FilteredNilpotentGenerators R.n → ℝ≥0) : W.D (minimal_prime_eq_ker_aeval W Z y s t) = matrix_family_bilinear_form (minimal_prime_eq_ker_aeval W Z y s t) (quotient_curve_label W τ Z y) := by
  rw [quotient_curve_label, minimal_prime_eq_ker_aeval, minimal_prime_eq_ker_aeval, weight_eq_coordinate_expression hn (fun β => τ β.matrix_evaluations_eq_on_domain) 0]
  refine W.degree_kernel_eq_of_support hn (preserved_by_adjoint_translation h hy) _ (fun α => (normalized_action_zero_bound hτ α).2.symm) fun α j hj => .inl ?_
  rw [weight_eq_coordinate_expression hn]
  exact ite_eq_right hj.ne'

theorem pairing_left_right_eq_zero (s t : FilteredNilpotentGenerators R.n → ℝ≥0) : matrix_family_bilinear_form (minimal_prime_eq_ker_aeval W Z y s 0) (minimal_prime_eq_ker_aeval W Z y 0 t) = 0 := by
  rw [minimal_prime_eq_ker_aeval, minimal_prime_eq_ker_aeval, W.toEquivariantCone.bilinear_form_eq_sum_min (.invariant_siegel_family_of_specialization (preserved_by_adjoint_translation h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]

theorem top_of_depth_eq_one {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (hd : 𝔭.depth R = 1) : W.toEquivariantCone.Top 𝔭 (quotient_curve_label W τ Z y) := by
  let e : FilteredNilpotentGenerators R.n ↪ NormalizedWeightCoordinates R.n := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have pro_100 := EquivariantCone.Inv_100.invariant_siegel_family_of_specialization (preserved_by_adjoint_translation h hy)
  have off : ∀ p, p.1 ∉ Set.range e → wt (fun β => τ β.matrix_evaluations_eq_on_domain) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [quotient_curve_label, minimal_prime_eq_ker_aeval, W.restrict_weights_to_embedding _ e _ pro_100.1 pro_100.2 off, weight_eq_coordinate_expression hn]
  exact W.coordinate_weight_top hn h_prime_4 hd ((preserved_by_adjoint_translation h hy).comp e) (valuation_pow_degree_le_of_total_degree_le hn) (t := fun β => τ β.matrix_evaluations_eq_on_domain)
    fun β => ⟨(hτ β.matrix_evaluations_eq_on_domain).1, (normalized_action_zero_bound hτ (β, false)).2.symm⟩

omit hτ in
theorem orthogonality_of_depth_pos {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (hd : 0 < 𝔭.depth R) (s s' t t' : FilteredNilpotentGenerators R.n → ℝ≥0) :
    W.toEquivariantCone.InvariantOrthogonalityConditions 𝔭 (minimal_prime_eq_ker_aeval W Z y s t) (minimal_prime_eq_ker_aeval W Z y s' t') :=
  W.toEquivariantCone.kernel_invariant_orthogonality h_prime_4 (.invariant_siegel_family_of_specialization (preserved_by_adjoint_translation h hy))
    (W.valuation_sequence_of_positive_depth hn h_prime_4 hd _ _ (preserved_by_adjoint_translation h hy) fun _ => trivial) _ _

theorem indicator_weight_of_depth_bound {u : ℕ → ℕ} (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hd : 0 < (PadicComplexValuation.fin u).depth R)
    (h2 : 2 * (PadicComplexValuation.fin u).depth R < τ 6) (e : y 6 = algebraic_relation_of_cofinite_specializations u) {s : FilteredNilpotentGenerators R.n → ℝ≥0}
    (hs : ∀ β, s β = if FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = 6 then 1 else 0) :
    W.ν (.fin u) (minimal_prime_eq_ker_aeval W Z y s 0) = W.ν (.fin u) (minimal_prime_eq_ker_aeval W Z 0 s 0) := by
  have small : R.projective_point_field_condition (Z (none, true)) := by simpa using projective_condition_int_smul (h.specialization_add_smul (none, true)) 1
  have indep := joint_law_smul_1 h (α := (none, false)) (γ := (none, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.valuation_depth_bound hu hd (o := valuation_pow_degree_le_of_total_degree_le hn none) rfl (h.specialization_add_smul (none, false))
    (h2.trans_eq (normalized_action_zero_bound hτ (none, false)).2.symm) (h.1 (none, true)) indep small
  rw [minimal_prime_eq_ker_aeval, minimal_prime_eq_ker_aeval, translate_zero_1, character_sum_conditional_formula hn hs, W.toEquivariantCone.kernel_single_coordinate (.invariant_siegel_family_of_specialization (preserved_by_adjoint_translation h hy)),
    W.toEquivariantCone.kernel_single_coordinate (.invariant_siegel_family_of_specialization h)]
  rw [← e] at this
  exact this

end

theorem quotient_curve_weight_eq_zero_label (hs : W.toEquivariantCone.RationalUltrascale) {u : ℕ → ℕ} (hu : (PadicComplexValuation.inf u).AffineRelationSystem R) (hd : (PadicComplexValuation.inf u).depth R = 1)
    (y : WittCoordinateLift ℤ) : W.ν (.inf u) (quotient_curve_label W τ Z fun l => (y l : prime_measure_index_1)) = W.ν (.inf u) (quotient_curve_label W τ Z 0) := by
  have hy := small_range_integer_lift (R := R) (fun l => (hτ l).1) y
  rw [quotient_curve_label, quotient_curve_label, minimal_prime_eq_ker_aeval, minimal_prime_eq_ker_aeval, translate_zero_1]
  set w := wt (fun β : FilteredNilpotentGenerators R.n => τ β.matrix_evaluations_eq_on_domain) 0 with hw
  refine (fraction_property_of_adjoin (P := fun V => R.prime_residue_bounds V (prod_pow_le_of_coordinate_bounds R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨bounded_lattice_estimate hy hV β, ?_⟩).2
  have one := W.residue_estimate_of_depth_one hn hs hu hd (valuation_pow_degree_le_of_total_degree_le hn β) (hV.specialization_add_smul (β, false)) (hτ β.matrix_evaluations_eq_on_domain).1
    (normalized_action_zero_bound hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y β.matrix_evaluations_eq_on_domain * ·))
    (joint_law_smul_1 hV (γ := (β, true)) (by simp) (y β.matrix_evaluations_eq_on_domain)) (projective_condition_int_smul (hV.specialization_add_smul (β, true)) _)
  have all := W.toEquivariantCone.prime_residue_bound_update hu (W.valuation_sequence_of_positive_depth hn hu (hd ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (bounded_lattice_estimate hy hV β) w (generator_weight_estimate hn _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, FiniteMeasures.finite_polynomial_system_estimate]
  simpa using all

end Ari_102.Pri_101
