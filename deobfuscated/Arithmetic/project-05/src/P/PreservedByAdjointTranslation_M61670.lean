import P.AdBracketEigenvalueAdd_M17587
import P.MinimalPrimeEqKerAeval_M07202

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.G
open Ari_102 Ari_102.number_field_zeta_condition
open Ari_102.Pri_101.FiniteSetMeasure_6 (tendsto_log_height tendsto_log_int_div_scale eventually_weighted_exp_le ultrafilter_scale_vanishing scaled_coordinates_and_bound
  joint_law_smul_1 projective_condition_int_smul)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def scaled_index_value (R : UltrafilterScale) (τ : ι → ℝ≥0) : NormalizedWeightCoordinates dep → ℕ → ℝ
  | (β, false) => fun i => τ (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * R.J i
  | (_, true) => R.ultrafilter_scale_value

variable {dep} {R : UltrafilterScale} {τ : ι → ℝ≥0} {Z : NormalizedWeightCoordinates dep → prime_residue_family} {y : ι → prime_measure_index_1}

theorem normalized_action_zero_bound (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : NormalizedWeightCoordinates dep) :
    R.max_valuation_eq_pow_mul_max_valuation (scaled_index_value dep R τ α) ∧ R.hom_100 (scaled_index_value dep R τ α) = interpolated_weight (fun β => τ (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [scaled_coordinates_and_bound (hτ (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).1 (hτ (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).2, ultrafilter_scale_vanishing]

variable (dep) in
theorem exists_generating_lie_word_extension (R : UltrafilterScale) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z : NormalizedWeightCoordinates dep → prime_residue_family, R.prime_residue_bounds Z (scaled_index_value dep R τ) := by
  obtain ⟨Z, int_109, -⟩ := UltrafilterScale.exists_residue_family_realization (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (normalized_action_zero_bound (dep := dep) (R := R) hτ α).1
  exact ⟨Z, int_109⟩

theorem small_range_integer_lift (hτ : ∀ l, 0 < τ l) (y : ι → ℤ) : BoundedAdjointLattice R τ fun l => (y l : prime_measure_index_1) := by
  refine fun l => ⟨UltrafilterScale.finite_family_count_const _, ?_⟩
  exact (UltrafilterScale.padic_limit_eq_of_congruent (tendsto_log_int_div_scale (y l))).trans_lt (NNReal.coe_pos.2 (hτ l))

theorem bounded_adjoint_lattice_zero (hτ : ∀ l, 0 < τ l) : BoundedAdjointLattice R τ (0 : ι → prime_measure_index_1) := small_range_integer_lift hτ 0

theorem bounded_adjoint_of_log_condition (hτ : ∀ l, 0 < τ l) {x : ι → prime_measure_index_1} (h : ultrafilter_scale_condition R x) : BoundedAdjointLattice R τ x :=
  fun l => ⟨(h l).1, (h l).2.trans_lt (NNReal.coe_pos.2 (hτ l))⟩

theorem projective_condition_int_constant (y : ι → ℤ) : ultrafilter_scale_condition R fun l => (y l : prime_measure_index_1) :=
  fun l => ⟨UltrafilterScale.finite_family_count_const _, UltrafilterScale.padic_limit_eq_of_congruent (tendsto_log_int_div_scale (y l))⟩

theorem bounded_lattice_estimate (hy : BoundedAdjointLattice R τ y) {V : NormalizedWeightCoordinates dep → prime_residue_family} (h : R.prime_residue_bounds V (scaled_index_value dep R τ)) (β : FilteredNilpotentGenerators dep) :
    R.prime_residue_bounds (FiniteMeasures.finite_polynomial_system_estimate (β, false) (β, true) (y (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) V) (scaled_index_value dep R τ) :=
  FiniteMeasures.prime_residue_bounds_update h (by simp) (eventually_weighted_exp_le (tendsto_log_height (hy (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).1) (hy (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).2)

theorem preserved_by_adjoint_translation (h : R.prime_residue_bounds Z (scaled_index_value dep R τ)) (hy : BoundedAdjointLattice R τ y) : R.prime_residue_bounds (exists_fraction_of_adjoin_eq dep y Z) (scaled_index_value dep R τ) :=
  fraction_property_of_adjoin (P := fun V => R.prime_residue_bounds V (scaled_index_value dep R τ)) h fun _ β hV => bounded_lattice_estimate hy hV β

theorem residue_condition_map {E} (h : R.prime_power_residue_family_condition Z E) :
    R.prime_power_residue_family_condition (exists_fraction_of_adjoin_eq dep y Z) fun p => exists_fraction_of_adjoin_eq dep (residue_coordinates_1 p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := FinitePrimeMeasures.prime_scale_of_eventually_surjective h (Z' := exists_fraction_of_adjoin_eq dep y Z) (fun p => coordinate_translation (residue_coordinates_1 p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => witt_coordinate_hom_surjective _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [coordinate_translation, exists_fraction_of_adjoin_eq, residue_coordinates_1]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl

variable {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c)

variable (dep) in
def witt_coordinate_lift_of_vector_1 (Z : NormalizedWeightCoordinates dep → prime_residue_family) (y : ι → prime_measure_index_1) (s t : FilteredNilpotentGenerators dep → ℝ≥0) : W.X := W.K (exists_fraction_of_adjoin_eq dep y Z) (wt dep s t)

variable (dep) in
def weighted_residue_point (τ : ι → ℝ≥0) (Z : NormalizedWeightCoordinates dep → prime_residue_family) (y : ι → prime_measure_index_1) : W.X := witt_coordinate_lift_of_vector_1 dep W Z y (fun β => τ (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) 0

variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.prime_residue_bounds Z (scaled_index_value dep R τ))
  (hy : BoundedAdjointLattice R τ y)
include hn hd hτ h

section
include hy

theorem weighted_pair_add (s s' t t' : FilteredNilpotentGenerators dep → ℝ≥0) :
    witt_coordinate_lift_of_vector_1 dep W Z y (s + s') (t + t') = witt_coordinate_lift_of_vector_1 dep W Z y s t ⊞ witt_coordinate_lift_of_vector_1 dep W Z y s' t' := by
  rw [witt_coordinate_lift_of_vector_1, ad_bracket_eigenvalue_add, W.toEquivariantCone.kernel_add_eq_convolution (.invariant_siegel_family_of_specialization (preserved_by_adjoint_translation h hy)), witt_coordinate_lift_of_vector_1, witt_coordinate_lift_of_vector_1]

theorem weighted_pair_smul (ξ : ℝ≥0) (s t : FilteredNilpotentGenerators dep → ℝ≥0) : witt_coordinate_lift_of_vector_1 dep W Z y (ξ • s) (ξ • t) = ξ • witt_coordinate_lift_of_vector_1 dep W Z y s t := by
  rw [witt_coordinate_lift_of_vector_1, weight_smul_of_ne_zero, W.toEquivariantCone.kernel_smul (.invariant_siegel_family_of_specialization (preserved_by_adjoint_translation h hy)), witt_coordinate_lift_of_vector_1]

theorem eq_zero_iff_both_zero {s t : FilteredNilpotentGenerators dep → ℝ≥0} : witt_coordinate_lift_of_vector_1 dep W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← weight_eq_zero_iff_1 hd]
  refine ⟨Pri_101.FiniteSetMeasure_6.eq_zero_of_invariant_kernel W.toEquivariantCone (.invariant_siegel_family_of_specialization (preserved_by_adjoint_translation h hy)), fun e => ?_⟩
  rw [witt_coordinate_lift_of_vector_1, e, W.toEquivariantCone.kernel_zero (.invariant_siegel_family_of_specialization (preserved_by_adjoint_translation h hy))]

theorem weighted_pair_eq_zero_weight_of_le {s t : FilteredNilpotentGenerators dep → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = 0) :
    witt_coordinate_lift_of_vector_1 dep W Z y s t = witt_coordinate_lift_of_vector_1 dep W Z 0 s t := by
  rw [witt_coordinate_lift_of_vector_1, witt_coordinate_lift_of_vector_1, translate_zero_1]
  refine (fraction_property_of_adjoin (P := fun V => R.prime_residue_bounds V (scaled_index_value dep R τ) ∧ W.K V (wt dep s t) = W.K Z (wt dep s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨bounded_lattice_estimate hy hV β, ?_⟩).2
  rw [← e, FiniteMeasures.finite_polynomial_system_estimate]
  rcases hst β with le | zero
  · have size := (bounded_lattice_estimate hy hV β).specialization_add_smul (β, false)
    rw [FiniteMeasures.finite_polynomial_system_estimate, Function.update_self] at size
    have := W.distinct_residue_family_estimate V (β, false) (β, true) 1 (y (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) (wt dep s t) (by simp) (EquivariantCone.Inv_100.invariant_siegel_family_of_specialization hV).1
      hV.residue_family_of_bounds (UltrafilterScale.finite_family_count_const 1) (hy (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [generator_weight_estimate hd, generator_character_apply hd] using character_weight_mono _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]

theorem degree_weighted_pair_eq_pairing (s t : FilteredNilpotentGenerators dep → ℝ≥0) : W.D (witt_coordinate_lift_of_vector_1 dep W Z y s t) = matrix_family_bilinear_form (witt_coordinate_lift_of_vector_1 dep W Z y s t) (weighted_residue_point dep W τ Z y) := by
  rw [weighted_residue_point, witt_coordinate_lift_of_vector_1, witt_coordinate_lift_of_vector_1, weight_eq_coordinate_expression hd (fun β => τ (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) 0]
  refine W.degree_kernel_eq_of_support hn (preserved_by_adjoint_translation h hy) _ (fun α => (normalized_action_zero_bound hτ α).2.symm) fun α j hj => .inl ?_
  rw [weight_eq_coordinate_expression hd]
  exact ite_eq_right hj.ne'

theorem pairing_left_right_eq_zero (s t : FilteredNilpotentGenerators dep → ℝ≥0) : matrix_family_bilinear_form (witt_coordinate_lift_of_vector_1 dep W Z y s 0) (witt_coordinate_lift_of_vector_1 dep W Z y 0 t) = 0 := by
  rw [witt_coordinate_lift_of_vector_1, witt_coordinate_lift_of_vector_1, W.toEquivariantCone.bilinear_form_eq_sum_min (.invariant_siegel_family_of_specialization (preserved_by_adjoint_translation h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]

theorem top_of_depth_eq_one {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (factorial_smul_divided_power : 𝔭.depth R = 1) : W.toEquivariantCone.Top 𝔭 (weighted_residue_point dep W τ Z y) := by
  let e : FilteredNilpotentGenerators dep ↪ NormalizedWeightCoordinates dep := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have pro_100 := EquivariantCone.Inv_100.invariant_siegel_family_of_specialization (preserved_by_adjoint_translation h hy)
  have off : ∀ p : NormalizedWeightCoordinates dep × Fin R.n, p.1 ∉ Set.range e → wt dep (fun β => τ (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [weighted_residue_point, witt_coordinate_lift_of_vector_1, W.restrict_weights_to_embedding _ e _ pro_100.1 pro_100.2 off, weight_eq_coordinate_expression hd]
  exact W.coordinate_weight_top hn h_prime_4 factorial_smul_divided_power ((preserved_by_adjoint_translation h hy).comp e) (generator_index hd) (t := fun β => τ (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β))
    fun β => ⟨(hτ (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).1, (normalized_action_zero_bound hτ (β, false)).2.symm⟩

omit hτ in
theorem orthogonality_of_depth_pos {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (factorial_smul_divided_power : 0 < 𝔭.depth R) (s s' t t' : FilteredNilpotentGenerators dep → ℝ≥0) :
    W.toEquivariantCone.InvariantOrthogonalityConditions 𝔭 (witt_coordinate_lift_of_vector_1 dep W Z y s t) (witt_coordinate_lift_of_vector_1 dep W Z y s' t') :=
  W.toEquivariantCone.kernel_invariant_orthogonality h_prime_4 (.invariant_siegel_family_of_specialization (preserved_by_adjoint_translation h hy))
    (W.valuation_sequence_of_positive_depth hn h_prime_4 factorial_smul_divided_power _ _ (preserved_by_adjoint_translation h hy) fun _ => trivial) _ _

theorem indicator_weight_of_depth_bound {ϖ : ι} (h1 : dep ϖ = 1) {u : ℕ → ℕ} (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hdu : 0 < (PadicComplexValuation.fin u).depth R)
    (h2 : 2 * (PadicComplexValuation.fin u).depth R < τ ϖ) (e : y ϖ = algebraic_relation_of_cofinite_specializations u) {s : FilteredNilpotentGenerators dep → ℝ≥0}
    (hs : ∀ β, s β = if FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = ϖ then 1 else 0) :
    W.ν (.fin u) (witt_coordinate_lift_of_vector_1 dep W Z y s 0) = W.ν (.fin u) (witt_coordinate_lift_of_vector_1 dep W Z 0 s 0) := by
  have small : R.projective_point_field_condition (Z (generators_of_depth_one ϖ h1, true)) := by simpa using projective_condition_int_smul (h.specialization_add_smul (generators_of_depth_one ϖ h1, true)) 1
  have indep := joint_law_smul_1 h (α := (generators_of_depth_one ϖ h1, false)) (γ := (generators_of_depth_one ϖ h1, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.valuation_depth_bound hu hdu (o := generator_index hd (generators_of_depth_one ϖ h1)) rfl (h.specialization_add_smul (generators_of_depth_one ϖ h1, false))
    (h2.trans_eq (normalized_action_zero_bound hτ (generators_of_depth_one ϖ h1, false)).2.symm) (h.1 (generators_of_depth_one ϖ h1, true)) indep small
  rw [witt_coordinate_lift_of_vector_1, witt_coordinate_lift_of_vector_1, translate_zero_1, differential_height_of_entry_bound hd h1 hs, W.toEquivariantCone.kernel_single_coordinate (.invariant_siegel_family_of_specialization (preserved_by_adjoint_translation h hy)),
    W.toEquivariantCone.kernel_single_coordinate (.invariant_siegel_family_of_specialization h)]
  rw [← e] at this
  exact this

end

theorem residue_estimate_of_depth_one (hs : W.toEquivariantCone.RationalUltrascale) {u : ℕ → ℕ} (hu : (PadicComplexValuation.inf u).AffineRelationSystem R) (hdu : (PadicComplexValuation.inf u).depth R = 1)
    (hy : ultrafilter_scale_condition R y) : W.ν (.inf u) (weighted_residue_point dep W τ Z y) = W.ν (.inf u) (weighted_residue_point dep W τ Z 0) := by
  have hy' : BoundedAdjointLattice R τ y := bounded_adjoint_of_log_condition (fun l => (hτ l).1) hy
  rw [weighted_residue_point, weighted_residue_point, witt_coordinate_lift_of_vector_1, witt_coordinate_lift_of_vector_1, translate_zero_1]
  set w := wt dep (n := R.n) (fun β : FilteredNilpotentGenerators dep => τ (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) 0 with hw
  refine (fraction_property_of_adjoin (P := fun V => R.prime_residue_bounds V (scaled_index_value dep R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨bounded_lattice_estimate hy' hV β, ?_⟩).2
  have one := W.residue_estimate_of_depth_one hn hs hu hdu (generator_index hd β) (hV.specialization_add_smul (β, false)) (hτ (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).1
    (normalized_action_zero_bound hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) i * ·))
    (joint_law_smul_1 hV (γ := (β, true)) (by simp) (y (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)))
    (projective_point_field_condition_mul (hV.specialization_add_smul (β, true)) (hy (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).1 (hy (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).2)
  have all := W.toEquivariantCone.prime_residue_bound_update hu (W.valuation_sequence_of_positive_depth hn hu (hdu ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (bounded_lattice_estimate hy' hV β) w (generator_weight_estimate hd _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, FiniteMeasures.finite_polynomial_system_estimate]
  simpa using all

end w_arith.G
