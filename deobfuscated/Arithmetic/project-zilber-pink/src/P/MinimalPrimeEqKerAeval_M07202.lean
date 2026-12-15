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
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨h1, h2⟩ :=
      scaled_coordinates_and_bound (R := R) (t := τ β.matrix_evaluations_eq_on_domain) (mod_cast (hτ β.matrix_evaluations_eq_on_domain).1) (mod_cast (hτ β.matrix_evaluations_eq_on_domain).2)
    exact ⟨h1, by simpa [prod_pow_le_of_coordinate_bounds, exists_independent_subfamily_span_eq] using h2⟩
  · exact ⟨ultrafilter_scale_vanishing.1, by simpa [prod_pow_le_of_coordinate_bounds, exists_independent_subfamily_span_eq] using (ultrafilter_scale_vanishing (R := R)).2⟩

private theorem locus_bound_of_prime_bounds {σ : Type} [Fintype σ] {V : σ → prime_residue_family} {z : σ → ℕ → ℝ} (h : R.prime_residue_bounds V z)
    (α : σ) : R.locus_weight_bound (V α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => Subsingleton.elim _ _⟩

theorem exists_generating_lie_word_extension (R : UltrafilterScale) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) :
    ∃ Z, R.prime_residue_bounds Z (prod_pow_le_of_coordinate_bounds R τ) :=
  let ⟨V, hV, _⟩ :=
    UltrafilterScale.exists_residue_family_realization (Z := fun e : Empty => e.elim) (·.elim) (normalized_action_zero_bound hτ · |>.1)
  ⟨V, hV⟩

theorem small_range_integer_lift (hτ : ∀ l, 0 < τ l) (y : WittCoordinateLift ℤ) : SmallRangeSequence R τ fun l => (y l : prime_measure_index_1) := fun l =>
  ⟨UltrafilterScale.finite_family_count_const (y l), by
    simpa [UltrafilterScale.hom_100, UltrafilterScale.padic_limit_eq_of_congruent (tendsto_log_int_div_scale (y l))] using hτ l⟩

theorem bounded_adjoint_lattice_zero (hτ : ∀ l, 0 < τ l) : SmallRangeSequence R τ 0 := by
  convert small_range_integer_lift (R := R) hτ 0 using 1

private theorem bounded_lattice_estimate (hy : SmallRangeSequence R τ y) {V : NormalizedWeightCoordinates R.n → prime_residue_family} (h : R.prime_residue_bounds V (prod_pow_le_of_coordinate_bounds R τ))
    (β : FilteredNilpotentGenerators R.n) : R.prime_residue_bounds (FiniteMeasures.finite_polynomial_system_estimate (β, false) (β, true) (y β.matrix_evaluations_eq_on_domain) V) (prod_pow_le_of_coordinate_bounds R τ) :=
  FiniteMeasures.prime_residue_bounds_update h (by simp) <| by
    simpa [prod_pow_le_of_coordinate_bounds] using eventually_weighted_exp_le (tendsto_log_height (hy β.matrix_evaluations_eq_on_domain).1) (hy β.matrix_evaluations_eq_on_domain).2

theorem preserved_by_adjoint_translation (h : R.prime_residue_bounds Z (prod_pow_le_of_coordinate_bounds R τ)) (hy : SmallRangeSequence R τ y) : R.prime_residue_bounds (exists_fraction_of_adjoin_eq y Z) (prod_pow_le_of_coordinate_bounds R τ) :=
  fraction_property_of_adjoin (P := fun V => R.prime_residue_bounds V (prod_pow_le_of_coordinate_bounds R τ)) h fun _ β hV => bounded_lattice_estimate hy hV β

private theorem invariant_family_of_small_range (h : R.prime_residue_bounds Z (prod_pow_le_of_coordinate_bounds R τ)) (hy : SmallRangeSequence R τ y) : EquivariantCone.Inv_100 R (exists_fraction_of_adjoin_eq y Z) :=
  .invariant_siegel_family_of_specialization (preserved_by_adjoint_translation h hy)

theorem residue_condition_map {E} (h : R.prime_power_residue_family_condition Z E) :
    R.prime_power_residue_family_condition (exists_fraction_of_adjoin_eq y Z) fun p => exists_fraction_of_adjoin_eq (exists_residue_specialization p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  convert FinitePrimeMeasures.prime_scale_of_eventually_surjective h (fun p => witt_coordinate_hom (exists_residue_specialization p.1 ((p.2 : ℕ) ^ R.n) y))
    (.of_forall fun p => witt_coordinate_hom_surjective _) (fun p ω => ?_) using 1 <;>
    [funext p ⟨β, b⟩ ω; funext ⟨β, b⟩] <;> cases b <;> simp [exists_fraction_of_adjoin_eq, witt_coordinate_hom, exists_residue_specialization]

variable {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c)

def minimal_prime_eq_ker_aeval (Z : NormalizedWeightCoordinates R.n → prime_residue_family) (y : WittCoordinateLift prime_measure_index_1) (s t : FilteredNilpotentGenerators R.n → ℝ≥0) : W.X := W.K (exists_fraction_of_adjoin_eq y Z) (wt s t)

def quotient_curve_label (τ : Fin 7 → ℝ≥0) (Z : NormalizedWeightCoordinates R.n → prime_residue_family) (y : WittCoordinateLift prime_measure_index_1) : W.X := minimal_prime_eq_ker_aeval W Z y (fun β => τ β.matrix_evaluations_eq_on_domain) 0

variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.prime_residue_bounds Z (prod_pow_le_of_coordinate_bounds R τ))
  (hy : SmallRangeSequence R τ y)
include hn hτ h

section
include hy

theorem weighted_pair_add (s s' t t' : FilteredNilpotentGenerators R.n → ℝ≥0) :
    minimal_prime_eq_ker_aeval W Z y (s + s') (t + t') = minimal_prime_eq_ker_aeval W Z y s t ⊞ minimal_prime_eq_ker_aeval W Z y s' t' := by
  simp only [minimal_prime_eq_ker_aeval, ad_bracket_eigenvalue_add, W.toEquivariantCone.kernel_add_eq_convolution (invariant_family_of_small_range h hy)]

theorem weighted_pair_smul (ξ : ℝ≥0) (s t : FilteredNilpotentGenerators R.n → ℝ≥0) :
    minimal_prime_eq_ker_aeval W Z y (ξ • s) (ξ • t) = ξ • minimal_prime_eq_ker_aeval W Z y s t := by
  simp only [minimal_prime_eq_ker_aeval, weight_smul_of_ne_zero, W.toEquivariantCone.kernel_smul (invariant_family_of_small_range h hy)]

theorem eq_zero_iff_both_zero {s t : FilteredNilpotentGenerators R.n → ℝ≥0} : minimal_prime_eq_ker_aeval W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun e => (weight_eq_zero_iff_1 hn).1 (eq_zero_of_invariant_kernel _ (invariant_family_of_small_range h hy) e), ?_⟩
  rintro ⟨rfl, rfl⟩
  rw [minimal_prime_eq_ker_aeval, (weight_eq_zero_iff_1 hn).2 ⟨rfl, rfl⟩, W.toEquivariantCone.kernel_zero (invariant_family_of_small_range h hy)]

theorem weighted_pair_eq_zero_weight_of_le {s t : FilteredNilpotentGenerators R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.matrix_evaluations_eq_on_domain = 0) :
    minimal_prime_eq_ker_aeval W Z y s t = minimal_prime_eq_ker_aeval W Z 0 s t := by
  simp only [minimal_prime_eq_ker_aeval, translate_zero_1]
  refine (fraction_property_of_adjoin (P := fun V => R.prime_residue_bounds V (prod_pow_le_of_coordinate_bounds R τ) ∧ W.K V (wt s t) = W.K Z (wt s t))
    ⟨h, rfl⟩ ?_).2
  rintro V β ⟨hV, hK⟩
  refine ⟨bounded_lattice_estimate hy hV β, hK ▸ ?_⟩
  rcases hst β with hle | h0
  · have hF := EquivariantCone.Inv_100.invariant_siegel_family_of_specialization hV
    have log_height_le_of_size_bound := locus_bound_of_prime_bounds (bounded_lattice_estimate hy hV β) (β, false)
    simp only [FiniteMeasures.finite_polynomial_system_estimate, Function.update_self] at log_height_le_of_size_bound
    simpa [FiniteMeasures.finite_polynomial_system_estimate] using W.toEquivariantCone.distinct_residue_family_estimate V (β, false) (β, true) 1 (y β.matrix_evaluations_eq_on_domain) (wt s t)
      (by simp) hF.1 hF.2 (UltrafilterScale.finite_family_count_const 1) (hy β.matrix_evaluations_eq_on_domain).1 (.of_forall fun _ => one_ne_zero)
      ⟨_, by simpa using log_height_le_of_size_bound⟩ fun l => Finset.sum_le_sum fun j _ => by
        simp only [wt]
        split_ifs <;> simp_all
  · simp [FiniteMeasures.finite_polynomial_system_estimate, h0]

theorem degree_weighted_pair_eq_pairing (s t : FilteredNilpotentGenerators R.n → ℝ≥0) : W.D (minimal_prime_eq_ker_aeval W Z y s t) = matrix_family_bilinear_form (minimal_prime_eq_ker_aeval W Z y s t) (quotient_curve_label W τ Z y) := by
  simp only [quotient_curve_label, minimal_prime_eq_ker_aeval, weight_eq_coordinate_expression hn]
  exact W.degree_kernel_eq_of_support hn (preserved_by_adjoint_translation h hy) _ (fun α => (normalized_action_zero_bound hτ α).2.symm) fun α j hj => by
    simp [indexed_coordinate_pair_weight, exists_character_of_lie_compatibility, hj.ne']

theorem pairing_left_right_eq_zero (s t : FilteredNilpotentGenerators R.n → ℝ≥0) : matrix_family_bilinear_form (minimal_prime_eq_ker_aeval W Z y s 0) (minimal_prime_eq_ker_aeval W Z y 0 t) = 0 := by
  rw [minimal_prime_eq_ker_aeval, minimal_prime_eq_ker_aeval, W.toEquivariantCone.bilinear_form_eq_sum_min (invariant_family_of_small_range h hy)]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero ?_
  cases b <;> simp [wt]

theorem top_of_depth_eq_one {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (hd : 𝔭.depth R = 1) : W.toEquivariantCone.Top 𝔭 (quotient_curve_label W τ Z y) := by
  have hF := invariant_family_of_small_range h hy
  let e : FilteredNilpotentGenerators R.n ↪ NormalizedWeightCoordinates R.n := ⟨fun β => (β, false), fun _ _ h => (Prod.mk.inj h).1⟩
  have he : ∀ β, e β = (β, false) := fun _ => rfl
  rw [quotient_curve_label, minimal_prime_eq_ker_aeval, W.toEquivariantCone.restrict_weights_to_embedding (exists_fraction_of_adjoin_eq y Z) e _ hF.1 hF.2]
  · convert W.coordinate_weight_top hn h_prime_4 hd ((preserved_by_adjoint_translation h hy).comp e) (fun β => valuation_pow_degree_le_of_total_degree_le hn β) fun β =>
      ⟨(hτ β.matrix_evaluations_eq_on_domain).1, by simpa [he, exists_independent_subfamily_span_eq] using ((normalized_action_zero_bound hτ (β, false)).2).symm⟩ using 2
    funext ⟨β, j⟩
    simp only [he, wt, indexed_coordinate_pair_weight, exists_character_of_lie_compatibility, valuation_pow_degree_le_of_total_degree_le, Fin.ext_iff]
    split_ifs <;> simp_all
  · rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]

omit hτ in
theorem orthogonality_of_depth_pos {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) (hd : 0 < 𝔭.depth R) (s s' t t' : FilteredNilpotentGenerators R.n → ℝ≥0) :
    W.toEquivariantCone.InvariantOrthogonalityConditions 𝔭 (minimal_prime_eq_ker_aeval W Z y s t) (minimal_prime_eq_ker_aeval W Z y s' t') :=
  W.toEquivariantCone.kernel_invariant_orthogonality h_prime_4 (invariant_family_of_small_range h hy)
    (W.valuation_sequence_of_positive_depth hn h_prime_4 hd _ _ (preserved_by_adjoint_translation h hy) fun _ => trivial) _ _

theorem indicator_weight_of_depth_bound {u : ℕ → ℕ} (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hd : 0 < (PadicComplexValuation.fin u).depth R)
    (h2 : 2 * (PadicComplexValuation.fin u).depth R < τ 6) (e : y 6 = algebraic_relation_of_cofinite_specializations u) {s : FilteredNilpotentGenerators R.n → ℝ≥0}
    (hs : ∀ β, s β = if FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = 6 then 1 else 0) :
    W.ν (.fin u) (minimal_prime_eq_ker_aeval W Z y s 0) = W.ν (.fin u) (minimal_prime_eq_ker_aeval W Z 0 s 0) := by
  have e1 : exists_fraction_of_adjoin_eq y Z (none, false) = Z (none, false) + algebraic_relation_of_cofinite_specializations u • Z (none, true) := by
    rw [← e]
    rfl
  simp only [minimal_prime_eq_ker_aeval, translate_zero_1, character_sum_conditional_formula hn hs]
  rw [W.toEquivariantCone.kernel_single_coordinate (invariant_family_of_small_range h hy), W.toEquivariantCone.kernel_single_coordinate (.invariant_siegel_family_of_specialization h), e1]
  exact W.valuation_depth_bound hu hd (o := valuation_pow_degree_le_of_total_degree_le hn none) rfl (locus_bound_of_prime_bounds h _)
    (by rw [(normalized_action_zero_bound hτ _).2]; exact h2) (h.1 (none, true))
    (by simpa using joint_law_smul_1 h (α := (none, false)) (γ := (none, true)) (by simp) 1)
    (by simpa using projective_condition_int_smul (locus_bound_of_prime_bounds h (none, true)) 1)

end

theorem quotient_curve_weight_eq_zero_label (hs : W.toEquivariantCone.RationalUltrascale) {u : ℕ → ℕ} (hu : (PadicComplexValuation.inf u).AffineRelationSystem R)
    (hd : (PadicComplexValuation.inf u).depth R = 1) (y : WittCoordinateLift ℤ) :
    W.ν (.inf u) (quotient_curve_label W τ Z fun l => (y l : prime_measure_index_1)) = W.ν (.inf u) (quotient_curve_label W τ Z 0) := by
  have hA := small_range_integer_lift (R := R) (fun l => (hτ l).1) y
  simp only [quotient_curve_label, minimal_prime_eq_ker_aeval, translate_zero_1]
  set w := wt (fun β : FilteredNilpotentGenerators R.n => τ β.matrix_evaluations_eq_on_domain) 0
  refine (fraction_property_of_adjoin (P := fun V => R.prime_residue_bounds V (prod_pow_le_of_coordinate_bounds R τ) ∧
    W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w)) ⟨h, rfl⟩ ?_).2
  rintro V β ⟨hV, hν⟩
  refine ⟨bounded_lattice_estimate hA hV β, hν ▸ ?_⟩
  have hloc : ∀ i, Loc ((((y β.matrix_evaluations_eq_on_domain : ℤ) : prime_measure_index_1) • V (β, true)) i) := fun i => by
    obtain ⟨I, hI⟩ := hV.1 (β, true) i
    exact ⟨I, fun ω ω' hω => by simp only [smul_residue_family_apply, hI hω]⟩
  have eval2_smul_of_is_homogeneous := W.residue_estimate_of_depth_one hn hs hu hd (valuation_pow_degree_le_of_total_degree_le hn β) (locus_bound_of_prime_bounds hV _) (t := τ β.matrix_evaluations_eq_on_domain) (hτ β.matrix_evaluations_eq_on_domain).1
    (by rw [(normalized_action_zero_bound hτ _).2]; exact le_rfl) hloc
    (joint_law_smul_1 hV (α := (β, false)) (γ := (β, true)) (by simp) _)
    (projective_condition_int_smul (locus_bound_of_prime_bounds hV (β, true)) (y β.matrix_evaluations_eq_on_domain))
  have has_deriv_at_linear_mul_difference := W.toEquivariantCone.prime_residue_bound_update hu (W.valuation_sequence_of_positive_depth hn hu (by rw [hd]; exact one_pos))
    (fun _ => trivial) (β, false) hV (bounded_lattice_estimate hA hV β) w
    (fun j => generator_weight_estimate hn _ _ β j) (le_of_eq (by rw [eval2_smul_of_is_homogeneous, dist_self]))
  simp at has_deriv_at_linear_mul_difference
  exact has_deriv_at_linear_mul_difference.symm

end Ari_102.Pri_101
