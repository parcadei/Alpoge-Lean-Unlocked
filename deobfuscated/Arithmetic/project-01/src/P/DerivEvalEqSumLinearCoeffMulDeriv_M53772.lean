import P.UniformBoundOfProjectiveGenerators_M44600

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace SmoothMaps
variable {n : ℕ}

theorem fderiv_block_component {f g : E n → ℂ} {y : E n} (a : ℂ) (p : DifferentiableAt ℝ f y) (q : DifferentiableAt ℝ g y) :
    fderiv ℝ (fun z => f z + a • g z) y = fderiv ℝ f y + a • fderiv ℝ g y :=
  (p.hasFDerivAt.add (q.hasFDerivAt.const_smul a)).fderiv

theorem coordinate_condition_add_smul {g g' : E n → transform_compatible n} {θ θ' : E n → Fin n → ℂ} {y₀ : E n} (a : ℂ) (p : local_matrix_coordinate_condition g θ y₀) (q : local_matrix_coordinate_condition g' θ' y₀) :
    local_matrix_coordinate_condition (fun y => g y + a • g' y) (fun y => θ y + a • θ' y) y₀ := by
  unfold local_matrix_coordinate_condition at p q ⊢
  filter_upwards [p, q] with y p q
  have d : ∀ j, DifferentiableAt ℝ (fun z => θ z j) y := fun j =>
    differentiableAt_pi.1 (p.1.differentiableAt (by simp)) j
  have d' : ∀ j, DifferentiableAt ℝ (fun z => θ' z j) y := fun j =>
    differentiableAt_pi.1 (q.1.differentiableAt (by simp)) j
  have e : ∀ j, fderiv ℝ (fun z => (θ z + a • θ' z) j) y = fderiv ℝ (fun z => θ z j) y + a • fderiv ℝ (fun z => θ' z j) y :=
    fun j => fderiv_block_component a (d j) (d' j)
  refine ⟨p.1.add (q.1.const_smul a), fun j k => ?_⟩
  obtain ⟨p1, p2⟩ := p.2 j k
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := q.2 j k
  unfold exists_simple_lie_algebra_realization at p1 bracket_quadratic_form_le ⊢
  unfold dependent_pair_germ_bound at p2 definable_formula_exists_arrays ⊢
  rw [e j, e k]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply] at p1 p2 bracket_quadratic_form_le definable_formula_exists_arrays ⊢
  exact ⟨by linear_combination p1 + a * bracket_quadratic_form_le, by linear_combination p2 + a * definable_formula_exists_arrays⟩

theorem coordinate_condition_zero (y₀ : E n) : local_matrix_coordinate_condition (fun _ => (0 : transform_compatible n)) (fun _ => 0) y₀ :=
  Eventually.of_forall fun y => ⟨contDiffAt_const, fun j k => by simp [exists_simple_lie_algebra_realization, dependent_pair_germ_bound]⟩

theorem local_section_add_smul {Z : CompactChartedSpace n} (g g' : Z.M → transform_compatible n) (a : ℂ) (c : AnalyticLocalSection n Z.M) :
    local_section_transform_3 (fun x => g x + a • g' x) c = fun y => local_section_transform_3 g c y + a • local_section_transform_3 g' c y := by
  funext y
  simp only [local_section_transform_3, pull, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem zero_section_action {Z : CompactChartedSpace n} (c : AnalyticLocalSection n Z.M) : local_section_transform_3 (fun _ => (0 : transform_compatible n)) c = fun _ => 0 := by
  funext y
  simp only [local_section_transform_3, pull, Matrix.mul_zero, Matrix.zero_mul]

variable {Z₀ Z : CompactChartedSpace n}

def T (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) (c₀ : AnalyticLocalSection n Z₀.M) (c : AnalyticLocalSection n Z.M) (g₀ : Z₀.M → transform_compatible n) (g : Z.M → transform_compatible n)
    (η : Z₀.M → E n →L[ℝ] ℂ) : Prop :=
  ∃ (measure_parameter θ : E n → Fin n → ℂ) (ψ : E n → ℂ), local_matrix_coordinate_condition (local_section_transform_3 g₀ c₀) measure_parameter (c₀ x) ∧ local_matrix_coordinate_condition (local_section_transform_3 g c) θ (c (Φ x)) ∧
    ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧ local_section_differential_1 η c₀ y =
      ∑ j, θ (c (Φ (c₀.symm y))) j • (derivation_eq_on_transcendence_basis j ∘L trdeg_of_independent_coordinate_polynomials c₀ (adjoin_generator_comparison Φ c) y) - ∑ j, measure_parameter y j • derivation_eq_on_transcendence_basis j + fderiv ℝ ψ y

variable {Φ : Z₀.M ≃ₜ Z.M} {x : Z₀.M} {c₀ : AnalyticLocalSection n Z₀.M} {c : AnalyticLocalSection n Z.M}

theorem compatible_data_add_smul {g₀ g₀' : Z₀.M → transform_compatible n} {g g' : Z.M → transform_compatible n} {η η' : Z₀.M → E n →L[ℝ] ℂ} (a : ℂ) (p : T Φ x c₀ c g₀ g η)
    (q : T Φ x c₀ c g₀' g' η') :
    T Φ x c₀ c (fun x => g₀ x + a • g₀' x) (fun x => g x + a • g' x) (fun x => η x + a • η' x) := by
  obtain ⟨measure_parameter, θ, ψ, p1, p2, projection_eq_of_bracket_eq_zero⟩ := p
  obtain ⟨h_arg_5256, θ', ψ', bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := q
  refine ⟨fun y => measure_parameter y + a • h_arg_5256 y, fun y => θ y + a • θ' y, fun y => ψ y + a • ψ' y, ?_, ?_, ?_⟩
  · rw [local_section_add_smul]; exact coordinate_condition_add_smul a p1 bracket_quadratic_form_le
  · rw [local_section_add_smul]; exact coordinate_condition_add_smul a p2 definable_formula_exists_arrays
  filter_upwards [projection_eq_of_bracket_eq_zero, eva_104] with y p q
  refine ⟨p.1.add (q.1.const_smul a), ?_⟩
  have e : local_section_differential_1 (fun x => η x + a • η' x) c₀ y = local_section_differential_1 η c₀ y + a • local_section_differential_1 η' c₀ y := rfl
  rw [e, p.2, q.2, fderiv_block_component a (p.1.differentiableAt (by simp)) (q.1.differentiableAt (by simp))]
  simp only [Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib, smul_add, smul_sub, Finset.smul_sum,
    smul_assoc]
  abel

theorem term_eq_zero_of_ge : T Φ x c₀ c (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, Eventually.of_forall fun y => ⟨contDiffAt_const, ?_⟩⟩
  · rw [zero_section_action]; exact coordinate_condition_zero _
  · rw [zero_section_action]; exact coordinate_condition_zero _
  · simp [local_section_differential_1]

theorem stable_under_finite_sums {ι : Type} (s : Finset ι) {g₀ : ι → Z₀.M → transform_compatible n} {g : ι → Z.M → transform_compatible n} {η : ι → Z₀.M → E n →L[ℝ] ℂ}
    (h : ∀ i, T Φ x c₀ c (g₀ i) (g i) (η i)) :
    T Φ x c₀ c (fun x => ∑ i ∈ s, g₀ i x) (fun x => ∑ i ∈ s, g i x) (fun x => ∑ i ∈ s, η i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using term_eq_zero_of_ge
  | insert i s hi ih => simpa only [Finset.sum_insert hi, one_smul] using compatible_data_add_smul 1 (h i) ih

theorem deriv_eval_eq_sum_linear_coeff_mul_deriv {A B : transform_compatible n} {ε : ℝ} (hA : A.PosSemidef) (hB : B.PosDef) (e : 0 < ε) : (A + (ε : ℂ) • B).PosDef :=
  Matrix.PosDef.posSemidef_add hA (hB.smul (by exact_mod_cast e))

theorem extended_imaginary_part_bound {ι : Type} (s : Finset ι) {A : ι → transform_compatible n} (h : ∀ i, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef :=
  Finset.sum_induction A _ (fun _ _ a b => a.add b) Matrix.PosSemidef.zero fun i _ => h i

end SmoothMaps

open SmoothMaps in
theorem finite_bound_of_differential : ExtendedDifferentialHypotheses → coordinate_product_condition → interval_filtration_condition → continuous_real_det_ratio → chart_transport_det_integral_eq := by
  intro h exists_invariant_of_bounded_degree matrix_map_mul_1 bounded_polynomial_projection n V _ _ _ G Z K Z₀ K₀ Φ hΦ hs r γ₀ γ hγ
  obtain ⟨η, hη⟩ := hs
  choose ξ hξ using fun i => (hγ i).1
  have key : ∀ x, ∃ (c₀ : AnalyticLocalSection n Z₀.M) (c : AnalyticLocalSection n Z.M), differentiable_chart_transitions c₀ ∧ differentiable_chart_transitions c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
      T Φ x c₀ c (fun x => ∑ i, γ₀ i x) (fun x => ∑ i, γ i x) (fun x => ∑ i, ξ i x) ∧ T Φ x c₀ c Z₀.g Z.g η := fun x => by
    obtain ⟨c₀, c, measure_parameter, θ, ψ, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := hη x
    exact ⟨c₀, c, a1, a2, a3, le_one_sub_inv_mul, stable_under_finite_sums _ fun i => hξ i x c₀ c a1 a2 a3 le_one_sub_inv_mul, measure_parameter, θ, ψ, iterate_two_pow_le_ack⟩
  have cont : ∀ {g : E n → transform_compatible n} {θ y}, local_matrix_coordinate_condition g θ y → ContinuousAt g y := fun p =>
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((h.E8 n V G).1 _ _ _ p).self_of_nhds.1 j k).continuousAt
  have d₀ := bounded_polynomial_projection n Z₀ (fun x => ∑ i, γ₀ i x) fun x => by
    obtain ⟨c₀, c, a1, -, a3, -, ⟨measure_parameter, θ, ψ, p, -⟩, -⟩ := key x
    exact ⟨c₀, a1, a3, cont p⟩
  have d := bounded_polynomial_projection n Z (fun x => ∑ i, γ i x) fun z => by
    obtain ⟨x, rfl⟩ := Φ.surjective z
    obtain ⟨c₀, c, -, a2, -, le_one_sub_inv_mul, ⟨measure_parameter, θ, ψ, -, p, -⟩, -⟩ := key x
    exact ⟨c, a2, le_one_sub_inv_mul, cont p⟩
  haveI := K.compact_chart_density_gluing.1
  haveI := K₀.compact_chart_density_gluing.1
  have l₀ := RecursiveMeasure.uniform_bound_of_projective_generators K₀.μ d₀
  have l := RecursiveMeasure.uniform_bound_of_projective_generators K.μ d
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at l₀ l
  refine tendsto_nhds_unique_of_eventuallyEq l₀ l (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  have e0 : 0 < ε := hε
  have k₀ : chart_transform_condition Z₀ fun x => ∑ i, γ₀ i x + (ε : ℂ) • Z₀.g x :=
    ⟨fun x => deriv_eval_eq_sum_linear_coeff_mul_deriv (extended_imaginary_part_bound _ fun i => (hγ i).2.1 x) (Z₀.pos x) e0, fun x => by
      obtain ⟨c₀, c, a1, -, a3, -, p, q⟩ := key x
      obtain ⟨measure_parameter, θ, ψ, p, -⟩ := compatible_data_add_smul (ε : ℂ) p q
      exact ⟨c₀, measure_parameter, a1, a3, p⟩⟩
  have k : chart_transform_condition Z fun x => ∑ i, γ i x + (ε : ℂ) • Z.g x :=
    ⟨fun x => deriv_eval_eq_sum_linear_coeff_mul_deriv (extended_imaginary_part_bound _ fun i => (hγ i).2.2 x) (Z.pos x) e0, fun z => by
      obtain ⟨x, rfl⟩ := Φ.surjective z
      obtain ⟨c₀, c, -, a2, -, le_one_sub_inv_mul, p, q⟩ := key x
      obtain ⟨measure_parameter, θ, ψ, -, p, -⟩ := compatible_data_add_smul (ε : ℂ) p q
      exact ⟨c, θ, a2, le_one_sub_inv_mul, p⟩⟩
  obtain ⟨h_loc_4083⟩ := (h.finite_witnesses_for_derivation_defect_drop n V G (Z₀.chain_of_injective_reindexing _ k₀)).1
  obtain ⟨K'⟩ := (h.finite_witnesses_for_derivation_defect_drop n V G (Z.chain_of_injective_reindexing _ k)).1
  have v := exists_invariant_of_bounded_degree n V G (Z.chain_of_injective_reindexing _ k) K' (Z₀.chain_of_injective_reindexing _ k₀) h_loc_4083 Φ hΦ ⟨fun x => ∑ i, ξ i x + (ε : ℂ) • η x, fun x => by
    obtain ⟨c₀, c, a1, a2, a3, le_one_sub_inv_mul, p, q⟩ := key x
    obtain ⟨measure_parameter, θ, ψ, p⟩ := compatible_data_add_smul (ε : ℂ) p q
    exact ⟨c₀, c, measure_parameter, θ, ψ, a1, a2, a3, le_one_sub_inv_mul, p⟩⟩
  have r₀ := (matrix_map_mul_1 n V G Z₀ K₀ _ k₀ h_loc_4083).1 (fun _ => 1) continuous_const
  have r₁ := (matrix_map_mul_1 n V G Z K _ k K').1 (fun _ => 1) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, one_mul] at r₀ r₁
  exact r₀.symm.trans (v.trans r₁)

end ProjectiveVarieties_1.centralizes_rational_vector
