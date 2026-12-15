module

public import P.HomogeneousIdealLinearSpecialization_M89801
import P.OneLeRelationPrimePow_M19143

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.PolynomialMeasure_5
open Fin_101 int_102

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : LocalMatrixApproximation dep)

def is_analytic_over_of_involution_preserving (τ : PolynomialElimination_2.RelationTerm dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (EquivariantDomainMap τ c N')
def lie_102 (τ : PolynomialElimination_2.RelationTerm dep → ℝ) (c : ℝ) : ℝ :=
  (homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
def DifferentialHeightData (τ : PolynomialElimination_2.RelationTerm dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β

theorem epsilon_le_one : S.P.ε ≤ 1 := by
  exact PolynomialCoefficientMeasures.epsilon_le_one S
theorem linear_forms_mono (τ : PolynomialElimination_2.RelationTerm dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) :
    is_analytic_over_of_involution_preserving S τ c N₁ ≤ is_analytic_over_of_involution_preserving S τ c' N₂ := by
  exact mul_le_mul_of_nonneg_left (domain_volume_monotone hc hN) S.ok.r_pos.le
theorem relation_count_bound : S.P.r * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) ≤ 2 * S.X.analytic_at_of_local_condition S.P := by
  exact PolynomialCoefficientMeasures.rank_mul_box_volume_le S
theorem linear_forms_le_twice_bound (τ : PolynomialElimination_2.RelationTerm dep → ℝ) (c : ℝ) : is_analytic_over_of_involution_preserving S τ c S.P.N ≤ 2 * S.X.analytic_at_of_local_condition S.P := by
  exact (mul_le_mul_of_nonneg_left (measureReal_mono
    (show EquivariantDomainMap τ c S.P.N ⊆ bounded_real_vectors _ S.P.N from fun x hx => ⟨hx.1, hx.2.1, by simp⟩)
    (volume_equivariant_domain_ne_top _ _ _)) S.ok.r_pos.le).trans (relation_count_bound S)

theorem measure_error_le (τ : PolynomialElimination_2.RelationTerm dep → ℝ) (c : ℝ) :
    |(admissible_polynomial_family_estimate (transform_germ_unique dep) S.κ).real (S.P.arithmetic_families_of_functions (EquivariantDomainMap τ c S.P.N)) - is_analytic_over_of_involution_preserving S τ c S.P.N| ≤
    20 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  refine (S.ok.measurable_box_condition _ (measurable_set_equivariant_domain τ c S.P.N) fun x hx β => ⟨(domain_coordinates_bounded _ _ _ x hx β).1, by
    linarith [(domain_coordinates_bounded _ _ _ x hx β).2, S.period_index_pos]⟩).trans ?_
  have := mul_le_mul_of_nonneg_left (linear_forms_le_twice_bound S τ c)
    (by positivity [S.ok.ε_pos] : (0 : ℝ) ≤ 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε)
  rw [is_analytic_over_of_involution_preserving] at this
  linarith

theorem exists_local_approximation_bound (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (S : LocalMatrixApproximation dep) (τ : PolynomialElimination_2.RelationTerm dep → ℝ) (c : ℝ), DifferentialHeightData τ →
    is_analytic_over_of_involution_preserving S τ (c + 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ) ≤
      is_analytic_over_of_involution_preserving S τ c S.P.N + C * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  obtain ⟨C, hC, wed_100⟩ := exists_bounded_vector_volume_estimate (PolynomialElimination_2.RelationTerm dep)
  refine ⟨8 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * C, by positivity, fun S τ c hτ => ?_⟩
  set b := (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ)
  have hN := S.period_index_pos
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hε := S.ok.ε_pos
  have h := (wed_100 S.P.N (4 * b * S.P.Δ) hN (by rw [S.ok.discriminant_eq]; positivity) (by
    rw [S.ok.discriminant_eq]; nlinarith [mul_le_mul_of_nonneg_right (PolynomialCoefficientMeasures.card_relation_terms_mul_epsilon_le S) hN.le])).2
      τ c hτ.1 hτ.2
  rw [show 4 * b * S.P.Δ / S.P.N = 4 * b * S.P.ε by rw [S.ok.discriminant_eq]; field_simp] at h
  have h1 := mul_le_mul_of_nonneg_left h S.ok.r_pos.le
  have h3 := mul_le_mul_of_nonneg_left (relation_count_bound S) (by positivity : 0 ≤ C * (4 * b * S.P.ε))
  simp only [is_analytic_over_of_involution_preserving]
  linarith

variable {S} {t : PolynomialElimination_2.RelationTerm dep → ℕ} {C₀ : ℝ}
theorem relative_error_bound (h : S.GeneralPosition_1 t C₀) : |S.polynomial_measure_constant_2 * eta_100 (S.one_le_valuation_of_integral_ratios t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r := by
  exact h.mass.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) S.ok.ε_pos.le) S.ok.r_pos.le)

theorem linear_forms_le_of_general_position (h : S.GeneralPosition_1 t C₀) {τ : PolynomialElimination_2.RelationTerm dep → ℝ} (hτ : DifferentialHeightData τ) (c : ℝ) :
    is_analytic_over_of_involution_preserving S τ c S.P.N ≤ lie_102 S τ c * eta_100 (S.one_le_valuation_of_integral_ratios t) + 2 * |C₀| * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  have h1 : S.polynomial_measure_constant_2 * volume.real (EquivariantDomainMap τ c S.P.N) ≤ lie_102 S τ c :=
    volume_le_card (PolynomialCoefficientMeasures.one_le_relation_prime_pow S) (fun β => (hτ.1 β).1) c S.P.N
  have h2 := (abs_le.1 (relative_error_bound h)).1
  have h3 : S.P.r * volume.real (EquivariantDomainMap τ c S.P.N) ≤ 2 * S.X.analytic_at_of_local_condition S.P := linear_forms_le_twice_bound S τ c
  have wed_100 : 0 ≤ volume.real (EquivariantDomainMap τ c S.P.N) := measureReal_nonneg
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  have h5 := mul_le_mul_of_nonneg_left h1 (subspace_measure_nonneg_1 (S.one_le_valuation_of_integral_ratios t))
  have abv_100 := mul_le_mul_of_nonneg_right
    (by linarith : S.P.r ≤ S.polynomial_measure_constant_2 * eta_100 (S.one_le_valuation_of_integral_ratios t) + |C₀| * S.P.ε * S.P.r) wed_100
  rw [is_analytic_over_of_involution_preserving]
  linarith

theorem relation_card_bound (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : LocalMatrixApproximation dep) t, S.GeneralPosition_1 t C₀ →
    ∀ (τ : PolynomialElimination_2.RelationTerm dep → ℝ) (c c' : ℝ), DifferentialHeightData τ →
      c + Fintype.card (PolynomialElimination_2.RelationTerm dep) ≤
        c' + 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ →
      lie_102 S τ c * eta_100 (S.one_le_valuation_of_integral_ratios t) ≤ is_analytic_over_of_involution_preserving S τ c' S.P.N + C * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  obtain ⟨C, hC, hl⟩ := exists_local_approximation_bound dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hcc => ?_⟩
  set b := (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ)
  have hV : 0 ≤ volume.real (EquivariantDomainMap τ (c + b) (S.P.N + b)) := measureReal_nonneg
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hΔ : 1 ≤ S.P.Δ := by nlinarith [S.ok.exi_138, epsilon_le_one S, S.ok.ε_pos]
  have h1 : lie_102 S τ c ≤ S.polynomial_measure_constant_2 * volume.real (EquivariantDomainMap τ (c + b) (S.P.N + b)) :=
    weighted_volume_bound (PolynomialCoefficientMeasures.one_le_relation_prime_pow S) hτ.1 c S.P.N
  have h2 := mul_le_mul_of_nonneg_right (abs_le.1 (relative_error_bound h)).2 hV
  have h3 : S.P.r * volume.real (EquivariantDomainMap τ (c + b) (S.P.N + b)) ≤
      is_analytic_over_of_involution_preserving S τ (c' + 4 * b * S.P.Δ) (S.P.N + 4 * b * S.P.Δ) :=
    linear_forms_mono S τ hcc (by nlinarith [mul_le_mul_of_nonneg_left hΔ hb, hb])
  have hk : 0 ≤ |C₀| * S.P.ε := mul_nonneg (abs_nonneg _) S.ok.ε_pos.le
  have h4 := hl S τ c' hτ
  have h5 := mul_le_mul_of_nonneg_left h3 hk
  have abv_100 := mul_le_mul_of_nonneg_left (show is_analytic_over_of_involution_preserving S τ (c' + 4 * b * S.P.Δ) (S.P.N + 4 * b * S.P.Δ) ≤
    (2 + C) * S.X.analytic_at_of_local_condition S.P by nlinarith [linear_forms_le_twice_bound S τ c', mul_nonneg hC S.analytic_parameter_pos.le, epsilon_le_one S]) hk
  linarith [mul_le_mul_of_nonneg_right h1 (subspace_measure_nonneg_1 (S.one_le_valuation_of_integral_ratios t))]

variable (S)
theorem mem_homogeneous_system_iff (ω : ι → ℝ) (c : ℝ) (a : PolynomialElimination_2.Mat_100 dep) :
    a ∈ homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      PolynomialElimination_2.weighted_span_value S.p 1 a < S.P.N ∧ PolynomialElimination_2.weighted_span_value S.p ω a ≤ c := by
  rw [relation_value_eq_sum, relation_value_eq_sum]
  simp only [homogeneous_system_of_integral_extension, EquivariantDomainMap, Set.mem_ofPred_eq, Pi.one_apply, one_mul]
  exact ⟨fun h => h.2, fun h => ⟨fun β => by positivity, h⟩⟩

theorem valuation_multiplier_product (t : PolynomialElimination_2.RelationTerm dep → ℕ)
    (b : Submodule (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N)) :
    eta_100 (S.subobject_of_weighted_submodule t b) = Module.finrank (preserves_product_and_polynomial S.p) b * eta_100 (S.one_le_valuation_of_integral_ratios t) := by
  rw [LocalMatrixApproximation.subobject_of_weighted_submodule, column_weight_eq_finrank_mul, LinearEquiv.finrank_map_eq]

theorem weighted_subobject_mono (t : PolynomialElimination_2.RelationTerm dep → ℕ)
    {b b' : Submodule (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N)} (h : b ≤ b') :
    S.subobject_of_weighted_submodule t b ≤ S.subobject_of_weighted_submodule t b' := by
  exact exists_multiplier_of_le_of_subset.2 fun v wed_100 => exists_multiplier_of_le_of_subset.1 le_rfl v (Submodule.map_mono h wed_100)

theorem weighted_elimination_submodule_mono (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') :
    S.weighted_elimination_submodule z T θ ≤ S.weighted_elimination_submodule z T θ' := by
  rw [LocalMatrixApproximation.weighted_elimination_submodule, LocalMatrixApproximation.weighted_elimination_submodule, ← S.h.dist.finite_set_estimate_10 _ S.dimension_le_prime, ← S.h.dist.finite_set_estimate_10 _ S.dimension_le_prime]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a ha => le_trans ha h))

theorem finrank_weighted_elimination_submodule (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (preserves_product_and_polynomial S.p) (S.weighted_elimination_submodule z T θ) : ℝ) = lie_102 S (fun β => exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T) β) θ := by
  rw [LocalMatrixApproximation.weighted_elimination_submodule, PolynomialElimination_2.weighted_span_cardinality_bound, lie_102]
  simp_rw [coefficient_valuation_eq]
  congr 2
  ext a
  exact (mem_homogeneous_system_iff S (PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ a).symm

theorem card_le_sum_embedding_bounds (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) : ℝ) ≤
    Module.finrank (preserves_product_and_polynomial S.p) (S.weighted_height_submodule ω γ) + lie_102 S (fun β => ω β.1.1) γ := by
  have hw := PolynomialCoefficientMeasures.one_le_relation_prime_pow S
  rw [S.card_relation_witnesses, LocalMatrixApproximation.weighted_height_submodule, PolynomialElimination_2.weighted_span_card_bound, lie_102, ← Nat.cast_add, Nat.cast_le]
  refine (Set.ncard_le_ncard (fun a ha => ?_) (((affine_open_field_points hw 0 0 S.P.N).subset
    fun a ha => PolynomialCoefficientMeasures.mem_homogeneous_system_iff.2 ha.1).union (affine_open_field_points hw _ γ S.P.N))).trans
    (Set.ncard_union_le _ _)
  have h1 := PolynomialCoefficientMeasures.mem_homogeneous_system_iff.1 ha
  exact (le_total γ _).imp (⟨h1, ·⟩) fun h => (mem_homogeneous_system_iff S (fun l => (ω l : ℝ)) γ a).2 ⟨h1, h⟩

theorem differential_height_eliminant {T : Finset ι} (h : (exists_field_extension_of_integral dep T).Nonempty) :
    DifferentialHeightData fun β => (exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  exact ⟨fun β' => by by_cases hb : β' ∈ exists_field_extension_of_integral dep T <;> simp [exists_bounded_eliminant_of_invariant_family, hb], β, by norm_num [exists_bounded_eliminant_of_invariant_family, hβ]⟩

end Ari_102.Pri_101.prime_power_bound_condition.PolynomialMeasure_5
