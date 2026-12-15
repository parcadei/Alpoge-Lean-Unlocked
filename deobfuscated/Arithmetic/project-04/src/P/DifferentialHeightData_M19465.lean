module

public import P.HomogeneousIdealLinearSpecialization_M89801

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.PolynomialMeasure_5
open Fin_101 int_102

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : LocalMatrixApproximation dep)

def is_analytic_over_of_involution_preserving (τ : PolynomialElimination_2.RelationTerm dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (EquivariantDomainMap τ c N')
def lie_102 (τ : PolynomialElimination_2.RelationTerm dep → ℝ) (c : ℝ) : ℝ := (homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
def DifferentialHeightData (τ : PolynomialElimination_2.RelationTerm dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β

theorem relation_card_mul_epsilon_le : 100 * (Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) ≤ 1 := by linarith [S.ok.epsilon_le_one_div_hundred, S.ok.ε_pos]
theorem epsilon_le_one : S.P.ε ≤ 1 := by
  have : 0 ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.epsilon_le_one_div_hundred, S.ok.ε_pos]
theorem linear_form_bound_nonneg (τ : PolynomialElimination_2.RelationTerm dep → ℝ) (c N' : ℝ) : 0 ≤ is_analytic_over_of_involution_preserving S τ c N' := mul_nonneg S.ok.r_pos.le measureReal_nonneg
theorem linear_forms_mono (τ : PolynomialElimination_2.RelationTerm dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) : is_analytic_over_of_involution_preserving S τ c N₁ ≤ is_analytic_over_of_involution_preserving S τ c' N₂ :=
  mul_le_mul_of_nonneg_left (domain_volume_monotone hc hN) S.ok.r_pos.le
theorem relation_count_bound : S.P.r * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) ≤ 2 * S.X.analytic_at_of_local_condition S.P := by
  have pos : 0 ≤ S.P.r * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) := linear_form_bound_nonneg S 0 0 _
  have mab_100 := (abs_le.1 S.volume_error_bound).1
  nlinarith [relation_card_mul_epsilon_le S]
theorem linear_forms_le_twice_bound (τ : PolynomialElimination_2.RelationTerm dep → ℝ) (c : ℝ) : is_analytic_over_of_involution_preserving S τ c S.P.N ≤ 2 * S.X.analytic_at_of_local_condition S.P := by
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (volume_equivariant_domain_ne_top _ _ _)) S.ok.r_pos.le) (relation_count_bound S)
  exact fun x hx => ⟨hx.1, hx.2.1, by simp⟩

theorem measure_error_le (τ : PolynomialElimination_2.RelationTerm dep → ℝ) (c : ℝ) : |(admissible_polynomial_family_estimate (transform_germ_unique dep) S.κ).real (S.P.arithmetic_families_of_functions (EquivariantDomainMap τ c S.P.N)) - is_analytic_over_of_involution_preserving S τ c S.P.N| ≤
    20 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  have flat := S.ok.measurable_box_condition _ (measurable_set_equivariant_domain τ c S.P.N) fun x hx β =>
    ⟨(domain_coordinates_bounded τ c _ x hx β).1, by linarith [(domain_coordinates_bounded τ c _ x hx β).2, S.period_index_pos]⟩
  have pos : 0 ≤ 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε := by have := S.ok.ε_pos; positivity
  exact flat.trans ((mul_le_mul_of_nonneg_left (linear_forms_le_twice_bound S τ c) pos).trans_eq (by ring))

theorem exists_local_approximation_bound (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : LocalMatrixApproximation dep) (τ : PolynomialElimination_2.RelationTerm dep → ℝ) (c : ℝ), DifferentialHeightData τ →
    is_analytic_over_of_involution_preserving S τ (c + 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ) (S.P.N + 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ) ≤
      is_analytic_over_of_involution_preserving S τ c S.P.N + C * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  obtain ⟨C, hC, exists_eval_growth_lipschitz⟩ := exists_bounded_vector_volume_estimate (PolynomialElimination_2.RelationTerm dep)
  refine ⟨8 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * C, by positivity, fun S τ c hτ => ?_⟩
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.eight_le_delta]
  have hε := S.ok.ε_pos
  have linear_functional_bound_of_thresholds := (exists_eval_growth_lipschitz S.P.N (4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ) S.period_index_pos (by positivity)
    (by linarith [relation_card_mul_delta_le S, S.period_index_pos])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ / S.P.N = 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε := by
    rw [S.ok.discriminant_eq, div_eq_iff S.period_index_pos.ne']
    ring
  rw [ratio] at linear_functional_bound_of_thresholds
  have ideal_height_bound_of_extension := mul_le_mul_of_nonneg_left linear_functional_bound_of_thresholds S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (relation_count_bound S)
    (show 0 ≤ C * (4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) by positivity)
  unfold is_analytic_over_of_involution_preserving
  linarith

variable {S} {t : PolynomialElimination_2.RelationTerm dep → ℕ} {C₀ : ℝ}
theorem relative_error_bound (h : S.GeneralPosition_1 t C₀) : |S.polynomial_measure_constant_2 * eta_100 (S.one_le_valuation_of_integral_ratios t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r :=
  h.mass.trans (by have := S.ok.ε_pos; have := S.ok.r_pos; gcongr; exact le_abs_self C₀)

theorem linear_forms_le_of_general_position (h : S.GeneralPosition_1 t C₀) {τ : PolynomialElimination_2.RelationTerm dep → ℝ} (hτ : DifferentialHeightData τ) (c : ℝ) :
    is_analytic_over_of_involution_preserving S τ c S.P.N ≤ lie_102 S τ c * eta_100 (S.one_le_valuation_of_integral_ratios t) + 2 * |C₀| * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  have count := mul_le_mul_of_nonneg_right (volume_le_card (w := fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2)
    (fun β => one_le_relation_prime_pow S _) (fun β => (hτ.1 β).1) c S.P.N) (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one (S.one_le_valuation_of_integral_ratios t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (relative_error_bound h)).1
    (measureReal_nonneg (μ := volume) (s := EquivariantDomainMap τ c S.P.N))
  have bound := mul_le_mul_of_nonneg_left (linear_forms_le_twice_bound S τ c) (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  unfold is_analytic_over_of_involution_preserving lie_102 LocalMatrixApproximation.polynomial_measure_constant_2 at *
  rw [val_eq_ratio_multiplier] at count
  linarith

theorem relation_card_bound (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : LocalMatrixApproximation dep) t, S.GeneralPosition_1 t C₀ →
    ∀ (τ : PolynomialElimination_2.RelationTerm dep → ℝ) (c c' : ℝ), DifferentialHeightData τ → c + Fintype.card (PolynomialElimination_2.RelationTerm dep) ≤ c' + 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ →
      lie_102 S τ c * eta_100 (S.one_le_valuation_of_integral_ratios t) ≤ is_analytic_over_of_involution_preserving S τ c' S.P.N + C * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  obtain ⟨C, hC, linear_functional_bound_of_thresholds⟩ := exists_local_approximation_bound dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hc => ?_⟩
  have hε := S.ok.ε_pos
  have hl := S.analytic_parameter_pos
  have count := mul_le_mul_of_nonneg_right (weighted_volume_bound (w := fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2)
    (fun β => one_le_relation_prime_pow S _) hτ.1 c S.P.N) (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one (S.one_le_valuation_of_integral_ratios t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (relative_error_bound h)).2 (measureReal_nonneg (μ := volume)
    (s := EquivariantDomainMap τ (c + Fintype.card (PolynomialElimination_2.RelationTerm dep)) (S.P.N + Fintype.card (PolynomialElimination_2.RelationTerm dep))))
  have wide : (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * 1 ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (Nat.cast_nonneg _)
  have mab_100 := (linear_forms_mono S τ hc (N₁ := S.P.N + Fintype.card (PolynomialElimination_2.RelationTerm dep)) (by linarith)).trans (linear_functional_bound_of_thresholds S τ c' hτ)
  have small : C * S.P.ε * S.X.analytic_at_of_local_condition S.P ≤ C * 1 * S.X.analytic_at_of_local_condition S.P := by gcongr; exact epsilon_le_one S
  have bound : is_analytic_over_of_involution_preserving S τ (c + Fintype.card (PolynomialElimination_2.RelationTerm dep)) (S.P.N + Fintype.card (PolynomialElimination_2.RelationTerm dep)) ≤ (2 + C) * S.X.analytic_at_of_local_condition S.P := by
    linarith [linear_forms_le_twice_bound S τ c']
  have ideal_height_bound_of_extension := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold is_analytic_over_of_involution_preserving lie_102 LocalMatrixApproximation.polynomial_measure_constant_2 at *
  rw [val_eq_ratio_multiplier] at count
  linarith

variable (S)
theorem mem_homogeneous_system_iff (ω : ι → ℝ) (c : ℝ) (a : PolynomialElimination_2.Mat_100 dep) :
    a ∈ homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      PolynomialElimination_2.weighted_span_value S.p 1 a < S.P.N ∧ PolynomialElimination_2.weighted_span_value S.p ω a ≤ c := by
  have := finite_place_prime_pos S
  simp only [relation_value_eq_sum, Pi.one_apply, one_mul]
  exact and_iff_right fun β => by positivity

theorem valuation_multiplier_product (t : PolynomialElimination_2.RelationTerm dep → ℕ) (b : Submodule (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N)) :
    eta_100 (S.subobject_of_weighted_submodule t b) = Module.finrank (preserves_product_and_polynomial S.p) b * eta_100 (S.one_le_valuation_of_integral_ratios t) := by
  rw [LocalMatrixApproximation.subobject_of_weighted_submodule, column_weight_eq_finrank_mul, LinearEquiv.finrank_map_eq]

theorem weighted_subobject_mono (t : PolynomialElimination_2.RelationTerm dep → ℕ) {b b' : Submodule (preserves_product_and_polynomial S.p) (PolynomialElimination_2.height_parameter_space S.p dep (preserves_product_and_polynomial S.p) S.P.N)} (h : b ≤ b') :
    S.subobject_of_weighted_submodule t b ≤ S.subobject_of_weighted_submodule t b' := exists_multiplier_of_le_of_subset.2 fun v wed_100 => exists_multiplier_of_le_of_subset.1 le_rfl v (Submodule.map_mono h wed_100)

theorem weighted_elimination_submodule_mono (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') : S.weighted_elimination_submodule z T θ ≤ S.weighted_elimination_submodule z T θ' := by
  rw [LocalMatrixApproximation.weighted_elimination_submodule, LocalMatrixApproximation.weighted_elimination_submodule, ← S.h.dist.finite_set_estimate_10 _ S.dimension_le_prime, ← S.h.dist.finite_set_estimate_10 _ S.dimension_le_prime]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans h))

theorem finrank_weighted_elimination_submodule (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (preserves_product_and_polynomial S.p) (S.weighted_elimination_submodule z T θ) : ℝ) = lie_102 S (fun β => exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T) β) θ := by
  rw [LocalMatrixApproximation.weighted_elimination_submodule, PolynomialElimination_2.weighted_span_cardinality_bound, lie_102]
  simp only [coefficient_valuation_eq]
  exact congrArg (fun s : Set (PolynomialElimination_2.Mat_100 dep) => (s.ncard : ℝ)) (Set.ext fun a => (mem_homogeneous_system_iff S _ θ a).symm)

theorem card_le_sum_embedding_bounds (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) : ℝ) ≤
    Module.finrank (preserves_product_and_polynomial S.p) (S.weighted_height_submodule ω γ) + lie_102 S (fun β => ω β.1.1) γ := by
  have fin := affine_open_field_points (w := fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2) fun β => one_le_relation_prime_pow S _
  have total := mem_homogeneous_system_iff S 0 0
  rw [S.card_relation_witnesses, LocalMatrixApproximation.weighted_height_submodule, PolynomialElimination_2.weighted_span_card_bound, lie_102, ← Nat.cast_add, Nat.cast_le]
  refine le_trans (Set.ncard_le_ncard (fun a ha => ?_) (.union ((fin 0 0 S.P.N).subset fun a ha => ?_) (fin _ _ _)))
    (Set.ncard_union_le _ _)
  · have lt := ((total a).1 ha).1
    exact (le_total γ _).imp (fun le => ⟨lt, le⟩) fun le => (mem_homogeneous_system_iff S (fun l => ω l) γ a).2 ⟨lt, le⟩
  · exact (total a).2 ⟨ha.1, by simp [relation_value_eq_sum]⟩

theorem differential_height_eliminant {T : Finset ι} (h : (exists_field_extension_of_integral dep T).Nonempty) : DifferentialHeightData fun β => (exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨fun β => ?_, β, by norm_num [exists_bounded_eliminant_of_invariant_family, hβ]⟩
  by_cases h : β ∈ exists_field_extension_of_integral dep T <;> simp [exists_bounded_eliminant_of_invariant_family, h]

end Ari_102.Pri_101.prime_power_bound_condition.PolynomialMeasure_5
