import P.UniformLocalApproximationCondition_M62012
import P.MemOfCoordinateExtension_M43370
import P.RatioMultiplierMono_M87874
import P.TransformSubmoduleEq_M30928

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.ConstantFamily_1
open Ari_102 Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

namespace FinsuppMeasure
open Ari_102.Pri_101.prime_power_bound_condition.PolynomialMeasure_7
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable (S : LocalMatrixApproximation dep)

theorem measure_sub_inf_le {t t' : PolynomialElimination_2.RelationTerm dep → ℕ} (ht : t ∈ eli_100 (relation_term_weight S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ eli_100 (relation_term_weight S) (3 * S.P.Δ) S.P.Δ) : eta_100 (S.one_le_valuation_of_integral_ratios t) - eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image) ≤ eta_100 (S.one_le_valuation_of_integral_ratios t') := by
  rw [mem_combined_iff (one_le_relation_weight S)] at ht ht'
  have pos : ∀ β, 0 < relation_term_weight S β := fun β => one_pos.trans_le (one_le_relation_weight S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.weighted_integral_bound t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.bounded_range_condition * relation_term_weight S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, hundred_mul_delta_le S, S.eight_le_delta, show S.P.N ≤ S.bounded_range_condition from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.bounded_range_condition := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

theorem bounded_multiplier_of_modular_pairs (a : ℝ) :
    ∑ t ∈ eli_100 (relation_term_weight S) a S.P.Δ, eta_100 (S.one_le_valuation_of_integral_ratios t) = eta_100 (S.m.a.G.fg_adjoin_and_is_transcendence_basis (modular_pairs S a)) := by
  simpa only [top_inf_eq] using (eventual_intersection_bound (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

theorem sum_intersection_measure_le : ∑ t ∈ eli_100 (relation_term_weight S) (2 * S.P.Δ) S.P.Δ, eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image) ≤
    5 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) := by
  simp only [inf_comm _ S.local_bound_matrix_image]
  rw [← eventual_intersection_bound S.graded_witt_action_of_intertwining]
  refine le_trans (ratio_multiplier_mono (inf_le_inf_left _ (S.m.a.G.span_mono_of_nonzero_mem ?_))) S.kernel
  intro d hd _ β
  linarith [(modular_pair_bounds hd β).2, hundred_mul_delta_le S, S.eight_le_delta, show S.P.N ≤ S.bounded_range_condition from Nat.le_ceil _]

theorem card_weight_window_le {a : ℝ} (ha : 0 ≤ a) : (eli_100 (relation_term_weight S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.polynomial_measure_constant_2 := by
  refine (card_elimination_set_le (one_le_relation_weight S) ha (by linarith [S.eight_le_delta])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (add_pow_le_linear_error (by linarith [S.eight_le_delta]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.exi_138]) (by linarith [ultrascale_bounds S, card_mul_bound_nonneg S, S.ok.ε_pos])) S.measure_parameter_pos.le

theorem le_card_weight_window {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.polynomial_measure_constant_2 ≤
      (eli_100 (relation_term_weight S) a S.P.Δ).card := by
  refine le_trans ?_ (product_le_box_card (one_le_relation_weight S) ha (by linarith [S.eight_le_delta]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (linear_error_le_sub_pow _ (by linarith [S.eight_le_delta]) (by linarith [epsilon_le_one_div_hundred S])
    (by linarith [S.ok.exi_138])) S.measure_parameter_pos.le

theorem exists_near_average_measure {η : ℝ} (hη : η = (13 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + 1) * S.P.ε) :
    ∃ t ∈ eli_100 (relation_term_weight S) (2 * S.P.Δ) S.P.Δ, |eta_100 (S.one_le_valuation_of_integral_ratios t) - S.P.r / S.polynomial_measure_constant_2| ≤ 5 * η * (S.P.r / S.polynomial_measure_constant_2) ∧
      eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image) ≤ 5 * η * (S.P.r / S.polynomial_measure_constant_2) := by
  have hΔ := S.eight_le_delta
  have hN := hundred_mul_delta_le S
  have hb := ultrascale_bounds S
  have hb₀ := card_mul_bound_nonneg S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.polynomial_measure_constant_2 := mul_pos (pow_pos (by linarith) _) S.measure_parameter_pos
  have total : S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.polynomial_measure_constant_2 * (S.P.r / S.polynomial_measure_constant_2) =
      S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) := by field_simp [S.measure_parameter_pos.ne']
  have up : 1 + 2 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.polynomial_measure_constant_2) ≤ (eli_100 (relation_term_weight S) a S.P.Δ).card :=
    fun a ha => by linarith [le_card_weight_window S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine weighted_finset_estimate (T₂ := eli_100 (relation_term_weight S) (3 * S.P.Δ) S.P.Δ) (m := fun t => eta_100 (S.one_le_valuation_of_integral_ratios t))
    (k := fun t => eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image)) hV (div_pos S.ok.r_pos S.measure_parameter_pos) (by linarith) (by linarith) hε
    (by linarith) (fun _ => subspace_measure_nonneg_1 _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => measure_sub_inf_le S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [card_weight_window_le S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, bounded_multiplier_of_modular_pairs, hη]
    exact modular_pairs_ratio_bound_1 le_rfl (by linarith)
  · rw [total, bounded_multiplier_of_modular_pairs, hη]
    exact relation_measure_bound (by linarith) (by linarith)
  · rw [total]
    refine (sum_intersection_measure_le S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end FinsuppMeasure

theorem finsupp_integral_comparison : finite_measure_additivity := by
  intro ι _ _ dep S _
  show ∃ t, S.GeneralPosition_1 t (5 * (13 * (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) + 1))
  obtain ⟨t, ht, mass, ker⟩ := FinsuppMeasure.exists_near_average_measure S rfl
  rw [PolynomialMeasure_7.mem_combined_iff (PolynomialMeasure_7.one_le_relation_weight S)] at ht
  have back : S.polynomial_measure_constant_2 * (S.P.r / S.polynomial_measure_constant_2) = S.P.r := mul_div_cancel₀ _ S.measure_parameter_pos.ne'
  have bound : S.polynomial_measure_constant_2 * (5 * ((13 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + 1) * S.P.ε) * (S.P.r / S.polynomial_measure_constant_2)) =
      5 * (13 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.measure_parameter_pos, back]
    exact mul_le_mul_of_nonneg_left mass S.measure_parameter_pos.le
  · exact (mul_le_mul_of_nonneg_left ker S.measure_parameter_pos.le).trans_eq bound

section subspace_weight
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem general_position_constant_nonneg {S : LocalMatrixApproximation dep} {t : PolynomialElimination_2.RelationTerm dep → ℕ} {C₀ : ℝ} (h : S.GeneralPosition_1 t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

theorem intersection_dimension_bound (S : LocalMatrixApproximation dep) {Z : S.Ω.Sub Unit} (h : S.X.Pol_101 S.P ≤ Z) :
    eta_100 (Z ⊓ S.X.M S.P) - eta_100 (S.X.matrix_submodule S.P) ≤ eta_100 (S.m.lift Z) ∧
      eta_100 (S.m.lift Z) ≤ eta_100 (Z ⊓ S.X.M S.P) - eta_100 (S.X.matrix_submodule S.P) + 2 * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  have lower := S.m.value_le_lift Z
  have upper := S.m.multiplier_le_cubic Z
  rw [inf_eq_right.2 (S.matrix_submodule_le_atlas.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) ≤ S.P.ε * (2 * S.X.analytic_at_of_local_condition S.P) :=
    mul_le_mul (by nlinarith [PolynomialCoefficientMeasures.epsilon_le_one S]) S.rank_mul_pow_le_twice_parameter
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.eight_le_delta]) _)) hε.le
  exact ⟨lower, by linarith⟩

theorem bounded_multiplier_of_polynomial_atlas (S : LocalMatrixApproximation dep) : S.X.analytic_at_of_local_condition S.P = eta_100 (S.X.M S.P) - eta_100 (S.X.Pol_101 S.P) := by
  rw [TranslatedThresholdFamily.analytic_at_of_local_condition, Con_101.rel, inf_eq_right.2 S.polynomial_atlas_le]
  rfl
end subspace_weight

theorem finsupp_measure_estimate : finite_measure_product := by
  intro analytic_count_condition ι _ _ dep C₀ S _ t ht
  have count := analytic_count_condition dep
  have hC : 0 ≤ isa_101 (Fintype.card (PolynomialElimination_2.RelationTerm dep)) := by unfold isa_101 is_adic_complete_span_singleton; positivity
  show |Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) * eta_100 (S.one_le_valuation_of_integral_ratios t) - S.X.analytic_at_of_local_condition S.P| ≤
    2 * (isa_101 (Fintype.card (PolynomialElimination_2.RelationTerm dep)) + (1 + isa_101 (Fintype.card (PolynomialElimination_2.RelationTerm dep))) * |C₀| +
      10 * Fintype.card (PolynomialElimination_2.RelationTerm dep)) * S.P.ε * S.X.analytic_at_of_local_condition S.P
  generalize isa_101 (Fintype.card (PolynomialElimination_2.RelationTerm dep)) = C at hC count ⊢
  obtain ⟨low, up⟩ := count S
  have hC₀ := general_position_constant_nonneg ht
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.volume_error_bound
  have h_loc_23216 := PolynomialCoefficientMeasures.rank_mul_box_volume_le S
  have hε := S.ok.ε_pos
  have hε₁ := PolynomialCoefficientMeasures.epsilon_le_one S
  have hr := S.ok.r_pos
  have hm : 0 ≤ eta_100 (S.one_le_valuation_of_integral_ratios t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.card_relation_witnesses]
  set V := volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have h_loc_1940 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.polynomial_measure_constant_2 * eta_100 (S.one_le_valuation_of_integral_ratios t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.polynomial_measure_constant_2 * eta_100 (S.one_le_valuation_of_integral_ratios t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.polynomial_measure_constant_2 * eta_100 (S.one_le_valuation_of_integral_ratios t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep)) * (S.P.ε * (2 * S.X.analytic_at_of_local_condition S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_loc_23216 hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have relation_of_vanishing_specialization := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith

theorem finsupp_measure_bound : finite_measure_projection := by
  intro analytic_count_condition ι _ _ dep C₀ S _ t ht
  have count := analytic_count_condition dep
  have hC : 0 ≤ fueter_polya_constant (Fintype.card (PolynomialElimination_2.RelationTerm dep)) := by unfold fueter_polya_constant is_adic_complete_span_singleton; positivity
  show eta_100 (⊤ : S.m.N.Sub Unit) - eta_100 (((S.one_le_valuation_of_integral_ratios t).pow _).matrix_image_submodule S.relation_witness_row ⊔ S.m.lift (S.X.Pol_101 S.P) : S.m.N.Sub Unit) ≤
    (2 * (fueter_polya_constant (Fintype.card (PolynomialElimination_2.RelationTerm dep)) + 2 * |C₀| + 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep)) + 2) *
      S.P.ε * S.X.analytic_at_of_local_condition S.P
  generalize fueter_polya_constant (Fintype.card (PolynomialElimination_2.RelationTerm dep)) = C at hC count ⊢
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := general_position_constant_nonneg ht
  have image := PolynomialCoefficientMeasures.valuation_rank_difference S t ht.high
  have top := (intersection_dimension_bound S (le_top (a := S.X.Pol_101 S.P))).2
  have constant_arity_term := (intersection_dimension_bound S le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.polynomial_atlas_le] at constant_arity_term
  have l₂ := (abs_le.1 S.volume_error_bound).2
  have h_loc_23216 := PolynomialCoefficientMeasures.rank_mul_box_volume_le S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have uniform_intermediate_valuation_condition_1 : 0 ≤ eta_100 (S.one_le_valuation_of_integral_ratios t) - eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image) := sub_nonneg.2 (subspace_measure_strict_mono.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.polynomial_measure_constant_2 * (eta_100 (S.one_le_valuation_of_integral_ratios t) - eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low uniform_intermediate_valuation_condition_1
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep)) * (S.P.ε * (2 * S.X.analytic_at_of_local_condition S.P)) := by gcongr
  linarith [bounded_multiplier_of_polynomial_atlas S]

theorem finsupp_measure_identity : finite_measure_restriction := by
  intro tot h_loc_17920 ι _ _ dep C₀ S hS t ht Z hO hM
  have hC₂ : 0 ≤ growth_constant (o097893 dep) C₀ := by unfold growth_constant fueter_polya_constant is_adic_complete_span_singleton; positivity
  show |eta_100 (S.exists_compact_nonvanishing_control_1 t Z) - (eta_100 Z - eta_100 (S.X.Pol_101 S.P))| ≤ (fueter_polya_bound_1 (o097893 dep) C₀ + growth_constant (o097893 dep) C₀ + 2) * S.P.ε * S.X.analytic_at_of_local_condition S.P
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot dep C₀ S hS t ht)
  have field_tower_derivation_property_of_uniformity := h_loc_17920 dep C₀ S hS t ht
  have exists_coordinate_basis_extension := PolynomialCoefficientMeasures.intersection_rank_difference S.relation_witness_row ((S.one_le_valuation_of_integral_ratios t).pow _) (S.m.lift Z)
  have below := subspace_measure_strict_mono.monotone (sup_le_sup_left (S.m.mono hO) (((S.one_le_valuation_of_integral_ratios t).pow _).matrix_image_submodule S.relation_witness_row))
  have above := subspace_measure_strict_mono.monotone (le_top (a := ((S.one_le_valuation_of_integral_ratios t).pow _).matrix_image_submodule S.relation_witness_row ⊔ S.m.lift Z))
  obtain ⟨u₁, finite_index_system_data⟩ := intersection_dimension_bound S (le_top (a := S.X.Pol_101 S.P))
  obtain ⟨z₁, z₂⟩ := intersection_dimension_bound S hO
  rw [S.m.lift_top, top_inf_eq] at u₁ finite_index_system_data
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [matrix_bounds_of_pow] at exists_coordinate_basis_extension
  have pos : 0 ≤ growth_constant (o097893 dep) C₀ * S.P.ε * S.X.analytic_at_of_local_condition S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.analytic_parameter_pos.le
  rw [LocalMatrixApproximation.exists_compact_nonvanishing_control_1, abs_le]
  constructor <;> linarith [bounded_multiplier_of_polynomial_atlas S]

end w_arith.E.ConstantFamily_1
