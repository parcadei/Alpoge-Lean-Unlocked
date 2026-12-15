module

public import P.OneLeValuationOfIntegralRatios_M06566
import P.TransformSubmoduleEq_M30928

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace LocalMatrixApproximation
variable (S : LocalMatrixApproximation dep) (t : PolynomialElimination_2.RelationTerm dep → ℕ)
theorem compact_control_inf (Z : S.Ω.Sub Unit) {Z' : S.Ω.Sub Unit} (h : S.X.Pol_101 S.P ≤ Z') :
    S.exists_compact_nonvanishing_control_1 t (Z ⊓ Z') = S.exists_compact_nonvanishing_control_1 t Z ⊓ S.exists_compact_nonvanishing_control_1 t Z' := by
  unfold exists_compact_nonvanishing_control_1
  rw [S.m.lift_inf Z Z' (S.matrix_submodule_le_atlas.trans h),
    (PolynomialCoefficientMeasures.matrix_image_galois_connection S.relation_witness_row).u_inf, inf_inf_distrib_left]
theorem card_relation_witnesses : (Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) : ℝ) =
    (homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card,
    Nat.card_congr (α := FiniteRelationWitnesses S.p dep S.P.N)
      (Equiv.subtypeEquivRight fun _ => PolynomialCoefficientMeasures.mem_homogeneous_system_iff.symm)]

private theorem GeneralPosition_1.nonneg_of_invariant_approximation {S : LocalMatrixApproximation dep} {t : PolynomialElimination_2.RelationTerm dep → ℕ} {C₀ : ℝ}
    (h : S.GeneralPosition_1 t C₀) : 0 ≤ C₀ := by
  nlinarith [(abs_nonneg _).trans h.mass, mul_pos S.ok.ε_pos S.ok.r_pos]

private theorem lift_value_bounds {Z : S.Ω.Sub Unit} (h : S.X.Pol_101 S.P ≤ Z) :
    eta_100 (Z ⊓ S.X.M S.P) - eta_100 (S.X.matrix_submodule S.P) ≤ eta_100 (S.m.lift Z) ∧
      eta_100 (S.m.lift Z) ≤ eta_100 (Z ⊓ S.X.M S.P) - eta_100 (S.X.matrix_submodule S.P) + 2 * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  have hK := inf_eq_right.2 (S.matrix_submodule_le_atlas.trans h)
  have hε := S.ok.ε_pos.le
  have hr := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.eight_le_delta] : (0 : ℝ) ≤ S.P.Δ)
    (Fintype.card (PolynomialElimination_2.RelationTerm dep)))
  refine ⟨hK ▸ S.m.value_le_lift Z, (hK ▸ S.m.multiplier_le_cubic Z).trans ?_⟩
  nlinarith [mul_le_mul (by nlinarith [PolynomialCoefficientMeasures.epsilon_le_one S] : S.P.ε ^ 2 ≤ S.P.ε)
    S.rank_mul_pow_le_twice_parameter hr hε]

private theorem analytic_invariant_eq_rank_difference : S.X.analytic_at_of_local_condition S.P = eta_100 (S.X.M S.P) - eta_100 (S.X.Pol_101 S.P) := by
  rw [TranslatedThresholdFamily.analytic_at_of_local_condition, Con_101.rel, inf_eq_right.2 S.polynomial_atlas_le]; rfl
end LocalMatrixApproximation

theorem lie_word_functional_of_graph_condition (dep : ι → ℕ) (C₀ : ℝ) : AbelianUniformization dep fun S C => ∀ t, S.GeneralPosition_1 t C₀ →
    |Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) * eta_100 (S.one_le_valuation_of_integral_ratios t) - S.X.analytic_at_of_local_condition S.P| ≤
      C * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  obtain ⟨C, hC, count⟩ := PolynomialCoefficientMeasures.exists_volume_card_bound dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep)), 1,
    by positivity, one_pos, fun S _ t ht => ?_⟩
  rw [S.card_relation_witnesses, abs_of_nonneg ht.nonneg_of_invariant_approximation]
  set V := volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N)
  set b := (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ)
  set g := eta_100 (S.one_le_valuation_of_integral_ratios t)
  have hg : 0 ≤ g := bottom_weight_eq_zero (M := S.m.N) (ι := Unit) ▸ subspace_measure_strict_mono.monotone bot_le
  have hV : 0 ≤ V := measureReal_nonneg
  obtain ⟨n₁, n₂⟩ := count S
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.volume_error_bound
  have hε := S.ok.ε_pos; have := S.ok.r_pos; have h1 := PolynomialCoefficientMeasures.epsilon_le_one S
  have h0 : 0 ≤ b := Nat.cast_nonneg _
  have hC₀ := ht.nonneg_of_invariant_approximation
  have e := mul_le_mul_of_nonneg_left (PolynomialCoefficientMeasures.rank_mul_box_volume_le S) hε.le
  rw [abs_le]; constructor
  · nlinarith [mul_le_mul_of_nonneg_right n₁ hg, mul_le_mul_of_nonneg_left m₁ hV,
      mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + C₀ + C * C₀ + 10 * b),
      (by positivity : 0 ≤ (C + C * C₀) * (S.P.ε * (S.P.r * V)))]
  · nlinarith [mul_le_mul_of_nonneg_right n₂ hg,
      mul_le_mul_of_nonneg_left m₂ (by positivity : 0 ≤ (1 + C * S.P.ε) * V),
      mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C * (C₀ * S.P.ε * S.P.r * V)),
      mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + C₀ + C * C₀ + 10 * b)]

private theorem lifted_join_measure_bound (dep : ι → ℕ) (C₀ : ℝ) : AbelianUniformization dep fun S C => ∀ t, S.GeneralPosition_1 t C₀ →
    eta_100 (⊤ : S.m.N.Sub Unit) - eta_100 (((S.one_le_valuation_of_integral_ratios t).pow _).matrix_image_submodule S.relation_witness_row ⊔ S.m.lift (S.X.Pol_101 S.P) :
      S.m.N.Sub Unit) ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  obtain ⟨C, hC, count⟩ := PolynomialCoefficientMeasures.exists_auxiliary_volume_bound dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep)) + 2, 1,
    by positivity, one_pos, fun S _ t ht => ?_⟩
  rw [abs_of_nonneg ht.nonneg_of_invariant_approximation]
  obtain ⟨V', c₁, c₂, c₃, c₄⟩ := count S
  set V := volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N)
  set b := (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ)
  have hk : eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image) ≤ eta_100 (S.one_le_valuation_of_integral_ratios t) := subspace_measure_strict_mono.monotone inf_le_left
  have prime_degree_bounds_map_cast_int_matrix := PolynomialCoefficientMeasures.valuation_rank_difference S t ht.high
  have top := (S.lift_value_bounds (le_top : S.X.Pol_101 S.P ≤ ⊤)).2
  have low := (S.lift_value_bounds le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.polynomial_atlas_le] at low
  obtain ⟨m₁, -⟩ := abs_le.1 ht.mass
  obtain ⟨-, l₂⟩ := abs_le.1 S.volume_error_bound
  have hε := S.ok.ε_pos; have := S.ok.r_pos; have hC₀ := ht.nonneg_of_invariant_approximation
  have h0 : 0 ≤ b := Nat.cast_nonneg _
  have e := mul_le_mul_of_nonneg_left (PolynomialCoefficientMeasures.rank_mul_box_volume_le S) hε.le
  nlinarith [S.analytic_invariant_eq_rank_difference, ht.ker, mul_le_mul_of_nonneg_right c₁ (sub_nonneg.2 hk),
    mul_le_mul_of_nonneg_left c₄ S.ok.r_pos.le,
    mul_le_mul_of_nonneg_left c₃ (by positivity : 0 ≤ C₀ * S.P.ε * S.P.r),
    mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + 2 * C₀ + 10 * b),
    mul_le_mul_of_nonneg_left (show S.P.r - 2 * (C₀ * S.P.ε * S.P.r) ≤
      S.polynomial_measure_constant_2 * (eta_100 (S.one_le_valuation_of_integral_ratios t) - eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image)) by linarith [ht.ker]) c₂]

theorem analytic_chart_error_bound (dep : ι → ℕ) (C₀ : ℝ) : AbelianUniformization dep fun S C => ∀ t, S.GeneralPosition_1 t C₀ → ∀ Z,
    S.X.Pol_101 S.P ≤ Z → Z ≤ S.X.M S.P →
    |eta_100 (S.exists_compact_nonvanishing_control_1 t Z) - (eta_100 Z - eta_100 (S.X.Pol_101 S.P))| ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := lie_word_functional_of_graph_condition dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, h_loc_17920⟩ := lifted_join_measure_bound dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hε t ht Z hO hM => ?_⟩
  have exists_coordinate_basis_extension := PolynomialCoefficientMeasures.intersection_rank_difference S.relation_witness_row ((S.one_le_valuation_of_integral_ratios t).pow _) (S.m.lift Z)
  rw [matrix_bounds_of_pow] at exists_coordinate_basis_extension
  have mono : eta_100 (((S.one_le_valuation_of_integral_ratios t).pow _).matrix_image_submodule S.relation_witness_row ⊔ S.m.lift (S.X.Pol_101 S.P) : S.m.N.Sub Unit) ≤
      eta_100 (((S.one_le_valuation_of_integral_ratios t).pow _).matrix_image_submodule S.relation_witness_row ⊔ S.m.lift Z : S.m.N.Sub Unit) :=
    subspace_measure_strict_mono.monotone (sup_le_sup_left (S.m.mono hO) _)
  have up := subspace_measure_strict_mono.monotone
    (le_top : (((S.one_le_valuation_of_integral_ratios t).pow _).matrix_image_submodule S.relation_witness_row ⊔ S.m.lift Z : S.m.N.Sub Unit) ≤ ⊤)
  have top := S.lift_value_bounds (le_top : S.X.Pol_101 S.P ≤ ⊤)
  have z := S.lift_value_bounds hO
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 hM] at z
  have t₁ := abs_le.1 (tot S (hε.trans (min_le_left _ _)) t ht)
  have c := h_loc_17920 S (hε.trans (min_le_right _ _)) t ht
  have := S.ok.ε_pos; have := S.analytic_parameter_pos
  rw [abs_le, LocalMatrixApproximation.exists_compact_nonvanishing_control_1]; constructor <;> nlinarith [S.analytic_invariant_eq_rank_difference, top.1, top.2, z.1, z.2]

end Ari_102.Pri_101.prime_power_bound_condition
