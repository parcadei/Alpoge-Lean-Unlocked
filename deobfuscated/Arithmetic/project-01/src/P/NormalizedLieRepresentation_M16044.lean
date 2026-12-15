import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply is_profile_comparison)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem polynomial_criterion_permute (hR : finite_prime_condition_6) (hF : block_frame_and_weight_action_laws) {a : PrimeTestData K dep τ} (hK : K.ScaleSeparationBounds_1)
    (V : a.WeightedRepresentativeFamily) {g : configuration_permutation_subgroup} {z : ι → K.C → ℤ} {s t : FilteredNilpotentGenerators dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : uniform_polynomial_criterion (permute_configuration g a.F) (cont_diff_at_complex_linear_apply (weight_coordinate_operator K dep z) a.F) K.π) :
    K.LieRepresentationData a.F (normalized_weight_polynomial K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.eval_append_rename_right 52)
      90 1 := by
  obtain ⟨h₀, -, -, positive_matrix_family_data, -⟩ := (hF K).2 dep z 0
  rw [h₀, zero_add] at positive_matrix_family_data
  have h_loc_8203 : uniform_polynomial_criterion (permute_configuration g a.F) (cont_diff_at_complex_linear_apply (weight_coordinate_operator K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have h₁ := (hR K hK a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep))).carry a.F (weight_coordinate_operator K dep z) (normalized_weight_polynomial K dep z) g
    (G.wt dep s t) (V.x s t) (K.eval_append_rename_right 60) 99 1 1 a.finite_index_condition_3.1 h_loc_8203 positive_matrix_family_data (V.rep s t hst).2.1
  have h₂ := (hR K hK a.F (normalized_weight_polynomial K dep z)).mono _ _ _ _ _ 90 _ 1 h₁
    (hK.weighted_valuation_bound (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₂

private theorem normalized_lie_representation (hS : arithmetic_matrix_condition_7) {a : PrimeTestData K dep τ} (hK : K.ScaleSeparationBounds_1)
    (h_loc_24376 : ValuativeRankOneBounds K dep τ) (V : a.WeightedRepresentativeFamily) {g : configuration_permutation_subgroup} {z : ι → K.C → ℤ} {s t : FilteredNilpotentGenerators dep → ℝ≥0} (l : ℤ)
    (hw : is_profile_comparison s t)
    (h : K.LieRepresentationData a.F (normalized_weight_polynomial K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t)
      ((1 : ℕ) * K.eval_append_rename_right 52) 90 1) :
    a.weighted_residue_bound (A.exists_bounded_metric_extension g ((V.x s t).step l)) (specializes_of_normalized_monomials K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK h_loc_24376 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem core_compatibility_holds : disjoint_blocks_core_compatibility := by
  intro hR hF hP hS hO A n ι _ _ K dep τ a hK h_loc_24376 V
  have exists_full_root_presentation : ∀ (g : configuration_permutation_subgroup) z s t (l : ℤ), is_profile_comparison s t →
      uniform_polynomial_criterion (permute_configuration g a.F) (cont_diff_at_complex_linear_apply (weight_coordinate_operator K dep z) a.F) K.π →
      a.weighted_residue_bound (A.exists_bounded_metric_extension g ((V.x s t).step l)) (specializes_of_normalized_monomials K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.weighted_residue_bound (A.exists_bounded_metric_extension g ((V.x s t).step l)) (specializes_of_normalized_monomials K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := polynomial_criterion_permute hR hF hK V hw.1 hoff
    refine ⟨normalized_lie_representation hS hK h_loc_24376 V l hw hrp, fun hle => normalized_lie_representation hS hK h_loc_24376 V l hw ?_⟩
    exact hP K hK a.F z 0 s t _ _ _ _ _ (fun β => Or.inl (hle β)) hrp
  have hadm : ∀ x, a.AffineRelationSystem x → embedding_exponent_bound K a.q a.InvolutionPreservingRepresentation 2 x.y := fun x hx l I =>
    (hx.1 l I).trans (by gcongr; norm_num)
  refine ⟨exists_full_root_presentation, fun x hx => ⟨(exists_full_root_presentation (a.mv x.y) x.y x.s x.t _ hx.2 (a.polynomial_comparison_5 x.y (hadm x hx))).1,
    ?_⟩⟩
  have hrp := polynomial_criterion_permute hR hF hK V hx.2.1 (a.polynomial_comparison_5 x.y (hadm x hx))
  have h_mem_156 := V.exists_group_factorization x.s x.t x.β
  have hb : |((V.norm_kronecker_eq_mul x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.eval_append_rename_right 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [h_mem_156.1, h_mem_156.2]
  have h₁ := hS a hK h_loc_24376 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.eval_append_rename_right 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
    field_simp [hK.eventually_lambda_pos.ne', (hK.prime_pow_pos 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.prime_pow_pos 4) (hK.base_pow_mono (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.eval_append_rename_right 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK h_loc_24376 _ (V.val x) _ (V.exists_integral_tuple_of_valuation_bound x) _ _ _ _ h₁).1 hle le_rfl

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
