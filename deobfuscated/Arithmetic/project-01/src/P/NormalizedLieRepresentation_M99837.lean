import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem PrimeTestData.WeightedRepresentativeFamily.weighted_representative_bound (hR : finite_prime_condition_6) {a : PrimeTestData K dep τ} (hK : K.ScaleSeparationBounds_1) (V : a.WeightedRepresentativeFamily)
    {g : configuration_permutation_subgroup} {z : ι → ℤ} {s t : FilteredNilpotentGenerators dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : uniform_polynomial_criterion (permute_configuration g a.F) (G.exists_fraction_of_adjoin_eq dep z a.F) K.π) :
    K.LieRepresentationData (G.exists_fraction_of_adjoin_eq dep z a.F) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.eval_append_rename_right 52) 90 1 := by
  have L := hR K hK (NormalizedWeightCoordinates dep)
  have h₁ := L.mv a.F _ _ _ _ _ g a.finite_index_condition_3.1 (V.rep s t hst).2.1
  have h₂ := L.off _ _ _ _ _ 99 _ hoff h₁
  have h₃ := L.mono _ _ _ _ _ _ 90 _ 1 h₂ (hK.weighted_valuation_bound (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₃

theorem PrimeTestData.WeightedRepresentativeFamily.normalized_lie_representation (hS : arithmetic_matrix_condition_7) {a : PrimeTestData K dep τ} (hK : K.ScaleSeparationBounds_1)
    (h_loc_24376 : ValuativeRankOneBounds K dep τ) (V : a.WeightedRepresentativeFamily) {g : configuration_permutation_subgroup} {z : ι → ℤ} {s t : FilteredNilpotentGenerators dep → ℝ≥0} (l : ℤ)
    (hw : is_profile_comparison s t)
    (h : K.LieRepresentationData (G.exists_fraction_of_adjoin_eq dep z a.F) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.eval_append_rename_right 52) 90 1) :
    a.weighted_residue_bound (exists_bounded_metric_extension A g ((V.x s t).step l)) (a.specializes_of_normalized_monomials z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK h_loc_24376 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem core_compatibility_holds : disjoint_blocks_core_compatibility := by
  intro _ hR hF hS hO A d n ι _ _ K dep τ a hK h_loc_24376 V
  have exists_full_root_presentation : ∀ (g : configuration_permutation_subgroup) z s t (l : ℤ), is_profile_comparison s t → uniform_polynomial_criterion (permute_configuration g a.F) (G.exists_fraction_of_adjoin_eq dep z a.F) K.π →
      a.weighted_residue_bound (exists_bounded_metric_extension A g ((V.x s t).step l)) (a.specializes_of_normalized_monomials z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.weighted_residue_bound (exists_bounded_metric_extension A g ((V.x s t).step l)) (a.specializes_of_normalized_monomials 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := V.weighted_representative_bound hR hK hw.1 hoff
    refine ⟨V.normalized_lie_representation hS hK h_loc_24376 l hw hrp, fun hle => V.normalized_lie_representation hS hK h_loc_24376 l hw ?_⟩
    have h₀ := (hF K a.F z s t _ _ _ _ _ fun β => Or.inl (hle β)).1 hrp
    exact (hF K a.F 0 s t _ _ _ _ _ fun β => Or.inr rfl).2 h₀
  refine ⟨exists_full_root_presentation, fun x hx => ⟨(exists_full_root_presentation (a.mv x.y) x.y x.s x.t _ hx.2 (a.polynomial_comparison_5 x.y hx.1)).1, ?_⟩⟩
  have hrp := V.weighted_representative_bound hR hK hx.2.1 (a.polynomial_comparison_5 x.y hx.1)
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

end w_arith.E.RationalUltrascale
