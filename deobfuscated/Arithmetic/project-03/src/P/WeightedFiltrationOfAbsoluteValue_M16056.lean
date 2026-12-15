module
public import P.DedekindIntegralityCondition_M09629
public import P.LogNormCondition_M55717
public import P.IntermediateFieldDegreeBound_M20973
public import P.PolynomialExtensionConclusion_M80690

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel Finset

open Classical in
def tangent_minor_condition : Prop := absolute_height_condition_2 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  IsCurveFunctionField k K → ∀ 𝓑 : Med_100 k K, 𝓑.Smooth_1 → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M) (o : M) (a₀ a₁ : 𝓑.sta_100), o ∉ Set.range j → a₀ ≠ a₁ →
    ∀ (h_arg_1553 : M → Finset P.L) (h_loc_11587 h_loc_24292 : Finset K),
    (∀ i, ∀ u ∈ h_arg_1553 i, u ∈ P.fg_adjoin_and_is_transcendence_basis (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) →
    (∀ u ∈ h_loc_11587, 𝓑.D u ≠ 0) → (∀ u ∈ h_loc_24292, 𝓑.D u ≠ 0) → ∃ Ξ h_arg_3910 : M → Finset P.L,
      derivation_finset_family_compatibility (P.pd ∘ Sum.inr) Ξ ∧ derivation_finset_family_compatibility (P.pd ∘ Sum.inr) h_arg_3910 ∧
      (∀ i, h_arg_1553 i ∪ (h_loc_11587 ∪ h_loc_24292).map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ Ξ i ∩ h_arg_3910 i) ∧
      (∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ h_arg_3910 i) ∧
      (∀ i ∉ insert o (Set.range j), tangent_minor_cross_identity P j o a₀ a₁ i ∈ Ξ i) ∧
      ∀ i, ∀ u ∈ Ξ i ∪ h_arg_3910 i, u ∈ h_arg_1553 i ∨ (∃ f ∈ h_loc_11587 ∪ h_loc_24292, u = P.x (.inr i) f) ∨
        (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨
          (i ∉ insert o (Set.range j) ∧ u = tangent_minor_cross_identity P j o a₀ a₁ i)

def weighted_filtration_of_absolute_value : Prop := ∀ (F M : Type) [Field F] [CharZero F] [Fintype M] (L : ℕ) (w : AbsoluteValue F ℝ)
  (μ : M → ℝ) (ν θ : ℝ), (∀ i, 0 < μ i) → 1 ≤ ν → 1 ≤ θ → (IsNonarchimedean w ∨ 2 ≤ θ) →
    (∀ j : ℕ, j ≤ L → w (j : F)⁻¹ ≤ θ) →
      ∃ S : WeightedRingFiltration F M L, ∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ

variable (G : ℕ → ℕ)

def absolute_value_condition_9 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : Med_100 F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H₀ H : ℝ) (q : 𝓑.sta_100 → poi_100 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M) (o : M) (a₀ a₁ : 𝓑.sta_100), Sized_1 𝓑 P₀ y g H₀ → H₀ ≤ H →
    (∀ b, Int_103 𝓑 y H (q b)) → Moc_102 𝓑 q → Fintype.card M ≤ g → o ∉ Set.range j → a₀ ≠ a₁ →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (B : Set (poi_100 F K)),
      n + 𝒰.card ≤ G g ∧ (∀ f, SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H₀)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ Quo_100 (G g) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧ B.encard ≤ G g ∧
      ∀ (x : M → poi_100 F K) (z : FieldValuedPoint P.L F), (∀ i, x i ∉ B ∧ Int_103 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        CompatiblePointEvaluation P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
          (Matrix.of fun b c => value_1 (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (dual_number_eval_1 P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (dual_number_eval_1 P j a₀ i) ≠ 0 ∧ z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) ≠ 0 ∧
            ∀ i' ∉ insert o (Set.range j), i ≠ i' → z.val (tangent_minor_cross_identity P j o a₀ a₁ i) ≠ z.val (tangent_minor_cross_identity P j o a₀ a₁ i')

def local_height_condition_23 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : Med_100 F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.sta_100 → poi_100 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M), Sized_1 𝓑 P₀ y g H₀ → H₀ ≤ H → (∀ b, Int_103 𝓑 y H (q b)) →
    Moc_102 𝓑 q → Fintype.card M ≤ g →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (S : Finset F) (Ξ : M → Finset P.L) (c : 𝓑.sta_100 → F)
      (h : M → P.L) (m : 𝓑.sta_100 → ℕ) (e : 𝓑.sta_100 → 𝓑.sta_100 → ℕ) (r N : ℕ) (B : Set (poi_100 F K)),
      n + 𝒰.card ≤ G (g + k) ∧ (∀ f, SubmoduleLimitModel F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ Quo_100 (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
      (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 ∧ u ∈ P.fg_adjoin_and_is_transcendence_basis {.inr i}) ∧
      (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.sta_100 * m a) ∧ (∀ i, h i ∈ 𝒰) ∧ 0 < r ∧
      0 < N ∧ N ≤ 2 ^ G (g + k) ∧ B.encard ≤ G g ∧
      ∀ (x : M → poi_100 F K) (z : FieldValuedPoint P.L F), (∀ i, x i ∉ B ∧ Int_103 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        CompatiblePointEvaluation P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) → ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ S, w s ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤
              max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
            ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
              w (c a * z.val (dual_number_eval_1 P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
          (IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) → w (N : F) = 1 →
            (∀ i a, w (z.val (exi_110 P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (complex_matrix_coefficient P j a b) ^ m a) ≤
              ∏ b', μ (j b') ^ e a b')

def absolute_value_comparison_27 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : Med_100 F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H₀ : ℝ), Sized_1 𝓑 P₀ y g H₀ → 2 ≤ prime_matrix_condition_of_siegel_geometry F K →
    ∃ (h_loc_11587 : Finset K) (S₀ : Finset F) (B : Set (poi_100 F K)), h_loc_11587.card + S₀.card ≤ G g ∧
      (∀ u ∈ h_loc_11587, 𝓑.D u ≠ 0 ∧ SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H₀)) u) ∧ (∀ s ∈ S₀, s ≠ 0 ∧ ht s ≤ G g * (1 + H₀)) ∧
      B.encard ≤ G g ∧ ∀ (L : Type) [Field L] [Algebra F L] (D : Derivation F L L) (ι : K →ₐ[F] L)
        (z : FieldValuedPoint L F) (O : poi_100 F K) (S : Finset L) (E : ℝ), O ∉ B →
        (∀ f ∈ O.1, ι f ∈ z.A ∧ z.val (ι f) = value_1 O f) →
        (∀ s : F, algebraMap F L s ∈ z.A ∧ z.val (algebraMap F L s) = s) → (∀ f, D (ι f) = ι (𝓑.D f)) →
        (∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) → (∀ u ∈ h_loc_11587, u ∈ O.1 ∧ 𝓑.D u ∈ O.1 ∧ value_1 O u ≠ 0) →
        (∀ s ∈ S₀, algebraMap F L s ∈ S) → 0 ≤ E →
        projective_point_field_condition (fun _ : Unit => D) z S (fun _ => h_loc_11587.map ⟨ι, ι.injective⟩) E →
          ht (value_1 O 𝓑.t) + ht (value_1 O y) ≤ G g * (1 + H₀ + E)

def number_field_norm_condition_3 : Prop := iterate_and_jump_growth_laws → bombieri_lang_height_conjecture_1 → ded_100 → absolute_value_valuation_compatibility_13 → absolute_height_condition_2 →
  ∀ G G', Lift G G' → chart_representation_and_extension_laws G → absolute_value_condition_9 G'

def archimedean_height_condition_4 : Prop := weighted_filtration_of_absolute_value → w_arith.quadratic_field_conjugate_height_bound.Frame.Local_1.finite_place_log_sum_nat_inv → iterate_and_jump_growth_laws → valuation_comparison_condition_5 → absolute_value_bound_4 →
  valuation_normalization_3 → reduced_period_basis_and_differential_laws → absolute_value_valuation_compatibility_13 → weighted_filtration_polynomial_system_condition → weighted_polynomial_filtration_extension → ∀ G G', Lift G G' → chart_representation_and_extension_laws G →
    absolute_value_bound_condition_5 G → absolute_height_condition G → global_height_bound G → monomial_coeff_membership_condition G → growth_window_condition G → local_height_condition_23 G'

def number_field_height_condition_14 : Prop := iterate_and_jump_growth_laws → ded_100 → reduced_period_basis_and_differential_laws → ∀ G G', Lift G G' → chart_representation_and_extension_laws G → absolute_value_bound_condition_5 G →
  absolute_value_comparison_27 G'

def number_field_absolute_value_condition_15 : Prop := w_arith.quadratic_field_conjugate_height_bound.Frame.Local_1.polynomial_extension_conclusion →
  w_arith.quadratic_field_conjugate_height_bound.Frame.Local_1.finite_place_log_sum_nat_inv → w_arith.tower_pairing_criterion.finite_feature_condition.log_norm_condition → w_arith.tower_pairing_criterion.finite_feature_condition.ultrametric_norm_condition →
  w_arith.tower_pairing_criterion.finite_feature_condition.ultrametric_log_bound → w_arith.tower_pairing_criterion.finite_feature_condition.nonarchimedean_weighted_minor_bound → w_arith.tower_pairing_criterion.finite_feature_condition.intermediate_field_degree_bound → tangent_minor_condition → weighted_filtration_of_absolute_value → number_field_norm_condition_3 → archimedean_height_condition_4 →
    number_field_height_condition_14 → extension_of_number_fields_condition

end Corollaries_1.Curves_1
