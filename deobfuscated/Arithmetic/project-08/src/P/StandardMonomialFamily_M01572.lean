module
public import P.WeightedFiltrationOfAbsoluteValue_M16056
public import P.ReducedPeriodEntry_M52602

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel Finset

section h_arg_3077
variable (G : ℕ → ℕ)

def absolute_value_condition_17 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : Med_100 F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.sta_100 → poi_100 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M), Sized_1 𝓑 P₀ y g H₀ → H₀ ≤ H → (∀ b, Int_103 𝓑 y H (q b)) →
    Moc_102 𝓑 q → Nonempty 𝓑.sta_100 → Fintype.card M ≤ g →
    ∃ (n : ℕ) (Φ : Fin n → K) (Λ : Finset K) (𝒰 : Finset P.L) (S : Finset F) (Ξ : M → Finset P.L)
      (h : M → P.L) (r N : ℕ) (B : Set (poi_100 F K)),
      n + 𝒰.card ≤ G (g + k) ∧ (∀ f, SubmoduleLimitModel F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      Λ.card ≤ G g ∧ (∀ f ∈ Λ, (∃ f', Φ f' = f) ∧ SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H)) f) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ Quo_100 (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
      (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 ∧ u ∈ P.fg_adjoin_and_is_transcendence_basis {.inr i}) ∧
      (∀ i, h i ∈ 𝒰) ∧ 0 < r ∧
      0 < N ∧ N ≤ 2 ^ G (g + k) ∧ B.encard ≤ G g ∧
      ∀ (x : M → poi_100 F K) (z : FieldValuedPoint P.L F), (∀ i, x i ∉ B ∧ Int_103 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        CompatiblePointEvaluation P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
        ∃ (c : 𝓑.sta_100 → F) (m : 𝓑.sta_100 → ℕ) (e : 𝓑.sta_100 → 𝓑.sta_100 → ℕ),
        (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.sta_100 * m a) ∧ ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ S, w s ≤ ν) → (∀ i, ∀ f ∈ Λ, w (value_1 (x i) f) ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤
              max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
            ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
              w (c a * z.val (dual_number_eval_1 P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
          (IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) → w (N : F) = 1 →
            (∀ i a, w (z.val (exi_110 P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (complex_matrix_coefficient P j a b) ^ m a) ≤
              ∏ b', μ (j b') ^ e a b')

end h_arg_3077

def local_absolute_value_estimate_1 : Prop := weighted_filtration_of_absolute_value → w_arith.quadratic_field_conjugate_height_bound.Frame.Local_1.finite_place_log_sum_nat_inv → iterate_and_jump_growth_laws → valuation_comparison_condition_5 → absolute_value_bound_4 →
  valuation_normalization_3 → reduced_period_basis_and_differential_laws → absolute_value_valuation_compatibility_13 → weighted_filtration_polynomial_system_condition → weighted_polynomial_filtration_extension → ∀ G G', Lift G G' → chart_representation_and_extension_laws G →
    absolute_value_bound_condition_5 G → absolute_height_condition G → global_height_bound G → monomial_coeff_membership_condition G → growth_window_condition G → absolute_value_condition_17 G'

def local_height_bound_2 : Prop := w_arith.quadratic_field_conjugate_height_bound.Frame.Local_1.polynomial_extension_conclusion →
  w_arith.quadratic_field_conjugate_height_bound.Frame.Local_1.finite_place_log_sum_nat_inv → w_arith.tower_pairing_criterion.finite_feature_condition.log_norm_condition → w_arith.tower_pairing_criterion.finite_feature_condition.ultrametric_norm_condition →
  w_arith.tower_pairing_criterion.finite_feature_condition.ultrametric_log_bound → w_arith.tower_pairing_criterion.finite_feature_condition.nonarchimedean_weighted_minor_bound → w_arith.tower_pairing_criterion.finite_feature_condition.intermediate_field_degree_bound → tangent_minor_condition → weighted_filtration_of_absolute_value → number_field_norm_condition_3 → local_absolute_value_estimate_1 →
    number_field_height_condition_14 → extension_of_number_fields_condition


section h_arg_12910
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : Med_100 F K}

open Classical in
def standard_monomial_family (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ Empty)) (z : FieldValuedPoint P.L F) (D₀ D₁ : ℕ) :
    Finset (MvPolynomial 𝓑.sta_100 F) :=
  ((Finset.range (Fintype.card 𝓑.sta_100 + 1)) ×ˢ (Finset.Icc D₀ D₁)).image fun p =>
    projective_functional z (standard_monomial_polynomial_1 P p.1 p.2) ^ (D₁.factorial ^ 2 / p.2 ^ 2)
end h_arg_12910

def absolute_value_growth_condition_1 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : Med_100 F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.sta_100 → poi_100 F K)
  (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ Empty)) (z : FieldValuedPoint P.L F), Sized_1 𝓑 P₀ y g H → (∀ j, Int_103 𝓑 y H (q j)) →
    Moc_102 𝓑 q → CompatiblePointEvaluation P z (Sum.elim q Empty.elim) → 1 ≤ D₀ →
      TranslationInvariantForms ⊥ ((G (g + D₀)).factorial ^ 2) (standard_monomial_family P z D₀ (G (g + D₀)))

def absolute_value_growth_of_absolute_height : Prop := valuation_normalization_3 → ∀ G : ℕ → ℕ, absolute_height_condition G → absolute_value_growth_condition_1 G

def archimedean_bound_3 : Prop := weighted_filtration_polynomial_system_condition → weighted_polynomial_filtration_extension → ∀ (F M J A : Type) [Field F] [CharZero F]
  [Fintype J] (L : ℕ) (S : WeightedRingFiltration F M L) (wt : J → M → ℤ) (u : J → A → F) (H : MvPolynomial A F) (ρ : ℝ)
  (l n p : ℕ), (map_of_equiv_add_smul u H).support.card ≤ 2 ^ n →
    (∀ β, (map_of_equiv_add_smul u H).coeff β ∈ S.V (β.sum fun j k => k • wt j) ρ l) →
      ∀ β, (map_of_equiv_add_smul u (H ^ p)).coeff β ∈ S.V (β.sum fun j k => k • wt j) (p * ρ) (p * (l + n))

def nonarchimedean_bound : Prop := ded_100 → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : Med_100 F K) (q : 𝓑.sta_100 → poi_100 F K) (M : Type) [DecidableEq M] [Fintype M] (x : M → poi_100 F K)
  (Γ : Finset K) (L : ℕ) (S : WeightedRingFiltration F M L) (w : AbsoluteValue F ℝ) (μ : M → ℝ) (ν θ : ℝ),
    (∀ i, 0 < μ i) → 1 ≤ ν → 1 ≤ θ → (∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ) →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) →
    (∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (value_1 (x i) f) ≤ ν ∧ ∀ m < L, 𝓑.D^[m] f ≠ 0 →
      value_1 (x i) (𝓑.D^[m] f) ≠ 0 ∧ w (value_1 (x i) (𝓑.D^[m + 1] f) / value_1 (x i) (𝓑.D^[m] f)) ≤ μ i) →
    (∀ i (c : F), (∃ l ≠ i, c = value_1 (x l) 𝓑.t) ∨ (∃ j, c = value_1 (q j) 𝓑.t) ∨
      (∃ e ≤ Fintype.card 𝓑.sta_100, c = (e : ℕ)) → value_1 (x i) 𝓑.t ≠ c ∧ w (value_1 (x i) 𝓑.t - c)⁻¹ ≤ μ i) →
      PeriodDerivativeBounds 𝓑 q x Γ S

def global_place_estimate : Prop := ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (L l : ℕ),
  (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → ∃ θ : ℝ, 1 ≤ θ ∧ (IsNonarchimedean w ∨ 2 ≤ θ) ∧
    (∀ j : ℕ, j ≤ L → w (j : F)⁻¹ ≤ θ) ∧
      θ ^ l ≤ max 1 (w ((2 ^ l * L.factorial ^ l : ℕ) : F)) * max 1 (w ((2 ^ l * L.factorial ^ l : ℕ) : F)⁻¹)

def place_condition_over_number_fields : Prop := ded_100 → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : Med_100 F K) (y : K) (H : ℝ) (q : 𝓑.sta_100 → poi_100 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M) (x : M → poi_100 F K) (z : FieldValuedPoint P.L F),
    (∀ i, Int_103 𝓑 y H (x i)) → CompatiblePointEvaluation P z (Sum.elim q x) →
    (Matrix.of fun b c => value_1 (x (j c)) (𝓑.s b)).det ≠ 0 →
      ∃ v : Basis 𝓑.sta_100 F (𝓑.sta_100 → F), (∀ b, v b = fun a => value_1 (x (j b)) (𝓑.s a)) ∧
        (∀ a b, complex_matrix_coefficient P j a b ∈ z.A ∧ z.val (complex_matrix_coefficient P j a b) = v.repr (Pi.single b 1) a) ∧
        ∀ a i, dual_number_eval_1 P j a i ∈ z.A ∧ z.val (dual_number_eval_1 P j a i) = v.repr (fun b => value_1 (x i) (𝓑.s b)) a

def local_height_growth_condition (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : Med_100 F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.sta_100 → poi_100 F K) (M : Type)
  [Fintype M] [DecidableEq M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (i : M), Sized_1 𝓑 P₀ y g H →
    (∀ j, Int_103 𝓑 y H (q j)) → Moc_102 𝓑 q → Nonempty 𝓑.sta_100 → 1 ≤ D₀ → ∃ e ≤ Fintype.card 𝓑.sta_100, ∃ D, D₀ ≤ D ∧
      D ≤ G (g + D₀) ∧ MvPolynomial.aeval (fun a => exi_110 P (.inr i) a) (standard_monomial_polynomial_1 P e D) ≠ 0

def local_height_growth_of_absolute_height : Prop := ded_100 → valuation_normalization_3 → absolute_value_bound_4 → valuation_comparison_condition_5 → partial_derivation_extension →
  intermediate_field_height_bound_1 → ∀ G : ℕ → ℕ, absolute_height_condition G → local_height_growth_condition G

def global_height_growth_condition (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : Med_100 F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.sta_100 → poi_100 F K)
  (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ Empty)) (z : FieldValuedPoint P.L F), Sized_1 𝓑 P₀ y g H → (∀ j, Int_103 𝓑 y H (q j)) →
    Moc_102 𝓑 q → CompatiblePointEvaluation P z (Sum.elim q Empty.elim) → Nonempty 𝓑.sta_100 → 1 ≤ D₀ →
      ∃ e ≤ Fintype.card 𝓑.sta_100, ∃ D, D₀ ≤ D ∧ D ≤ G (g + D₀) ∧
        MvPolynomial.aeval 𝓑.s (projective_functional z (standard_monomial_polynomial_1 P e D)) ≠ 0

def global_height_growth_of_absolute_height : Prop := ded_100 → valuation_normalization_3 → ∀ G : ℕ → ℕ, absolute_height_condition G →
  global_height_growth_condition G

def uniform_height_bound (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : Med_100 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.sta_100 → poi_100 F K)
  (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ Empty)) (z : FieldValuedPoint P.L F), Sized_1 𝓑 P₀ y g H → (∀ j, Int_103 𝓑 y H (q j)) →
    Moc_102 𝓑 q → CompatiblePointEvaluation P z (Sum.elim q Empty.elim) →
      ∃ S : Finset F, S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
        ∀ (w : AbsoluteValue F ℝ) (L : ℕ), IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) →
          w (L.factorial : F) = 1 → ∀ e ≤ Fintype.card 𝓑.sta_100, ∀ (D : ℕ) β, 4 * D ≤ L →
            w ((projective_functional z (standard_monomial_polynomial_1 P e D)).coeff β) ≤ 1

def uniform_absolute_value_estimate : Prop := ded_100 → valuation_normalization_3 → ∀ G G' : ℕ → ℕ, Lift G G' → chart_representation_and_extension_laws G →
  uniform_height_bound G'

def product_formula_condition_1 : Prop := ded_100 → partial_derivation_extension → intermediate_field_height_bound_1 → absolute_value_growth_of_absolute_height →
  archimedean_bound_3 → nonarchimedean_bound → global_place_estimate → place_condition_over_number_fields → local_height_growth_of_absolute_height →
    uniform_absolute_value_estimate → local_absolute_value_estimate_1

end Corollaries_1.Curves_1
