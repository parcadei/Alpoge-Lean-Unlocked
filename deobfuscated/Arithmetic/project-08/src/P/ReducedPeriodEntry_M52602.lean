module
public import P.DedekindIntegralityCondition_M09629

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel Finset

section Table
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def reduced_period_entry (𝓑 : Med_100 k K) (e : ℕ) (a b : Fin (𝓑.m + 1)) : K :=
  (∑ l, 𝓑.dual l * algebraMap k K ((𝓑.table l b a).eval (e : k))) / (algebraMap k K (e : k) - 𝓑.t)

end Table

section Defs
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def monomial_evaluation_matrix (𝓑 : Med_100 F K) (q : 𝓑.sta_100 → poi_100 F K) : Matrix 𝓑.sta_100 𝓑.sta_100 F :=
  (Matrix.of fun j b => value_1 (q j) (𝓑.s b))⁻¹

def standard_monomial_point_value (𝓑 : Med_100 F K) (q : 𝓑.sta_100 → poi_100 F K) (j : 𝓑.sta_100) : K :=
  ∑ a, algebraMap F K (monomial_evaluation_matrix 𝓑 q a j) * 𝓑.s a

def basis_point_coordinate (𝓑 : Med_100 F K) (q : 𝓑.sta_100 → poi_100 F K) (j : 𝓑.sta_100) : K :=
  (∑ l, algebraMap F K (value_1 (q j) (𝓑.dual l)) * 𝓑.ω l) / (𝓑.t - algebraMap F K (value_1 (q j) 𝓑.t))

def per_100 (𝓑 : Med_100 F K) (q : 𝓑.sta_100 → poi_100 F K) (c : F) : Prop :=
  (∃ j f, (f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ Fintype.card 𝓑.sta_100, ∃ a b, f = reduced_period_entry 𝓑 e a b) ∧ c = value_1 (q j) f) ∨
    (∃ a j, c = monomial_evaluation_matrix 𝓑 q a j) ∨
    ∃ e ≤ Fintype.card 𝓑.sta_100, (∃ j, c = ((e : F) - value_1 (q j) 𝓑.t)⁻¹) ∨
      c = ∏ j, ((e : F) - value_1 (q j) 𝓑.t) ∨ c = (∏ j, ((e : F) - value_1 (q j) 𝓑.t))⁻¹

def period_point_condition (𝓑 : Med_100 F K) (q : 𝓑.sta_100 → poi_100 F K) (Γ : Finset K) : Prop :=
  𝓑.t ∈ Γ ∧ (∀ l, 𝓑.ω l ∈ Γ ∧ 𝓑.dual l ∈ Γ) ∧ (∀ a, 𝓑.s a ∈ Γ) ∧
    (∀ j, standard_monomial_point_value 𝓑 q j ∈ Γ ∧ basis_point_coordinate 𝓑 q j ∈ Γ) ∧
    (∀ e ≤ Fintype.card 𝓑.sta_100, ∀ a b, reduced_period_entry 𝓑 e a b ∈ Γ) ∧
    ∀ c, per_100 𝓑 q c → algebraMap F K c ∈ Γ

end Defs

def weighted_filtration_pullback_condition : Prop := ∀ (L F M : Type) [Field L] [CharZero L] [Field F] [CharZero F] (N : ℕ)
  (S : WeightedRingFiltration F M N) (z : FieldValuedPoint L F), (∀ j : ℕ, j ≤ N → (j : L)⁻¹ ∈ z.A ∧ z.val (j : L)⁻¹ = (j : F)⁻¹) →
    ∃ S' : WeightedRingFiltration L M N, ∀ α ρ l a, a ∈ S'.V α ρ l ↔ a ∈ z.A ∧ z.val a ∈ S.V α ρ l

def intermediate_field_height_bound_1 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : Med_100 F K) (q : 𝓑.sta_100 → poi_100 F K) (M : Type) [Fintype M] [DecidableEq M] (x : M → poi_100 F K)
  (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ Empty)) (z : FieldValuedPoint P.L F) (P' : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (z' : FieldValuedPoint P'.L F),
    partial_derivation_extension → (∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) → Moc_102 𝓑 q → (∀ j b, 𝓑.s b ∈ (q j).1) →
      (∀ i a, 𝓑.s a ∈ (x i).1) →
      CompatiblePointEvaluation P z (Sum.elim q Empty.elim) → CompatiblePointEvaluation P' z' (Sum.elim q x) → ∀ (e D : ℕ) (β : M →₀ ℕ),
        (map_of_equiv_add_smul (fun i => exi_110 P' (.inr i)) (standard_monomial_polynomial_1 P' e D)).coeff β ∈ z'.A ∧
          z'.val ((map_of_equiv_add_smul (fun i => exi_110 P' (.inr i)) (standard_monomial_polynomial_1 P' e D)).coeff β) =
            (map_of_equiv_add_smul (fun i a => value_1 (x i) (𝓑.s a)) (projective_functional z (standard_monomial_polynomial_1 P e D))).coeff β

def exists_bounded_period_point_family : Prop := ∀ G : ℕ → ℕ, Num_100 G → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : Med_100 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.sta_100 → poi_100 F K),
    Sized_1 𝓑 P₀ y g H → (∀ j, Int_103 𝓑 y H (q j)) → Moc_102 𝓑 q → ∃ Γ : Finset K, Γ.card ≤ G g ∧
      (∀ f ∈ Γ, SubmoduleLimitModel F 𝓑.t y (G (G g)) (G (G g) * (1 + H)) f) ∧ period_point_condition 𝓑 q Γ ∧ 𝓑.m ≤ G g

def specialized_coeff_filtration_bound : Prop := ded_100 → weighted_filtration_polynomial_system_condition → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : Med_100 F K) (y : K) (H : ℝ) (q : 𝓑.sta_100 → poi_100 F K) (Γ : Finset K) (M : Type) [Fintype M]
  [DecidableEq M] (x : M → poi_100 F K) (L : ℕ) (S : WeightedRingFiltration F M L) (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (z : FieldValuedPoint P.L F)
  (Y : GermEmbedding P) (𝒪 : MarkedSubalgebraFamily Y), (∀ j, Int_103 𝓑 y H (q j)) → Moc_102 𝓑 q → period_point_condition 𝓑 q Γ →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → CompatiblePointEvaluation P z (Sum.elim q x) → PeriodDerivativeBounds 𝓑 q x Γ S →
      ∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.indexed_field_coefficient l n i) ∈ z.A ∧
        z.val (𝒪.coeff (.inr i) j (Y.indexed_field_coefficient l n i)) ∈
          S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (16 * (𝓑.m + Fintype.card 𝓑.sta_100 + n + j + 4))

def exists_differential_model_for_period_entries : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : Med_100 k K)
  (ι : Type) [DecidableEq ι] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) (Y : GermEmbedding P) (e : ℕ),
    ∃ Φ : DifferentialMatrixModel Y e, ∀ p a b, Φ.exists_local_integral_matrix (Y.kernel p) a b = P.x p (reduced_period_entry 𝓑 e a b)

def specialized_entry_filtration_bound : Prop := ded_100 → weighted_filtration_polynomial_system_condition → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : Med_100 F K) (y : K) (H : ℝ) (q : 𝓑.sta_100 → poi_100 F K) (Γ : Finset K) (M : Type) [Fintype M]
  [DecidableEq M] (x : M → poi_100 F K) (L : ℕ) (S : WeightedRingFiltration F M L) (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (z : FieldValuedPoint P.L F)
  (Y : GermEmbedding P) (e : ℕ) (Φ : DifferentialMatrixModel Y e), (∀ j, Int_103 𝓑 y H (q j)) → Moc_102 𝓑 q → period_point_condition 𝓑 q Γ →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → CompatiblePointEvaluation P z (Sum.elim q x) → PeriodDerivativeBounds 𝓑 q x Γ S →
    e ≤ Fintype.card 𝓑.sta_100 → (∀ p a b, Φ.exists_local_integral_matrix (Y.kernel p) a b = P.x p (reduced_period_entry 𝓑 e a b)) →
      ∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.exists_local_integral_matrix (Y.coordinate_pow_mem_of_homogeneous_system l n) a b ∈ z.A ∧
        z.val (Φ.exists_local_integral_matrix (Y.coordinate_pow_mem_of_homogeneous_system l n) a b) ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (16 * (𝓑.m + Fintype.card 𝓑.sta_100 + n + 4))

def standard_monomial_coefficient_membership : Prop := ∀ G : ℕ → ℕ, Num_100 G → filtered_series_congruence_spec G → truncation_filtration_criterion → weighted_filtration_polynomial_system_condition → weighted_polynomial_filtration_extension →
  power_series_congruence_witness_spec → field_polynomial_specialization → valuation_normalization_3 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (𝓑 : Med_100 k K) (M : Type) [Fintype M] [DecidableEq M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (Y : GermEmbedding P)
  (𝒪 : MarkedSubalgebraFamily Y) (e : ℕ) (Φ : DifferentialMatrixModel Y e) (Φ₀ : DifferentialMatrixModel Y 0) (c k' D L : ℕ) (S : WeightedRingFiltration P.L M L),
    G^[2] (Fintype.card M + 𝓑.m + k') ≤ D → 4 * D ≤ L →
    (∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.indexed_field_coefficient l n i) ∈
      S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (c + 16 * (n + j))) →
    (∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.exists_local_integral_matrix (Y.coordinate_pow_mem_of_homogeneous_system l n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) ∧
      Φ₀.exists_local_integral_matrix (Y.coordinate_pow_mem_of_homogeneous_system l n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n)) →
    (∀ i, (P.x (.inr i) 𝓑.t - (e : P.L))⁻¹ ∈ S.V (Pi.single i 1) 0 0 ∧
      (P.x (.inr i) 𝓑.t)⁻¹ ∈ S.V (Pi.single i 1) 0 0) →
    exists_local_derivation P e / exists_local_derivation P 0 ∈ S.V 0 2 c → exists_local_derivation P 0 / exists_local_derivation P e ∈ S.V 0 2 c → ∀ β : M →₀ ℕ,
      (map_of_equiv_add_smul (fun i => exi_110 P (.inr i)) (standard_monomial_polynomial_1 P e D)).coeff β ∈
        S.V (fun i => β i) ((D : ℝ) ^ 2 / (k' + 1)) (G^[3] (c + Fintype.card M + 𝓑.m + D))

def lift_preserves_field_condition : Prop := ded_100 → weighted_filtration_pullback_condition → intermediate_field_height_bound_1 → exists_bounded_period_point_family →
  specialized_coeff_filtration_bound → exists_differential_model_for_period_entries → specialized_entry_filtration_bound → standard_monomial_coefficient_membership → relative_discriminant_condition

end Corollaries_1.Curves_1
