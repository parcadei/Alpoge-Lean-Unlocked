module
public import P.NumberFieldPolynomialGrowth_M32430

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

def period_table_leibniz_vector_eq_zero : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : Med_100 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : poi_100 F K),
    Sized_1 𝓑 P₀ y g H → Int_103 𝓑 y H O → ∀ v : Fin (𝓑.m + 1) → F,
      (∀ l l', v l * value_1 O (𝓑.ω l') + value_1 O (𝓑.ω l) * v l' =
        ∑ a, (𝓑.table l l' a).eval (value_1 O 𝓑.t) * v a) → v = 0

def basis_degree_growth_condition (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : Med_100 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : poi_100 F K),
    Sized_1 𝓑 P₀ y g H → Int_103 𝓑 y H O → ∀ l (k : ℕ),
      ht (value_1 O (𝓑.D^[k] (𝓑.ω l)) / k.factorial) ≤ G (g + k) * (1 + H)

def basis_height_growth_condition (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : Med_100 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ)
  (q : 𝓑.sta_100 → poi_100 F K) (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ Empty)) (z : FieldValuedPoint P.L F),
    Sized_1 𝓑 P₀ y g H → (∀ j, Int_103 𝓑 y H (q j)) → Moc_102 𝓑 q →
    CompatiblePointEvaluation P z (Sum.elim q Empty.elim) → ∀ e ≤ Fintype.card 𝓑.sta_100, ∀ w : List 𝓑.sta_100,
      w.foldr (fun a f => exists_integral_curve_on_compact P a f) (exists_local_derivation P e / exists_local_derivation P 0) ∈ z.A ∧
        ht (z.val (w.foldr (fun a f => exists_integral_curve_on_compact P a f) (exists_local_derivation P e / exists_local_derivation P 0))) ≤
          G (g + w.length) * (1 + H)

def uniform_basis_growth_condition (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : Med_100 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ)
  (q : 𝓑.sta_100 → poi_100 F K) (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ Empty)) (z : FieldValuedPoint P.L F),
    Sized_1 𝓑 P₀ y g H → (∀ j, Int_103 𝓑 y H (q j)) → Moc_102 𝓑 q →
    CompatiblePointEvaluation P z (Sum.elim q Empty.elim) → ∀ e ≤ Fintype.card 𝓑.sta_100, ∀ m : ℕ,
      (∀ β, (transform_polynomial_atlas P (exists_local_derivation P e / exists_local_derivation P 0) m).coeff β ∈ z.A ∧
        ht (z.val ((transform_polynomial_atlas P (exists_local_derivation P e / exists_local_derivation P 0) m).coeff β)) ≤ G (g + m) * (1 + H)) ∧
      (transform_polynomial_atlas P (exists_local_derivation P e / exists_local_derivation P 0) m).support.card ≤ (m + 1) ^ g

def polynomial_height_of_dedekind_integrality : Prop := ded_100 → period_table_leibniz_vector_eq_zero

def number_field_polynomial_condition_166 : Prop :=
  ded_100 → period_table_leibniz_vector_eq_zero → ∀ G : ℕ → ℕ, Num_100 G → basis_degree_growth_condition (G^[3])

def polynomial_degree_condition_97 : Prop :=
  ded_100 → ∀ G : ℕ → ℕ, Num_100 G → basis_degree_growth_condition G → number_field_polynomial_growth (G^[3])

def polynomial_height_condition_68 : Prop :=
  ded_100 → ∀ G : ℕ → ℕ, Num_100 G → number_field_polynomial_growth G → basis_height_growth_condition (G^[3])

def polynomial_evaluation_condition_7 : Prop :=
  ∀ G : ℕ → ℕ, Num_100 G → basis_height_growth_condition G → uniform_basis_growth_condition (G^[3])

def polynomial_coefficient_condition_24 : Prop :=
  ded_100 → ∀ G : ℕ → ℕ, Num_100 G → uniform_basis_growth_condition G → global_height_bound (G^[3])

def polynomial_root_bound_condition_1 : Prop :=
  polynomial_height_of_dedekind_integrality → number_field_polynomial_condition_166 → polynomial_degree_condition_97 → arithmetic_polynomial_bound_condition

def polynomial_coefficient_condition_57 : Prop :=
  polynomial_height_condition_68 → polynomial_evaluation_condition_7 → polynomial_coefficient_condition_24 → arithmetic_specialization_condition

end Corollaries_1.Curves_1
