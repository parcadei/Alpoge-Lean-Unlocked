module
public import P.StandardMonomialFamily_M01572
public import P.PeriodTableLeibnizVectorEqZero_M39585

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

def isa_100 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : Med_100 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.sta_100 → poi_100 F K),
    Sized_1 𝓑 P₀ y g H → (∀ j, Int_103 𝓑 y H (q j)) → Moc_102 𝓑 q →
      ∃ S : Finset F, S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
        ∀ w : AbsoluteValue F ℝ, IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) →
          (∀ j b (k : ℕ), w (value_1 (q j) (𝓑.D^[k] (𝓑.s b))) ≤ 1) ∧ (∀ j, w (value_1 (q j) 𝓑.t) ≤ 1) ∧
          (∀ j, ∀ e ≤ Fintype.card 𝓑.sta_100, w (((e : ℕ) : F) - value_1 (q j) 𝓑.t)⁻¹ ≤ 1) ∧
          w ((Matrix.of fun j b => value_1 (q j) (𝓑.s b)).det)⁻¹ ≤ 1

def absolute_height_condition_38 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : Med_100 F K) (y : K) (H : ℝ) (q : 𝓑.sta_100 → poi_100 F K) (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ Empty))
  (z : FieldValuedPoint P.L F) (w : AbsoluteValue F ℝ) (L : ℕ), (∀ j, Int_103 𝓑 y H (q j)) → Moc_102 𝓑 q →
    CompatiblePointEvaluation P z (Sum.elim q Empty.elim) → IsNonarchimedean w → w (L.factorial : F) = 1 →
    (∀ j b (k : ℕ), w (value_1 (q j) (𝓑.D^[k] (𝓑.s b))) ≤ 1) → (∀ j, w (value_1 (q j) 𝓑.t) ≤ 1) →
    (∀ j, ∀ e ≤ Fintype.card 𝓑.sta_100, w (((e : ℕ) : F) - value_1 (q j) 𝓑.t)⁻¹ ≤ 1) →
    w ((Matrix.of fun j b => value_1 (q j) (𝓑.s b)).det)⁻¹ ≤ 1 →
      ∀ e ≤ Fintype.card 𝓑.sta_100, ∀ (D : ℕ) β, 4 * D ≤ L →
        w ((projective_functional z (standard_monomial_polynomial_1 P e D)).coeff β) ≤ 1

def abs_101 : Prop :=
  ded_100 → period_table_leibniz_vector_eq_zero → ∀ G G' : ℕ → ℕ, Lift G G' → chart_representation_and_extension_laws G → isa_100 G'

def absolute_value_condition_5 : Prop :=
  polynomial_height_of_dedekind_integrality → abs_101 → absolute_height_condition_38 → uniform_absolute_value_estimate

end Corollaries_1.Curves_1
