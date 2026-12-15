module
public import P.DedekindIntegralityCondition_M09629

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

def number_field_valuation_condition_51 : Prop := valuation_normalization_3 → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : Med_100 F K) (y : K) (H : ℝ) (q : 𝓑.sta_100 → poi_100 F K) (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ Empty))
  (z : FieldValuedPoint P.L F), (∀ j, Int_103 𝓑 y H (q j)) → Moc_102 𝓑 q → CompatiblePointEvaluation P z (Sum.elim q Empty.elim) →
    ∀ v : 𝓑.sta_100 → AlgebraicClosure F, ∃ S : z.A →+* PowerSeries (AlgebraicClosure F),
      (∀ f m, PowerSeries.coeff m (S f) = MvPolynomial.aeval v (projective_functional z (transform_polynomial_atlas P (f : P.L) m))) ∧
      ∀ f : z.A, ∃ h : ∀ a, exists_integral_curve_on_compact P a (f : P.L) ∈ z.A,
        PowerSeries.derivative (R := AlgebraicClosure F) (S f) = ∑ a, PowerSeries.C (v a) * S ⟨_, h a⟩

def specialized_series_coefficients : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : Med_100 F K) (y : K) (H : ℝ) (q : 𝓑.sta_100 → poi_100 F K) (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ Empty))
  (z : FieldValuedPoint P.L F) (v : 𝓑.sta_100 → AlgebraicClosure F) (S : z.A →+* PowerSeries (AlgebraicClosure F)),
  (∀ j, Int_103 𝓑 y H (q j)) → Moc_102 𝓑 q → CompatiblePointEvaluation P z (Sum.elim q Empty.elim) →
  (∀ f m, PowerSeries.coeff m (S f) = MvPolynomial.aeval v (projective_functional z (transform_polynomial_atlas P (f : P.L) m))) →
  (∀ f : z.A, ∃ h : ∀ a, exists_integral_curve_on_compact P a (f : P.L) ∈ z.A,
    PowerSeries.derivative (R := AlgebraicClosure F) (S f) = ∑ a, PowerSeries.C (v a) * S ⟨_, h a⟩) →
    ∃ (ψ : ∀ j, (q j).1 →+* PowerSeries (AlgebraicClosure F)) (u : 𝓑.sta_100 → PowerSeries (AlgebraicClosure F))
      (φ : ℕ → PowerSeries (AlgebraicClosure F)), (∀ j (h : 𝓑.t ∈ (q j).1), ψ j ⟨_, h⟩ = u j) ∧
      (∀ j f, PowerSeries.constantCoeff (ψ j f) = algebraMap F _ (value_1 (q j) f)) ∧
      (∀ j (f : (q j).1) (h : 𝓑.D (f : K) ∈ (q j).1), PowerSeries.derivative (R := AlgebraicClosure F) (ψ j f) =
        ψ j ⟨_, h⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (u j)) ∧
      (∀ b (h : ∀ j, 𝓑.s b ∈ (q j).1),
        ∑ j, ψ j ⟨_, h j⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (u j) = PowerSeries.C (v b)) ∧
      (∀ e ≤ Fintype.card 𝓑.sta_100, φ e * ∏ j, -u j = ∏ j, ((e : PowerSeries (AlgebraicClosure F)) - u j)) ∧
      ∀ e ≤ Fintype.card 𝓑.sta_100, ∀ D,
        MvPolynomial.aeval v (projective_functional z (standard_monomial_polynomial_1 P e D)) = sequence_truncation_value (fun m => PowerSeries.coeff m (φ e)) D

def local_valuation_condition_54 : Prop := ∀ (E : Type) [Field E] [CharZero E] (ι : Type) [Fintype ι]
  (u : ι → PowerSeries E) (D₀ L : ℕ) (p r : ℕ → E[X]),
  Function.Injective (fun j => PowerSeries.constantCoeff (u j)) →
  (∀ j, ∀ e ≤ Fintype.card ι, PowerSeries.constantCoeff (u j) ≠ e) →
  (∀ e ≤ Fintype.card ι, (r e).coeff 0 = 1 ∧ (p e).natDegree ≤ D₀ ∧ (r e).natDegree ≤ D₀ ∧
    PowerSeries.X ^ L ∣ (r e : PowerSeries E) * ∏ j, ((e : PowerSeries E) - u j) - (p e : PowerSeries E) * ∏ j, -u j) →
    ∃ σ : ι → PowerSeries E, ∀ j, PowerSeries.X ^ L ∣ σ j - u j ∧
      PowerSeries.constantCoeff (σ j) = PowerSeries.constantCoeff (u j) ∧
      ∃ W : E[X][X], W ≠ 0 ∧ DegreeLe_1 W ((Fintype.card ι + 1) * (D₀ + 1)) ∧
        W.eval₂ Polynomial.coeToPowerSeries.ringHom (σ j) = 0

def global_valuation_condition_17 : Prop := ded_100 → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : Med_100 F K) (O : poi_100 F K) (E : Type) [Field E] [CharZero E] [Algebra F E] (ht : 𝓑.t ∈ O.1)
  (σ : PowerSeries E), (∀ f ∈ O.1, 𝓑.D f ∈ O.1) →
    PowerSeries.constantCoeff σ = algebraMap F E (value_1 O 𝓑.t) →
    ∃ ψ : O.1 →+* PowerSeries E, ψ ⟨_, ht⟩ = σ ∧
      (∀ f, PowerSeries.constantCoeff (ψ f) = algebraMap F E (value_1 O f)) ∧
      (∀ c (h : algebraMap F K c ∈ O.1), ψ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) ∧
      (∀ (f : O.1) (h : 𝓑.D (f : K) ∈ O.1),
        PowerSeries.derivative (R := E) (ψ f) = ψ ⟨_, h⟩ * PowerSeries.derivative (R := E) σ) ∧
      (PowerSeries.derivative (R := E) σ ≠ 0 → Function.Injective ψ) ∧
      ∀ (ψ' : O.1 →+* PowerSeries E) (L : ℕ),
        (∀ f, PowerSeries.constantCoeff (ψ' f) = algebraMap F E (value_1 O f)) →
        (∀ (f : O.1) (h : 𝓑.D (f : K) ∈ O.1), PowerSeries.derivative (R := E) (ψ' f) =
          ψ' ⟨_, h⟩ * PowerSeries.derivative (R := E) (ψ' ⟨_, ht⟩)) →
        PowerSeries.X ^ L ∣ ψ' ⟨_, ht⟩ - σ → ∀ f, PowerSeries.X ^ L ∣ ψ' f - ψ f

def valuation_growth_condition_7 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P₀ : F[X][X]) (t y : K) (O : poi_100 F K) (E : Type) [Field E] [CharZero E] [Algebra F E]
  (ψ : O.1 →+* PowerSeries E) (g m : ℕ) (H : ℝ) (f : K) (ht : t ∈ O.1) (hf : f ∈ O.1),
  y ∈ O.1 → IntegralProjectiveFamily P₀ t y → DegreeLe_1 P₀ g → SubmoduleLimitModel F t y g H f →
  (∀ c (h : algebraMap F K c ∈ O.1), ψ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) → Function.Injective ψ →
  (∃ W : E[X][X], W ≠ 0 ∧ DegreeLe_1 W m ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (ψ ⟨_, ht⟩) = 0) →
    ∃ W : E[X][X], W ≠ 0 ∧ DegreeLe_1 W (G (g + m)) ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (ψ ⟨_, hf⟩) = 0

def number_field_valuation_condition_116 : Prop := ∀ G : ℕ → ℕ, Num_100 G → field_extension_growth_condition G → valuation_growth_condition_7 (G^[3])

def number_field_valuation_condition_7 : Prop := bombieri_lang_height_hypothesis.absolute_value_bound_condition_2 → ∀ (F K : Type) [Field F] [CharZero F] [Field K]
  [Algebra F K] (𝓑 : Med_100 F K) (E : Type) [Field E] [CharZero E] [IsAlgClosed E] [Algebra F E]
  (q : 𝓑.sta_100 → ValuationSubring K) (ψ : ∀ j, q j →+* PowerSeries E) (v : 𝓑.sta_100 → E)
  (ht : ∀ j, 𝓑.t ∈ q j) (hs : ∀ j b, 𝓑.s b ∈ q j) (hD : ∀ j, ∀ f ∈ q j, 𝓑.D f ∈ q j), 𝓑.Smooth_1 →
  (∀ j c (h : algebraMap F K c ∈ q j), ψ j ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) →
  (∀ j (f : q j), PowerSeries.derivative (R := E) (ψ j f) =
    ψ j ⟨_, hD j f f.2⟩ * PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩)) →
  (∀ j, PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩) ≠ 0 → Function.Injective (ψ j)) →
  (∀ j, ∃ W : E[X][X], W ≠ 0 ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (ψ j ⟨_, ht j⟩) = 0) →
  (∀ b, ∑ j, ψ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩) = PowerSeries.C (v b)) → v = 0

def number_field_valuation_bound_43 : Prop := number_field_valuation_condition_51 → specialized_series_coefficients → local_valuation_condition_54 → global_valuation_condition_17 →
  number_field_valuation_condition_116 → number_field_valuation_condition_7 → intermediate_field_condition_4

end Corollaries_1.Curves_1
