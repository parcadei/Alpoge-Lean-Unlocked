module
public import P.TwistedThetaEvaluation_M92227

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open IsDedekindDomain NumberField

def number_field_integrality_condition_3 : Prop :=
  ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] (n : ℕ) (u : Fin n → K')
    (w' : HeightOneSpectrum (𝓞 L')),
    AlgebraicIndependent L' u → Algebra.IsAlgebraic (IntermediateField.adjoin L' (Set.range u)) K' →
    ∃ O : ValuationSubring K', valuation_extension_data_1 w' u O ∧
      (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      ∀ q : L', q ≠ 0 → w'.valuation L' q < 1 →
        (∀ x : K', ∃ k : ℕ, algebraMap L' K' (q ^ k) * x ∈ O) ∧
        ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L' K' q)⁻¹ ∈ O

def number_field_integral_extension_condition : Prop :=
  ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] (n : ℕ) (ι : Type)
    [Fintype ι] (r : ι → K') (c₀ : ι) (x : Fin n → K') (w' : HeightOneSpectrum (𝓞 L')),
    IntermediateField.adjoin L' (Set.range r) = ⊤ → r c₀ = 1 → IsTranscendenceBasis L' x →
    ∃ (L'' : Type) (_ : Field L'') (_ : NumberField L'') (_ : Algebra L' L'') (K'' : Type)
      (_ : Field K'') (_ : Algebra L' K'') (_ : Algebra L'' K'') (_ : Algebra K' K'')
      (_ : IsScalarTower L' L'' K'') (_ : IsScalarTower L' K' K'')
      (w'' : HeightOneSpectrum (𝓞 L'')) (a : Fin (n + 1) → ι → L''),
      IsAbovePlace_1 w' w'' ∧ IntermediateField.adjoin L'' (Set.range (algebraMap K' K'')) = ⊤ ∧
        (∀ j c, w''.valuation L'' (a j c) ≤ 1) ∧
        (∑ c, algebraMap L'' K'' (a 0 c) * algebraMap K' K'' (r c)) ≠ 0 ∧
        AlgebraicIndependent L'' (fun j : Fin n =>
          (∑ c, algebraMap L'' K'' (a j.succ c) * algebraMap K' K'' (r c)) /
            ∑ c, algebraMap L'' K'' (a 0 c) * algebraMap K' K'' (r c)) ∧
        ∀ c, IsIntegral (Algebra.adjoin ℤ
          ({t | ∃ e : L'', w''.valuation L'' e ≤ 1 ∧ t = algebraMap L'' K'' e} ∪
            Set.range (fun j : Fin n =>
              (∑ c, algebraMap L'' K'' (a j.succ c) * algebraMap K' K'' (r c)) /
                ∑ c, algebraMap L'' K'' (a 0 c) * algebraMap K' K'' (r c))))
          (algebraMap K' K'' (r c) / ∑ c, algebraMap L'' K'' (a 0 c) * algebraMap K' K'' (r c))

def number_field_ideal_condition : Prop :=
  ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] (n δ l : ℕ)
    (u : Fin n → K') (w' : HeightOneSpectrum (𝓞 L')) (q : L') (O : ValuationSubring K'),
    l.Prime → w'.valuation L' (l : L') < 1 → AlgebraicIndependent L' u →
    FiniteDimensional (IntermediateField.adjoin L' (Set.range u)) K' →
    Module.finrank (IntermediateField.adjoin L' (Set.range u)) K' ≤ δ →
    valuation_extension_data_1 w' u O → (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) →
    q ≠ 0 → w'.valuation L' q < 1 → (∀ x : K', ∃ k : ℕ, algebraMap L' K' (q ^ k) * x ∈ O) →
    (∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L' K' q)⁻¹ ∈ O) →
    ∀ (v : Fin n → K'ˣ) (e : K'),
      exteriorPower.ιMulti K' n (fun j => ((v j : K')⁻¹) • KaehlerDifferential.D L' K' (v j)) =
        e • exteriorPower.ιMulti K' n (fun j => KaehlerDifferential.D L' K' (u j)) →
      (l : K') ^ (if δ < l then 0 else n * (2 * padicValNat l δ.factorial + 2)) * e ∈ O

def scaled_log_deriv_mem_valuation_subring : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (δ l : ℕ), l.Prime →
    ∀ (F : IntermediateField L' K') (O : ValuationSubring K'),
    IsDiscreteValuationRing (O.comap (algebraMap F K')) → FiniteDimensional F K' →
    Module.finrank F K' ≤ δ → (l : K') ∈ O → (l : K')⁻¹ ∉ O →
    ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) → (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∀ x : K', x ≠ 0 →
      (l : K') ^ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) * (x⁻¹ * D x) ∈ O

def arithmetic_trace_condition : Prop := scaled_log_deriv_mem_valuation_subring → number_field_ideal_condition

end w_arith.AbelianHeights_1
