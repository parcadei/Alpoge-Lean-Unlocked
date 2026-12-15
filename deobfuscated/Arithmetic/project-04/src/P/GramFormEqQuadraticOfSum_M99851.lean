module
public import P.AffineFunctionFieldModel_M24128

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

namespace AffineFunctionFieldModel

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

def smul (m : AffineFunctionFieldModel L K g) (c : L) (hc : c ≠ 0) : AffineFunctionFieldModel L K g where
  ring := m.ring
  algebra_map_compatibility := m.algebra_map_compatibility
  isFractionRing := m.isFractionRing
  coord := m.coord
  isTranscendenceBasis := m.isTranscendenceBasis
  coeff := algebraMap L m.ring c * m.coeff
  coeff_ne_zero := by
    refine mul_ne_zero ?_ m.coeff_ne_zero
    intro h
    apply hc
    have h' := congrArg (fun x : m.ring => (x : K)) h
    simpa using h'

def gram_form_eq_quadratic_of_sum (m : AffineFunctionFieldModel L K g) : ⋀[K]^g Ω[K⁄L] :=
  (m.coeff : K) • exteriorPower.ιMulti K g fun j => KaehlerDifferential.D L K (m.coord j : K)

def compatible_model_relation (m m' : AffineFunctionFieldModel L K g) : Prop := m.gram_form_eq_quadratic_of_sum = m'.gram_form_eq_quadratic_of_sum

end AffineFunctionFieldModel

namespace AffineFunctionFieldModel

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : AffineFunctionFieldModel L K g)

open IsDedekindDomain NumberField

def relative_prime_height_set {L' K' : Type} [Field L'] [NumberField L'] [Algebra L L'] [Field K'] [Algebra L K']
    [Algebra L' K'] [Algebra K K'] (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) :
    Set ℝ :=
  {s : ℝ | ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
    (∀ a : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O) ∧
    (m.relative_place_values w w' O).Nonempty ∧ BddBelow (m.relative_place_values w w' O) ∧ s = sInf (m.relative_place_values w w' O)}

end AffineFunctionFieldModel

end w_arith.AbelianHeights_1
