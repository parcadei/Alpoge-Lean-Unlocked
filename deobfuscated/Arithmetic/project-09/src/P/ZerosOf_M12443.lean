import P.ProjectiveKobayashiChain_M18323
import P.FgAdjoinAndIsTranscendenceBasis_M67032

namespace w_arith.SearchHeights_1

open NumberField Module Height V.SchemeSetting_1

def zerosOf_1 {R : Type} [CommRing R] (θ : R) (N : ℕ) (G : List Sea_100) : Set (Fin N → R) :=
  {y | ∀ c ∈ G, c.val ((θ :: List.ofFn y).getD · 0) = 0}

def bombieri_lang_height_condition_21 : Prop := ∃ f : (ℕ × Sea_100 × List Sea_100 × List Sea_100) × ℕ →. ℕ, Partrec f ∧
  ∀ (N : ℕ) (w : Sea_100) (G H : List Sea_100) (θ : ℂ), Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ)) →
    w.val (fun _ => θ) = 0 → (∀ c : ℂ, ∀ y ∈ zerosOf_1 θ N G, c • y ∈ zerosOf_1 θ N G) →
    (∀ c : ℂ, ∀ y ∈ zerosOf_1 θ N H, c • y ∈ zerosOf_1 θ N H) →
    Hyperbolic_1.height_exceptional_set_condition (zerosOf_1 θ N G \ {0}) (zerosOf_1 θ N H) → ∀ d, ∃ C ∈ f ((N, w, G, H), d),
      ∀ (F : Type) [Field F] [NumberField F] (t : F), finrank ℚ F = d → w.val (fun _ => t) = 0 →
        ∀ y ∈ zerosOf_1 t N G \ zerosOf_1 t N H, logHeight y ≤ C * (1 + Real.log |(discr F : ℝ)|)

end w_arith.SearchHeights_1
