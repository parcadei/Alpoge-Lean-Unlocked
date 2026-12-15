import P.EffectiveForm_M86554

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def PolynomialTraceRealization (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) : Prop := ∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V

def induced_valuation_subring (P : Place_1 Ω F) (b : Valuation Ω ℝ≥0) : ValuationSubring F :=
  Classical.epsilon fun V => ∀ f, f ∈ V ↔ P.finrank_le_sum_local_contributions 0 f ∧ b (P.val f) ≤ 1

section Model

variable {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (G : S.monodromy_comparison_condition → F)

def comparison_valuation_ring (β : S.monodromy_comparison_condition) : ValuationSubring F :=
  Classical.epsilon fun V => ∀ f, f ∈ V ↔ M.v β.1 f ≤ 1 ∧ β.2.finrank_le_sum_local_contributions 0 (M.red β.1 f)

structure CompatibleLocalFactors : Prop where
  ne : ∀ β, G β ≠ 0
  adj_100 : ∀ β, G (S.adj_100 β) / G β ∈ M.Pol_101 β
  size : ∀ i P P', M.v i (G ⟨i, P⟩) = M.v i (G ⟨i, P'⟩)
  fin : {x : Place_1 Ω F | x.valuation_pow_degree_le_of_total_degree_le (G (M.sp x)) ≠ 0}.Finite

def height_ratio_le : CartierDivisor Ω F := .witt_vector_of_family fun x => -x.valuation_pow_degree_le_of_total_degree_le (G (M.sp x))

def coordinate_divisor (i : S.ι) : CartierDivisor L (S.K i) := .witt_vector_of_family fun P => -M.height_estimate_of_quartic_duplication Ω ⟨i, P⟩ (G ⟨i, P⟩)

def valuation_exponent (i : S.ι) : ℤ := (coordinate_divisor M G i).finrank_adjoin_le_card_of_galois_labels

def coordinate_value_sup (i : S.ι) : ℝ≥0 := ⨆ P, M.v i (G ⟨i, P⟩)

def valuation_norm (φ : F) : ℝ≥0 := Finset.univ.sup fun i => M.v i φ / coordinate_value_sup M G i

def valuation_admissible_set : Set F := {φ | ∀ β, φ / G β ∈ M.Pol_101 β}

def CountingScaleBounds (T : Set S.ι) : Prop :=
  S.quadruple_pair_condition T ∧ (∀ i ∈ T, 2 * (prime_matrix_condition_of_siegel_geometry L (S.K i) : ℤ) - 2 < valuation_exponent M G i) ∧ ∀ i ∉ T, S.d i < valuation_exponent M G i

def AuxiliarySizeBounds (Φ : Finset F) : Prop := ∀ u ∈ Φ, ∀ β, u ∈ M.Pol_101 β ∨ u⁻¹ ∈ M.Pol_101 β

end Model

structure PolynomialReconstructionConditions (L F : Type) {Ω : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω) where
  S : AbsoluteValueExtensionPoint L t → FiniteFieldFamily L
  M : ∀ b, AnalyticLocalSection Ω F (S b)

structure SmoothValuationAtlas {t : Ω} (𝒜 : PolynomialReconstructionConditions L F t) (X : Frame Ω F) (Φ : Finset F) : Prop where
  model : ∀ b, LocalSectionSlopeCondition b.1 (𝒜.M b)
  val_111 : ∀ b, AuxiliarySizeBounds (𝒜.M b) Φ
  flat : uniform_extension_property fun b => Subsingleton (𝒜.S b).ι ∧ ∀ i, IntegralValuationPresentation b.1 ((𝒜.M b).v i) X.x
  type : ∃ Z : Finset (F → L), ∀ b, Subsingleton (𝒜.S b).ι ∨ ∃ R : Set (𝒜.S b).monodromy_comparison_condition,
    (∀ i, ∃ β ∈ R, β.1 = i) ∧ (∀ β ∈ (𝒜.S b).filtration_data_of_injective_cast, β ∈ R) ∧
      ∀ β ∈ R, ∃ ζ ∈ Z, ∀ u ∈ Φ, (𝒜.M b).ev β u = ζ u

end w_arith.ValuedFieldExtensions_5
