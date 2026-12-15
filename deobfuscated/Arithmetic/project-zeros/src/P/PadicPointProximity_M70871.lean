module

public import P.AffineRelationSystem_M78906
public import P.ScaledMeasureBound_M81092
public import P.BaseChangeCompatibility_M95510
public import P.ExistsAnnihilatorModPrincipal_M74048
public import P.UniformPrimeResidueBound_M38783

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

section FlatUltrafilterModel

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L)

def conjugate_coordinates {σ : Type} {q : σ → ℕ} (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) :
    σ × (L ≃ₐ[ℚ] L) → characteristic_locus → 𝓞 L :=
  fun i o => i.2 • w.conjugate_integer_family 1 (X i.1) o

open Classical in
def prime_weight_family_condition (ω : indexed_polynomial_family_parameter_condition) (S : ℝ) (n : ℕ) {σ : Type} [Fintype σ]
    (a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (q : σ → ℕ) [∀ α, NeZero (q α)] (B e : ℝ) : Prop :=
  ∀ X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α), siegel_uniformization_1 (fun o α => X α o) → w.prime_weight_estimate_1 ω S n a (conjugate_coordinates w X) B e

def PadicPointProximity (ω : indexed_polynomial_family_parameter_condition) (y : w.W.M.F) (x : ∀ P : Nat.Primes, (w.A.res P).M.F) (e δ : ℝ) : Prop :=
  ∃ g : Nat.Primes → ℝ, (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e ∧
    ω.hol_101 δ fun P => dist (w.dist_le_of_rare_residue_error P y) (x P) ≤ g P + δ

end FlatUltrafilterModel

section Data

variable {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)

def coordinate_weight_family (β : Fin N × Fin n × Fin M) : ℕ → ℝ → ℝ≥0 :=
  RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f β.1 k - β.2.1) h η

def local_weight_1 (t : Fin N) : ℕ → ℝ → ℝ≥0 :=
  ∑ k' : Fin n, RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f t k - k') h η

def local_section_transform_1 (r : ℕ) (β : Fin N × Fin n × Fin M) : PrimeMeasureTheory.SignOrderData r :=
  sign_order_of_bounds r (coordinate_weight_family f h η β) (local_weight_1 (n := n) f h η β.1)

def indexed_sign_order (r : ℕ) (ℏ : ℝ) (β : Fin N × Fin n × Fin M) : PrimeMeasureTheory.SignOrderData r :=
  sign_order_of_profiles r ℏ (coordinate_weight_family f h η β) (local_weight_1 (n := n) f h η β.1)

end Data

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
