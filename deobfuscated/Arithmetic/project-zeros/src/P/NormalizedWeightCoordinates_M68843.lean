module

public import P.BoundedWeightedFamilyEstimate_M60266
public import P.NegMulErrorBound_M48366

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {w : com_125.FlatUltrafilterModel}

abbrev NormalizedWeightCoordinates (κ m : ℕ) : Type := Fin κ × Fin (m + 1)

abbrev EquivariantDomainMap {κ m : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (N : ℕ) : Type := ↥𝓔 × (NormalizedWeightCoordinates κ m → ZMod N)

def domain_weight_vector {κ m : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (N : ℕ) : EquivariantDomainMap 𝓔 N → NormalizedWeightCoordinates κ m → ℤ :=
  fun x α => (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ)

def SurjectiveParabolicLieEndomorphism {κ m : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) : Inv_100 w (EquivariantDomainMap 𝓔 N) :=
  siegel_family_average ϖ R fun v => invariant_family_of_fiber m v (domain_weight_vector 𝓔 N)

def lattice_span_locus_mono {κ m : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) : Inv_100 w (EquivariantDomainMap 𝓔 N) :=
  FiniteIndexData.global_bound_of_projective_image (5 * m) (SurjectiveParabolicLieEndomorphism (w := w) 𝓔 N ϖ R)

def normalized_ball_weight (g : FiniteSetWithZeroAndFinset) {κ m : ℕ} (i₀ kl linear_approximation_filter : ℕ) (α : NormalizedWeightCoordinates κ m) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter),
    if (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) then (g.tendsto_centered_value_log i).indicator 1 μ else 0

def twist_equivariant_map {κ m : ℕ} {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {N N₁ : ℕ} (x : EquivariantDomainMap 𝓔 N) (D : NormalizedWeightCoordinates κ m → ZMod N₁) :
    EquivariantDomainMap 𝓔 N :=
  (x.1, combine_residue_families_1 x.2 D)

end ExtendedRiemannHypothesis_1.Filter
