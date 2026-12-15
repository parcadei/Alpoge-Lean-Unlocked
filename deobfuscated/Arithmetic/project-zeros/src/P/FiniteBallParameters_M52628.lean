module
public import P.ResidueMeasureOfGalois_M86618
public import P.ExistsIntegralAdjointSeparator_M34069

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities

variable {w : com_125.FlatUltrafilterModel}

def finite_ball_parameters (h η : ℝ) (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50) (kl linear_approximation_filter : ℕ) : FiniteSetWithZeroAndFinset where
  β := h * Real.exp (-(kl * η))
  η := η
  K := kl + linear_approximation_filter
  beta_condition := mul_pos hh (Real.exp_pos _)
  inv_sq_pos := hη
  scale_eq_4 := complex_coordinates

def normalized_invariant_siegel_family {κ m : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) :
    Inv_100 w (NormalizedWeightCoordinates κ m → ZMod N) :=
  Inv_100.smul ((5 * m : ℝ≥0)⁻¹)
    (push (exi_108 (Equiv.prodComm (NormalizedWeightCoordinates κ m → ZMod N) ↥𝓔) (FiniteIndexData.uniform_fibers_of_equiv _)
      (square_corner_bounds_map (5 * m : ℝ≥0) Prod.fst (lattice_span_locus_mono (w := w) 𝓔 N ϖ R))))

def residue_weight_family {κ m : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) (qs : ℕ) [NeZero qs] :
    Inv_100 w (NormalizedWeightCoordinates κ m → ZMod qs) :=
  exists_algebraically_closed_lift 1 (fun _ => qs) (normalized_invariant_siegel_family (w := w) 𝓔 N ϖ R)

def invariant_siegel_family_mod {κ m : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) (qs q' : ℕ) [NeZero qs]
    [NeZero q'] : Inv_100 w (NormalizedWeightCoordinates κ m → ZMod qs) :=
  Inv_100.smul 5 (square_corner_bounds_lift (1 / 5) (fun _ => q') (residue_weight_family (w := w) 𝓔 N ϖ R qs))

end ExtendedRiemannHypothesis_1.Base
