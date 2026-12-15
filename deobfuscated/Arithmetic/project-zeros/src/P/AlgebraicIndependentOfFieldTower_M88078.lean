module

public import P.AnalyticDirectionalEstimate_M27867
public import P.UniformTestEstimate_M83893
public import P.NumField_Galois_M14410
public import P.FgAdjoinAndIsTranscendenceBasis_M16886
public import P.SkewPairingOfTendsto_M36598
public import P.ExistsAnnihilatorModPrincipal_M25414

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

theorem projective_field_condition_pair (hℓ : ∀ i, isi_100 (ℓ i).1 ≤ ρ / 2 ∧ isi_100 (ℓ i).2 ≤ ρ / 2) (ho : o ≤ ρ / 2) :
    ∀ y u : h.W.M.F, (y, u) ∈ WeightReflectionOrbit h.toExt ℓ o → projective_point_field_condition h.toExt ρ y ∧ projective_point_field_condition h.toExt ρ u := by
  intro y u hq
  obtain ⟨hy0, hu0, i, g, hy, hu⟩ := hq
  have key : ∀ x z : h.W.M.F, dist x (g • z) ≤ o → isi_100 z ≤ ρ / 2 → isi_100 x ≤ ρ := by
    intro x z hd hz
    have hg : dist (g • z) 0 = isi_100 z := by
      unfold isi_100
      conv_lhs => rw [← pri_109 (X := h.W.M.F) g]
      exact _root_.dist_smul g z 0
    have ht : isi_100 x ≤ dist x (g • z) + dist (g • z) 0 := dist_triangle x (g • z) 0
    linarith
  exact ⟨⟨hy0, key y _ hy (hℓ i).1⟩, hu0, key u _ hu (hℓ i).2⟩

namespace ResidueDerivationData

structure MultiplicativeMajorantFamily (U : ResidueDerivationData h p ℓ A ρ o) (γ : ℝ) : Prop where
  sup : (A * ρ) ^ 2 / (2 * U.t) + (U.e + U.κ) + 8 * A * ρ * U.θ ≤ A * γ
  uniform_test_estimate : U.r * √(2 * (U.e + U.κ)) + U.ε + A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ
  drop : 2 * (U.r' + 1) * √(U.e + 2 * U.κ) + U.κ + U.r' * √(2 * (U.e + U.κ)) +
    A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ
  sub : (A * (ρ + U.θ) + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
    5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
    (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + A * U.θ * (20 * ρ + 10 * U.θ) ≤ A * γ
  ske_100 : 2 * ρ * (U.e + 2 * U.θ) ≤ γ
  strip : 2 * ρ * ((ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
    5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
    (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 10 * U.θ * (ρ + U.θ + 1)) ≤ γ

theorem alg_100 (U : ResidueDerivationData h p ℓ A ρ o) (hρ : 1 ≤ ρ) (hℓ : ∀ i, isi_100 (ℓ i).1 ≤ ρ / 2 ∧ isi_100 (ℓ i).2 ≤ ρ / 2)
    (ho : o ≤ ρ / 2) {γ : ℝ} (hb : U.MultiplicativeMajorantFamily γ) : Indep U.s.differential_height_of_lattice_pairs (WeightReflectionOrbit h.toExt ℓ o) A ρ γ :=
  ⟨projective_field_condition_pair hℓ ho, U.ana_100 hb.sup, U.ske_100 hb.ske_100, U.uniform_test_estimate hb.uniform_test_estimate, U.drop hb.drop, U.fg_adjoin_and_is_transcendence_basis hb.sub,
    U.exists_annihilator_mod_principal hρ hb.strip⟩

end ResidueDerivationData

end ExtendedRiemannHypothesis_1.Sub_100
