import Mathlib
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem from_spec_mem_closure_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (a b : PrimeSpectrum Γ(X, U)) :
    a ∈ closure ({b} : Set (PrimeSpectrum Γ(X, U))) ↔
      hU.fromSpec a ∈ closure ({hU.fromSpec b} : Set (X : Type u)) := by
  have h_loc_16264 : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hind := (Scheme.Hom.isOpenEmbedding hU.fromSpec).toIsEmbedding.toIsInducing
  constructor
  · intro hab
    have h1 : b ⤳ a := specializes_iff_mem_closure.mpr hab
    exact specializes_iff_mem_closure.mp (hind.specializes_iff.mpr h1)
  · intro hab
    have h1 : hU.fromSpec b ⤳ hU.fromSpec a := specializes_iff_mem_closure.mpr hab
    exact specializes_iff_mem_closure.mp (hind.specializes_iff.mp h1)

private theorem mem_prime_ideal_of_not_mem_basic_open {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : (X : Type u)} (hx : x ∈ U) {f : Γ(X, U)}
    (hb : x ∉ X.basicOpen f) : f ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  by_contra pairing_neg_left
  apply hb
  have h1 : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen f := by
    rw [hU.fromSpec_preimage_basicOpen f]
    exact (PrimeSpectrum.mem_basicOpen f _).mpr pairing_neg_left
  have h2 : hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen f := h1
  rw [hU.fromSpec_primeIdealOf ⟨x, hx⟩] at h2
  exact h2

private theorem generator_mem_prime_of_support {X : Scheme.{u}} {I : X.IdealSheafData}
    {U : X.affineOpens} {x : (X : Type u)} (hx : x ∈ U.1) {f : Γ(X, U.1)}
    (hf : f ∈ I.ideal U) (hxs : x ∈ I.support) :
    f ∈ (U.2.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have hz : x ∈ X.zeroLocus (I.ideal U : Set Γ(X, U.1)) :=
    (Scheme.IdealSheafData.mem_support_iff_of_mem hx).mp hxs
  rw [Scheme.mem_zeroLocus_iff] at hz
  exact mem_prime_ideal_of_not_mem_basic_open U.2 hx (hz f hf)

theorem ideal_sheaf_condition_3.irreducible_component_not_subset_support
    {X : Scheme.{u}} {D : X.IdealSheafData} (hD : ideal_sheaf_condition_3 D)
    {Z : Set (X : Type u)} (int_109 : Z ∈ irreducibleComponents (X : Type u)) :
    ¬ Z ⊆ (D.support : Set (X : Type u)) := by
  intro hsub
  have h_mem_1063 : IsClosed Z := isClosed_of_mem_irreducibleComponents Z int_109
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober int_109.1 h_mem_1063
  have h_loc_11991 : closure ({ξ} : Set (X : Type u)) = Z := hξ
  have h_mem_920 : ξ ∈ Z := by rw [← h_loc_11991]; exact subset_closure rfl
  obtain ⟨U, f, hxU, hf, h_loc_16229⟩ := hD ξ
  have h_loc_4093 : f ∈ D.ideal U := by rw [h_loc_16229]; exact Ideal.subset_span rfl
  have hfp : f ∈ (U.2.primeIdealOf ⟨ξ, hxU⟩).asIdeal :=
    generator_mem_prime_of_support hxU h_loc_4093 (hsub h_mem_920)
  have stable_subspace_of_commuting_span : (U.2.primeIdealOf ⟨ξ, hxU⟩).asIdeal ∈ minimalPrimes Γ(X, U.1) := by
    refine ⟨⟨(U.2.primeIdealOf ⟨ξ, hxU⟩).isPrime, bot_le⟩, ?_⟩
    rintro q ⟨hq, -⟩ h_le_7927
    have h_loc_19117 : (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ≤ U.2.primeIdealOf ⟨ξ, hxU⟩ := h_le_7927
    have hxy : (U.2.primeIdealOf ⟨ξ, hxU⟩) ∈
        closure ({(⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))} : Set (PrimeSpectrum Γ(X, U.1))) :=
      (PrimeSpectrum.le_iff_mem_closure ⟨q, hq⟩ (U.2.primeIdealOf ⟨ξ, hxU⟩)).mp h_loc_19117
    have h_mem_1402 : ξ ∈ closure ({U.2.fromSpec (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))}
        : Set (X : Type u)) := by
      have h2 := (from_spec_mem_closure_iff U.2 (U.2.primeIdealOf ⟨ξ, hxU⟩) ⟨q, hq⟩).mp hxy
      rw [U.2.fromSpec_primeIdealOf ⟨ξ, hxU⟩] at h2
      exact h2
    have h_subset_17 : Z ⊆ closure ({U.2.fromSpec (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))}
        : Set (X : Type u)) := by
      rw [← h_loc_11991]
      exact closure_minimal (Set.singleton_subset_iff.mpr h_mem_1402) isClosed_closure
    have h_loc_17408 : U.2.fromSpec (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ∈ Z :=
      int_109.2 isIrreducible_singleton.closure h_subset_17 (subset_closure rfl)
    have hy : U.2.fromSpec (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))
        ∈ closure ({ξ} : Set (X : Type u)) := by
      rw [h_loc_11991]; exact h_loc_17408
    have h_le_4222 : (U.2.primeIdealOf ⟨ξ, hxU⟩) ≤ (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) := by
      refine (PrimeSpectrum.le_iff_mem_closure (U.2.primeIdealOf ⟨ξ, hxU⟩) ⟨q, hq⟩).mpr ?_
      refine (from_spec_mem_closure_iff U.2 ⟨q, hq⟩ (U.2.primeIdealOf ⟨ξ, hxU⟩)).mpr ?_
      rw [U.2.fromSpec_primeIdealOf ⟨ξ, hxU⟩]
      exact hy
    exact h_le_4222
  exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hfp stable_subspace_of_commuting_span hf

end SchemeGeometry_7
