module
public import P.BaseChangeNonZeroDivisor_M87506
public import P.OptionEquivLeftMap_M66551
public import P.AdjoinRootSpecialization_M33970
public import P.LocalizationOfPowerMemRange_M96375
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Localization.InvSubmonoid

@[expose] public section

open TensorProduct

namespace CoordinateRings

universe w

private theorem flat_field_of_faithful (A Ω : Type*) [CommRing A] [IsDomain A] [Field Ω]
    [Algebra A Ω] [FaithfulSMul A Ω] : Module.Flat A Ω := by
  let _ := FractionRing.liftAlgebra A Ω
  exact Module.Flat.trans A (FractionRing A) Ω

private theorem exists_generic_domain_localization (A R Ω : Type*) [CommRing A]
    [CharZero A] [CommRing R] [IsDomain R] [Algebra A R] [FaithfulSMul A R]
    [Algebra.FiniteType A R] [Field Ω] [IsAlgClosed Ω] [Algebra A Ω] [FaithfulSMul A Ω]
    [IsDomain (Ω ⊗[A] R)] :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      IsDomain (k ⊗[A] R) := by
  have h_loc_14512 := FaithfulSMul.algebraMap_injective A Ω
  have : IsDomain A := IsDomain.of_faithfulSMul A Ω
  have := flat_field_of_faithful A Ω
  obtain ⟨n, F, ψ, g, hF, hg, hψ, h_loc_25103⟩ := adjoin_root_specialization A R
  have : IsDomain (Ω ⊗[A] AdjoinRoot F) :=
    (Module.Flat.lTensor_preserves_injective_linearMap (M := Ω) ψ.toLinearMap hψ).isDomain
      (Algebra.TensorProduct.map (AlgHom.id Ω Ω) ψ)
  have hg' : ψ (AdjoinRoot.of F g) ∈ nonZeroDivisors R := by
    refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ?_
    rw [map_eq_zero_iff ψ hψ] at h0
    obtain ⟨b, hb, h_loc_2449⟩ := monic_adjoin_root_specialization Ω F hF hg
    refine (h_loc_2449 Ω ((map_ne_zero_iff _ h_loc_14512).2 hb)).2 ?_
    rw [h0, TensorProduct.tmul_zero]
  obtain ⟨a₂, ha₂, h₂⟩ := monic_adjoin_root_specialization Ω F hF hg
  obtain ⟨a₃, ha₃, h₃⟩ := base_change_non_zero_divisor (A := A) hg'
  refine ⟨a₂ * a₃, mul_ne_zero ha₂ ha₃, fun k _ _ hk ↦ ?_⟩
  rw [map_mul] at hk
  obtain ⟨hD, h0⟩ := h₂ k (left_ne_zero_of_mul hk)
  exact localization_of_power_mem_range ψ hψ _ h_loc_25103 h0 (h₃ k (right_ne_zero_of_mul hk).isUnit)

theorem exists_open_domain_fibers (A R Ω : Type*) [CommRing A] [CharZero A] [CommRing R]
    [Algebra A R] [Algebra.FiniteType A R] [Field Ω] [IsAlgClosed Ω] [Algebra A Ω]
    [FaithfulSMul A Ω] [IsDomain (Ω ⊗[A] R)] :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      IsDomain (k ⊗[A] R) := by
  have h_loc_14512 := FaithfulSMul.algebraMap_injective A Ω
  have : IsDomain A := IsDomain.of_faithfulSMul A Ω
  obtain ⟨a₁, ha₁, exists_chain_preimage⟩ := exists_flat_localization A R
  let R' := Localization.Away (algebraMap A R a₁)
  have : Algebra.FiniteType A R' :=
    .trans (S := R) inferInstance
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (algebraMap A R a₁)) R')
  have h_mem_2487 := localization_away_base_change (k := Ω) (R := R) (R' := R') a₁
    ((map_ne_zero_iff _ h_loc_14512).2 ha₁).isUnit
  have : IsDomain (Ω ⊗[A] R') :=
    (AlgEquiv.ofBijective _ h_mem_2487).symm.injective.isDomain (AlgEquiv.ofBijective _ h_mem_2487).symm
  have hR' : Function.Injective
      (Algebra.TensorProduct.includeRight : R' →ₐ[A] Ω ⊗[A] R') :=
    Algebra.TensorProduct.includeRight_injective h_loc_14512
  have : IsDomain R' := hR'.isDomain _
  have : FaithfulSMul A R' := by
    rw [faithfulSMul_iff_algebraMap_injective]
    have h : Function.Injective (algebraMap A (Ω ⊗[A] R')) := by
      rw [IsScalarTower.algebraMap_eq A Ω (Ω ⊗[A] R'), RingHom.coe_comp]
      exact (algebraMap Ω (Ω ⊗[A] R')).injective.comp h_loc_14512
    rw [← (Algebra.TensorProduct.includeRight : R' →ₐ[A] Ω ⊗[A] R').comp_algebraMap,
      RingHom.coe_comp] at h
    exact h.of_comp
  obtain ⟨a', ha', h'⟩ := exists_generic_domain_localization A R' Ω
  refine ⟨a₁ * a', mul_ne_zero ha₁ ha', fun k _ _ hk ↦ ?_⟩
  rw [map_mul] at hk
  have := h' k (right_ne_zero_of_mul hk)
  exact (localization_away_base_change (k := k) (R := R) (R' := R') a₁
    (left_ne_zero_of_mul hk).isUnit).injective.isDomain _

end CoordinateRings
