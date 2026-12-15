import P.AnalyticAtMatrixOf_M60607
import P.ExplicitInequalities_M86570
import P.SubIsRelativeDerivationIff_M83381
import P.ExistsComplexAutExtension_M75231

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Eff_100 Matrix CategoryTheory AlgebraicGeometry NumberField ComplexTorusAction

namespace iterated_derivative_bound_away_from_primes

theorem map_injective_1 {K R R' : Type} [Field K] [Field R] [Field R'] (A : Abe_100 K) {i : K →+* R}
    {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') : Function.Injective (WittCoordinateLift.map A ψ h) := by
  intro P Q e
  have : Flat (specMap_1 ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (specMap_1 ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (specMap_1 ψ)
  exact WittCoordinateLift.ext ((cancel_epi (specMap_1 ψ)).mp (congrArg WittCoordinateLift.derivation_compatibility_of_realizations e))

theorem spec_map_comp_2 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) :
    specMap_1 g ≫ specMap_1 f = specMap_1 (g.comp f) := by
  simp [specMap_1, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

end iterated_derivative_bound_away_from_primes

theorem number_field_geometry_property_1 : iterated_derivative_bound_away_from_primes := by
  intro K _ A e m c U t u hu k Z X S w hL hS hw γ ⟨E, f⟩ n P hn hP
  obtain ⟨ψ, hψ⟩ := DualLieFrames.T.exists_complex_aut_extension e γ.1
  let σ : Eff_100.bou_100 (e '' K) := ⟨ψ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hψ, γ.2 z hz]⟩
  have pS : E.p ∉ S := fun mem => hw E.p mem E.prime.out (by
    have := (sub_is_relative_derivation_iff E E.p).2 dvd_rfl
    simpa [Isr_100] using this)
  have fix := hS e E.p E.e σ γ.1 pS (fun z => hψ z) f
  have n₀ : n ≠ 0 := by
    rintro rfl
    exact hn ((sub_is_relative_derivation_iff E 0).2 (dvd_zero _))
  obtain ⟨a, ha⟩ : ∃ a, Z.cover a = WittCoordinateLift.map A e rfl P := by
    obtain ⟨v, wed_100⟩ := hu.surj (WittCoordinateLift.map A e rfl P)
    obtain ⟨w', rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 Z.det_ne_zero.isUnit) v
    obtain ⟨R, hR⟩ := Z.exi_130.exists_continuous_linear_equiv_uniformization
    obtain ⟨x, rfl⟩ := R.surjective w'
    exact ⟨x, by rw [Z.coordinate_pow_eq_sum, ← hR]; exact wed_100⟩
  obtain ⟨b, hb, hba⟩ := ComplexTorusAction.mem_period_lattice_iff.1 ((hL.periods (n • a)).2 (by
    rw [map_nsmul, ha, ← map_nsmul, hP, map_zero]))
  set y : auxiliary_index_type (Fin (dim A)) := (n : ℚ)⁻¹ • b with hy
  have ry : chain_of_injective_reindexing y = a := by
    have nR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    ext i
    · have := congrFun (congrArg Prod.fst hba) i
      simp [chain_of_injective_reindexing, y] at this ⊢
      rw [this]
      field_simp
    · have := congrFun (congrArg Prod.snd hba) i
      simp [chain_of_injective_reindexing, y] at this ⊢
      rw [this]
      field_simp
  have ny : n • (y : auxiliary_index_type (Fin (dim A)) ⧸ X.lattice) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, hy, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 n₀), one_smul]
    exact (QuotientAddGroup.eq_zero_iff b).2 hb
  have mv := (hL.action σ y y).1 (fix n _ (fun d => hn ((sub_is_relative_derivation_iff E n).2 d)) ny)
  rw [ry] at mv
  refine iterated_derivative_bound_away_from_primes.map_injective_1 A e rfl ?_
  apply WittCoordinateLift.ext
  have e₁ : (WittCoordinateLift.map A e rfl P).derivation_compatibility_of_realizations = specMap_1 e ≫ P.derivation_compatibility_of_realizations := rfl
  have e₂ : (WittCoordinateLift.map A e rfl (γ • P)).derivation_compatibility_of_realizations = specMap_1 e ≫ specMap_1 (γ.1 : Alg_100 →+* Alg_100) ≫ P.derivation_compatibility_of_realizations := rfl
  rw [e₂, ← ha, mv, ha, e₁, ← Category.assoc, ← Category.assoc, iterated_derivative_bound_away_from_primes.spec_map_comp_2, iterated_derivative_bound_away_from_primes.spec_map_comp_2]
  congr 2
  exact (RingHom.ext fun z => hψ z).symm

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
