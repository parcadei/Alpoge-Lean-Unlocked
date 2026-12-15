import P.AlgebraicRelationOfCofiniteSpecializat_M93208
import P.MapSubSumZsmul_M12677
import P.PrimeQuotientSubstitutionRelations_M39144
import P.IsTranscendenceBasisSumElim_M53942
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.SchemeDifferential
open CategoryTheory AlgebraicGeometry
open int_106 (Abe_100 Equ_100 Alg_100)
open finite_place_sum.ControlledFiberMap (BoundedCoefficientFamily exists_alg_equiv_of_fixed_values)

theorem eval_jacobian_minor {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : Abe_100 K) {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i')
    (P : PairedCoreHypotheses.WittCoordinateLift A i) {U : A.X.left.Opens} (m : ⊤ ≤ P.derivation_compatibility_of_realizations ⁻¹ᵁ U) :
    ⊤ ≤ (PairedCoreHypotheses.WittCoordinateLift.map A ψ h P).derivation_compatibility_of_realizations ⁻¹ᵁ U ∧ ∀ s, PairedCoreHypotheses.ev (PairedCoreHypotheses.WittCoordinateLift.map A ψ h P).derivation_compatibility_of_realizations U s = ψ (PairedCoreHypotheses.ev P.derivation_compatibility_of_realizations U s) := by
  rw [PairedCoreHypotheses.spectrum_derivation_naturality]
  exact PairedCoreHypotheses.AnalyticGeometry.map_witt_eval_1 m ψ

theorem bounded_generated_family_transfer {K : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} (P : BoundedCoefficientFamily A e) (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z), exists_alg_equiv_of_fixed_values A (fun z _ => k z) P = P) :
    ∃ P' : PairedCoreHypotheses.TranslatedThresholdFamily A, PairedCoreHypotheses.WittCoordinateLift.map A e rfl P' = P := by
  obtain ⟨y, hy⟩ := finite_place_sum.ControlledFiberMap.descend_invariant_complex_point e P.derivation_compatibility_of_realizations fun σ k => (PairedCoreHypotheses.spectrum_derivation_naturality A _ _ P).symm.trans (congrArg PairedCoreHypotheses.WittCoordinateLift.derivation_compatibility_of_realizations (h σ k))
  have := finite_place_sum.ControlledFiberMap.spec_map_field_epi e
  have w : y ≫ A.X.hom = PairedCoreHypotheses.specMap_1 (algebraMap K Alg_100) := power_series_map_of_derivations (algebraMap K Alg_100) e A.X.hom y ((congrArg (· ≫ A.X.hom) hy).trans (Over.w P.hom))
  let P' : PairedCoreHypotheses.TranslatedThresholdFamily A := Additive.ofMul (Over.homMk (U := PairedCoreHypotheses.spec (algebraMap K Alg_100)) (V := A.X) y w)
  exact ⟨P', PairedCoreHypotheses.WittCoordinateLift.ext ((PairedCoreHypotheses.spectrum_derivation_naturality A e rfl P').trans hy)⟩

theorem height_aeval_le {R : Type} [Field R] {Y : Scheme.{0}} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ P ⁻¹ᵁ U) : PairedCoreHypotheses.ev P U 1 = 1 :=
  (dif_pos h).trans (tendsto_of_flat_valuation_transfer P U h)

theorem exists_partial_specialization_lift {R : Type} [Field R] {Y : Scheme.{0}} (P : Spec (.of R) ⟶ Y) {U U' : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) (n : PairedCoreHypotheses.ev P U s ≠ 0)
    (e : U ⊓ U' = Y.basicOpen s) : ⊤ ≤ P ⁻¹ᵁ U' :=
  (valuation_base_change_of_order_one P U').2 ((e.ge.trans inf_le_right) ((valuation_base_change_of_order_one P _).1 (is_transcendence_basis_sum_elim P U h s fun z => n ((dif_pos h).trans z))))

end CanonicalHeights_1.P.SchemeDifferential
