module
public import P.DedekindDomainCondition_M09743
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.DedekindDomain.Dvr

public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1.number_ring_factorization

open IsLocalRing

private lemma formally_smooth_quotient_map {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (Q : Ideal R) [Algebra.FormallySmooth R B] :
    Algebra.FormallySmooth (R ⧸ Q) (B ⧸ Q.map (algebraMap R B)) := by
  refine Algebra.FormallySmooth.iff_comp_surjective.2 fun C _ _ J blo_104 g => ?_
  letI : Algebra R C := ((algebraMap (R ⧸ Q) C).comp (Ideal.Quotient.mk Q)).toAlgebra
  haveI : IsScalarTower R (R ⧸ Q) C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g' : B →ₐ[R] C ⧸ J :=
    (g.restrictScalars R).comp (Ideal.Quotient.mkₐ R (Q.map (algebraMap R B)))
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.comp_surjective R B J blo_104 g'
  have exists_det_difference_representation : ∀ b ∈ Q.map (algebraMap R B), f b = 0 := by
    intro b hb
    refine Submodule.span_induction (hx := hb) ?_ (by simp) (fun x y _ _ hx hy => by
      rw [map_add, hx, hy, add_zero]) (fun a x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero])
    rintro _ ⟨q, hq, rfl⟩
    rw [f.commutes]
    change algebraMap (R ⧸ Q) C (Ideal.Quotient.mk Q q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hq, map_zero]
  let h_loc_21786 : B ⧸ Q.map (algebraMap R B) →ₐ[R ⧸ Q] C :=
    { Ideal.Quotient.lift _ f.toRingHom exists_det_difference_representation with
      commutes' := fun r => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        change f (algebraMap R B r) = _
        rw [f.commutes]
        rfl }
  refine ⟨h_loc_21786, AlgHom.ext fun x => ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact AlgHom.congr_fun hf b

set_option maxHeartbeats 1000000 in
theorem dedekind_extension_condition_holds_2 : exists_prime_over_with_valuation_localization := by
  intro h_arg_305 R F _ _ _ _ A Q _ hQ h_ne_zero_368 hfin eval2_smul_of_is_homogeneous fde_100 h_le_4957
  classical
  haveI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing R A
  obtain ⟨M, hM, h_le_1633⟩ := Ideal.exists_le_maximal _ h_le_4957
  haveI := hM.isPrime
  obtain ⟨P, h_loc_2095, -⟩ := Ideal.exists_minimalPrimes_le h_le_1633
  haveI hPp : P.IsPrime := h_loc_2095.1.1
  have hQP : Q.map (algebraMap R A) ≤ P := h_loc_2095.1.2
  have hcomap : P.comap (algebraMap R A) = Q :=
    (hQ.eq_of_le (Ideal.IsPrime.comap (algebraMap R A)).ne_top
      (Ideal.map_le_iff_le_comap.1 hQP)).symm
  refine ⟨P, hPp, hcomap, ?_⟩
  let B := Localization.AtPrime P
  haveI : IsNoetherianRing B := IsLocalization.isNoetherianRing P.primeCompl B inferInstance
  haveI : IsDomain B := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  haveI : Algebra.FormallySmooth A B := Algebra.FormallySmooth.of_isLocalization P.primeCompl
  haveI : Algebra.FormallySmooth R B := Algebra.FormallySmooth.comp R A B
  haveI : Algebra.EssFiniteType A B := Algebra.EssFiniteType.of_isLocalization _ P.primeCompl
  haveI : Algebra.EssFiniteType R B := Algebra.EssFiniteType.comp R A B
  set I := Q.map (algebraMap R B) with hI
  have h_loc_4218 : I = (Q.map (algebraMap R A)).map (algebraMap A B) := by
    rw [hI, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hIm : I ≤ maximalIdeal B := by
    rw [h_loc_4218, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hQP
  haveI : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal B).ne_top hIm)
  haveI : IsLocalRing (B ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  letI : Field (R ⧸ Q) := Ideal.Quotient.field Q
  haveI : Finite (R ⧸ Q) := hfin
  letI : Algebra (R ⧸ Q) (B ⧸ I) := Ideal.Quotient.algebraQuotientMapQuotient
  have pairing_sub_left : Algebra.FormallySmooth (R ⧸ Q) (B ⧸ I) := formally_smooth_quotient_map Q
  have uniform_points_of_dehomogenization : Algebra.EssFiniteType (R ⧸ Q) (B ⧸ I) :=
    (inferInstance : Algebra.EssFiniteType (R ⧸ Q) (B ⧸ Q.map (algebraMap R B)))
  have hprime : ∀ p : Ideal (B ⧸ I), p.IsPrime → p.IsMaximal := by
    intro p hp
    let J := p.comap (Ideal.Quotient.mk I)
    have hme_112 : J.comap (algebraMap A B) = P := by
      refine le_antisymm ?_ (h_loc_2095.2 ⟨Ideal.IsPrime.comap _, ?_⟩ ?_)
      · exact (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)).trans
          (Localization.AtPrime.comap_maximalIdeal (I := P)).le
      · rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
        intro q hq
        change Ideal.Quotient.mk I (algebraMap R B q) ∈ p
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hq)]
        exact p.zero_mem
      · exact (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)).trans
          (Localization.AtPrime.comap_maximalIdeal (I := P)).le
    have blo_104 : J = maximalIdeal B := by
      rw [← IsLocalization.map_comap P.primeCompl B J]
      change Ideal.map (algebraMap A B) (J.comap (algebraMap A B)) = _
      rw [hme_112, Localization.AtPrime.map_eq_maximalIdeal]
    have projection_intertwines_matrix : p = maximalIdeal (B ⧸ I) := by
      refine le_antisymm (le_maximalIdeal hp.ne_top) fun x hx => ?_
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hb : b ∈ maximalIdeal B := by
        by_contra h
        exact hx ((notMem_maximalIdeal.1 h).map _)
      rw [← blo_104] at hb
      exact hb
    rw [projection_intertwines_matrix]
    exact maximalIdeal.isMaximal _
  haveI : Ring.KrullDimLE 0 (B ⧸ I) := Ring.krullDimLE_zero_iff.2 hprime
  haveI : IsArtinianRing (B ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have h_loc_7392 : IsField (B ⧸ I) := h_arg_305 (R ⧸ Q) (B ⧸ I) uniform_points_of_dehomogenization pairing_sub_left
  have h_loc_16466 : I.IsMaximal := Ideal.Quotient.maximal_of_isField I h_loc_7392
  have h_loc_9656 : I = maximalIdeal B := IsLocalRing.eq_maximalIdeal h_loc_16466
  haveI : Q.IsPrime := hQ.isPrime
  let valuation_bound_apply_pair := Localization.AtPrime Q
  haveI : IsDiscreteValuationRing valuation_bound_apply_pair :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R h_ne_zero_368 valuation_bound_apply_pair
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible valuation_bound_apply_pair
  have hunit : ∀ y : Q.primeCompl, IsUnit (algebraMap R B y) := by
    rintro ⟨y, hy⟩
    change IsUnit (algebraMap R B y)
    rw [IsScalarTower.algebraMap_apply R A B]
    exact IsLocalization.map_units B (⟨algebraMap R A y, fun h => hy (by rw [← hcomap]; exact h)⟩ :
      P.primeCompl)
  let φ : valuation_bound_apply_pair →+* B := IsLocalization.lift hunit
  have hφ : φ.comp (algebraMap R valuation_bound_apply_pair) = algebraMap R B := IsLocalization.lift_comp hunit
  have hprinc : (maximalIdeal B).IsPrincipal := by
    refine ⟨⟨φ ϖ, ?_⟩⟩
    rw [← h_loc_9656, hI, ← hφ, ← Ideal.map_map, Localization.AtPrime.map_eq_maximalIdeal,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.map_span,
      Set.image_singleton]
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := B)).out 5 2).1 hprinc

end w_arith.AbelianHeights_1.Neron_1.number_ring_factorization
