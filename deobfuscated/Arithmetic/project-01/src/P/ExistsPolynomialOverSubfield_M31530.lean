import Mathlib
import P.ExistsIntermediateFieldWithIndepGenera_M07519
set_option autoImplicit false

open MvPolynomial

namespace SiegelGeometry.F

private theorem exists_injective_complex_algebra_map (L : Subfield ℂ)
    (hL : ∀ r : ℕ, ∃ t : Fin r → ℂ, AlgebraicIndependent L t)
    {S : Type} [CommRing S] [IsDomain S] [Algebra L S] (s : Set S) (hs : s.Finite)
    (htop : Algebra.adjoin L s = ⊤) : ∃ ψ : S →ₐ[L] ℂ, Function.Injective ψ := by
  have : Algebra.IsAlgebraic (Algebra.adjoin L s) S :=
    ⟨fun a => isAlgebraic_algebraMap (⟨a, by rw [htop]; trivial⟩ : Algebra.adjoin L s)⟩
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := exists_isTranscendenceBasis_subset (R := L) s
  have : Finite t := hs.subset polynomial_criterion_of_level_bounds
  obtain ⟨u, hu⟩ := hL (Nat.card t)
  let e := Finite.equivFin t
  have hu' : AlgebraicIndependent L (u ∘ e) := hu.comp e e.injective
  set R := Algebra.adjoin L (Set.range ((↑) : t → S))
  let f : R →+* ℂ :=
    (MvPolynomial.aeval (u ∘ e)).toRingHom.comp ht.1.aevalEquiv.symm.toAlgHom.toRingHom
  have hf : Function.Injective f :=
    (algebraicIndependent_iff_injective_aeval.1 hu').comp ht.1.aevalEquiv.symm.injective
  let : Algebra R ℂ := f.toAlgebra
  have : Module.IsTorsionFree R ℂ := Module.isTorsionFree_iff_algebraMap_injective.2 hf
  have : Algebra.IsAlgebraic R S := ht.isAlgebraic
  let h_loc_16503 : S →ₐ[R] ℂ := IsAlgClosed.lift
  have h_loc_20390 : ∀ r : R, h_loc_16503 (algebraMap R S r) = f r := fun r => h_loc_16503.commutes r
  refine ⟨{ h_loc_16503.toRingHom with commutes' := fun c => ?_ }, ?_⟩
  · change h_loc_16503 (algebraMap L S c) = algebraMap L ℂ c
    rw [IsScalarTower.algebraMap_apply L R S, h_loc_20390]
    change MvPolynomial.aeval (u ∘ e) (ht.1.aevalEquiv.symm (algebraMap L R c)) = _
    rw [AlgEquiv.commutes, AlgHom.commutes]
  · change Function.Injective h_loc_16503
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    refine Ideal.under_ne_bot_of_algebraic_mem (R := R) (I := RingHom.ker h_loc_16503) ha0
      (RingHom.mem_ker.2 ha) (Algebra.IsAlgebraic.isAlgebraic a) ?_
    refine eq_bot_iff.2 fun r hr => ?_
    have hr' : h_loc_16503 (algebraMap R S r) = 0 := RingHom.mem_ker.1 (Ideal.mem_comap.1 hr)
    rw [h_loc_20390, ← map_zero f] at hr'
    exact (Ideal.mem_bot).2 (hf hr')

private theorem exists_polynomial_over_subfield_1 (L : Subfield ℂ) {κ : Type} (Q : MvPolynomial κ ℂ)
    (hQ : (Q.coeffs : Set ℂ) ⊆ L) : ∃ q : MvPolynomial κ L, map L.subtype q = Q := by
  have : Q ∈ Set.range (MvPolynomial.map L.subtype) :=
    mem_range_map_iff_coeffs_subset.2 fun c hc => ⟨⟨c, hQ hc⟩, rfl⟩
  exact this

end SiegelGeometry.F

theorem SiegelGeometry.F.zilber_pink_height_bound_reduction : SiegelGeometry.F.zilber_pink_height_bound_13 → SiegelGeometry.F.frame_zilber_pink_height_bound := by
  intro h_loc_3911 κ _ P K hP hK
  obtain ⟨G, hG⟩ : P.FG := IsNoetherian.noetherian P
  change Ideal.span (G : Set (MvPolynomial κ ℂ)) = P at hG
  set C₀ : Set ℂ := K ∪ ⋃ g : G, ((g : MvPolynomial κ ℂ).coeffs : Set ℂ)
  have h_loc_7276 : C₀.Countable :=
    hK.union (Set.countable_iUnion fun g => (Finset.finite_toSet _).countable)
  set L := Subfield.closure C₀
  have hLc : Countable L := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max C₀).trans (max_le h_loc_7276.le_aleph0 le_rfl)
  have hKL : K ⊆ L := fun c hc => Subfield.subset_closure (Or.inl hc)
  let P₀ : Ideal (MvPolynomial κ L) := P.comap (MvPolynomial.map L.subtype)
  have : P₀.IsPrime := Ideal.comap_isPrime _ _
  have hadj : Algebra.adjoin L (Set.range fun i => Ideal.Quotient.mkₐ L P₀ (X i)) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, eq_top_iff]
    rintro a -
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective L P₀ a
    exact ⟨p, (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ L P₀)) p).symm⟩
  obtain ⟨ψ, hψ⟩ := exists_injective_complex_algebra_map L (h_loc_3911 L hLc).2 _
    (Set.finite_range _) hadj
  set x : κ → ℂ := fun i => ψ (Ideal.Quotient.mkₐ L P₀ (X i))
  have key : ∀ q : MvPolynomial κ L,
      eval x (map L.subtype q) = ψ (Ideal.Quotient.mkₐ L P₀ q) := by
    intro q
    have h := DFunLike.congr_fun (aeval_unique (ψ.comp (Ideal.Quotient.mkₐ L P₀))) q
    rw [AlgHom.comp_apply] at h
    rw [h, eval_map, aeval_def]
    rfl
  have hmem : ∀ q : MvPolynomial κ L, map L.subtype q ∈ P ↔ eval x (map L.subtype q) = 0 := by
    intro q
    rw [key, ← map_zero ψ, hψ.eq_iff, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    rfl
  refine ⟨x, ?_, fun Q hQ hQx => ?_⟩
  · rw [mem_zeroLocus_iff]
    intro p hp
    change eval x p = 0
    rw [← hG] at hp
    refine (Ideal.span_le (I := RingHom.ker (eval x))).2 (fun g hg => ?_) hp
    obtain ⟨q, rfl⟩ := exists_polynomial_over_subfield_1 L g fun c hc =>
      Subfield.subset_closure (Or.inr (Set.mem_iUnion.2 ⟨⟨g, hg⟩, hc⟩))
    exact RingHom.mem_ker.2 ((hmem q).1 (hG ▸ Ideal.subset_span hg))
  · obtain ⟨q, rfl⟩ := exists_polynomial_over_subfield_1 L Q fun c hc => by
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact hKL (hQ m)
    exact (hmem q).2 hQx
