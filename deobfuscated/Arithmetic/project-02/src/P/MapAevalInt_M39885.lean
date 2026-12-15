module
public import P.AdditionLawBound_M62209
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace effective_coset_bound

private theorem finite_bounded_int_mv_polynomials (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | w_arith.V.EffectiveForm_1.Bounded_1 e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have h_monic_17 : ∀ H : MvPolynomial σ ℤ, w_arith.V.EffectiveForm_1.Bounded_1 e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
      Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, w_arith.V.EffectiveForm_1.Bounded_1 e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e :=
    fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' h_le_7456 h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := h_monic_17 H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := h_monic_17 H' h_le_7456 a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

private theorem aeval_smul_of_is_homogeneous {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private theorem map_aeval_int {S S' σ F : Type} [CommRing S] [CommRing S'] [Algebra ℤ S] [Algebra ℤ S']
    [FunLike F S S'] [RingHomClass F S S']
    (φ : F) (x : σ → S)
    (H : MvPolynomial σ ℤ) : φ (aeval x H) = aeval (fun i => φ (x i)) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

variable {E : Type} [Field E] {r : ℕ} (T : Finset (Fin (r + 1)))

def universal_bounded_polynomial (H : MvPolynomial (Option T) ℤ) : Polynomial (FractionRing (MvPolynomial T E)) :=
  aeval (fun o : Option T => o.elim Polynomial.X fun t =>
    Polynomial.C (algebraMap (MvPolynomial T E) (FractionRing (MvPolynomial T E)) (X t))) H

def rational_shadow_estimate (H : MvPolynomial (Option T) ℤ) (l : Fin (r + 1)) :
    MvPolynomial (Fin (r + 1)) (FractionRing (MvPolynomial T E)) :=
  aeval (fun o : Option T => o.elim (X l) fun t =>
    C (algebraMap (MvPolynomial T E) (FractionRing (MvPolynomial T E)) (X t))) H

def generic_relation_ideal (hs : Fin (r + 1) → MvPolynomial (Option T) ℤ) :
    Ideal (MvPolynomial (Fin (r + 1)) (FractionRing (MvPolynomial T E))) :=
  Ideal.span (Set.range fun l => rational_shadow_estimate (E := E) T (hs l) l)

theorem rational_shadow_polynomial_estimate (H : MvPolynomial (Option T) ℤ) (l : Fin (r + 1)) :
    rational_shadow_estimate (E := E) T H l = Polynomial.aeval (X l) (universal_bounded_polynomial (E := E) T H) := by
  rw [universal_bounded_polynomial, map_aeval_int, rational_shadow_estimate]
  congr 2
  funext o
  cases o <;> simp [MvPolynomial.algebraMap_eq]

private theorem universal_bounded_polynomial_of_integer (H : MvPolynomial (Option T) ℤ) :
    universal_bounded_polynomial (E := E) T H = Polynomial.map (algebraMap (MvPolynomial T E) (FractionRing (MvPolynomial T E)))
      (optionEquivLeft E T (MvPolynomial.map (Int.castRingHom E) H)) := by
  have : (aeval (fun o : Option T => o.elim Polynomial.X fun t =>
      Polynomial.C (algebraMap (MvPolynomial T E) (FractionRing (MvPolynomial T E)) (X t))) :
        MvPolynomial (Option T) ℤ →ₐ[ℤ] Polynomial (FractionRing (MvPolynomial T E))).toRingHom =
      (Polynomial.mapRingHom (algebraMap (MvPolynomial T E) (FractionRing (MvPolynomial T E)))).comp
        ((optionEquivLeft E T).toAlgHom.toRingHom.comp (MvPolynomial.map (Int.castRingHom E))) := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun o => ?_
    cases o <;> simp
  exact RingHom.congr_fun this H

theorem universal_polynomial_ne_zero [CharZero E] {H : MvPolynomial (Option T) ℤ} (hH : H ≠ 0) :
    universal_bounded_polynomial (E := E) T H ≠ 0 := by
  intro h
  rw [universal_bounded_polynomial_of_integer] at h
  apply hH
  have h1 := Polynomial.map_injective _ (IsFractionRing.injective (MvPolynomial T E) (FractionRing (MvPolynomial T E)))
    (h.trans (Polynomial.map_zero _).symm)
  have h2 := (optionEquivLeft E T).injective (h1.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ Int.cast_injective (h2.trans (map_zero _).symm)

theorem finite_primes_over_polynomial_ideal [CharZero E] (hs : Fin (r + 1) → MvPolynomial (Option T) ℤ) (eva_108 : ∀ l, hs l ≠ 0) :
    {P : Ideal (MvPolynomial (Fin (r + 1)) (FractionRing (MvPolynomial T E))) |
      P.IsPrime ∧ generic_relation_ideal T hs ≤ P}.Finite := by
  classical
  set I := generic_relation_ideal (E := E) T hs
  have hX : ∀ l, IsIntegral (FractionRing (MvPolynomial T E)) (Ideal.Quotient.mk I (X l)) := fun l => by
    refine IsAlgebraic.isIntegral ⟨universal_bounded_polynomial T (hs l), universal_polynomial_ne_zero T (eva_108 l), ?_⟩
    rw [← Ideal.Quotient.mkₐ_eq_mk (FractionRing (MvPolynomial T E)), Polynomial.aeval_algHom_apply, ← rational_shadow_polynomial_estimate,
      Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨l, rfl⟩)
  haveI : Algebra.IsIntegral (FractionRing (MvPolynomial T E)) (MvPolynomial (Fin (r + 1)) (FractionRing (MvPolynomial T E)) ⧸ I) := ⟨fun a => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction p using MvPolynomial.induction_on with
    | C c =>
      have := isIntegral_algebraMap (R := FractionRing (MvPolynomial T E)) (A := MvPolynomial (Fin (r + 1)) (FractionRing (MvPolynomial T E)) ⧸ I) (x := c)
      rwa [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq] at this
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p l hp => rw [map_mul]; exact hp.mul (hX l)⟩
  haveI : Algebra.FiniteType (FractionRing (MvPolynomial T E)) (MvPolynomial (Fin (r + 1)) (FractionRing (MvPolynomial T E)) ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ _ I) (Ideal.Quotient.mkₐ_surjective _ I)
  haveI : Module.Finite (FractionRing (MvPolynomial T E)) (MvPolynomial (Fin (r + 1)) (FractionRing (MvPolynomial T E)) ⧸ I) := Algebra.IsIntegral.finite
  haveI : IsArtinianRing (MvPolynomial (Fin (r + 1)) (FractionRing (MvPolynomial T E)) ⧸ I) := IsArtinianRing.of_finite (FractionRing (MvPolynomial T E)) _
  refine (Set.finite_range fun p : PrimeSpectrum (MvPolynomial (Fin (r + 1)) (FractionRing (MvPolynomial T E)) ⧸ I) =>
    p.asIdeal.comap (Ideal.Quotient.mk I)).subset ?_
  rintro P ⟨hP, hIP⟩
  refine ⟨⟨P.map (Ideal.Quotient.mk I),
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])⟩, ?_⟩
  show Ideal.comap _ (Ideal.map _ P) = P
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
    sup_eq_left.2 hIP]

end effective_coset_bound

open effective_coset_bound in
theorem effective_coset_bound_holds : effective_coset_bound := by
  intro k _ _ r ι ρ ω G g E _ _
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  classical
  have hB : ∀ T : Finset (Fin (r + 1)), {hs : Fin (r + 1) → MvPolynomial (Option T) ℤ |
      ∀ l, hs l ≠ 0 ∧ w_arith.V.EffectiveForm_1.Bounded_1 g (hs l)}.Finite :=
    fun T => (Set.Finite.pi fun _ => finite_bounded_int_mv_polynomials (Option T) g).subset fun hs h l _ => (h l).2
  set Ker : Set (Ideal (MvPolynomial (Fin (r + 1)) E)) := ⋃ T : Finset (Fin (r + 1)),
    ⋃ hs ∈ {hs : Fin (r + 1) → MvPolynomial (Option T) ℤ | ∀ l, hs l ≠ 0 ∧ w_arith.V.EffectiveForm_1.Bounded_1 g (hs l)},
      (fun P => P.comap (MvPolynomial.map (algebraMap E (FractionRing (MvPolynomial T E))))) ''
        {P | P.IsPrime ∧ generic_relation_ideal T hs ≤ P} with h_loc_13674
  have hfin : Ker.Finite :=
    Set.finite_iUnion fun T => (hB T).biUnion fun hs h => (finite_primes_over_polynomial_ideal T hs fun l => (h l).1).image _
  refine ((hfin.image fun J => {p : G.FieldValuedPoint E | ∀ (q : MvPolynomial (Fin (r + 1)) E) (e : ℕ),
    q.IsHomogeneous e → q ∈ J → aeval p.1.rep q = 0}).preimage SetLike.coe_injective.injOn).subset ?_
  rintro finite_place_sum ⟨L, _, _, _, _, δ, o, b, T, hb, -, hind, hsize, hmem⟩
  choose hs eva_108 noe_100 exi_115 using hsize
  have hg : Function.Injective (aeval fun t : T => b t : MvPolynomial T E →ₐ[E] L) :=
    algebraicIndependent_iff_injective_aeval.1 hind
  set φ := IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial T E)) hg with hφ
  set ψ := eval₂Hom (φ : FractionRing (MvPolynomial T E) →+* L) b with hψ
  have h_loc_6306 : ∀ t : T, φ (algebraMap (MvPolynomial T E) (FractionRing (MvPolynomial T E)) (X t)) = b t := fun t => by
    simp [hφ, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  have hcomap : (RingHom.ker ψ).comap (MvPolynomial.map (algebraMap E (FractionRing (MvPolynomial T E)))) =
      RingHom.ker (aeval b : MvPolynomial (Fin (r + 1)) E →ₐ[E] L) := by
    ext q
    simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe]
    rw [hψ, coe_eval₂Hom, eval₂_map, AlgHom.comp_algebraMap, aeval_def]
  have hrel : generic_relation_ideal T hs ≤ RingHom.ker ψ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [rational_shadow_estimate]
    rw [map_aeval_int]
    convert exi_115 l using 3
    funext o
    cases o <;> simp [hψ, h_loc_6306]
  rw [Set.mem_preimage]
  refine ⟨RingHom.ker (aeval b : MvPolynomial (Fin (r + 1)) E →ₐ[E] L), ?_, ?_⟩
  · simp only [h_loc_13674, Set.mem_iUnion]
    exact ⟨T, hs, fun l => ⟨eva_108 l, noe_100 l⟩, RingHom.ker ψ, ⟨RingHom.ker_isPrime ψ, hrel⟩, hcomap⟩
  · obtain ⟨u, hu, hrep⟩ := hb.exists_nonzero_smul_of_common_image (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep δ)
    ext p
    simp only [Set.mem_setOf_eq, SetLike.mem_coe, hmem p, HomogeneousCoefficientSystem.FieldValuedPoint.Specialises_1]
    refine forall_congr' fun q => forall_congr' fun e => forall_congr' fun hq => imp_congr_left ?_
    rw [RingHom.mem_ker, hrep, aeval_smul_of_is_homogeneous hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

end Corollaries_1.LogCotangent_1
