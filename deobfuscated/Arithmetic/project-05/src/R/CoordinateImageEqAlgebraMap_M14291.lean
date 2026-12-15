import Mathlib
import R.IsNoetherianOfAffineSections_M62918

universe u

namespace SchemeGeometry_7

@[reducible] def polynomial_space_1 (k : Type u) [Field k] (m : ℕ) : Type u :=
  MvPolynomial (ULift.{u} (Fin m)) k

noncomputable def coordinate_image_1 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (polynomial_space_1 k m) S] (j : Fin m) : S :=
  algebraMap (polynomial_space_1 k m) S (MvPolynomial.X (ULift.up.{u} j))

theorem coordinate_image_eq_algebra_map (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (polynomial_space_1 k m) S] (j : Fin m) :
    coordinate_image_1 k m S j =
      algebraMap (polynomial_space_1 k m) S (MvPolynomial.X (ULift.up.{u} j)) :=
  rfl

private theorem regular_local_polynomial_at_prime (k : Type u) [Field k] (m : ℕ)
    (p : Ideal (polynomial_space_1 k m)) (hp : p.IsPrime) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  have := hp
  infer_instance

private theorem regular_local_at_prime_transfer (P S : Type u) [CommRing P] [CommRing S] [Algebra P S]
    [Algebra.Etale P S] [IsNoetherianRing P]
    (hreg : ∀ (p : Ideal P) [p.IsPrime], IsRegularLocalRing (Localization.AtPrime p))
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] :
    IsRegularLocalRing A ∧
      ringKrullDim A = ringKrullDim (Localization.AtPrime (q.comap (algebraMap P S))) := by
  have : Algebra.FiniteType P S := inferInstance
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing P S
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing q.primeCompl A inferInstance
  have : IsLocalRing A := IsLocalization.AtPrime.isLocalRing A q
  let : Algebra P A := ((algebraMap S A).comp (algebraMap P S)).toAlgebra
  have : IsScalarTower P S A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Flat P S := inferInstance
  have : Module.Flat S A := IsLocalization.flat A q.primeCompl
  have : Module.Flat P A := Module.Flat.trans P S A
  have : Algebra.FormallyUnramified P S := inferInstance
  have : Algebra.FormallyUnramified S A :=
    Algebra.FormallyUnramified.of_isLocalization q.primeCompl
  have : Algebra.FormallyUnramified P A := Algebra.FormallyUnramified.comp P S A
  have : Algebra.EssFiniteType P S := inferInstance
  have : Algebra.EssFiniteType S A := Algebra.EssFiniteType.of_isLocalization A q.primeCompl
  have : Algebra.EssFiniteType P A := Algebra.EssFiniteType.comp P S A
  have h_le_4107 : ∀ y : (q.comap (algebraMap P S)).primeCompl, IsUnit (algebraMap P A (y : P)) := by
    rintro ⟨y, hy⟩
    have hy' : algebraMap P S y ∈ q.primeCompl := hy
    have h := IsLocalization.map_units A ⟨algebraMap P S y, hy'⟩
    rw [IsScalarTower.algebraMap_apply P S A]
    exact h
  let : Algebra (Localization.AtPrime (q.comap (algebraMap P S))) A :=
    (IsLocalization.lift h_le_4107).toAlgebra
  have : IsScalarTower P (Localization.AtPrime (q.comap (algebraMap P S))) A :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq h_le_4107 x).symm
  have : Module.Flat (Localization.AtPrime (q.comap (algebraMap P S))) A :=
    (Module.flat_iff_of_isLocalization (Localization.AtPrime (q.comap (algebraMap P S)))
      (q.comap (algebraMap P S)).primeCompl A).mpr ‹_›
  have : Algebra.FormallyUnramified (Localization.AtPrime (q.comap (algebraMap P S))) A :=
    Algebra.FormallyUnramified.localization_base (M := (q.comap (algebraMap P S)).primeCompl)
  have : Algebra.EssFiniteType (Localization.AtPrime (q.comap (algebraMap P S))) A :=
    Algebra.EssFiniteType.of_comp P (Localization.AtPrime (q.comap (algebraMap P S))) A
  have : IsRegularLocalRing (Localization.AtPrime (q.comap (algebraMap P S))) :=
    hreg _
  have : IsLocalHom (algebraMap (Localization.AtPrime (q.comap (algebraMap P S))) A) := by
    constructor
    intro r hr
    obtain ⟨⟨x, s⟩, hx⟩ :=
      IsLocalization.surj (M := (q.comap (algebraMap P S)).primeCompl) r
    have hxA : algebraMap (Localization.AtPrime (q.comap (algebraMap P S))) A r
        * algebraMap P A (s : P) = algebraMap P A x := by
      have h := congrArg (algebraMap (Localization.AtPrime (q.comap (algebraMap P S))) A) hx
      rw [map_mul] at h
      rw [IsScalarTower.algebraMap_apply P
            (Localization.AtPrime (q.comap (algebraMap P S))) A (s : P),
        IsScalarTower.algebraMap_apply P
            (Localization.AtPrime (q.comap (algebraMap P S))) A x]
      exact h
    have h2 : IsUnit (algebraMap P A x) := by
      rw [← hxA]
      exact hr.mul (h_le_4107 s)
    have h3 : IsUnit (algebraMap S A (algebraMap P S x)) := by
      rw [← IsScalarTower.algebraMap_apply P S A]
      exact h2
    have h4 : algebraMap P S x ∈ q.primeCompl :=
      (IsLocalization.AtPrime.isUnit_to_map_iff A q (algebraMap P S x)).mp h3
    have h5 : x ∈ (q.comap (algebraMap P S)).primeCompl := h4
    have abv_100 : IsUnit (algebraMap P (Localization.AtPrime (q.comap (algebraMap P S))) x) :=
      IsLocalization.map_units _ ⟨x, h5⟩
    rw [← hx] at abv_100
    exact (IsUnit.mul_iff.mp abv_100).1
  exact ⟨unramified_local_extension_property
      (Localization.AtPrime (q.comap (algebraMap P S))) A,
    regular_local_base_change
      (Localization.AtPrime (q.comap (algebraMap P S))) A⟩

theorem localization_is_regular (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (polynomial_space_1 k m) S] [Algebra.Etale (polynomial_space_1 k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] :
    IsRegularLocalRing A :=
  (regular_local_at_prime_transfer (polynomial_space_1 k m) S
    (by intro p hp; exact regular_local_polynomial_at_prime k m p hp) q A).1

theorem regular_local_etale_at_prime (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (polynomial_space_1 k m) S] [Algebra.Etale (polynomial_space_1 k m) S]
    (q : Ideal S) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) :=
  localization_is_regular k m S q (Localization.AtPrime q)

theorem krull_dim_prime_localization (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (polynomial_space_1 k m) S] [Algebra.Etale (polynomial_space_1 k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] :
    ringKrullDim A =
      ringKrullDim
        (Localization.AtPrime (q.comap (algebraMap (polynomial_space_1 k m) S))) :=
  (regular_local_at_prime_transfer (polynomial_space_1 k m) S
    (by intro p hp; exact regular_local_polynomial_at_prime k m p hp) q A).2

theorem krull_dim_at_prime (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (polynomial_space_1 k m) S] [Algebra.Etale (polynomial_space_1 k m) S]
    (q : Ideal S) [q.IsPrime] :
    ringKrullDim (Localization.AtPrime q) =
      ringKrullDim
        (Localization.AtPrime (q.comap (algebraMap (polynomial_space_1 k m) S))) :=
  krull_dim_prime_localization k m S q (Localization.AtPrime q)

theorem regular_local_ring_localization (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (polynomial_space_1 k m) S]
    [Algebra.Etale (polynomial_space_1 k m) S] (p : Ideal (polynomial_space_1 k m))
    [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p] :
    IsRegularLocalRing (Localization.AtPrime q) :=
  regular_local_etale_at_prime k m S q

theorem krull_dim_localization (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (polynomial_space_1 k m) S]
    [Algebra.Etale (polynomial_space_1 k m) S] (p : Ideal (polynomial_space_1 k m))
    [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p] :
    ringKrullDim (Localization.AtPrime q) = ringKrullDim (Localization.AtPrime p) := by
  have h : p = q.comap (algebraMap (polynomial_space_1 k m) S) := ‹q.LiesOver p›.over
  subst h
  exact krull_dim_at_prime k m S q

end SchemeGeometry_7
