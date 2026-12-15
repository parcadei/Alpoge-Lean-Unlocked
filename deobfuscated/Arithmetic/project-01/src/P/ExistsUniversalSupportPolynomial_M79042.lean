import Mathlib

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.PrimeIdealExtensions
open MvPolynomial Set

variable {k K σ : Type} [Field k] [Field K] [Algebra k K]

theorem norm_map_det_le_factorial_mul_pow {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (P : MvPolynomial σ A) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem derivation_eighth_power_sum {A B : Type} [CommRing A] [CommRing B] {f : A →+* B} (i : Function.Injective f) (P : MvPolynomial σ A) :
    (map f P).totalDegree = P.totalDegree := by
  rw [totalDegree, support_map_of_injective P i, totalDegree]

theorem exists_adjoin_coeffs_of_valuation_cover {P : MvPolynomial σ k} : IsUnit P ↔ P ≠ 0 ∧ P.totalDegree = 0 := by
  refine ⟨fun h => ⟨h.ne_zero, (isUnit_iff_totalDegree_of_isReduced.1 h).2⟩, fun ⟨p, q⟩ => ?_⟩
  rw [totalDegree_eq_zero_iff_eq_C] at q
  rw [q] at p ⊢
  exact (Ne.isUnit fun z => p (by rw [z, map_zero])).map C

theorem is_unit_map_iff (P : MvPolynomial σ k) : IsUnit (map (algebraMap k K) P) ↔ IsUnit P := by
  rw [exists_adjoin_coeffs_of_valuation_cover, exists_adjoin_coeffs_of_valuation_cover, derivation_eighth_power_sum (algebraMap k K).injective, map_ne_zero_iff _ (map_injective _ (algebraMap k K).injective)]

theorem nonempty_alg_hom_of_finite_type [IsAlgClosed k] (R : Type) [CommRing R] [Nontrivial R] [Algebra k R] [Algebra.FiniteType k R] : Nonempty (R →ₐ[k] k) := by
  obtain ⟨m, _⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
  exact ⟨(IsAlgClosed.lift : _ →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m)⟩

theorem minimal_prime_eq_ker_aeval [IsAlgClosed k] (S : Finset K) : Nonempty (Algebra.adjoin k (S : Set K) →ₐ[k] k) :=
  have : Algebra.FiniteType k (Algebra.adjoin k (S : Set K)) := (Subalgebra.fg_iff_finiteType _).1 ⟨S, rfl⟩
  nonempty_alg_hom_of_finite_type _

theorem minimal_relation_of_independent_eval [IsAlgClosed k] (P : MvPolynomial σ k) : Irreducible (map (algebraMap k K) P) ↔ Irreducible P := by
  classical
  refine ⟨fun h => ⟨mt (is_unit_map_iff P).2 h.1, fun a b e => (h.2 (e ▸ map_mul _ a b)).imp (is_unit_map_iff a).1 (is_unit_map_iff b).1⟩,
    fun h => ⟨mt (is_unit_map_iff P).1 h.1, fun A B e => ?_⟩⟩
  obtain ⟨φ⟩ := minimal_prime_eq_ker_aeval (k := k) (A.coeffs ∪ B.coeffs)
  have l (Q : MvPolynomial σ K) (q : Q.coeffs ⊆ A.coeffs ∪ B.coeffs) :
      Q ∈ range (map (algebraMap (Algebra.adjoin k ((A.coeffs ∪ B.coeffs : Finset K) : Set K)) K)) :=
    mem_range_map_iff_coeffs_subset.2 fun x m => ⟨⟨x, Algebra.subset_adjoin (q m)⟩, rfl⟩
  obtain ⟨a, ha⟩ := l A Finset.subset_union_left
  obtain ⟨b, hb⟩ := l B Finset.subset_union_right
  generalize Algebra.adjoin k ((A.coeffs ∪ B.coeffs : Finset K) : Set K) = R at φ a b ha hb
  subst ha hb
  have i : Function.Injective (algebraMap R K) := Subtype.val_injective
  have e1 : map (algebraMap k R) P = a * b := map_injective _ i (by rw [map_map, map_mul]; exact e)
  have e2 : P = map φ.toRingHom a * map φ.toRingHom b := by
    rw [← map_mul, ← e1, map_map, show φ.toRingHom.comp (algebraMap k R) = .id k from φ.comp_algebraMap, map_id]
  have n := mul_ne_zero_iff.1 (e ▸ (map_ne_zero_iff _ (map_injective _ (algebraMap k K).injective)).2 h.ne_zero)
  have n' := mul_ne_zero_iff.1 (e2 ▸ h.ne_zero)
  have d1 := totalDegree_mul_of_isDomain n.1 n.2
  have d2 := totalDegree_mul_of_isDomain n'.1 n'.2
  rw [← e, derivation_eighth_power_sum (algebraMap k K).injective] at d1
  rw [← e2] at d2
  have d3 := (norm_map_det_le_factorial_mul_pow φ.toRingHom a).trans_eq (derivation_eighth_power_sum i a).symm
  have analytic_complexity_bound := (norm_map_det_le_factorial_mul_pow φ.toRingHom b).trans_eq (derivation_eighth_power_sum i b).symm
  exact (h.2 e2).imp (fun u => exists_adjoin_coeffs_of_valuation_cover.2 ⟨n.1, by have := (exists_adjoin_coeffs_of_valuation_cover.1 u).2; omega⟩) fun u => exists_adjoin_coeffs_of_valuation_cover.2 ⟨n.2, by have := (exists_adjoin_coeffs_of_valuation_cover.1 u).2; omega⟩

theorem exists_universal_support_polynomial {D : Type} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D] {g : D →+* K} (i : Function.Injective g) {t : K}
    {R A : Polynomial D} (p : Irreducible R) (h : R.eval₂ g t = 0) (a : A.eval₂ g t = 0) : R ∣ A := by
  obtain ⟨_, c⟩ : ∃ _ : Algebra (FractionRing D) K, (algebraMap (FractionRing D) K).comp (algebraMap D _) = g :=
    ⟨(IsFractionRing.lift i).toAlgebra, RingHom.ext fun x => IsFractionRing.lift_algebraMap i x⟩
  have q := p.isPrimitive fun d => by
    rw [Polynomial.eq_C_of_natDegree_eq_zero d, Polynomial.eval₂_C, map_eq_zero_iff _ i] at h
    exact p.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero d, h, map_zero])
  rw [← c, ← Polynomial.eval₂_map, ← Polynomial.aeval_def] at h a
  exact q.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing D) ((Dvd.intro _
    (minpoly.eq_of_irreducible ((q.irreducible_iff_irreducible_map_fraction_map (K := FractionRing D)).1 p) h)).trans (minpoly.dvd _ t a))

theorem gen {η : Option σ → K} (i : AlgebraicIndependent k (η ∘ some)) {χ A : MvPolynomial (Option σ) k} (p : Irreducible χ)
    (h : aeval η χ = 0) (a : aeval η A = 0) : χ ∣ A := by
  have e (Q : MvPolynomial (Option σ) k) : (optionEquivLeft k σ Q).eval₂ (aeval (η ∘ some) : MvPolynomial σ k →ₐ[k] K) (η none) = aeval η Q :=
    DFunLike.congr_fun (algHom_ext (f := (Polynomial.aevalTower (aeval (η ∘ some)) (η none)).comp (optionEquivLeft k σ).toAlgHom)
      fun o => by cases o <;> simp) Q
  have inj : Function.Injective ((aeval (η ∘ some) : MvPolynomial σ k →ₐ[k] K) : MvPolynomial σ k →+* K) := fun _ _ z => i z
  exact (map_dvd_iff (optionEquivLeft k σ)).1 (exists_universal_support_polynomial inj ((MulEquiv.irreducible_iff (optionEquivLeft k σ)).2 p) ((e χ).trans h) ((e A).trans a))

end UniformPoints_1.PrimeIdealExtensions
