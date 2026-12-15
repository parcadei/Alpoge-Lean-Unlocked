module
public import P.ExistsBoundedHomogeneousReduction_M48012

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1

namespace derivation_series_base_change

variable {E M : Type} [CommRing E]

def map_coefficients_additive (D : E → E) (p : MvPolynomial M E) : MvPolynomial M E :=
  ∑ β ∈ p.support, MvPolynomial.monomial β (D (p.coeff β))

theorem coeff_map_add_hom_1 (D : E → E) (hD : D 0 = 0) (p : MvPolynomial M E) (β : M →₀ ℕ) :
    (map_coefficients_additive D p).coeff β = D (p.coeff β) := by
  classical
  unfold map_coefficients_additive
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, hD]

theorem map_coefficients_additive_commute {E' : Type} [CommRing E'] (D : E → E) (D' : E' → E') (φ : E →+* E') (hD : D 0 = 0)
    (hD' : D' 0 = 0) (h : ∀ g, D' (φ g) = φ (D g)) (p : MvPolynomial M E) :
    MvPolynomial.map φ (map_coefficients_additive D p) = map_coefficients_additive D' (MvPolynomial.map φ p) := by
  ext β
  rw [MvPolynomial.coeff_map, coeff_map_add_hom_1 _ hD, coeff_map_add_hom_1 _ hD', MvPolynomial.coeff_map, h]

theorem map_derivation_polynomial [Fintype M] {E' : Type} [CommRing E'] (D : M → E → E) (D' : M → E' → E')
    (φ : E →+* E') (hD : ∀ i, D i 0 = 0) (hD' : ∀ i, D' i 0 = 0) (h : ∀ i g, D' i (φ g) = φ (D i g))
    (p : MvPolynomial M E) :
    MvPolynomial.map φ (polynomial_differential_1 D p) = polynomial_differential_1 D' (MvPolynomial.map φ p) := by
  change MvPolynomial.map φ (∑ i, MvPolynomial.X i * map_coefficients_additive (D i) p) =
    ∑ i, MvPolynomial.X i * map_coefficients_additive (D' i) (MvPolynomial.map φ p)
  simp only [map_sum, map_mul, MvPolynomial.map_X, map_coefficients_additive_commute _ _ φ (hD _) (hD' _) (h _)]

variable [Algebra ℚ E]

def coefficient_derivation (D : Derivation ℚ E E) :
    Derivation ℚ (MvPolynomial M E) (MvPolynomial M E) :=
  Derivation.mk'
    { toFun := map_coefficients_additive D
      map_add' := fun p q => by
        ext β
        simp [coeff_map_add_hom_1]
      map_smul' := fun r p => by
        ext β
        simp [coeff_map_add_hom_1] }
    (fun p q => by
      classical
      ext β
      change (map_coefficients_additive D (p * q)).coeff β = (p * map_coefficients_additive D q + q * map_coefficients_additive D p).coeff β
      rw [coeff_map_add_hom_1 _ (map_zero D), MvPolynomial.coeff_mul, map_sum, ← MvPolynomial.lcoeff_apply,
        map_add, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply, mul_comm q, MvPolynomial.coeff_mul,
        MvPolynomial.coeff_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Derivation.leibniz, coeff_map_add_hom_1 _ (map_zero D), coeff_map_add_hom_1 _ (map_zero D), smul_eq_mul,
        smul_eq_mul]
      ring)

end derivation_series_base_change

open derivation_series_base_change in
theorem derivation_series_base_change_holds : derivation_series_base_change := by
  intro E M _ _ _ D
  refine ⟨⟨∑ i, (MvPolynomial.X i : MvPolynomial M E) • coefficient_derivation (D i), fun p => ?_⟩, ?_⟩
  · rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]
    rfl
  · intro E' _ _ D' φ h f m
    have key : ∀ n, MvPolynomial.map φ ((fun g => polynomial_differential_1 (fun i => D i) g + f * g)^[n] 1) =
        (fun g => polynomial_differential_1 (fun i => D' i) g + MvPolynomial.map φ f * g)^[n] 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_add, map_mul,
          map_derivation_polynomial _ _ φ (fun i => map_zero (D i)) (fun i => map_zero (D' i)) h]
    simp only [semilinear_degree_transfer, PowerSeries.coeff_mk, map_rat_smul, key]

end Corollaries_1.Curves_1
