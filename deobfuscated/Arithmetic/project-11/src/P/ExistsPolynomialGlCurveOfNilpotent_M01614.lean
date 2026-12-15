import P.Value_M39105

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

variable {F : Type} [Field F]

def selected_monomial_transform (D : ℕ) (p : F[X]) : OrthogonalTripotentDecomposition F :=
  ∑ k ∈ p.support, MvPolynomial.monomial (Finsupp.single 0 (D - k) + Finsupp.single 1 k) (p.coeff k)

private def exists_polynomial_gl_curve_of_nilpotent (D k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (D - k) + Finsupp.single 1 k

private lemma nilpotent_exp_bound_one (D k : ℕ) : exists_polynomial_gl_curve_of_nilpotent D k 1 = k := by
  simp [exists_polynomial_gl_curve_of_nilpotent]

private lemma bounded_exponent_map_injective (D : ℕ) : Function.Injective (exists_polynomial_gl_curve_of_nilpotent D) := fun j k h => by
  simpa [nilpotent_exp_bound_one] using congrArg (· 1) h

private lemma restricted_monomial_transform_coeff (D : ℕ) (p : F[X]) (k : ℕ) :
    (selected_monomial_transform D p).coeff (exists_polynomial_gl_curve_of_nilpotent D k) = p.coeff k := by
  classical
  rw [selected_monomial_transform, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  change ∑ j ∈ p.support, (if exists_polynomial_gl_curve_of_nilpotent D j = exists_polynomial_gl_curve_of_nilpotent D k then p.coeff j else 0) = p.coeff k
  simp_rw [(bounded_exponent_map_injective D).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Polynomial.notMem_support_iff.mp h).symm

private lemma coeff_selected_eq_zero_of_not_range (D : ℕ) (p : F[X]) {m : Fin 2 →₀ ℕ}
    (hm : ∀ k, exists_polynomial_gl_curve_of_nilpotent D k ≠ m) : (selected_monomial_transform D p).coeff m = 0 := by
  classical
  rw [selected_monomial_transform, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
  exact fun h => absurd h (hm k)

private lemma support_selected_transform (D : ℕ) (p : F[X]) :
    (selected_monomial_transform D p).support = p.support.map ⟨exists_polynomial_gl_curve_of_nilpotent D, bounded_exponent_map_injective D⟩ := by
  ext m
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, MvPolynomial.mem_support_iff,
    Polynomial.mem_support_iff]
  constructor
  · intro h
    by_contra eva_108
    simp only [not_exists, not_and] at eva_108
    refine h (coeff_selected_eq_zero_of_not_range D p fun k hk => ?_)
    subst hk
    exact eva_108 k (by rwa [restricted_monomial_transform_coeff] at h) rfl
  · rintro ⟨k, hk, rfl⟩
    rwa [restricted_monomial_transform_coeff]

theorem selected_monomial_transform_is_homogeneous {D : ℕ} {p : F[X]} (hp : p.natDegree ≤ D) :
    (selected_monomial_transform D p).IsHomogeneous D := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => MvPolynomial.isHomogeneous_monomial _ ?_
  have hk : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k hk).trans hp
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single, Nat.sub_add_cancel hk]

theorem eval_selected_monomial_transform {S : Type} [CommRing S] (φ : F →+* S) (t : S) (D : ℕ) (p : F[X]) :
    MvPolynomial.eval₂Hom φ ![1, t] (selected_monomial_transform D p) = p.eval₂ φ t := by
  rw [selected_monomial_transform, map_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp

theorem height_selected_monomial_transform [NumberField F] (D : ℕ) (p : F[X]) :
    hP_1 (selected_monomial_transform D p) = ∑ k ∈ p.support, AbcStatement_1.ht (p.coeff k) := by
  rw [hP_1, support_selected_transform, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, restricted_monomial_transform_coeff]

end ExplicitBounds_1.NumberFieldPlaces_1
