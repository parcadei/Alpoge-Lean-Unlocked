import P.TrivialPolynomialReduction_M00775

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

section
variable {d n : ℕ}

private theorem fin_coordinate_injective (l : Fin d) : Function.Injective (tower_relation_index (n := n) l) := by
  rintro ⟨⟨i, j⟩, hu⟩ ⟨⟨i', j'⟩, wed_100⟩ h
  have hj : j = j' := congrArg (fun v : RelationTerm (exponent_vector d n) => v.1.2) h
  have hi : i = i' := Subsingleton.elim _ _
  subst hi hj
  rfl

private theorem tower_exponent_translation (l : Fin d) (b : Mat_100 (exponent_vector d n)) :
    Function.Injective fun I : Mat_100 (exponent_vector 1 n) => b + mapDomain (tower_relation_index l) I :=
  (add_right_injective b).comp (mapDomain_injective (fin_coordinate_injective l))

private theorem map_domain_zero_off_fiber {l : Fin d} (I : Mat_100 (exponent_vector 1 n)) {v : RelationTerm (exponent_vector d n)} (wed_100 : v.1.1 ≠ l) :
    mapDomain (tower_relation_index l) I v = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨_, hu⟩ => wed_100 (hu ▸ rfl)

private theorem map_domain_add_eq_iff {l : Fin d} {e b : Mat_100 (exponent_vector d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) {I J : Mat_100 (exponent_vector 1 n)} :
    e + mapDomain (tower_relation_index l) J = b + mapDomain (tower_relation_index l) I ↔ e = b ∧ J = I := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have off : ∀ {a : Mat_100 (exponent_vector d n)}, (∀ v ∈ a.support, v.1.1 ≠ l) → ∀ u, a (tower_relation_index l u) = 0 :=
    fun {a} ha u => notMem_support_iff.1 fun hu => ha _ hu rfl
  have blo_104 : J = I := by
    ext u
    have := DFunLike.congr_fun h (tower_relation_index l u)
    simpa [off he u, off hb u, mapDomain_apply_of_injective (fin_coordinate_injective l)] using this
  subst blo_104
  exact ⟨add_right_cancel h, rfl⟩

end

section
variable {d n : ℕ}

private theorem monomial_mul_rename_coeff {K : Type} [Field K] {l : Fin d} {e b : Mat_100 (exponent_vector d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l) (hb : ∀ v ∈ b.support, v.1.1 ≠ l) (r : K) (R : Pol_101 K (exponent_vector 1 n))
    (I : Mat_100 (exponent_vector 1 n)) :
    (monomial e r * rename (tower_relation_index l) R).coeff (b + mapDomain (tower_relation_index l) I) =
      if e = b then r * R.coeff I else 0 := by
  conv_lhs => rw [R.as_sum]
  simp only [map_sum, rename_monomial, Finset.mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial,
    map_domain_add_eq_iff he hb]
  by_cases h_loc_19195 : e = b
  · simp only [h_loc_19195, true_and, ite_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hI, mul_zero]
  · simp [h_loc_19195]

private theorem map_domain_comap_domain (l : Fin d) (a : Mat_100 (exponent_vector d n)) :
    a = a.filter (fun v => v.1.1 ≠ l) +
      mapDomain (tower_relation_index l) (comapDomain (tower_relation_index l) a (fin_coordinate_injective l).injOn) := by
  ext v
  rw [Finsupp.add_apply, filter_apply]
  by_cases wed_100 : v.1.1 = l
  · let u : RelationTerm (exponent_vector 1 n) := ⟨(0, v.1.2), v.2⟩
    have hvu : tower_relation_index l u = v := by
      obtain ⟨⟨i, j⟩, h⟩ := v
      dsimp only at wed_100
      subst wed_100
      rfl
    simp only [wed_100, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [← hvu, mapDomain_apply_of_injective (fin_coordinate_injective l), comapDomain_apply]
  · simp only [wed_100, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [map_domain_zero_off_fiber _ wed_100, add_zero]

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d n : ℕ}

private theorem witt_shift_fixes_variable {l : Fin d} (z : ℤ) {v : RelationTerm (exponent_vector d n)} (wed_100 : v.1.1 ≠ l) :
    trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K (Pi.single l z)) (X v) = X v := by
  rw [trdeg_of_independent_coordinate_polynomials, ev_variable, Pi.add_apply, WittCoordinateLift.map_integer_witt_lift, integer_witt_lift, Pi.single_eq_of_ne wed_100, Int.cast_zero, zero_add, exists_universal_support_polynomial,
    WittVector.coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd v.2 h

private theorem witt_shift_fixes_monomial {l : Fin d} (z : ℤ) {e : Mat_100 (exponent_vector d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (r : K) : trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K (Pi.single l z)) (monomial e r) = monomial e r := by
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  congr 1
  exact Finsupp.prod_congr fun v wed_100 => by rw [map_pow, witt_shift_fixes_variable z (he v wed_100)]

private theorem witt_shift_rename (l : Fin d) (z : ℤ) (R : Pol_101 K (exponent_vector 1 n)) :
    trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K (Pi.single l z)) (rename (tower_relation_index l) R) =
      rename (tower_relation_index l) (trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K fun _ => z) R) := by
  have key : (trdeg_of_independent_coordinate_polynomials (exponent_vector d n) K (integer_witt_lift p K (Pi.single l z))).comp (rename (tower_relation_index (n := n) l)) =
      (rename (tower_relation_index (n := n) l)).comp (trdeg_of_independent_coordinate_polynomials (exponent_vector 1 n) K (integer_witt_lift p K fun _ => z)) := by
    refine algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, ev_variable, ev_variable]
    have hw : WittVector.map (rename (tower_relation_index (n := n) l) : Pol_101 K (exponent_vector 1 n) →ₐ[K] Pol_101 K (exponent_vector d n)).toRingHom
        ((WittCoordinateLift.map (C : K →+* Pol_101 K (exponent_vector 1 n)) (integer_witt_lift p K fun _ => z) + exists_universal_support_polynomial p (exponent_vector 1 n) K : WittCoordinateLift p (Fin 1) _) u.1.1) =
        (WittCoordinateLift.map (C : K →+* Pol_101 K (exponent_vector d n)) (integer_witt_lift p K (Pi.single l z)) + exists_universal_support_polynomial p (exponent_vector d n) K : WittCoordinateLift p (Fin d) _) l := by
      rw [Pi.add_apply, Pi.add_apply, map_add, WittCoordinateLift.map_integer_witt_lift, WittCoordinateLift.map_integer_witt_lift, integer_witt_lift, integer_witt_lift, map_intCast, Pi.single_eq_same]
      congr 1
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff, exists_universal_support_polynomial, exists_universal_support_polynomial, WittVector.coeff_mk, WittVector.coeff_mk]
      split_ifs with h
      · exact rename_X (tower_relation_index l) _
      · exact map_zero (rename (tower_relation_index (n := n) l))
    exact (congrArg (fun w => WittVector.coeff w u.1.2) hw).symm.trans (WittVector.map_coeff _ _ _)
  exact DFunLike.congr_fun key R

end

theorem prime_finsupp_condition_holds : trivial_reduction_specialization_condition := by
  intro p _ K _ d n l b hb
  let c : Pol_101 K (exponent_vector d n) →ₗ[K] Pol_101 K (exponent_vector 1 n) :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun I : Mat_100 (exponent_vector 1 n) => b + mapDomain (tower_relation_index l) I) (tower_exponent_translation l b) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  refine ⟨c, fun Q I => rfl, fun Q z => ?_⟩
  have hc : ∀ (e : Mat_100 (exponent_vector d n)), (∀ v ∈ e.support, v.1.1 ≠ l) → ∀ (r : K) (R : Pol_101 K (exponent_vector 1 n)),
      c (monomial e r * rename (tower_relation_index l) R) =
        if e = b then r • R else 0 := by
    intro e he r R
    refine MvPolynomial.ext _ _ fun I => ?_
    change (monomial e r * rename (tower_relation_index l) R).coeff (b + mapDomain (tower_relation_index l) I) = _
    rw [monomial_mul_rename_coeff he hb]
    split_ifs
    · rw [coeff_smul, smul_eq_mul]
    · rfl
  induction Q using MvPolynomial.induction_on' with
  | monomial a r =>
    have ha := map_domain_comap_domain l a
    have hoff : ∀ v ∈ (a.filter fun v => v.1.1 ≠ l).support, v.1.1 ≠ l := by
      intro v wed_100
      rw [support_filter, Finset.mem_filter] at wed_100
      exact wed_100.2
    have h_monic_17 : monomial a r = monomial (a.filter fun v => v.1.1 ≠ l) r *
        rename (tower_relation_index l) (monomial (comapDomain (tower_relation_index l) a (fin_coordinate_injective l).injOn) 1) := by
      rw [rename_monomial, monomial_mul_monomial, mul_one, ← ha]
    rw [h_monic_17, map_mul, witt_shift_fixes_monomial z hoff, witt_shift_rename, hc _ hoff, hc _ hoff]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]

end w_arith.MultivariatePolynomialCoefficients
