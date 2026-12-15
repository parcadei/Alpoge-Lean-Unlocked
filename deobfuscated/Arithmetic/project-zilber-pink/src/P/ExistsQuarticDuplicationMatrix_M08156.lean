import P.PowerSeriesEvaluationCondition_M24435
import P.ExistsGeometricBoundOfGenerators_M20502

set_option autoImplicit false
namespace PolynomialMethods.K.IntermediateFieldArithmetic_1
open Polynomial Module IntermediateField

theorem dependent_of_bounded_fraction {R : ℕ} {a b : ℤ} {q : ℚ} (maximal_valuation_difference : 1 ≤ R) (a0 : a ≠ 0) (ha : |a| ≤ R) (hb : |b| ≤ R) (e : a * q = b) : is_dependent_over_set R q := by
  refine ⟨C a * X + C (-b), fun z => a0 ((leadingCoeff_linear a0).symm.trans (leadingCoeff_eq_zero.2 z)), natDegree_linear_le.trans maximal_valuation_difference,
    fun i => ?_, by simp [e]⟩
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
  split_ifs with h h'
  · omega
  · simpa using ha
  · simpa using hb
  · simp

theorem finite_dependent_elements (R : ℕ) : {z : ℂ | is_dependent_over_set R z}.Finite :=
  (lie_102 R).elim fun s h => s.finite_toSet.subset fun z m => m.elim fun P k => h.2 P z k.1 k.2.1 k.2.2.1 k.2.2.2

theorem exists_quartic_duplication_matrix (arithmetic_valuation_condition_holds : arithmetic_valuation_condition) {R : ℕ} (exi_138 : 4 ≤ R) (s : Finset ℂ) (hS : ∀ z ∈ s, is_dependent_over_set R z) : Ari_100 R 5 s.card ∧
    Ari_100 R 6 (finrank ℚ (adjoin ℚ (s : Set ℂ))) ∧ ∃ (_ : NumberField (adjoin ℚ (s : Set ℂ))) (ζ : adjoin ℚ (s : Set ℂ)) (M : ℕ) (Δ : ℤ),
      Ari_100 R 143 M ∧ IsIntegral ℤ ζ ∧ ℚ⟮ζ⟯ = ⊤ ∧ (minpoly ℤ ζ).natDegree ≤ finrank ℚ (adjoin ℚ (s : Set ℂ)) ∧
      (∀ j, |(minpoly ℤ ζ).coeff j| ≤ M * M) ∧ Δ ≠ 0 ∧ |Δ| ≤ M ∧ |NumberField.discr (adjoin ℚ (s : Set ℂ))| ≤ M ∧ ∀ z ∈ s, ∃ q : ℚ[X],
        q.degree < finrank ℚ (adjoin ℚ (s : Set ℂ)) ∧ aeval (ζ : ℂ) q = R.factorial * z ∧ ∀ m, ∃ n : ℤ, |n| ≤ M ∧ Δ * q.coeff m = n := by
  obtain ⟨s₀, c₀, h₀⟩ := lie_102 R
  have sub : s ⊆ s₀ := fun z m => (hS z m).elim fun P k => h₀ P z k.1 k.2.1 k.2.2.1 k.2.2.2
  have polynomial_index_of_pair : ∀ z ∈ s, IsIntegral ℚ z ∧ (minpoly ℚ z).natDegree ≤ R := fun z m => by
    obtain ⟨P, a, b, -, c⟩ := hS z m
    have a := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 a
    rw [← aeval_map_algebraMap ℚ] at c
    exact ⟨IsAlgebraic.isIntegral ⟨_, a, c⟩, (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ z a c)).trans (natDegree_map_le.trans b)⟩
  have r : Ari_100 R 0 R := ⟨by omega, le_rfl⟩
  have o : Ari_100 R 0 1 := r.reindex_bounded_family (by omega)
  have n := ((((r.add r).add o).pow (r.add o)).mul r).reindex_bounded_family ((Finset.card_le_card sub).trans c₀)
  have d := (r.pow n).reindex_bounded_family (exi_111 R s polynomial_index_of_pair)
  have : FiniteDimensional ℚ (adjoin ℚ (s : Set ℂ)) := finiteDimensional_adjoin fun z m => (polynomial_index_of_pair z m).1
  have : NumberField (adjoin ℚ (s : Set ℂ)) := {}
  have pair_eq_code_of_equality : (R.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  let x : s → adjoin ℚ (s : Set ℂ) := fun z => ⟨z, subset_adjoin _ _ z.2⟩
  let ι := (adjoin ℚ (s : Set ℂ)).val
  obtain ⟨ζ, M, Δ, m, sum_imaginary_smul_eq, top, m1, dot_product_singleton_words, padic_field_derivation, D1, D2, co⟩ := exists_bounded_conjugate_fields (h := R.factorial * (R + 1)) (k := 6)
    (fun j => R.factorial * x (s.equivFin.symm j))
    (fun j => (isIntegral_algHom_iff (ι.restrictScalars ℤ) Subtype.val_injective).1 (arithmetic_valuation_condition_holds R _ (hS _ (s.equivFin.symm j).2)).2.2.2.2.1)
    (fun φ ψ h => adjoin_algHom_ext ℚ fun z k => mul_left_cancel₀ pair_eq_code_of_equality (by
      simpa only [map_mul, map_natCast, Equiv.symm_apply_apply] using h (s.equivFin ⟨z, k⟩)))
    (fun φ j => by
      obtain ⟨P, a, b, c, e⟩ := hS _ (s.equivFin.symm j).2
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul, Nat.cast_succ]
      refine mul_le_mul_of_nonneg_left (arithmetic_valuation_condition_holds R _ ⟨P, a, b, c, (aeval_algHom_apply φ.toIntAlgHom _ P).trans ?_⟩).1 (Nat.cast_nonneg _)
      rw [show aeval (x (s.equivFin.symm j)) P = 0 from Subtype.ext ((aeval_algHom_apply (ι.restrictScalars ℤ) _ P).symm.trans e), map_zero])
    (n.mono (by omega)) ((r.factorial_mem_prime_of_log_norm_bound.mul (r.add o)).mono (by omega)) (d.mono (by omega))
  refine ⟨n, d, this, ζ, M, Δ, m, sum_imaginary_smul_eq, top, m1, dot_product_singleton_words, padic_field_derivation, D1, D2, fun z k => (co (s.equivFin ⟨z, k⟩)).imp fun q h => ⟨h.1, ?_, h.2.2⟩⟩
  rw [Equiv.symm_apply_apply] at h
  exact (aeval_algHom_apply ι ζ q).trans (congrArg ι h.2.1)

theorem number_field_condition_of_arithmetic_valuation (arithmetic_valuation_condition_holds : arithmetic_valuation_condition) : power_series_valuation_hypothesis := by
  intro R S exi_138 hS
  have exi_138 : 65536 ≤ R := exi_138
  obtain ⟨s, rfl⟩ := ((finite_dependent_elements R).subset hS).exists_finset_coe
  obtain ⟨n, d, _, ζ, M, Δ, m, sum_imaginary_smul_eq, top, m1, dot_product_singleton_words, padic_field_derivation, D1, D2, co⟩ := exists_quartic_duplication_matrix arithmetic_valuation_condition_holds (by omega) s hS
  have r : Ari_100 R 0 R := ⟨by omega, le_rfl⟩
  have o : Ari_100 R 0 1 := r.reindex_bounded_family (by omega)
  let ι := (adjoin ℚ (s : Set ℂ)).val
  have dA := d.fin (by omega)
  have image_mem_of_dual_frames := Int.ofNat_le.2 (m.fin (by omega))
  refine ⟨s.finite_toSet, (Set.ncard_coe_finset s).trans_le (n.fin (by omega)), ζ, ⟨minpoly ℤ ζ, minpoly.ne_zero sum_imaginary_smul_eq, m1.trans dA,
    fun j => (dot_product_singleton_words j).trans ((Nat.cast_mul M M).ge.trans (Int.ofNat_le.2 ((m.mul m).fin (by omega)))),
    (aeval_algHom_apply (ι.restrictScalars ℤ) ζ _).trans (by rw [minpoly.aeval, map_zero])⟩, sum_imaginary_smul_eq.map (ι.restrictScalars ℤ),
    (lift_adjoin_simple ℚ _ ζ).symm.trans ((congrArg lift top).trans (lift_top ℚ _)), fun z k => ?_, dA, D2.trans image_mem_of_dual_frames⟩
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := co z k
  refine ⟨C (R.factorial : ℚ)⁻¹ * q, (natDegree_C_mul_le _ _).trans ((natDegree_le_iff_degree_le.2 bracket_quadratic_form_le.le).trans dA), fun j => ?_, ?_⟩
  · obtain ⟨b, evr_100, blm_100⟩ := eva_104 j
    refine dependent_of_bounded_fraction (a := Δ * R.factorial) (o.fin (by omega)) (mul_ne_zero padic_field_derivation (Int.natCast_ne_zero.2 R.factorial_ne_zero)) ?_ (evr_100.trans image_mem_of_dual_frames) ?_
    · rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul_of_nonneg_right D1 (Int.natCast_nonneg _)).trans ((Nat.cast_mul M _).ge.trans (Int.ofNat_le.2 ((m.mul r.factorial_mem_prime_of_log_norm_bound).fin (by omega))))
    · rw [coeff_C_mul, Int.cast_mul, Int.cast_natCast, mul_assoc, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 R.factorial_ne_zero), blm_100]
  · rw [map_mul, aeval_C, definable_formula_exists_arrays, map_inv₀, map_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 R.factorial_ne_zero)]

end PolynomialMethods.K.IntermediateFieldArithmetic_1
