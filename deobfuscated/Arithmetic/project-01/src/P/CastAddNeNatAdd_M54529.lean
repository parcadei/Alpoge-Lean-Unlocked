import Mathlib
import P.LieRepresentationOfAdjointGeneration_M68118

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.ExponentialPolynomials

open residue_matrix_condition_6.WeierstrassPolynomials_1

variable {l : ℂ} (Λ : PeriodPairCorrespondence l)

theorem cast_add_ne_nat_add_2 (i j : Fin 4) : (Fin.castAdd 4 i : Fin 8) ≠ Fin.natAdd 4 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem fin_cast_add_ne_of_ne {i j : Fin 4} (h : i ≠ j) : (Fin.castAdd 4 i : Fin 8) ≠ Fin.castAdd 4 j := by
  intro h'
  apply h
  have := congrArg Fin.val h'
  simp at this
  exact Fin.ext this

theorem fin_nat_add_ne_of_ne {i j : Fin 4} (h : i ≠ j) : (Fin.natAdd 4 i : Fin 8) ≠ Fin.natAdd 4 j := by
  intro h'
  apply h
  have := congrArg Fin.val h'
  simp at this
  exact Fin.ext this

theorem coordinate_derivation_other (i : Fin 4) (k : Fin 8) (h1 : k ≠ Fin.castAdd 4 i) (h2 : k ≠ Fin.natAdd 4 i) :
    Λ.generated_algebra_coordinate_derivation i (MvPolynomial.X k) = 0 := by
  simp only [PeriodPairCorrespondence.generated_algebra_coordinate_derivation, Derivation.add_apply, Derivation.smul_apply, MvPolynomial.pderiv_X,
    Pi.single_apply, if_neg h1, if_neg h2, smul_zero, add_zero]

theorem derivative_single_coordinate (j : Fin 4) (k : Fin 8) :
    Λ.generated_algebra_coordinate_derivation j (MvPolynomial.X k) = 2 * integer_constraint_entry j * (Pi.single (Fin.castAdd 4 j) (1 : GeneratedDegreeBound) : Fin 8 → GeneratedDegreeBound) k +
      Polynomial.aeval (definable_exists_coordinates j) (Polynomial.derivative (Λ.trace_mul_nilpotent_eq_zero j)) *
        (Pi.single (Fin.natAdd 4 j) (1 : GeneratedDegreeBound) : Fin 8 → GeneratedDegreeBound) k := by
  simp only [PeriodPairCorrespondence.generated_algebra_coordinate_derivation, Derivation.add_apply, Derivation.smul_apply, MvPolynomial.pderiv_X,
    smul_eq_mul]

theorem coordinate_derivation_other_eq_zero {i j : Fin 4} (h : i ≠ j) : Λ.generated_algebra_coordinate_derivation i (definable_exists_coordinates j) = 0 :=
  coordinate_derivation_other Λ i _ (fin_cast_add_ne_of_ne (Ne.symm h)) (cast_add_ne_nat_add_2 j i)

theorem derivation_integer_entry_other_eq_zero {i j : Fin 4} (h : i ≠ j) : Λ.generated_algebra_coordinate_derivation i (integer_constraint_entry j) = 0 :=
  coordinate_derivation_other Λ i _ (fun e => cast_add_ne_nat_add_2 i j e.symm) (fin_nat_add_ne_of_ne (Ne.symm h))

theorem coordinate_derivation_twice_variable {i j : Fin 4} (h : i ≠ j) (k : Fin 8) :
    Λ.generated_algebra_coordinate_derivation i (Λ.generated_algebra_coordinate_derivation j (MvPolynomial.X k)) = 0 := by
  have hx := coordinate_derivation_other_eq_zero Λ h
  have hy := derivation_integer_entry_other_eq_zero Λ h
  have ha : ∀ p : Polynomial ℂ, Λ.generated_algebra_coordinate_derivation i (Polynomial.aeval (definable_exists_coordinates j) p) = 0 := by
    intro p
    rw [Derivation.map_aeval, hx, smul_zero]
  have h2 : Λ.generated_algebra_coordinate_derivation i (2 * integer_constraint_entry j) = 0 := by
    rw [two_mul, map_add, hy, add_zero]
  rw [derivative_single_coordinate]
  simp only [Pi.single_apply]
  split_ifs <;> simp only [mul_one, mul_zero, map_add, map_zero, h2, ha, add_zero]

theorem coordinate_derivations_commute (i j : Fin 4) : ⁅Λ.generated_algebra_coordinate_derivation i, Λ.generated_algebra_coordinate_derivation j⁆ = 0 := by
  by_cases h : i = j
  · subst h
    exact lie_self _
  · apply MvPolynomial.derivation_ext
    intro k
    rw [Derivation.commutator_apply, coordinate_derivation_twice_variable Λ h k, coordinate_derivation_twice_variable Λ (Ne.symm h) k, sub_zero]
    rfl

theorem monic_division_comp (v w : Fin 4 → ℂ) : ⁅Λ.exists_monic_division_degree_bound v, Λ.exists_monic_division_degree_bound w⁆ = 0 := by
  simp only [PeriodPairCorrespondence.exists_monic_division_degree_bound, sum_lie, lie_sum, smul_lie, lie_smul, coordinate_derivations_commute, smul_zero,
    Finset.sum_const_zero]

theorem directional_endomorphisms_commute (v w : Fin 4 → ℂ) :
    Commute (Λ.exists_monic_division_degree_bound v : Module.End ℂ GeneratedDegreeBound) (Λ.exists_monic_division_degree_bound w : Module.End ℂ GeneratedDegreeBound) := by
  have h := congrArg (fun D : Derivation ℂ GeneratedDegreeBound GeneratedDegreeBound => (D : Module.End ℂ GeneratedDegreeBound)) (monic_division_comp Λ v w)
  simp only [Derivation.commutator_coe_linear_map, Ring.lie_def] at h
  have h' : (Λ.exists_monic_division_degree_bound v : Module.End ℂ GeneratedDegreeBound) * (Λ.exists_monic_division_degree_bound w : Module.End ℂ GeneratedDegreeBound) -
      (Λ.exists_monic_division_degree_bound w : Module.End ℂ GeneratedDegreeBound) * (Λ.exists_monic_division_degree_bound v : Module.End ℂ GeneratedDegreeBound) = 0 := by
    rw [h]
    rfl
  exact sub_eq_zero.mp h'

theorem directional_endomorphism_add_smul (v w : Fin 4 → ℂ) (c : ℂ) : Λ.exists_monic_division_degree_bound (v + c • w) = Λ.exists_monic_division_degree_bound v + c • Λ.exists_monic_division_degree_bound w := by
  simp only [PeriodPairCorrespondence.exists_monic_division_degree_bound, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

theorem directional_endomorphism_pow_apply (a : ℂ) (k : ℕ) (P : GeneratedDegreeBound) :
    (⇑(Λ.exists_monic_division_degree_bound (Λ.tez_100 + a • Λ.twm_100)))^[k] P =
      ((a • (Λ.exists_monic_division_degree_bound Λ.twm_100 : Module.End ℂ GeneratedDegreeBound) + (Λ.exists_monic_division_degree_bound Λ.tez_100 : Module.End ℂ GeneratedDegreeBound)) ^ k) P := by
  have e : (Λ.exists_monic_division_degree_bound (Λ.tez_100 + a • Λ.twm_100) : Module.End ℂ GeneratedDegreeBound) =
      a • (Λ.exists_monic_division_degree_bound Λ.twm_100 : Module.End ℂ GeneratedDegreeBound) + (Λ.exists_monic_division_degree_bound Λ.tez_100 : Module.End ℂ GeneratedDegreeBound) := by
    rw [directional_endomorphism_add_smul, add_comm]
    ext x
    simp
  rw [← e, Module.End.coe_pow, Derivation.coeFn_coe]

theorem eval_line_substitution (D : Derivation ℂ GeneratedDegreeBound GeneratedDegreeBound) (k : ℕ) (P : GeneratedDegreeBound) :
    (⇑D)^[k] P = ((D : Module.End ℂ GeneratedDegreeBound) ^ k) P := by
  rw [Module.End.coe_pow, Derivation.coeFn_coe]

end residue_matrix_condition_6.WeierstrassPolynomials_1.ExponentialPolynomials

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.ExponentialPolynomials

theorem weierstrass_local_condition_10 : residue_matrix_condition_6.WeierstrassPolynomials_1.A.arithmetic_derivative_condition := by
  intro l Λ T P hP κ hκ
  set A : Module.End ℂ GeneratedDegreeBound := (Λ.exists_monic_division_degree_bound Λ.tez_100 : Module.End ℂ GeneratedDegreeBound) with hA
  set B : Module.End ℂ GeneratedDegreeBound := (Λ.exists_monic_division_degree_bound Λ.twm_100 : Module.End ℂ GeneratedDegreeBound) with hB
  have hAB : Commute A B := directional_endomorphisms_commute Λ Λ.tez_100 Λ.twm_100
  set k := κ 0 + κ 1 with hk
  let c : ℕ → ℂ := fun m => MvPolynomial.aeval Λ.ad_sq_sub_two_i_smul_ad_eq_zero ((B ^ m * A ^ (k - m)) P)
  let Q : Polynomial ℂ := ∑ m ∈ Finset.range (k + 1),
    Polynomial.C ((k.choose m : ℂ) * c m) * Polynomial.X ^ m
  have exi_115 : ∀ a : ℕ, a ≤ T → Q.eval (a : ℂ) = 0 := by
    intro a ha
    have h0 := hP a ha k hκ
    rw [directional_endomorphism_pow_apply, (hAB.symm.smul_left (a : ℂ)).add_pow] at h0
    rw [← h0]
    simp only [Q, c, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, LinearMap.sum_apply, map_sum,
      smul_pow, Module.End.mul_apply, LinearMap.smul_apply, Module.End.natCast_apply,
      map_nsmul, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [nsmul_eq_mul]
    ring
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q
      ((Finset.range (T + 1)).image (fun n : ℕ => (n : ℂ)))
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact exi_115 a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      have : Q.natDegree ≤ k := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro m hm
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      omega
  have h_loc_16179 := congrArg (fun q : Polynomial ℂ => q.coeff (κ 1)) hQ
  simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at h_loc_16179
  rw [Finset.sum_eq_single (κ 1)] at h_loc_16179
  · rw [if_pos rfl] at h_loc_16179
    have hch : (k.choose (κ 1) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hc := (mul_eq_zero.mp h_loc_16179).resolve_left hch
    simp only [c] at hc
    have global_bound_of_local_estimates_1 : k - κ 1 = κ 0 := by omega
    rw [global_bound_of_local_estimates_1, ((hAB.pow_pow (κ 0) (κ 1)).eq).symm] at hc
    rw [PeriodPairCorrespondence.transform_generated_degree, Function.comp_apply, eval_line_substitution, eval_line_substitution]
    simpa [Module.End.mul_apply] using hc
  · intro m _ hm
    rw [if_neg (Ne.symm hm)]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

end residue_matrix_condition_6.WeierstrassPolynomials_1
