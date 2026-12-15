import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

variable {R : Type} [CommRing R] {g : ℕ}

private theorem square_zero_le_jacobson {I : Ideal R} (hI : I ^ 2 = ⊥) :
    I ≤ Ideal.jacobson ⊥ := by
  intro x hx
  apply Ideal.radical_le_jacobson
  refine ⟨2, ?_⟩
  rw [← hI, pow_two, pow_two]
  exact Ideal.mul_mem_mul hx hx

private theorem coeff_sum_of_not_gap {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (v : Fin (2 * g) → R)
    (wed_100 : ∀ h : Fin (2 * g), h.1 ∈ C.card_mul_error_le → v h = 0) (k : Fin (2 * g)) (hk : k.1 ∉ C.card_mul_error_le) :
    (∑ h, v h • C.f h).coeff (-(k.1 : ℤ)) = v k := by
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp [hC.exists_optimal_coeff_minor k hk k hk]
  · intro h _ eva_108
    by_cases hh : h.1 ∈ C.card_mul_error_le
    · rw [wed_100 h hh, zero_mul]
    · have h_loc_10353 : (k : ℕ) ≠ h := fun e => eva_108 (Fin.ext e.symm)
      simp [hC.exists_optimal_coeff_minor h hh k hk, h_loc_10353]
  · intro h
    exact absurd (Finset.mem_univ k) h

private theorem coefficients_zero_of_sum_zero {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (v : Fin (2 * g) → R)
    (wed_100 : ∀ h : Fin (2 * g), h.1 ∈ C.card_mul_error_le → v h = 0) (hsum : ∑ h, v h • C.f h = 0) : v = 0 := by
  funext k
  by_cases hk : k.1 ∈ C.card_mul_error_le
  · exact wed_100 k hk
  · rw [← coeff_sum_of_not_gap hC v wed_100 k hk, hsum]
    rfl

private theorem family_bound_change_of_coefficients (C : FixedPairDecomposition R g) (b b' : Fin (2 * g) → R) :
    C.fif_100 b' = C.fif_100 b + ∑ h, (b' h - b h) • C.f h := by
  simp only [FixedPairDecomposition.fif_100, sub_smul, Finset.sum_sub_distrib]
  abel

private theorem eq_zero_of_mul_vec_eq_zero_1 {T : Type} [Fintype T] [DecidableEq T]
    {M : Matrix T T R} (hM : IsUnit M.det) {v : T → R} (wed_100 : M.mulVec v = 0) : v = 0 := by
  have h := congrArg (fun w => M⁻¹.mulVec w) wed_100
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  exact h

theorem valuation_of_reduction_and_atlas : ring_structure_condition := by
  intro hS special_linear hN R _ g C C' C'' S I b b' hg h_loc_18716 hC hI hbb' h_loc_10622 h_arg_4718
  obtain ⟨⟨analytic_polynomial_condition_of_special_linear, h_loc_10454, h_arg_6628, Φ, hΦ, hlo_115⟩, h_arg_5453, h_arg_10981⟩ := h_loc_10622
  obtain ⟨⟨h_ne_zero_1146, h_arg_5913, h_arg_6629, Ψ, hΨ, h_ne_zero_414⟩, h_arg_1277, -⟩ := h_arg_4718
  have h_loc_2973 : has_unit_multiplier 1 (Φ.symm.trans Ψ) := by
    have h1 := (((hS.submodule_eq_2 R).2 1).2 Φ hΦ.1).1
    have h2 := (((hS.submodule_eq_2 R).2 1⁻¹).2 Φ.symm h1).2.1 1 Ψ hΨ.1
    simpa using h2
  have hiso : C'.OrderedFamilyIso C'' 1 (Φ.symm.trans Ψ) := by
    refine ⟨h_loc_2973, ?_⟩
    have hcomp : ((Φ.symm.trans Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩).comp
        (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) :=
      AlgHom.ext fun y => by simp
    rw [← hΦ.2, ← hΨ.2, Subalgebra.map_map, hcomp]
  have h_mem_1457 := special_linear R g C' hg h_loc_18716 h_loc_10454
  obtain ⟨b'', h_loc_15186, h_arg_1118⟩ := h_mem_1457.2 C'' (Φ.symm.trans Ψ) h_arg_5913 hiso h_arg_1277.1
  rw [h_arg_6629] at h_loc_15186
  have pairing_neg_left : C'.fif_100 b'' = Φ (C.fif_100 b') := by
    have h1 : Ψ (Φ.symm (C'.fif_100 b'')) = Ψ (C.fif_100 b') := by
      rw [h_ne_zero_414]
      simpa using h_arg_1118
    rw [← Ψ.injective h1, AlgEquiv.apply_symm_apply]
  have hdiff : ∑ h, b'' h • C'.f h = Φ (∑ h, (b' h - b h) • C.f h) := by
    have e1 : C'.fif_100 b'' = single (-(2 * g : ℕ) : ℤ) 1 + ∑ h, b'' h • C'.f h := by
      rw [FixedPairDecomposition.fif_100, h_arg_5453.1]
    rw [e1, family_bound_change_of_coefficients C b b', map_add, hlo_115] at pairing_neg_left
    exact add_left_cancel pairing_neg_left
  have h_loc_1456 : ∀ h : Fin (2 * g), h.1 ∈ C'.card_mul_error_le → b'' h = 0 := h_loc_15186.1
  have h_mem_639 : ∀ h, b'' h ∈ I := by
    intro k
    by_cases hk : k.1 ∈ C'.card_mul_error_le
    · rw [h_loc_1456 k hk]
      exact I.zero_mem
    · rw [← coeff_sum_of_not_gap h_loc_10454 b'' h_loc_1456 k hk, hdiff, map_sum, HahnSeries.coeff_sum]
      refine I.sum_mem fun h _ => ?_
      rw [series_equiv_map_smul, HahnSeries.coeff_smul, smul_eq_mul]
      refine I.mul_mem_right _ ?_
      rw [← neg_sub]
      exact I.neg_mem (hbb' h)
  obtain ⟨C''', h_arg_2059, -, coefficient_linear_map_3⟩ :=
    hN R g C' I b'' hg h_loc_18716 h_loc_10454 h_arg_5453.1 (square_zero_le_jacobson hI) h_mem_639 h_loc_1456
  rw [h_arg_6628] at h_arg_2059
  have h_loc_18838 : C''' = C'' := (h_mem_1457.1 S b'' C'' h_loc_15186).2.1 C''' h_arg_2059
  subst h_loc_18838
  have h_loc_5765 : ∀ k : Fin (2 * g), k.1 ∉ C'.card_mul_error_le → ∑ h', b'' h' * C'.conjugate_dual_list_criterion C'.top
      (single (2 * g + 1 : ℤ) 1 * C'.f h'.1 *
        LaurentSeries.derivative R (C'.f (C'.top + 2 * g - k.1))) = 0 := by
    intro k hk
    have hk'' : k.1 ∉ C'''.card_mul_error_le := by rwa [h_arg_6629, ← h_arg_6628]
    have hmem := coefficient_linear_map_3 k.1 k.2
    rw [hI] at hmem
    have e1 : C'''.alg_hom_eq_of_separable_pow k.1 = 0 := h_arg_1277.2 k.1 k.2 hk''
    have e2 : C'.alg_hom_eq_of_separable_pow k.1 = 0 := h_arg_5453.2 k.1 k.2 hk
    rw [e1, e2, sub_self, mul_zero, zero_sub, Ideal.mem_bot, neg_eq_zero] at hmem
    exact hmem
  have wed_100 : (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C'.card_mul_error_le} => C'.conjugate_dual_list_criterion C'.top
      (single (2 * g + 1 : ℤ) 1 * C'.f h'.1 *
        LaurentSeries.derivative R (C'.f (C'.top + 2 * g - h.1)))).mulVec (fun h => b'' h.1) = 0 := by
    funext k
    rw [Pi.zero_apply, ← h_loc_5765 k.1 k.2, Matrix.mulVec, dotProduct,
      ← Fintype.sum_subtype_add_sum_subtype (fun h : Fin (2 * g) => h.1 ∉ C'.card_mul_error_le)]
    have hz : ∀ h : {h : Fin (2 * g) // ¬ h.1 ∉ C'.card_mul_error_le}, b'' h.1 = 0 :=
      fun h => h_loc_1456 h.1 (not_not.mp h.2)
    simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.of_apply, mul_comm]
  have house_zero_2 := eq_zero_of_mul_vec_eq_zero_1 h_arg_10981 wed_100
  have h_loc_13971 : b'' = 0 := by
    funext k
    by_cases hk : k.1 ∈ C'.card_mul_error_le
    · exact h_loc_1456 k hk
    · exact congrFun house_zero_2 ⟨k, hk⟩
  have hsum : ∑ h, (b' h - b h) • C.f h = 0 := by
    apply Φ.injective
    rw [← hdiff, map_zero, h_loc_13971]
    simp
  have hvb := coefficients_zero_of_sum_zero hC (fun h => b' h - b h)
    (fun h hh => by simp [analytic_polynomial_condition_of_special_linear h hh, h_ne_zero_1146 h hh]) hsum
  funext k
  exact (sub_eq_zero.mp (congrFun hvb k)).symm

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
