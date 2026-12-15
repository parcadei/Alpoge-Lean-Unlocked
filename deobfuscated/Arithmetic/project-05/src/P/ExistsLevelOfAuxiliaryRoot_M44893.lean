module
public import P.BoundedProjectiveMap_M62262

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open MvPolynomial ridout_form_condition ProjectiveLineMap

variable {F : Type} [Field F] {d : ℕ} (f : ProjectiveLineMap F d) (β : F)

private theorem exists_level_of_auxiliary_root {j : ℕ} {a : AlgebraicClosure F}
    (h0 : aeval ![a, 1] (f.binary_auxiliary_polynomial_1 β j) = 0)
    (h1 : aeval ![a, 1] (pderiv 0 (f.binary_auxiliary_polynomial_1 β j)) ≠ 0) : ∃ τ, f.algebraic_element_condition β τ a := by
  classical
  have hex : ∃ s, aeval ![a, 1] (f.binary_auxiliary_polynomial_1 β s) = 0 := ⟨j, h0⟩
  obtain ⟨τ, h_le_4907, h_arg_13203⟩ : ∃ τ, aeval ![a, 1] (f.binary_auxiliary_polynomial_1 β τ) = 0 ∧
      ∀ s < τ, aeval ![a, 1] (f.binary_auxiliary_polynomial_1 β s) ≠ 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  have h_le_8167 : τ ≤ j := not_lt.mp fun h => h_arg_13203 j h h0
  refine ⟨τ, ⟨h_le_4907, h_arg_13203⟩, fun has_matrix_derivative_at_ratio => h1 ?_⟩
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  set y : Fin 2 → AlgebraicClosure F := fun e => aeval ![a, 1] (f.iterate_forms τ e) with hy
  have h_loc_21860 : y ≠ 0 := by rw [hy, aeval_iterate_forms]; exact iterate_algebraic_pair_transform_ne_zero f τ hx
  have h_loc_23431 : y 0 = algebraMap F _ β * y 1 := by
    have := h_le_4907
    simp only [binary_auxiliary_polynomial_1, map_sub, map_mul, aeval_C] at this
    rw [sub_eq_zero] at this
    simpa only [hy] using this
  have hy1 : y 1 ≠ 0 := fun h => h_loc_21860 (by funext e; fin_cases e <;> simp [h_loc_23431, h])
  have hj : j = (j - τ) + τ := by omega
  have hT : aeval y (f.binary_auxiliary_polynomial_1 β (j - τ)) = 0 := by
    have := h0
    rwa [hj, auxiliary_polynomial_add_iterates, aeval_bind₁] at this
  have hfac := (aeval_pderiv_bind_at_zero (Ψ := f.iterate_forms τ) (f.binary_auxiliary_is_homogeneous β (j - τ))
    (x := ![a, 1]) (y := y) (fun e => rfl) hT).1
  have hW : y 1 * aeval ![a, 1] (pderiv 0 (f.iterate_forms τ 0)) -
      y 0 * aeval ![a, 1] (pderiv 0 (f.iterate_forms τ 1)) = 0 := by
    simp only [binary_auxiliary_polynomial_1, map_sub, pderiv_C_mul, map_mul, aeval_C] at has_matrix_derivative_at_ratio
    rw [h_loc_23431]
    linear_combination y 1 * has_matrix_derivative_at_ratio
  rw [hW, mul_zero, ← auxiliary_polynomial_add_iterates, ← hj] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left hy1

private theorem exists_level_of_projective_pair {j : ℕ} {x : Fin 2 → AlgebraicClosure F}
    (hx1 : x 1 ≠ 0) (h : f.conjugate_pair_condition β j x) : ∃ τ, f.algebraic_element_condition β τ (x 0 / x 1) := by
  have hx : x = x 1 • ![x 0 / x 1, 1] := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp
  have hG := f.binary_auxiliary_is_homogeneous β j
  obtain ⟨h0, k, hk⟩ := h
  rw [hx, aeval_smul_of_is_homogeneous hG] at h0
  rw [hx, aeval_smul_of_is_homogeneous hG.pderiv] at hk
  have h_loc_23187 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx1)
  refine exists_level_of_auxiliary_root f β h_loc_23187 fun has_matrix_derivative_at_ratio => ?_
  have he := euler_identity_for_homogeneous_polynomial hG ![x 0 / x 1, 1]
  rw [h_loc_23187, mul_zero, has_matrix_derivative_at_ratio, mul_zero, zero_add] at he
  have lie_bracket_eq_zero_of_ne : aeval ![x 0 / x 1, 1] (pderiv 1 (f.binary_auxiliary_polynomial_1 β j)) = 0 := by simpa using he
  fin_cases k
  · exact hk (by simp [has_matrix_derivative_at_ratio])
  · exact hk (by simp [lie_bracket_eq_zero_of_ne])

private theorem finite_level_set (τ : ℕ) : {a | f.algebraic_element_condition β τ a}.Finite := by
  by_cases hP : exists_nonzero_integer_specialization (f.binary_auxiliary_polynomial_1 β τ) = 0
  · refine Set.finite_empty.subset fun a ha => ha.2 ?_
    rw [← aeval_reindexed_coordinate, ← specialization_commutes_with_partial_derivative, hP]
    simp
  · refine ((exists_nonzero_integer_specialization (f.binary_auxiliary_polynomial_1 β τ)).rootSet_finite (AlgebraicClosure F)).subset fun a ha => ?_
    rw [Polynomial.mem_rootSet, aeval_reindexed_coordinate]
    exact ⟨hP, ha.1.1⟩

private theorem exists_arbitrarily_large_level (h_loc_6740 : f.is_admissible_element β) (L : ℕ) :
    ∃ i ≥ L, ∃ a, f.algebraic_element_condition β i a := by
  by_contra! hL
  have hsub : {P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) |
      P.rep 1 = 0}.Subsingleton := by
    intro P hP Q hQ
    have h_ne_zero_368 : Q.rep 0 ≠ 0 := fun h0 =>
      Q.rep_nonzero (by funext e; fin_cases e <;> simp_all)
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep 0 / Q.rep 0, ?_⟩
    funext e
    fin_cases e <;> simp_all
  have hinj : Set.InjOn
      (fun P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) =>
        P.rep 0 / P.rep 1)
      ({P | ∃ i, f.conjugate_pair_condition β i P.rep} \ {P | P.rep 1 = 0}) := by
    intro P hP Q hQ hPQ
    have hP1 : P.rep 1 ≠ 0 := hP.2
    have h_loc_3705 : Q.rep 1 ≠ 0 := hQ.2
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep 1 / Q.rep 1, ?_⟩
    simp only at hPQ
    rw [div_eq_div_iff hP1 h_loc_3705] at hPQ
    funext e
    fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul]
    · rw [div_mul_eq_mul_div, div_eq_iff h_loc_3705]
      linear_combination -hPQ
    · exact div_mul_cancel₀ _ h_loc_3705
  refine ((h_loc_6740.sdiff hsub.finite).image hinj) (((Set.finite_Iio L).biUnion
    fun τ _ => finite_level_set f β τ).subset ?_)
  rintro _ ⟨P, ⟨⟨j, hj⟩, hP1⟩, rfl⟩
  obtain ⟨τ, hτ⟩ := exists_level_of_projective_pair f β hP1 hj
  refine Set.mem_biUnion (x := τ) ?_ hτ
  by_contra h
  exact hL τ (not_lt.mp h) _ hτ

private theorem transform_mem_previous_level {s : ℕ} {x : Fin 2 → AlgebraicClosure F}
    (h : f.conjugate_pair_condition β (s + 1) x) : f.conjugate_pair_condition β s (f.algebraic_pair_transform x) := by
  obtain ⟨h0, k, hk⟩ := h
  have hT : f.binary_auxiliary_polynomial_1 β (s + 1) = bind₁ f.form (f.binary_auxiliary_polynomial_1 β s) := by
    rw [auxiliary_polynomial_add_iterates, iterate_forms_one]
  have exi_115 : ∀ G, aeval x (bind₁ f.form G) = aeval (f.algebraic_pair_transform x) G := fun G => by
    rw [aeval_bind₁]
    rfl
  refine ⟨by rw [← exi_115, ← hT]; exact h0, ?_⟩
  by_contra! szp_100
  apply hk
  rw [hT, pderiv_bind]
  simp [Fin.sum_univ_two, exi_115, szp_100]

private theorem iterate_transform_mem_level {s : ℕ} (k : ℕ) {x : Fin 2 → AlgebraicClosure F}
    (h : f.conjugate_pair_condition β (s + k) x) : f.conjugate_pair_condition β s (f.algebraic_pair_transform^[k] x) := by
  induction k generalizing x with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (transform_mem_previous_level f β h)

theorem number_field_map_condition : number_field_local_condition := by
  intro F _ _ d f β _ h_loc_6740 i
  obtain ⟨j, hj, a, ha⟩ := exists_arbitrarily_large_level f β h_loc_6740 i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  refine ⟨f.algebraic_pair_transform^[k] ![a, 1], iterate_algebraic_pair_transform_ne_zero f k hx,
    iterate_transform_mem_level f β k ⟨ha.1.1, 0, ha.2⟩, fun s hs => ?_⟩
  rw [aeval_auxiliary_at_iterate]
  exact ha.1.2 _ (by omega)

end Corollaries_1.NumberFieldPolynomials_4
