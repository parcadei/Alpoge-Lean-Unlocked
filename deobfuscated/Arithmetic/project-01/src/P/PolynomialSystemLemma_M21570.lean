module
public import P.CoefficientField_M36851

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

private def polynomials_over_subfield (ι : Type*) (K : Subfield ℂ) : Subring (MvPolynomial ι ℂ) where
  carrier := {R | ∀ m, R.coeff m ∈ K}
  mul_mem' {a b} ha hb m := by
    classical
    rw [coeff_mul]
    exact K.sum_mem fun p _ => K.mul_mem (ha _) (hb _)
  one_mem' m := by
    classical
    rw [coeff_one]
    split_ifs
    · exact K.one_mem
    · exact K.zero_mem
  add_mem' {a b} ha hb m := by
    simpa using K.add_mem (ha m) (hb m)
  zero_mem' m := by
    simp
  neg_mem' {a} ha m := by
    rw [coeff_neg]
    exact K.neg_mem (ha m)

private lemma mem_iff_coeff_mem_subfield {ι : Type*} {K : Subfield ℂ} {R : MvPolynomial ι ℂ} :
    R ∈ polynomials_over_subfield ι K ↔ ∀ m, R.coeff m ∈ K :=
  Iff.rfl

private lemma constant_mem_subfield_polynomials {ι : Type*} {K : Subfield ℂ} {a : ℂ} (ha : a ∈ K) :
    (C a : MvPolynomial ι ℂ) ∈ polynomials_over_subfield ι K := by
  classical
  intro m
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact K.zero_mem

private lemma variable_mem_coefficient_subalgebra {ι : Type*} {K : Subfield ℂ} (i : ι) :
    (X i : MvPolynomial ι ℂ) ∈ polynomials_over_subfield ι K := by
  classical
  intro m
  rw [coeff_X]
  split_ifs
  · exact K.one_mem
  · exact K.zero_mem

private lemma aeval_mem_of_coeff_mem_2 {ι : Type*} {K : Subfield ℂ}
    {s : ι → MvPolynomial ι ℂ} (hs : ∀ i, s i ∈ polynomials_over_subfield ι K) {R : MvPolynomial ι ℂ}
    (hR : ∀ m, R.coeff m ∈ K) : aeval s R ∈ polynomials_over_subfield ι K :=
  eval₂_mem (fun m _ => constant_mem_subfield_polynomials (hR m)) hs

private def signed_permutation_action (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) :
    Der_100 g M ⊕ Der_100 g M →
      MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ :=
  Sum.elim (fun c => C (ε (σ.symm c))⁻¹ * X (Sum.inl (σ.symm c)))
    (fun c => C (ε (σ.symm c))⁻¹ * X (Sum.inr (σ.symm c)))

private lemma inverse_substitution_aeval (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (hε : ∀ c, ε c ≠ 0)
    (R : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) :
    theta_polynomial_hom σ ε (aeval (signed_permutation_action σ ε) R) = R := by
  have h : (theta_polynomial_hom σ ε).comp (aeval (signed_permutation_action σ ε)) = AlgHom.id ℂ _ := by
    rw [comp_aeval]
    ext i : 1
    rcases i with c | c <;>
    · simp only [signed_permutation_action, theta_polynomial_hom, Sum.elim_inl, Sum.elim_inr, map_mul,
        algHom_C, aeval_X, Equiv.apply_symm_apply, AlgHom.coe_id, id_eq, aeval_X]
      rw [← mul_assoc, algebraMap_eq, ← map_mul, inv_mul_cancel₀ (hε _), map_one, one_mul]
  exact AlgHom.congr_fun h R

private lemma rank_condition_coefficient_ne_zero (k : ℕ) (c : Der_100 g M) : rank_condition_coefficient M k c ≠ 0 :=
  Complex.exp_ne_zero _

private lemma eval_theta_sum_map (φ : ℂ ≃+* ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (R : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) :
    eval (φ ∘ Sum.elim (theta_value_at_level M τ) (fun c => the_102 M τ z c))
      (aeval (signed_permutation_action σ ε) R) = eval (conjugate_theta_coordinates φ σ ε τ z) R := by
  have h : (aeval (φ ∘ Sum.elim (theta_value_at_level M τ) (fun c => the_102 M τ z c))).comp
      (aeval (signed_permutation_action σ ε)) = aeval (conjugate_theta_coordinates φ σ ε τ z) := by
    rw [comp_aeval]
    congr 1
    funext i
    rcases i with c | c <;>
    · simp only [signed_permutation_action, conjugate_theta_coordinates, Sum.elim_inl, Sum.elim_inr, map_mul,
        aeval_C, aeval_X, Function.comp_apply]
      rw [div_eq_mul_inv, mul_comm]
      rfl
  exact AlgHom.congr_fun h R

private lemma theta_shift_derivation_reindex (hF : rank_coeff_mem_coefficient_field) (hM : 0 < M)
    (hT : positive_level_condition_3 g M hM) (φ : ℂ ≃+* ℂ) (k : ℕ) (hk : Nat.Coprime k M)
    (hφ : φ (complex_level_coefficient M 1) = complex_level_coefficient M k)
    (σ : Der_100 g M ≃ Der_100 g M) (hσ : ∀ c, σ c = shift_derivation_index hM k c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel_1 τ) (z : Fin g → ℂ)
    (Q : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ)
    (hQ : Q ∈ rank_relation_ideal g M) (h_ne_zero_467 : ∀ m, Q.coeff m ∈ coefficient_field M) :
    eval (conjugate_theta_coordinates φ σ (rank_condition_coefficient M k) τ z) Q = 0 := by
  set ε := rank_condition_coefficient M k with hε
  set K := coefficient_field M
  set U := aeval (signed_permutation_action σ ε) Q with hU
  set Q' := U.map (φ.symm : ℂ →+* ℂ) with hQ'
  have local_valuation_transfer_of_variable_family : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ := by
    ext x
    simp
  have hs : ∀ i, signed_permutation_action σ ε i ∈ polynomials_over_subfield _ K := by
    intro i
    rcases i with c | c <;>
    · refine Subring.mul_mem _ (constant_mem_subfield_polynomials ?_) (variable_mem_coefficient_subalgebra _)
      exact K.inv_mem ((hF g M hM).2 k _)
  have hUK : U ∈ polynomials_over_subfield _ K := aeval_mem_of_coeff_mem_2 hs h_ne_zero_467
  have h_mem_810 : ∀ m, Q'.coeff m ∈ K := by
    intro m
    rw [hQ', coeff_map]
    exact (hF g M hM).1 _ _ (hUK m)
  have hlo_120 : theta_polynomial_hom σ ε (Q'.map (φ : ℂ →+* ℂ)) = Q := by
    rw [hQ', map_map, local_valuation_transfer_of_variable_family, map_id]
    exact inverse_substitution_aeval σ ε (rank_condition_coefficient_ne_zero k) Q
  have h_mem_1665 : Q' ∈ rank_relation_ideal g M := by
    rw [hT φ k hk hφ σ hσ Q' h_mem_810, hlo_120]
    exact hQ
  have wed_100 : Sum.elim (theta_value_at_level M τ) (fun c => the_102 M τ z c) ∈ paired_coordinate_locus g M :=
    ⟨τ, hτ, z, 1, 1, by simp only [one_smul]; rfl⟩
  have h0 : eval (Sum.elim (theta_value_at_level M τ) (fun c => the_102 M τ z c)) Q' = 0 :=
    (mem_vanishingIdeal_iff.1 h_mem_1665) _ wed_100
  have h1 : φ (eval (Sum.elim (theta_value_at_level M τ) (fun c => the_102 M τ z c)) Q') =
      eval (conjugate_theta_coordinates φ σ ε τ z) Q := by
    rw [hQ', eval_map, ← RingEquiv.coe_toRingHom, eval₂_comp_left, local_valuation_transfer_of_variable_family,
      ← eval_theta_sum_map φ σ ε τ z Q]
    rfl
  rw [← h1, h0, map_zero]

theorem polynomial_system_lemma : coefficient_field_polynomial_relation_condition := by
  intro hF g M hM hD hT φ k hk hφ σ hσ τ hτ z P hP
  have hlo_136 := hD hM P hP
  have hle : Submodule.span ℂ {Q : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ |
      Q ∈ rank_relation_ideal g M ∧ ∀ m, Q.coeff m ∈ coefficient_field M} ≤
      LinearMap.ker (aeval (conjugate_theta_coordinates φ σ (rank_condition_coefficient M k) τ z)).toLinearMap := by
    rw [Submodule.span_le]
    rintro Q ⟨hQ, h_ne_zero_467⟩
    exact theta_shift_derivation_reindex hF hM hT φ k hk hφ σ hσ τ hτ z Q hQ h_ne_zero_467
  exact hle hlo_136

end w_arith.AbelianHeights_1
