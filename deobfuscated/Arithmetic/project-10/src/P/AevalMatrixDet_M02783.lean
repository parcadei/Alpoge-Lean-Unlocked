module
public import P.PolynomialSizeBounds_M51912
public import P.CoefficientHeightMonomialLe_M81379

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1
open MvPolynomial
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height coefficient_height_sum_le_2 coefficient_height_prod_le coefficient_height_monomial_le coefficient_height_one
  polynomial_growth_principle_1)

private theorem projective_point_field_condition_mono_1 {τ : Type} {a b : ℕ} {P : MvPolynomial τ ℤ} (hP : projective_point_field_condition 2 a P)
    (hab : a ≤ b) : projective_point_field_condition 2 b P :=
  (polynomial_growth_principle_1 τ 2 a b P P le_rfl).1 hP hab

private theorem projective_point_condition_neg {τ : Type} {b : ℕ} {P : MvPolynomial τ ℤ} (hP : projective_point_field_condition 2 b P) :
    projective_point_field_condition 2 b (-P) :=
  (polynomial_growth_principle_1 τ 2 b b P P le_rfl).2.1 hP

private theorem projective_condition_zero_one {τ : Type} (b : ℕ) :
    projective_point_field_condition 2 b (0 : MvPolynomial τ ℤ) ∧ projective_point_field_condition 2 b (1 : MvPolynomial τ ℤ) :=
  ⟨⟨by simp, by simp [coefficient_height]⟩, ⟨by simp, by rw [coefficient_height_one]; exact Nat.one_le_two_pow⟩⟩

private theorem determinant_degree_bound {τ n : Type} [Fintype n] [DecidableEq n] {b : ℕ}
    (M : Matrix n n (MvPolynomial τ ℤ)) (hM : ∀ i j, projective_point_field_condition 2 b (M i j)) :
    projective_point_field_condition 2 (Fintype.card n * b + Fintype.card n * Fintype.card n) M.det := by
  have h_loc_5629 (π : Equiv.Perm n) :
      projective_point_field_condition 2 (Fintype.card n * b) (Equiv.Perm.sign π • ∏ i, M (π i) i) := by
    have hp : projective_point_field_condition 2 (Fintype.card n * b) (∏ i, M (π i) i) := by
      refine ⟨(totalDegree_finsetProd _ _).trans ?_, (coefficient_height_prod_le _ _).trans ?_⟩
      · have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => (hM (π i) i).1
        rwa [Finset.card_univ, smul_eq_mul] at h
      · rw [mul_comm, pow_mul]
        have h := Finset.prod_le_pow_card Finset.univ _ _ fun i _ => (hM (π i) i).2
        rwa [Finset.card_univ] at h
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
    · simpa using hp
    · simpa using projective_point_condition_neg hp
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun π _ => (h_loc_5629 π).1.trans (Nat.le_add_right _ _)),
    (coefficient_height_sum_le_2 _ _).trans ?_⟩
  calc ∑ π, coefficient_height (Equiv.Perm.sign π • ∏ i, M (π i) i)
      ≤ Fintype.card (Equiv.Perm n) * 2 ^ (Fintype.card n * b) := by
        have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun π _ => (h_loc_5629 π).2
        rwa [Finset.card_univ, smul_eq_mul] at h
    _ ≤ 2 ^ (Fintype.card n * Fintype.card n) * 2 ^ (Fintype.card n * b) := by
        rw [Fintype.card_perm]
        gcongr
        calc (Fintype.card n).factorial ≤ Fintype.card n ^ Fintype.card n := Nat.factorial_le_pow _
          _ ≤ (2 ^ Fintype.card n) ^ Fintype.card n :=
            Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
          _ = _ := by rw [← pow_mul]
    _ = 2 ^ (Fintype.card n * b + Fintype.card n * Fintype.card n) := by rw [← pow_add, add_comm]

private theorem growth_bound_add {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g * (3 * g * g + 1) + g * g ≤ G' g := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.1.2 b))
  calc g * (3 * g * g + 1) + g * g ≤ (g + 2) ^ (g + 2) := by
        rcases lt_or_ge g 2 with hg | hg
        · interval_cases g <;> norm_num
        · calc g * (3 * g * g + 1) + g * g ≤ (g + 2) ^ 4 := by
                ring_nf
                linarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
            _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[99] g := by
        rw [Function.iterate_succ_apply]
        exact Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 98 (G g)
    _ ≤ G' g := hG.2 g

private theorem aeval_matrix_det {τ n F : Type} [Fintype n] [DecidableEq n] [Field F] (x : τ → F)
    (M : Matrix n n (MvPolynomial τ ℤ)) : aeval x M.det = (M.map (aeval x)).det := by
  simpa using AlgHom.map_det (aeval x) M

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

private def jacobian_matrix (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) :
    Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ) :=
  Matrix.of fun i j => pderiv (.inr j) (ρ i)

private def jacobian_cofactor_vector (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) ℤ
  | .inl t => if s = t then (jacobian_matrix ρ).det else 0
  | .inr j => ((jacobian_matrix ρ).updateCol j fun i => -pderiv (.inl s) (ρ i)).det

private theorem aeval_det_mul_eq_minor {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F}
    {v : σ → σ ⊕ ν → F} (wed_100 : Tangent_1 ρ x v) (s : σ) (l : σ ⊕ ν) :
    aeval x (jacobian_matrix ρ).det * v s l = aeval x (jacobian_cofactor_vector ρ s l) := by
  obtain ⟨-, -, hme_109, hsum⟩ := wed_100
  cases l with
  | inl t => simp only [jacobian_cofactor_vector, hme_109]; split_ifs <;> simp
  | inr j =>
    set J := (jacobian_matrix ρ).map (aeval x)
    have hw : J.mulVec (fun j => v s (.inr j)) = fun i => -aeval x (pderiv (.inl s) (ρ i)) := by
      funext i
      have h := hsum s i
      simp only [Fintype.sum_sum_type, hme_109, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] at h
      simp only [J, Matrix.mulVec, dotProduct, Matrix.map_apply, jacobian_matrix,
        Matrix.of_apply]
      simp_rw [mul_comm (aeval x _) (v s _)]
      linear_combination h
    have is_unit_of_matrix_base_change : ((jacobian_matrix ρ).updateCol j fun i => -pderiv (.inl s) (ρ i)).map (aeval x) =
        J.updateCol j (J.mulVec fun j => v s (.inr j)) := by
      rw [hw]
      ext i k
      simp only [Matrix.map_apply, Matrix.updateCol_apply, J]
      split_ifs <;> simp
    rw [jacobian_cofactor_vector, aeval_matrix_det, aeval_matrix_det, is_unit_of_matrix_base_change, ← Matrix.cramer_apply,
      Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl

private theorem coordinate_minor_det_identity {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F}
    {v : σ → σ ⊕ ν → F} (wed_100 : Tangent_1 ρ x v) (I : σ → σ ⊕ ν) (hx : ∀ t, x (I t) ≠ 0) :
    aeval x (Matrix.diagonal fun t => (jacobian_matrix ρ).det * X (I t)).det * coordinate_minor x v I =
      aeval x (Matrix.of fun s t => jacobian_cofactor_vector ρ s (I t)).det := by
  rw [aeval_matrix_det, aeval_matrix_det, coordinate_minor, mul_comm, ← Matrix.det_mul,
    Matrix.diagonal_map (map_zero _)]
  congr 1
  ext s t
  simp only [Matrix.mul_diagonal, Matrix.map_apply, Matrix.of_apply, map_mul, aeval_X,
    ← aeval_det_mul_eq_minor wed_100]
  field_simp [hx t]

theorem effective_coset_transfer_holds : effective_coset_transfer := by
  intro G G' hG g σ ν F _ _ _ _ _ ρ x v hcard hρ wed_100
  have hsize := growth_bound_add hG g
  rw [Fintype.card_sum] at hcard
  have has_deriv_at_radial_eval (l : σ ⊕ ν) (i : ν) : projective_point_field_condition 2 (2 * g) (pderiv l (ρ i)) :=
    (polynomial_growth_principle_1 _ 2 g g (ρ i) (ρ i) le_rfl).2.2.2.2.1 l (hρ i)
  have dif_105 (M : Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ)) (hM : ∀ i j, projective_point_field_condition 2 (2 * g) (M i j)) :
      projective_point_field_condition 2 (3 * g * g) M.det :=
    projective_point_field_condition_mono_1 (determinant_degree_bound M hM) (by nlinarith)
  have hD : projective_point_field_condition 2 (3 * g * g) (jacobian_matrix ρ).det := dif_105 _ fun i j => has_deriv_at_radial_eval _ _
  have hnum (s : σ) (l : σ ⊕ ν) : projective_point_field_condition 2 (3 * g * g) (jacobian_cofactor_vector ρ s l) := by
    cases l with
    | inl t => simp only [jacobian_cofactor_vector]; split_ifs; exacts [hD, (projective_condition_zero_one _).1]
    | inr j =>
      refine dif_105 _ fun i k => ?_
      rw [Matrix.updateCol_apply]
      split_ifs
      exacts [projective_point_condition_neg (has_deriv_at_radial_eval _ i), has_deriv_at_radial_eval _ _]
  have hD0 : aeval x (jacobian_matrix ρ).det ≠ 0 := by
    rw [aeval_matrix_det]
    convert wed_100.2.1 using 2
    ext i j
    simp [jacobian_matrix]
  have h_loc_15676 (P : MvPolynomial (σ ⊕ ν) ℤ) (b : ℕ) (hP : projective_point_field_condition 2 b P)
      (hb : b ≤ g * (3 * g * g + 1) + g * g) : Bounded_1 (G' g) P :=
    projective_point_field_condition_mono_1 hP (hb.trans hsize)
  have h_le_2863 : 3 * g * g ≤ g * (3 * g * g + 1) + g * g := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ hg).trans (Nat.le_add_right _ _))
  refine ⟨fun v' hv' => ?_, fun s l => ?_, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD0 ((aeval_det_mul_eq_minor hv' s l).trans (aeval_det_mul_eq_minor wed_100 s l).symm)
  · exact ⟨_, _, h_loc_15676 _ _ (hnum s l) h_le_2863, h_loc_15676 _ _ hD h_le_2863, hD0, aeval_det_mul_eq_minor wed_100 s l⟩
  by_cases hx : ∀ t, x (I t) ≠ 0
  · refine ⟨_, _, h_loc_15676 _ _ (determinant_degree_bound _ fun s t => projective_point_field_condition_mono_1 (hnum s (I t)) (Nat.le_succ _)) ?_,
      h_loc_15676 _ _ (determinant_degree_bound (b := 3 * g * g + 1) _ fun s t => ?_) ?_, ?_,
      coordinate_minor_det_identity wed_100 I hx⟩
    · nlinarith
    · rw [Matrix.diagonal_apply]
      split_ifs
      · exact (polynomial_growth_principle_1 _ 2 _ _ _ _ le_rfl).2.2.2.1 hD
          ⟨by simp, by rw [X, coefficient_height_monomial_le]; simp⟩
      · exact projective_point_field_condition_mono_1 (projective_condition_zero_one _).1 (Nat.zero_le _)
    · nlinarith
    · rw [aeval_matrix_det, Matrix.diagonal_map (by simp), Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun t _ => by simpa using mul_ne_zero hD0 (hx t)
  · simp only [not_forall, not_not] at hx
    obtain ⟨t, ht⟩ := hx
    refine ⟨0, 1, (projective_condition_zero_one _).1, (projective_condition_zero_one _).2, by simp, ?_⟩
    rw [coordinate_minor, Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]]
    simp

end w_arith.V.EffectiveForm_1
