module
public import P.IntegralHeightCondition_M15122
public import P.Jump_M35996
public import P.HomogenizedEvalEqMulEval_M78802

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1

private lemma encard_fiber_at_infinity {F : Type} [Field F] {n : ℕ} (φ : F[X]) {m : F} (hm : m ≠ 0) (form_nonneg_of_mem : n ≠ 0) :
    ({p : F × F | padic_coordinate_eval n φ p.1 p.2 = m} ∩ {p | p.2 = 0}).encard ≤ n := by
  classical
  set P : F[X] := C (φ.coeff n) * X ^ n - C m with h_loc_20177
  have hP : P ≠ 0 := by
    intro h
    have h0 := congrArg (coeff · 0) h
    simp only [h_loc_20177, coeff_sub, coeff_C_mul_X_pow, coeff_C, Ne.symm form_nonneg_of_mem, ↓reduceIte,
      coeff_zero, zero_sub, neg_eq_zero] at h0
    exact hm h0
  have hPdeg : P.natDegree ≤ n := (natDegree_sub_le_of_le (natDegree_C_mul_X_pow_le _ _)
    (natDegree_C _).le).trans_eq (max_eq_left (Nat.zero_le _))
  calc _ ≤ ((P.roots.toFinset : Finset F) : Set F).encard := by
        refine Set.encard_le_encard_of_injOn (f := Prod.fst) ?_ ?_
        · rintro ⟨a, b⟩ ⟨hab, hb⟩
          simp only [Set.mem_ofPred_eq] at hab hb
          subst hb
          rw [padic_coordinate_eval_zero] at hab
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def, h_loc_20177]
          simp [hab]
        · rintro ⟨a, b⟩ ⟨-, hb⟩ ⟨a', b'⟩ ⟨-, hb'⟩ h
          simp only [Set.mem_ofPred_eq] at hb hb' h
          simp [h, hb, hb']
    _ = P.roots.toFinset.card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ n := by exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hPdeg)

theorem integral_element_bound_2 : integral_uniformity_condition := by
  intro h_arg_14038 h_arg_991 G G' hG h_arg_12104 n hn F _ _ φ m hφ hm
  have form_nonneg_of_mem : n ≠ 0 := by omega
  have exists_weighted_homogeneous_monic_relation : φ.natDegree ≤ n := by rcases hφ.2 with h | h <;> omega
  have hpos : 0 < φ.natDegree := by rcases hφ.2 with h | h <;> omega
  obtain ⟨K, _, _, t, y, -, hK, hM, -⟩ := h_arg_14038 F n φ m (by omega) hm hφ.1 hpos
  have hme_100 := h_arg_12104 n F K _ t y hK (h_arg_991 F K n φ m t y hn hm hφ hK hM) hM (superelliptic_degree_le m exists_weighted_homogeneous_monic_relation)
    (superelliptic_primitive φ hm form_nonneg_of_mem)
  set S := {p : F × F | padic_coordinate_eval n φ p.1 p.2 = m} with hS
  set b := n + finrank ℚ F
  have eva_108 : (S ∩ {p | p.2 ≠ 0}).encard ≤ G b := by
    refine le_trans (Set.encard_le_encard_of_injOn (f := fun p : F × F => (p.1 / p.2, 1 / p.2)) ?_ ?_) hme_100
    · rintro ⟨a, c⟩ ⟨hac, hc⟩
      simp only [hS, Set.mem_ofPred_eq, ne_eq] at hac hc ⊢
      rw [homogenized_eval_eq_mul_eval exists_weighted_homogeneous_monic_relation a hc] at hac
      simp only [evalEval_sub, evalEval_mul, evalEval_C, evalEval_pow, evalEval_X, eval_C]
      rw [sub_eq_zero, ← hac, mul_comm, ← mul_assoc, ← mul_pow, one_div_mul_cancel hc, one_pow, one_mul]
    · rintro ⟨a, c⟩ ⟨-, hc⟩ ⟨a', c'⟩ ⟨-, hc'⟩ h
      simp only [Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, one_div, inv_inj] at hc hc' h
      obtain ⟨h1, rfl⟩ := h
      rw [div_left_inj' hc] at h1
      rw [h1]
  obtain ⟨hlt, -, -, hmono, h_arg_3746, -⟩ := polynomial_presentation_property G hG.1
  have continuous_matrix_eq : G b ≤ G^[1] b := by rw [Function.iterate_one]
  have hn1 : n ≤ G^[1] b := (Nat.le_add_right n _).trans ((hlt b).le.trans continuous_matrix_eq)
  have hsum : G b + n ≤ G' b :=
    ((h_arg_3746 1 b _ _ continuous_matrix_eq hn1).1.trans (hmono 2 99 b b (by norm_num) le_rfl)).trans (hG.2 b)
  calc S.encard ≤ (S ∩ {p | p.2 ≠ 0} ∪ S ∩ {p | p.2 = 0}).encard := by
        refine Set.encard_le_encard fun p hp => ?_
        by_cases h : p.2 = 0
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    _ ≤ (S ∩ {p | p.2 ≠ 0}).encard + (S ∩ {p | p.2 = 0}).encard := Set.encard_union_le _ _
    _ ≤ G b + n := add_le_add eva_108 (encard_fiber_at_infinity φ hm form_nonneg_of_mem)
    _ ≤ G' b := by exact_mod_cast hsum

end Corollaries_1.Integral
