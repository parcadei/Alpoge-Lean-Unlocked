module
public import P.EffectiveFormBoundMono_M69675
public import P.ExistsEvalDetNeZeroOfLinearIndependent_M20874

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_polynomial_condition_2

open Matrix

theorem vec_mul_adjugate_mul_eq_det_smul {K : Type} [CommRing K] {k : ℕ} (M : Matrix (Fin k) (Fin k) K) (r : Fin k → K) :
    r ᵥ* M.adjugate ᵥ* M = M.det • r := by
  rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]

public theorem finite_field_matrix_criterion : polynomial_minor_condition := by
  intro K Q E _ g k A C E₀ P col hP hdiag hrank
  classical
  have height_bihomogeneous_le : ∀ i q, P⁻¹ * ∑ j, C (E₀ i) j * A j q = A i q := by
    intro i q
    simp only [hdiag, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← mul_assoc, inv_mul_cancel₀ hP, one_mul]
  obtain ⟨I, hI⟩ : ∃ I, factorial_smul_alternating_expansion (fun e q => P⁻¹ * ∑ j, C e j * A j q) col I ≠ 0 := by
    by_contra h
    push_neg at h
    exact hrank.1 (funext h)
  have hI' : ((Matrix.of fun a j => C (I a) j) * Matrix.of fun j b => A j (col b)).det ≠ 0 := by
    intro h0
    apply hI
    have h : (Matrix.of fun a b => P⁻¹ * ∑ j, C (I a) j * A j (col b)) =
        P⁻¹ • ((Matrix.of fun a j => C (I a) j) * Matrix.of fun j b => A j (col b)) := by
      ext a b
      simp [Matrix.mul_apply]
    rw [factorial_smul_alternating_expansion, h, det_smul, h0, mul_zero]
  have hind : LinearIndependent K fun b : Fin k => fun j : Fin g => A j (col b) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h_loc_13737 : (Matrix.of fun j b => A j (col b)) *ᵥ c = 0 := by
      ext j
      have h := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      simp only [mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have h := Matrix.eq_zero_of_mulVec_eq_zero hI' (by rw [← mulVec_mulVec, h_loc_13737, mulVec_zero])
    exact congrFun h
  obtain ⟨exists_complementary_rank_minor, hrows⟩ := cone_coordinate_polynomial_condition.exists_eval_det_ne_zero_of_linear_independent K (Fin g) k _ hind
  have hinj : Function.Injective exists_complementary_rank_minor := by
    intro a a' h
    by_contra eva_108
    exact hrows (Matrix.det_zero_of_column_eq eva_108 fun i => by simp [h])
  have hk : k ≤ g := by simpa using Fintype.card_le_of_injective exists_complementary_rank_minor hinj
  have hcard : Fintype.card {j // j ∉ Set.range exists_complementary_rank_minor} = g - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    congr 1
    have h := Set.card_range_of_injective hinj
    rw [Fintype.card_fin] at h
    convert h using 1
  let σ : Fin (g - k) ⊕ Fin k ≃ Fin g := (Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.ofInjective exists_complementary_rank_minor hinj)
    (Fintype.equivFinOfCardEq hcard).symm).trans (Equiv.sumCompl (· ∈ Set.range exists_complementary_rank_minor)))
  have h_loc_23419 : ∀ i, σ (.inr i) = exists_complementary_rank_minor i := fun i => rfl
  have h_loc_19121 : selected_minor A col σ = (Matrix.of fun i i' => A (exists_complementary_rank_minor i') (col i))ᵀ := by
    ext i j
    simp [selected_minor, h_loc_23419]
  have hμ : (selected_minor A col σ).det ≠ 0 := by
    rw [h_loc_19121, det_transpose]
    exact hrows
  refine ⟨hk, σ, hμ, ?_, ?_⟩
  · intro i q
    haveI : Invertible (selected_minor A col σ) := (selected_minor A col σ).invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hμ)
    have hN : (Matrix.fromBlocks (selected_minor A col σ) (Matrix.of fun s (_ : Unit) => A (σ (.inr s)) q)
        (Matrix.of fun (_ : Unit) t => A (σ (.inl i)) (col t))
        (Matrix.of fun (_ : Unit) (_ : Unit) => A (σ (.inl i)) q)).det = 0 := by
      let e : Fin k ⊕ Unit ≃ Fin (k + 1) := (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv
      let height_degree_bound_3 : Fin k ⊕ Unit → Fin g := Sum.elim (fun s => σ (.inr s)) fun _ => σ (.inl i)
      let cN : Fin k ⊕ Unit → Q := Sum.elim col fun _ => q
      have h0 := congrFun (hrank.2 (cN ∘ e.symm)) (E₀ ∘ height_degree_bound_3 ∘ e.symm)
      have hfb : Matrix.fromBlocks (selected_minor A col σ) (Matrix.of fun s (_ : Unit) => A (σ (.inr s)) q)
          (Matrix.of fun (_ : Unit) t => A (σ (.inl i)) (col t))
          (Matrix.of fun (_ : Unit) (_ : Unit) => A (σ (.inl i)) q) = Matrix.of fun a b => A (height_degree_bound_3 a) (cN b) := by
        ext a b
        rcases a with a | a <;> rcases b with b | b <;> rfl
      rw [hfb, ← det_reindex_self e]
      rw [factorial_smul_alternating_expansion, Pi.zero_apply] at h0
      rw [← h0]
      congr 1
      ext a b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply, height_bihomogeneous_le]
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv] at hN
    have h1 := (mul_eq_zero.mp hN).resolve_left hμ
    rw [det_unique] at h1
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.inv_def, Ring.inverse_eq_inv',
      Matrix.smul_apply, smul_eq_mul] at h1
    have hd := sub_eq_zero.mp h1
    rw [← Equiv.sum_comp σ, Fintype.sum_sum_type]
    simp only [complementary_minor_entry, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, vecMul, dotProduct]
    rw [hd, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h3 : ∑ t, A (σ (.inl i)) (col t) * ((selected_minor A col σ).det⁻¹ * (selected_minor A col σ).adjugate t s) =
        (selected_minor A col σ).det⁻¹ * ∑ t, A (σ (.inl i)) (col t) * (selected_minor A col σ).adjugate t s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [h3]
    field_simp
    ring
  · intro I
    set pair_indexed_matrix : Matrix (Fin (g - k)) (Fin k) K :=
      Matrix.of fun i s => complementary_minor_entry A col σ i (σ (.inr s)) / (selected_minor A col σ).det with weight_le
    set FilteredCoefficientConditions : Matrix (Fin k) (Fin (g - k)) K := Matrix.of fun a i => C (I a) (σ (.inl i)) with mem_of_coeff_mem
    set auxiliary_matrix_minor : Matrix (Fin k) (Fin k) K := Matrix.of fun a s => C (I a) (σ (.inr s)) with h_loc_21879
    have h_loc_781 : (Matrix.of fun a b => Sum.elim (fun i j => complementary_minor_entry A col σ i j / (selected_minor A col σ).det)
        (fun i => C (I i)) a (σ b)) = Matrix.fromBlocks 1 pair_indexed_matrix FilteredCoefficientConditions auxiliary_matrix_minor := by
      ext a b
      rcases a with i | a <;> rcases b with i' | s
      · simp only [Matrix.of_apply, Sum.elim_inl, complementary_minor_entry, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.one_apply]
        split_ifs
        · exact div_self hμ
        · exact zero_div _
      · rfl
      · rfl
      · rfl
    have dif_105 := det_div_rows_mul_pow σ (complementary_minor_entry A col σ) (fun i => C (I i)) hμ
    rw [h_loc_781, det_fromBlocks_one₁₁] at dif_105
    have h_loc_16840 : ∀ i b, ∑ s, ((fun t => A (σ (.inl i)) (col t)) ᵥ* (selected_minor A col σ).adjugate) s *
        A (σ (.inr s)) (col b) = (selected_minor A col σ).det * A (σ (.inl i)) (col b) := by
      intro i b
      have h := congrFun (vec_mul_adjugate_mul_eq_det_smul (selected_minor A col σ) fun t => A (σ (.inl i)) (col t)) b
      simpa [vecMul, dotProduct, selected_minor] using h
    have height_bound_prod : (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)) = (auxiliary_matrix_minor - FilteredCoefficientConditions * pair_indexed_matrix) * selected_minor A col σ := by
      ext a b
      rw [Matrix.of_apply, ← Equiv.sum_comp σ, Fintype.sum_sum_type, Matrix.mul_apply]
      simp only [Matrix.sub_apply, Matrix.mul_apply, weight_le, mem_of_coeff_mem, h_loc_21879, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
      have hlo_102 : ∑ s, (∑ i, C (I a) (σ (.inl i)) * (complementary_minor_entry A col σ i (σ (.inr s)) /
          (selected_minor A col σ).det)) * selected_minor A col σ s b = -∑ i, C (I a) (σ (.inl i)) * A (σ (.inl i)) (col b) := by
        simp only [complementary_minor_entry, Equiv.symm_apply_apply, Sum.elim_inr]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := h_loc_16840 i b
        calc ∑ s, C (I a) (σ (.inl i)) * (-((fun t => A (σ (.inl i)) (col t)) ᵥ* (selected_minor A col σ).adjugate) s /
              (selected_minor A col σ).det) * selected_minor A col σ s b =
            -(C (I a) (σ (.inl i)) / (selected_minor A col σ).det) * ∑ s, ((fun t => A (σ (.inl i)) (col t)) ᵥ*
              (selected_minor A col σ).adjugate) s * A (σ (.inr s)) (col b) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => by simp only [selected_minor, Matrix.of_apply]; ring
          _ = _ := by
              rw [h]
              field_simp
      rw [hlo_102]
      simp only [selected_minor, Matrix.of_apply]
      ring
    rw [height_bound_prod, det_mul, ← dif_105]
    ring

end w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_polynomial_condition_2
