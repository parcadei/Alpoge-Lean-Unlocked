import P.ModelLiftingPrinciples_M83199

noncomputable section

open MvPolynomial Matrix

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1

variable {L : Type} [Field L]

private lemma mem_variable_span_of_mul_mem {s : Set (Fin 3)} {j : Fin 3} (hj : j ∉ s) {p : CommonFormallyEtaleHypersurfaceChart L}
    (h : X j * p ∈ Ideal.span (X '' s : Set (CommonFormallyEtaleHypersurfaceChart L))) :
    p ∈ Ideal.span (X '' s : Set (CommonFormallyEtaleHypersurfaceChart L)) := by
  rw [mem_ideal_span_X_image] at h ⊢
  intro m hm
  have hm' : Finsupp.single j 1 + m ∈ (X j * p).support := by
    rw [mem_support_iff, coeff_X_mul]
    exact mem_support_iff.mp hm
  obtain ⟨i, hi, eva_108⟩ := h _ hm'
  have hji : j ≠ i := fun e => hj (e ▸ hi)
  exact ⟨i, hi, by simpa [Finsupp.single_apply, hji] using eva_108⟩

private lemma exists_cross_product_representation (w : Fin 3 → CommonFormallyEtaleHypersurfaceChart L)
    (h : w 0 * X 0 + w 1 * X 1 + w 2 * X 2 = 0) :
    ∃ v : Fin 3 → CommonFormallyEtaleHypersurfaceChart L,
      w = ![v 1 * X 2 - v 2 * X 1, v 2 * X 0 - v 0 * X 2, v 0 * X 1 - v 1 * X 0] := by
  have det_eq_weight_two_minor : ({X 0, X 1} : Set (CommonFormallyEtaleHypersurfaceChart L)) = X '' {0, 1} := by simp
  have h2 : w 2 ∈ Ideal.span ({X 0, X 1} : Set (CommonFormallyEtaleHypersurfaceChart L)) := by
    rw [det_eq_weight_two_minor]
    refine mem_variable_span_of_mul_mem (j := 2) (by simp [Fin.ext_iff]) ?_
    rw [← det_eq_weight_two_minor, Ideal.mem_span_pair]
    exact ⟨-w 0, -w 1, by linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h2
  have hs1 : ({X 0} : Set (CommonFormallyEtaleHypersurfaceChart L)) = X '' {0} := by simp
  have h1 : w 1 + b * X 2 ∈ Ideal.span ({X 0} : Set (CommonFormallyEtaleHypersurfaceChart L)) := by
    rw [hs1]
    refine mem_variable_span_of_mul_mem (j := 1) (by simp) ?_
    rw [← hs1, Ideal.mem_span_singleton']
    exact ⟨-(w 0 + a * X 2), by linear_combination -h - X 2 * hab⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
  have h0 : w 0 + a * X 2 + c * X 1 = 0 := by
    have h_loc_23187 : (w 0 + a * X 2 + c * X 1) * X 0 = 0 := by
      linear_combination h + X 2 * hab + X 1 * hc
    exact (mul_eq_zero.mp h_loc_23187).resolve_right (X_ne_zero 0)
  refine ⟨![b, -a, c], funext fun i => ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination h0
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -hc
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -hab

private lemma det_update_row_sub_mem_span (M : Matrix (Fin 3) (Fin 3) (CommonFormallyEtaleHypersurfaceChart L)) (i : Fin 3)
    (r : Fin 3 → CommonFormallyEtaleHypersurfaceChart L) (h : r ⬝ᵥ X = (M *ᵥ X) i) :
    (M.updateRow i r).det - M.det ∈ Ideal.span (Set.range (M *ᵥ X)) := by
  obtain ⟨v, wed_100⟩ := exists_cross_product_representation (fun j => r j - M i j) (by
    simp only [dotProduct, mulVec, Fin.sum_univ_three] at h
    linear_combination h)
  have hr : r = fun j => M i j +
      ![v 1 * X 2 - v 2 * X 1, v 2 * X 0 - v 0 * X 2, v 0 * X 1 - v 1 * X 0] j := by
    funext j
    have hj := congrFun wed_100 j
    rw [← hj]
    ring
  subst hr
  refine (Submodule.mem_span_range_iff_exists_fun _).mpr ?_
  fin_cases i
  · refine ⟨![0, -(v 0 * M 2 0 + v 1 * M 2 1 + v 2 * M 2 2),
      v 0 * M 1 0 + v 1 * M 1 1 + v 2 * M 1 2], ?_⟩
    simp [Fin.sum_univ_three, det_fin_three, mulVec, dotProduct, updateRow_apply]
    ring
  · refine ⟨![v 0 * M 2 0 + v 1 * M 2 1 + v 2 * M 2 2, 0,
      -(v 0 * M 0 0 + v 1 * M 0 1 + v 2 * M 0 2)], ?_⟩
    simp [Fin.sum_univ_three, det_fin_three, mulVec, dotProduct, updateRow_apply]
    ring
  · refine ⟨![-(v 0 * M 1 0 + v 1 * M 1 1 + v 2 * M 1 2),
      v 0 * M 0 0 + v 1 * M 0 1 + v 2 * M 0 2, 0], ?_⟩
    simp [Fin.sum_univ_three, det_fin_three, mulVec, dotProduct, updateRow_apply]
    ring

private lemma update_row_mul_vec_eq (M A' : Matrix (Fin 3) (Fin 3) (CommonFormallyEtaleHypersurfaceChart L)) (i : Fin 3)
    (h : A' *ᵥ X = M *ᵥ X) : M.updateRow i (A' i) *ᵥ X = M *ᵥ X := by
  funext k
  by_cases hk : k = i
  · subst hk
    simpa [mulVec, updateRow_apply] using congrFun h k
  · simp [mulVec, updateRow_apply, hk]

private lemma det_sub_mem_span_mul_vec (A A' : Matrix (Fin 3) (Fin 3) (CommonFormallyEtaleHypersurfaceChart L))
    (h : A' *ᵥ X = A *ᵥ X) : A'.det - A.det ∈ Ideal.span (Set.range (A *ᵥ X)) := by
  set M₁ := A.updateRow 0 (A' 0)
  set M₂ := M₁.updateRow 1 (A' 1)
  have h₁ : M₁ *ᵥ X = A *ᵥ X := update_row_mul_vec_eq A A' 0 h
  have h₂ : M₂ *ᵥ X = A *ᵥ X := (update_row_mul_vec_eq M₁ A' 1 (h.trans h₁.symm)).trans h₁
  have hA' : A' = M₂.updateRow 2 (A' 2) := by
    ext k l
    fin_cases k <;> simp [M₂, M₁, updateRow_apply]
  have s₁ := det_update_row_sub_mem_span A 0 (A' 0) (congrFun h 0)
  have s₂ := det_update_row_sub_mem_span M₁ 1 (A' 1) (by rw [h₁]; exact congrFun h 1)
  have s₃ := det_update_row_sub_mem_span M₂ 2 (A' 2) (by rw [h₂]; exact congrFun h 2)
  rw [h₁] at s₂
  rw [h₂] at s₃
  have hsum := Ideal.add_mem _ (Ideal.add_mem _ s₃ s₂) s₁
  rw [← hA'] at hsum
  convert hsum using 1
  ring

private lemma monomial_not_mem_higher_power_ideal (e : ℕ) :
    ∏ i : Fin 3, (X i : CommonFormallyEtaleHypersurfaceChart L) ^ e ∉
      Ideal.span (Set.range fun i : Fin 3 => (X i : CommonFormallyEtaleHypersurfaceChart L) ^ (e + 1)) := by
  have hs : (Set.range fun i : Fin 3 => (X i : CommonFormallyEtaleHypersurfaceChart L) ^ (e + 1)) =
      (fun s => monomial s (1 : L)) '' Set.range fun i : Fin 3 => Finsupp.single i (e + 1) := by
    ext p
    simp [X_pow_eq_monomial]
  have hp : ∏ i : Fin 3, (X i : CommonFormallyEtaleHypersurfaceChart L) ^ e = monomial (∑ i : Fin 3, Finsupp.single i e) 1 := by
    rw [monomial_sum_one]
    simp [X_pow_eq_monomial]
  intro hmem
  rw [hs, hp, mem_ideal_span_monomial_image] at hmem
  obtain ⟨_, ⟨i, rfl⟩, hle⟩ := hmem (∑ i : Fin 3, Finsupp.single i e) (by simp)
  have hi := hle i
  simp at hi

theorem matrix_ideal_criterion : determinant_mod_image_ideal_condition := by
  intro L _ A
  refine ⟨fun A' h => det_sub_mem_span_mul_vec A A' h, fun e he dif_105 => ?_⟩
  set F := A *ᵥ X
  have lie_bracket_eq_zero_of_ne : ∀ i, X i ^ (e + 1) ∈ Ideal.span (Set.range F) := fun i => by
    rw [pow_succ]
    exact Ideal.mul_mem_right _ _ (he i)
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun _).mp (lie_bracket_eq_zero_of_ne i)
  let B : Matrix (Fin 3) (Fin 3) (CommonFormallyEtaleHypersurfaceChart L) := Matrix.of c
  have automorphic_norm_condition_holds : B *ᵥ F = fun i => X i ^ (e + 1) := by
    funext i
    rw [← hc i]
    simp [B, mulVec, dotProduct]
  set J := Ideal.span (Set.range fun i : Fin 3 => (X i : CommonFormallyEtaleHypersurfaceChart L) ^ (e + 1))
  have h_loc_13168 : ∀ j, B.det * F j ∈ J := by
    intro j
    have hadj : B.det • F = B.adjugate *ᵥ (B *ᵥ F) := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    have hj := congrFun hadj j
    rw [Pi.smul_apply, smul_eq_mul, automorphic_norm_condition_holds] at hj
    rw [hj]
    simp only [mulVec, dotProduct]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  have hBA : B.det * A.det ∈ J := by
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp dif_105
    rw [← hd, Finset.mul_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ (h_loc_13168 j)
  let D : Matrix (Fin 3) (Fin 3) (CommonFormallyEtaleHypersurfaceChart L) := diagonal fun i => X i ^ e
  have hD : D *ᵥ X = (B * A) *ᵥ X := by
    rw [← mulVec_mulVec, automorphic_norm_condition_holds]
    funext i
    simp [D, mulVec_diagonal, pow_succ]
  have hdiff := det_sub_mem_span_mul_vec (B * A) D hD
  rw [← mulVec_mulVec, automorphic_norm_condition_holds, det_mul] at hdiff
  apply monomial_not_mem_higher_power_ideal (L := L) e
  have hsum := Ideal.add_mem _ hdiff hBA
  simpa [D, det_diagonal] using hsum

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
