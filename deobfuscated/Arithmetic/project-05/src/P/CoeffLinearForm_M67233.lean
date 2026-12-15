module
public import P.DirectionalDerivativeNonnegCriterion_M94209
public import P.CoordinateMinorEqSum_M63816

@[expose] public section

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open MvPolynomial AmpleCotangent_1.PolynomialHeights

namespace quadratic_abs_bound_1

variable {K : Type} [Field K] {q : ℕ}

theorem coeff_linear_form_2 (c : Fin q → K) (μ : Fin q →₀ ℕ) :
    (∑ j, C (c j) * X j : MvPolynomial (Fin q) K).coeff μ =
      ∑ j, if Finsupp.single j 1 = μ then c j else 0 := by
  simp only [coeff_sum, coeff_C_mul, coeff_X]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem linear_form_coeff_eq_zero_or_entry (c : Fin q → K) (μ : Fin q →₀ ℕ) :
    (∑ j, C (c j) * X j : MvPolynomial (Fin q) K).coeff μ = 0 ∨
      ∃ j, (∑ j, C (c j) * X j : MvPolynomial (Fin q) K).coeff μ = c j := by
  rw [coeff_linear_form_2]
  by_cases h : ∃ j, Finsupp.single j 1 = μ
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, ?_⟩
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro i _ hi
      have : Finsupp.single i 1 ≠ μ := by
        rw [← hj]
        intro h'
        exact hi ((Finsupp.single_left_inj one_ne_zero).mp h')
      simp [this]
    · simp
  · push Not at h
    exact Or.inl (Finset.sum_eq_zero fun j _ => by simp [h j])

theorem absolute_size_linear_form_le (v : AbsoluteValue K ℝ) (c : Fin q → K) :
    mvp_100 v (∑ j, C (c j) * X j : MvPolynomial (Fin q) K) ≤ ∑ j, v (c j) := by
  set f : MvPolynomial (Fin q) K := ∑ j, C (c j) * X j
  have hsub : f.support ⊆ Finset.univ.image fun j : Fin q => Finsupp.single j 1 := by
    intro μ hμ
    rw [mem_support_iff, coeff_linear_form_2] at hμ
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    have : Finsupp.single j 1 = μ := by
      by_contra h
      simp [h] at hj
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, this⟩
  have hinj : Set.InjOn (fun j : Fin q => Finsupp.single j 1) (Finset.univ : Finset (Fin q)) :=
    fun i _ j _ h => (Finsupp.single_left_inj one_ne_zero).mp h
  calc mvp_100 v f = ∑ μ ∈ f.support, v (f.coeff μ) := rfl
    _ ≤ ∑ μ ∈ Finset.univ.image (fun j : Fin q => Finsupp.single j 1), v (f.coeff μ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => v.nonneg _
    _ = ∑ j, v (f.coeff (Finsupp.single j 1)) := Finset.sum_image hinj
    _ = ∑ j, v (c j) := Finset.sum_congr rfl fun j _ => by
        simp only [f, coeff_linear_form_2]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi
          simp [(Finsupp.single_left_inj one_ne_zero).not.mpr hi]
        · simp

theorem coefficient_norm_linear_form_le (v : AbsoluteValue K ℝ) (c : Fin q → K) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ j, v (c j) ≤ B) : coefficient_norm v (∑ j, C (c j) * X j : MvPolynomial (Fin q) K) ≤ B := by
  refine Real.iSup_le (fun μ => ?_) hB
  rcases linear_form_coeff_eq_zero_or_entry c μ.1 with h | ⟨j, h⟩
  · rw [h, map_zero]; exact hB
  · rw [h]; exact hc j

end quadratic_abs_bound_1

open quadratic_abs_bound_1 in
theorem scale_weight_2 : quadratic_abs_bound_1 := by
  intro K _ v κ q z y b hz hy p
  rw [coordinate_minor_eq_sum]
  have hb : 0 ≤ v (z b) := v.nonneg _
  have height_bound_prod : ∀ i l j, v (z i * y j l) ≤ v (z b) ^ 2 := fun i l j => by
    rw [map_mul, sq]
    exact mul_le_mul (hz i) (hy j l) (v.nonneg _) hb
  constructor
  · refine (absolute_size_linear_form_le v _).trans ?_
    calc ∑ j, v (z p.1 * y j p.2 - z p.2 * y j p.1) ≤ ∑ _j : Fin q, 2 * v (z b) ^ 2 :=
          Finset.sum_le_sum fun j _ => by
            refine (v.sub_le_add _ _).trans ?_
            linarith [height_bound_prod p.1 p.2 j, height_bound_prod p.2 p.1 j]
      _ = 2 * q * v (z b) ^ 2 := by simp; ring
  · intro wed_100
    refine coefficient_norm_linear_form_le v _ (sq_nonneg _) fun j => ?_
    rw [sub_eq_add_neg]
    refine (wed_100 _ _).trans (max_le (height_bound_prod p.1 p.2 j) ?_)
    rw [v.map_neg]
    exact height_bound_prod p.2 p.1 j

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1
