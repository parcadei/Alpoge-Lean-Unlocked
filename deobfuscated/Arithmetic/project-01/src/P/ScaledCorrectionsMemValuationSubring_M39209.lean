import Mathlib
import P.WittCoordinateLift_M28223
import P.NumberFieldLocalConditionHolds_M68368

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.G.NumberFieldAbsoluteValue_7

open Height MvPolynomial AdmissibleAbsValues

noncomputable section

variable {K : Type*} [Field K]

def compare_compatible_matrix_images (a b : ℕ) (c : K) : MvPolynomial (Fin 2) K :=
  monomial (Finsupp.single 0 a + Finsupp.single 1 b) c

theorem matrix_image_form_is_homogeneous (a b : ℕ) (c : K) : (compare_compatible_matrix_images a b c).IsHomogeneous (a + b) :=
  isHomogeneous_monomial c (by simp)

theorem coordinate_image_eq_eval_monomial (a b : ℕ) (c : K) (x : Fin 2 → K) :
    eval x (compare_compatible_matrix_images a b c) = c * x 0 ^ a * x 1 ^ b := by
  rw [compare_compatible_matrix_images, eval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [mul_assoc]

theorem witt_matrix_residue_comparison (v : AbsoluteValue K ℝ) (p : MvPolynomial (Fin 2) K) :
    (AddMonoidAlgebra.coeff p).sum (fun _ c => v c) = ∑ s ∈ p.support, v (p.coeff s) := rfl

theorem coeff_norm_sum_add_le (v : AbsoluteValue K ℝ) (p q : MvPolynomial (Fin 2) K) :
    ∑ s ∈ (p + q).support, v ((p + q).coeff s) ≤
      ∑ s ∈ p.support, v (p.coeff s) + ∑ s ∈ q.support, v (q.coeff s) := by
  classical
  have h1 : ∑ s ∈ (p + q).support, v ((p + q).coeff s) =
      ∑ s ∈ p.support ∪ q.support, v ((p + q).coeff s) :=
    Finset.sum_subset support_add (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
  have h2 : ∑ s ∈ p.support, v (p.coeff s) = ∑ s ∈ p.support ∪ q.support, v (p.coeff s) :=
    Finset.sum_subset Finset.subset_union_left
      (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
  have h3 : ∑ s ∈ q.support, v (q.coeff s) = ∑ s ∈ p.support ∪ q.support, v (q.coeff s) :=
    Finset.sum_subset Finset.subset_union_right
      (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => by rw [MvPolynomial.coeff_add]; exact v.add_le _ _

theorem support_coeff_valuation_le (v : AbsoluteValue K ℝ) (a b : ℕ) (c : K) :
    ∑ s ∈ (compare_compatible_matrix_images a b c).support, v ((compare_compatible_matrix_images a b c).coeff s) ≤ v c := by
  classical
  calc ∑ s ∈ (compare_compatible_matrix_images a b c).support, v ((compare_compatible_matrix_images a b c).coeff s)
      ≤ ∑ s ∈ {Finsupp.single 0 a + Finsupp.single 1 b}, v ((compare_compatible_matrix_images a b c).coeff s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (support_monomial_subset) (fun _ _ _ => v.nonneg _)
    _ = v c := by rw [Finset.sum_singleton, compare_compatible_matrix_images, coeff_monomial, if_pos rfl]

theorem coeff_valuation_le (v : AbsoluteValue K ℝ) (a b : ℕ) (c : K) (s : Fin 2 →₀ ℕ) :
    v ((compare_compatible_matrix_images a b c).coeff s) ≤ v c := by
  classical
  rw [compare_compatible_matrix_images, coeff_monomial]
  split_ifs
  · exact le_rfl
  · rw [map_zero]; exact v.nonneg _

def local_matrix_subgroup : MvPolynomial (Fin 2) K :=
  compare_compatible_matrix_images 6 0 (256 : K) + compare_compatible_matrix_images 5 1 (-768) + compare_compatible_matrix_images 4 2 1536 + compare_compatible_matrix_images 3 3 (-1792) + compare_compatible_matrix_images 2 4 1536 +
    compare_compatible_matrix_images 1 5 (-768) + compare_compatible_matrix_images 0 6 256

def scaled_corrections_mem_valuation_subring : MvPolynomial (Fin 2) K :=
  compare_compatible_matrix_images 4 2 (1 : K) + compare_compatible_matrix_images 3 3 (-2) + compare_compatible_matrix_images 2 4 1

def pp : Fin 2 → MvPolynomial (Fin 2) K := ![local_matrix_subgroup, scaled_corrections_mem_valuation_subring]

theorem legendre_polynomial_condition : ∀ i, (pp (K := K) i).IsHomogeneous 6 := by
  intro i
  fin_cases i
  · simp only [pp, Fin.zero_eta, Matrix.cons_val_zero, local_matrix_subgroup]
    exact (((((((matrix_image_form_is_homogeneous 6 0 _).add (matrix_image_form_is_homogeneous 5 1 _)).add (matrix_image_form_is_homogeneous 4 2 _)).add
      (matrix_image_form_is_homogeneous 3 3 _)).add (matrix_image_form_is_homogeneous 2 4 _)).add (matrix_image_form_is_homogeneous 1 5 _)).add (matrix_image_form_is_homogeneous 0 6 _))
  · simp only [pp, Fin.mk_one, Matrix.cons_val_one, scaled_corrections_mem_valuation_subring]
    exact ((matrix_image_form_is_homogeneous 4 2 _).add (matrix_image_form_is_homogeneous 3 3 _)).add (matrix_image_form_is_homogeneous 2 4 _)

theorem sum_abs_coeff_add_le (v : AbsoluteValue K ℝ) {p q : MvPolynomial (Fin 2) K} {A B : ℝ}
    (hp : ∑ s ∈ p.support, v (p.coeff s) ≤ A) (hq : ∑ s ∈ q.support, v (q.coeff s) ≤ B) :
    ∑ s ∈ (p + q).support, v ((p + q).coeff s) ≤ A + B :=
  (coeff_norm_sum_add_le v p q).trans (add_le_add hp hq)

theorem valuation_coeff_le_of_mem_support (v : AbsoluteValue K ℝ) (a b n : ℕ) :
    ∑ s ∈ (compare_compatible_matrix_images a b (n : K)).support, v ((compare_compatible_matrix_images a b (n : K)).coeff s) ≤ n :=
  (support_coeff_valuation_le v a b _).trans (v.apply_nat_le_self n)

theorem valuation_coeff_le_index (v : AbsoluteValue K ℝ) (a b n : ℕ) :
    ∑ s ∈ (compare_compatible_matrix_images a b (-(n : K))).support, v ((compare_compatible_matrix_images a b (-(n : K))).coeff s) ≤ n :=
  (support_coeff_valuation_le v a b _).trans (by rw [map_neg_eq_map]; exact v.apply_nat_le_self n)

theorem local_polynomial_expansion : (local_matrix_subgroup : MvPolynomial (Fin 2) K) =
    compare_compatible_matrix_images 6 0 ((256 : ℕ) : K) + compare_compatible_matrix_images 5 1 (-((768 : ℕ) : K)) + compare_compatible_matrix_images 4 2 ((1536 : ℕ) : K) +
      compare_compatible_matrix_images 3 3 (-((1792 : ℕ) : K)) + compare_compatible_matrix_images 2 4 ((1536 : ℕ) : K) + compare_compatible_matrix_images 1 5 (-((768 : ℕ) : K)) +
      compare_compatible_matrix_images 0 6 ((256 : ℕ) : K) := by
  simp only [local_matrix_subgroup, Nat.cast_ofNat]

theorem correction_polynomial_expansion : (scaled_corrections_mem_valuation_subring : MvPolynomial (Fin 2) K) =
    compare_compatible_matrix_images 4 2 ((1 : ℕ) : K) + compare_compatible_matrix_images 3 3 (-((2 : ℕ) : K)) + compare_compatible_matrix_images 2 4 ((1 : ℕ) : K) := by
  simp only [scaled_corrections_mem_valuation_subring, Nat.cast_ofNat, Nat.cast_one]

theorem legendre_coeff_sum_bound (v : AbsoluteValue K ℝ) (j : Fin 2) :
    ∑ s ∈ (pp (K := K) j).support, v ((pp j).coeff s) ≤ 6912 := by
  fin_cases j
  · show ∑ s ∈ (local_matrix_subgroup : MvPolynomial (Fin 2) K).support, v (local_matrix_subgroup.coeff s) ≤ 6912
    rw [local_polynomial_expansion]
    have := sum_abs_coeff_add_le v (sum_abs_coeff_add_le v (sum_abs_coeff_add_le v (sum_abs_coeff_add_le v (sum_abs_coeff_add_le v (sum_abs_coeff_add_le v
      (valuation_coeff_le_of_mem_support v 6 0 256) (valuation_coeff_le_index v 5 1 768)) (valuation_coeff_le_of_mem_support v 4 2 1536))
      (valuation_coeff_le_index v 3 3 1792)) (valuation_coeff_le_of_mem_support v 2 4 1536)) (valuation_coeff_le_index v 1 5 768))
      (valuation_coeff_le_of_mem_support v 0 6 256)
    refine this.trans (le_of_eq ?_)
    norm_num
  · show ∑ s ∈ (scaled_corrections_mem_valuation_subring : MvPolynomial (Fin 2) K).support, v (scaled_corrections_mem_valuation_subring.coeff s) ≤ 6912
    rw [correction_polynomial_expansion]
    have := sum_abs_coeff_add_le v (sum_abs_coeff_add_le v (valuation_coeff_le_of_mem_support v 4 2 1) (valuation_coeff_le_index v 3 3 2))
      (valuation_coeff_le_of_mem_support v 2 4 1)
    refine this.trans ?_
    norm_num

theorem local_special_dimension_add {v : AbsoluteValue K ℝ} (wed_100 : IsNonarchimedean v) {p q : MvPolynomial (Fin 2) K}
    (hp : ∀ s, v (p.coeff s) ≤ 1) (hq : ∀ s, v (q.coeff s) ≤ 1) :
    ∀ s, v ((p + q).coeff s) ≤ 1 :=
  fun s => by rw [MvPolynomial.coeff_add]; exact (wed_100 _ _).trans (max_le (hp s) (hq s))

theorem valuation_coeff_le_one_1 {v : AbsoluteValue K ℝ} (wed_100 : IsNonarchimedean v) (a b n : ℕ) :
    ∀ s, v ((compare_compatible_matrix_images a b (n : K)).coeff s) ≤ 1 :=
  fun s => (coeff_valuation_le v a b _ s).trans (wed_100.apply_natCast_le_one (by simp) (by simp))

theorem valuation_coeff_le_one {v : AbsoluteValue K ℝ} (wed_100 : IsNonarchimedean v) (a b n : ℕ) :
    ∀ s, v ((compare_compatible_matrix_images a b (-(n : K))).coeff s) ≤ 1 :=
  fun s => (coeff_valuation_le v a b _ s).trans (by rw [map_neg_eq_map]; exact wed_100.apply_natCast_le_one (by simp) (by simp))

theorem nonarchimedean_legendre_coeff_bound {v : AbsoluteValue K ℝ} (wed_100 : IsNonarchimedean v) (j : Fin 2) :
    ∀ s, v ((pp (K := K) j).coeff s) ≤ 1 := by
  fin_cases j
  · show ∀ s, v ((local_matrix_subgroup : MvPolynomial (Fin 2) K).coeff s) ≤ 1
    rw [local_polynomial_expansion]
    exact local_special_dimension_add wed_100 (local_special_dimension_add wed_100 (local_special_dimension_add wed_100 (local_special_dimension_add wed_100 (local_special_dimension_add wed_100 (local_special_dimension_add wed_100
      (valuation_coeff_le_one_1 wed_100 6 0 256) (valuation_coeff_le_one wed_100 5 1 768)) (valuation_coeff_le_one_1 wed_100 4 2 1536))
      (valuation_coeff_le_one wed_100 3 3 1792)) (valuation_coeff_le_one_1 wed_100 2 4 1536)) (valuation_coeff_le_one wed_100 1 5 768)) (valuation_coeff_le_one_1 wed_100 0 6 256)
  · show ∀ s, v ((scaled_corrections_mem_valuation_subring : MvPolynomial (Fin 2) K).coeff s) ≤ 1
    rw [correction_polynomial_expansion]
    exact local_special_dimension_add wed_100 (local_special_dimension_add wed_100 (valuation_coeff_le_one_1 wed_100 4 2 1) (valuation_coeff_le_one wed_100 3 3 2)) (valuation_coeff_le_one_1 wed_100 2 4 1)

theorem combine_iterate_bounds (L : Type*) [Field L] [NumberField L] :
    mulHeightBound (pp (K := L)) ≤ 6912 ^ totalWeight L := by
  rw [mulHeightBound_eq]
  have hn : ∏ᶠ v : nonarchAbsVal (K := L),
      ⨆ j, max (⨆ s : (pp (K := L) j).support, v.val ((pp j).coeff s)) 1 = 1 := by
    refine (finprod_congr (g := fun _ => (1 : ℝ)) fun v => ?_).trans finprod_one
    have wed_100 := isNonarchimedean _ v.prop
    exact le_antisymm (ciSup_le fun j => max_le (Real.iSup_le (fun s => nonarchimedean_legendre_coeff_bound wed_100 j s) zero_le_one)
      le_rfl) (Finite.le_ciSup_of_le 0 (le_max_right _ _))
  rw [hn, mul_one]
  calc (archAbsVal.map fun v ↦ ⨆ j, (AddMonoidAlgebra.coeff (pp (K := L) j)).sum
        (fun _ c ↦ v c)).prod
      ≤ (archAbsVal.map fun _ ↦ (6912 : ℝ)).prod :=
        Multiset.prod_map_le_prod_map₀ _ _
          (fun v _ => Real.iSup_nonneg fun j => by
            rw [witt_matrix_residue_comparison]; exact Finset.sum_nonneg fun _ _ => v.nonneg _)
          (fun v _ => ciSup_le fun j => by rw [witt_matrix_residue_comparison]; exact legendre_coeff_sum_bound v j)
    _ = 6912 ^ totalWeight L := by simp [totalWeight]

theorem eval_legendre_pair (g : K) :
    (fun j => eval ![g, 1] (pp j)) = ![256 * (g ^ 2 - g + 1) ^ 3, g ^ 2 * (g - 1) ^ 2] := by
  funext j
  fin_cases j
  · simp [pp, local_matrix_subgroup, coordinate_image_eq_eval_monomial]; ring
  · simp [pp, scaled_corrections_mem_valuation_subring, coordinate_image_eq_eval_monomial]; ring

theorem log_height_legendre_j_le (L : Type*) [Field L] [NumberField L] (g : L) :
    logHeight₁ (256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)) ≤
      (Module.finrank ℚ L : ℝ) * Real.log 6912 + 6 * logHeight₁ g := by
  have h := logHeight_eval_le (legendre_polynomial_condition (K := L)) ![g, 1]
  rw [eval_legendre_pair, ← logHeight₁_div_eq_logHeight, ← logHeight₁_eq_logHeight] at h
  have hm : max (mulHeightBound (pp (K := L))) 1 ≤ 6912 ^ totalWeight L :=
    max_le (combine_iterate_bounds L) (one_le_pow₀ (by norm_num))
  have hb : Real.log (max (mulHeightBound (pp (K := L))) 1) ≤
      (Module.finrank ℚ L : ℝ) * Real.log 6912 := by
    calc Real.log (max (mulHeightBound (pp (K := L))) 1) ≤ Real.log (6912 ^ totalWeight L) :=
          Real.log_le_log (by positivity) hm
      _ = _ := by rw [Real.log_pow, NumberField.totalWeight_eq_finrank]
  push_cast at h
  linarith

theorem affine_height_legendre_j_le (L : Type) [Field L] [NumberField L] (g : L) :
    affineHeight_1 (256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)) ≤ 6 * affineHeight_1 g + Real.log 6912 := by
  have h := log_height_legendre_j_le L g
  rw [dedekind_height_condition_holds_2 L, dedekind_height_condition_holds_2 L] at h
  have hd : (0 : ℝ) < Module.finrank ℚ L := by
    have := Module.finrank_pos (R := ℚ) (M := L); exact_mod_cast this
  refine le_of_mul_le_mul_left ?_ hd
  linarith

end

end residue_matrix_condition_6.G.NumberFieldAbsoluteValue_7


namespace residue_matrix_condition_6.G

open NumberField IntermediateField

theorem automorphic_forms_property : automorphic_forms_1 := by
  intro F _ _ t exc_101 mem_base_of_mem_dvr_localizations
  by_cases hi : IsIntegral ℚ t
  · have : FiniteDimensional ℚ ℚ⟮t⟯ := adjoin.finiteDimensional hi
    have : NumberField ℚ⟮t⟯ := {}
    have hg : algebraMap ℚ⟮t⟯ F (AdjoinSimple.gen ℚ t) = t := AdjoinSimple.algebraMap_gen ℚ t
    have key := NumberFieldAbsoluteValue_7.affine_height_legendre_j_le ℚ⟮t⟯ (AdjoinSimple.gen ℚ t)
    have e1 := number_field_local_condition_holds_1 ℚ⟮t⟯ F (algebraMap ℚ⟮t⟯ F)
      (256 * (AdjoinSimple.gen ℚ t ^ 2 - AdjoinSimple.gen ℚ t + 1) ^ 3 /
        (AdjoinSimple.gen ℚ t ^ 2 * (AdjoinSimple.gen ℚ t - 1) ^ 2))
    have e2 := number_field_local_condition_holds_1 ℚ⟮t⟯ F (algebraMap ℚ⟮t⟯ F) (AdjoinSimple.gen ℚ t)
    simp only [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, hg] at e1 e2
    rw [e1, e2]
    exact key
  · have h0 : affineHeight_1 t = 0 := by
      show absLogHeight₁ t = 0
      unfold absLogHeight₁ absMulHeight₁
      rw [dif_neg hi, Real.log_one]
    rw [h0, mul_zero, zero_add]
    set j := 256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2) with h_loc_22285
    by_cases hj : IsIntegral ℚ j
    · exfalso
      apply hi
      have : FiniteDimensional ℚ ℚ⟮j⟯ := adjoin.finiteDimensional hj
      have : Algebra.IsAlgebraic ℚ ℚ⟮j⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮j⟯
      have hden : t ^ 2 * (t - 1) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ exc_101) (pow_ne_zero _ (sub_ne_zero.mpr mem_base_of_mem_dvr_localizations))
      have hrel : j * (t ^ 2 * (t - 1) ^ 2) = 256 * (t ^ 2 - t + 1) ^ 3 := by
        rw [h_loc_22285]; exact div_mul_cancel₀ _ hden
      have halg : IsAlgebraic ℚ⟮j⟯ t := by
        refine ⟨Polynomial.C 256 * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
          Polynomial.C (AdjoinSimple.gen ℚ j) * (Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2), ?_, ?_⟩
        · intro h
          have h' := congrArg (Polynomial.eval 0) h
          norm_num at h'
        · simp only [map_sub, map_mul, map_pow, map_add, map_one, Polynomial.aeval_C,
            Polynomial.aeval_X, AdjoinSimple.algebraMap_gen, map_ofNat]
          linear_combination -hrel
      exact (halg.restrictScalars ℚ).isIntegral
    · show absLogHeight₁ j ≤ Real.log 6912
      unfold absLogHeight₁ absMulHeight₁
      rw [dif_neg hj, Real.log_one]
      exact Real.log_nonneg (by norm_num)

end residue_matrix_condition_6.G
