import Mathlib
import P.WittCoordinateLift_M28223
import P.ExistsQuarticDuplicationMatrix_M72940
import P.AnalyticImpliesFiniteCondition_M55562
import P.DetDenNeZero_M11879
import P.IntermediateFieldPolynomialResult_M09605
import P.VanishingOfManyCurvePoints_M04592
import P.AlgebraicRelationCondition_M09192
import P.LogHeightIntLeOfAbsLe_M37046
import P.ValuationEqOneOfSumZero_M69847
import P.HomogeneousGradientEstimate_M67909
import P.ExistsQuarticDuplicationMatrix_M34172

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

open IntermediateField Polynomial Height

noncomputable section

theorem log_height_le_sum_coordinate_heights_2 {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*}
    [Fintype ι] (r : ι → K) : logHeight r ≤ ∑ i, logHeight₁ (r i) := by
  classical
  let e := Fintype.equivFin ι
  have h1 := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.log_height_le_sum_1 (r ∘ e.symm)
  rw [logHeight_comp_equiv] at h1
  have h2 : ∑ i : Fin (Fintype.card ι), logHeight₁ ((r ∘ e.symm) i) = ∑ i, logHeight₁ (r i) :=
    Equiv.sum_comp e.symm (fun i => logHeight₁ (r i))
  linarith

theorem log_height_powers_le {K : Type*} [Field K] [AdmissibleAbsValues K] (δ : ℕ) (φ : K) :
    logHeight (fun j : Fin (δ + 1) => φ ^ (j : ℕ)) ≤ δ * logHeight₁ φ := by
  classical
  let x : Fin δ → Fin 2 → K := fun _ => ![φ, 1]
  have hx : ∀ a, x a ≠ 0 := fun a h0 =>
    (one_ne_zero : (1 : K) ≠ 0) (by simpa [x] using congrFun h0 1)
  let f : Fin (δ + 1) → (Fin δ → Fin 2) := fun j a => if (a : ℕ) < j then 0 else 1
  have hT : (fun I : Fin δ → Fin 2 ↦ ∏ a, x a (I a)) ∘ f =
      fun j : Fin (δ + 1) => φ ^ (j : ℕ) := by
    ext j
    have hj := j.isLt
    have e1 : ∀ a : Fin δ, x a (f j a) = if (a : ℕ) < j then φ else 1 := by
      intro a
      simp only [x, f]
      split_ifs <;> rfl
    simp only [Function.comp_apply, e1]
    rw [Fin.prod_univ_eq_prod_range (fun a => if a < (j : ℕ) then φ else 1) δ, Finset.prod_ite,
      Finset.prod_const, Finset.prod_const_one, mul_one]
    have hf : (Finset.range δ).filter (fun a => a < (j : ℕ)) = Finset.range j := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range]
  have h1 := logHeight_comp_le f (fun I : Fin δ → Fin 2 ↦ ∏ a, x a (I a))
  rw [hT, logHeight_fun_prod_eq hx] at h1
  simpa [x, logHeight₁_eq_logHeight] using h1

theorem height_bound_of_polynomial_relation {K : Type*} [Field K] [AdmissibleAbsValues K] (d δ : ℕ)
    (hd : 1 ≤ d) (A : Fin (d + 1) × Fin (δ + 1) → K) (φ y : K)
    (hr : ∑ j : Fin (δ + 1), A (Fin.last d, j) * φ ^ (j : ℕ) ≠ 0)
    (h : ∑ i : Fin (d + 1), (∑ j : Fin (δ + 1), A (i, j) * φ ^ (j : ℕ)) * y ^ (i : ℕ) = 0) :
    logHeight₁ y ≤ (totalWeight K : ℝ) * Real.log d + (totalWeight K : ℝ) * Real.log (δ + 1) +
      ∑ weighted_polynomial_degree, logHeight₁ (A weighted_polynomial_degree) + δ * logHeight₁ φ := by
  let r : Fin (d + 1) → K := fun i => ∑ j : Fin (δ + 1), A (i, j) * φ ^ (j : ℕ)
  have h_le_3312 := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.root_height_le_of_polynomial_relation d hd r hr y h
  have h_loc_9470 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h1 : logHeight₁ y ≤ Real.log ((d : ℝ) ^ totalWeight K * mulHeight r) :=
    Real.log_le_log (mulHeight₁_pos _) h_le_3312
  rw [Real.log_mul (pow_ne_zero _ h_loc_9470) (mulHeight_ne_zero r), Real.log_pow,
    ← logHeight_eq_log_mulHeight] at h1
  have h2 : logHeight r ≤ totalWeight K * Real.log (Nat.card (Fin (δ + 1))) + logHeight A +
      logHeight (fun j : Fin (δ + 1) => φ ^ (j : ℕ)) :=
    logHeight_linearMap_apply_le A (fun j : Fin (δ + 1) => φ ^ (j : ℕ))
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h2
  have h3 := log_height_le_sum_coordinate_heights_2 A
  have h4 := log_height_powers_le δ φ
  linarith

end

end AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

namespace AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

open IntermediateField Polynomial Height

noncomputable section

theorem eval_eval_eq_map_eval_2 (φ y : ℂ) (G : Polynomial (Polynomial ℂ)) :
    Polynomial.evalEval φ y G = (G.map (Polynomial.evalRingHom φ)).eval y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.evalEval_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n a => simp [Polynomial.evalEval]

theorem elliptic_polynomial_descent : AnalyticFieldExtensions_1.EllipticFieldExtensions.polynomial_descent_property := by
  intro G δ halg exists_weighted_homogeneous_monic_relation
  classical
  refine ⟨Real.log ((G.natDegree : ℝ) + 1) + Real.log ((δ : ℝ) + 1) +
    ∑ i ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
      residue_matrix_condition_6.affineHeight_1 ((G.coeff i).coeff j), ?_⟩
  intro φ y hφ scaled_root_bound eva_108
  set f := G.map (Polynomial.evalRingHom φ) with hf
  have h_loc_16179 : ∀ i, f.coeff i = ∑ j ∈ Finset.range (δ + 1), (G.coeff i).coeff j * φ ^ j := by
    intro i
    rw [hf, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (exists_weighted_homogeneous_monic_relation i))]
  have hfy : f.eval y = 0 := by rw [← eval_eval_eq_map_eval_2]; exact scaled_root_bound
  have h_loc_13924 : f.natDegree ≤ G.natDegree := Polynomial.natDegree_map_le
  have hd : 1 ≤ f.natDegree := by
    by_contra h0
    have h_loc_19828 : f.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h_loc_19828
    rw [hC, Polynomial.eval_C] at hfy
    apply eva_108
    rw [hC, hfy, map_zero]
  have h_loc_322 : ∀ L : IntermediateField ℚ ℂ, φ ∈ L →
      (∀ i, i ≤ G.natDegree → ∀ j, j ≤ δ → (G.coeff i).coeff j ∈ L) → ∀ n, f.coeff n ∈ L := by
    intro L h_loc_8339 h_mem_2490 n
    by_cases hn : n ≤ G.natDegree
    · rw [h_loc_16179]
      exact sum_mem fun j hj => mul_mem (h_mem_2490 n hn j (by
        have := Finset.mem_range.mp hj; omega)) (pow_mem h_loc_8339 _)
    · rw [hf, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact zero_mem _
  let T : Finset ℂ := insert φ ((Finset.range (G.natDegree + 1) ×ˢ Finset.range (δ + 1)).image
    (fun weighted_polynomial_degree : ℕ × ℕ => (G.coeff weighted_polynomial_degree.1).coeff weighted_polynomial_degree.2))
  have h_mem_1887 : ∀ z ∈ T, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hφ
    · obtain ⟨weighted_polynomial_degree, _, rfl⟩ := Finset.mem_image.mp hz
      exact halg _ _
  have h_loc_11827 : ∀ L : IntermediateField ℚ ℂ, (∀ z ∈ T, z ∈ L) →
      ∀ i, i ≤ G.natDegree → ∀ j, j ≤ δ → (G.coeff i).coeff j ∈ L := by
    intro L hL i hi j hj
    have hij : ((i, j) : ℕ × ℕ) ∈ Finset.range (G.natDegree + 1) ×ˢ Finset.range (δ + 1) :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    exact hL _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun weighted_polynomial_degree : ℕ × ℕ => (G.coeff weighted_polynomial_degree.1).coeff weighted_polynomial_degree.2) hij))
  obtain ⟨fixed_subfield, hF0, hm0⟩ := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.exists_finite_extension_containing T h_mem_1887
  have h_loc_18858 : IsAlgebraic ℚ y := by
    have : Algebra.IsAlgebraic ℚ fixed_subfield := Algebra.IsAlgebraic.of_finite ℚ fixed_subfield
    have hlift : f ∈ Polynomial.lifts (algebraMap fixed_subfield ℂ) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨f.coeff n, h_loc_322 fixed_subfield (hm0 φ (Finset.mem_insert_self _ _)) (h_loc_11827 fixed_subfield hm0) n⟩, rfl⟩
    obtain ⟨g, hg⟩ := (Polynomial.mem_lifts f).mp hlift
    have hg0 : g ≠ 0 := by
      rintro rfl
      apply eva_108
      rw [← hg, Polynomial.map_zero]
    have h_loc_1699 : IsAlgebraic fixed_subfield y :=
      ⟨g, hg0, by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hg, hfy]⟩
    exact IsAlgebraic.restrictScalars ℚ h_loc_1699
  obtain ⟨F, hF, hm⟩ := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.exists_finite_extension_containing (insert y T) (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h_loc_18858
    · exact h_mem_1887 z hz)
  have : NumberField F := {}
  have h_le_4108 : ∀ z ∈ T, z ∈ F := fun z hz => hm z (Finset.mem_insert_of_mem hz)
  have constantH_1 := h_loc_11827 F h_le_4108
  set d := f.natDegree with h_diff_20
  have hA1 : ∀ i : Fin (d + 1), (i : ℕ) ≤ G.natDegree := fun i => by
    have := i.isLt
    omega
  have hA2 : ∀ j : Fin (δ + 1), (j : ℕ) ≤ δ := fun j => Nat.lt_succ_iff.mp j.isLt
  let A : Fin (d + 1) × Fin (δ + 1) → F := fun weighted_polynomial_degree =>
    ⟨(G.coeff weighted_polynomial_degree.1).coeff weighted_polynomial_degree.2, constantH_1 _ (hA1 weighted_polynomial_degree.1) _ (hA2 weighted_polynomial_degree.2)⟩
  let φ' : F := ⟨φ, h_le_4108 φ (Finset.mem_insert_self _ _)⟩
  let y' : F := ⟨y, hm y (Finset.mem_insert_self _ _)⟩
  have height_bihomogeneous_le : ∀ i : Fin (d + 1),
      algebraMap F ℂ (∑ j : Fin (δ + 1), A (i, j) * φ' ^ (j : ℕ)) = f.coeff i := by
    intro i
    rw [map_sum, h_loc_16179, ← Fin.sum_univ_eq_sum_range (fun j => (G.coeff i).coeff j * φ ^ j)]
    simp only [map_mul, map_pow]
    rfl
  have hr : ∑ j : Fin (δ + 1), A (Fin.last d, j) * φ' ^ (j : ℕ) ≠ 0 := by
    intro h0
    have h1 := height_bihomogeneous_le (Fin.last d)
    rw [h0, map_zero, Fin.val_last] at h1
    exact eva_108 (Polynomial.leadingCoeff_eq_zero.mp h1.symm)
  have hsum : ∑ i : Fin (d + 1), (∑ j : Fin (δ + 1), A (i, j) * φ' ^ (j : ℕ)) * y' ^ (i : ℕ) = 0 := by
    apply (algebraMap F ℂ).injective
    rw [map_sum, map_zero]
    simp only [map_mul, map_pow, height_bihomogeneous_le]
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hfy
    exact hfy
  have hL := height_bound_of_polynomial_relation d δ hd A φ' y' hr hsum
  rw [AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.total_weight_eq_finrank F] at hL
  have hn := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.real_cast_finrank_rat_pos_1 F
  set n : ℝ := (Module.finrank ℚ F : ℝ) with h_arg_14238
  have hy : residue_matrix_condition_6.affineHeight_1 y = logHeight₁ y' / n := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_le_of_signed_selection F y'
  have h_ne_zero_445 : residue_matrix_condition_6.affineHeight_1 φ = logHeight₁ φ' / n := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_le_of_signed_selection F φ'
  have h_loc_8034 : ∀ weighted_polynomial_degree, residue_matrix_condition_6.affineHeight_1 ((G.coeff weighted_polynomial_degree.1).coeff weighted_polynomial_degree.2) = logHeight₁ (A weighted_polynomial_degree) / n :=
    fun weighted_polynomial_degree => AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_le_of_signed_selection F (A weighted_polynomial_degree)
  have key : residue_matrix_condition_6.affineHeight_1 y ≤ Real.log d + Real.log (δ + 1) +
      ∑ weighted_polynomial_degree : Fin (d + 1) × Fin (δ + 1), residue_matrix_condition_6.affineHeight_1 ((G.coeff weighted_polynomial_degree.1).coeff weighted_polynomial_degree.2) + δ * residue_matrix_condition_6.affineHeight_1 φ := by
    rw [hy, h_ne_zero_445, Finset.sum_congr rfl (fun weighted_polynomial_degree _ => h_loc_8034 weighted_polynomial_degree), ← Finset.sum_div]
    have e1 := div_le_div_of_nonneg_right hL hn.le
    have e2 : (n * Real.log d + n * Real.log (δ + 1) + ∑ weighted_polynomial_degree, logHeight₁ (A weighted_polynomial_degree) +
        δ * logHeight₁ φ') / n = Real.log d + Real.log (δ + 1) + (∑ weighted_polynomial_degree, logHeight₁ (A weighted_polynomial_degree)) / n +
        δ * (logHeight₁ φ' / n) := by
      rw [add_div, add_div, add_div, mul_div_cancel_left₀ _ hn.ne',
        mul_div_cancel_left₀ _ hn.ne', mul_div_assoc]
    linarith
  have h_le_6383 : Real.log d ≤ Real.log ((G.natDegree : ℝ) + 1) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < d))
    have : (d : ℝ) ≤ G.natDegree := by exact_mod_cast h_loc_13924
    linarith
  have h_loc_8207 : ∑ weighted_polynomial_degree : Fin (d + 1) × Fin (δ + 1), residue_matrix_condition_6.affineHeight_1 ((G.coeff weighted_polynomial_degree.1).coeff weighted_polynomial_degree.2) ≤
      ∑ i ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        residue_matrix_condition_6.affineHeight_1 ((G.coeff i).coeff j) := by
    have inner : ∀ i : ℕ, ∑ j : Fin (δ + 1), residue_matrix_condition_6.affineHeight_1 ((G.coeff i).coeff j) =
        ∑ j ∈ Finset.range (δ + 1), residue_matrix_condition_6.affineHeight_1 ((G.coeff i).coeff j) :=
      fun i => Fin.sum_univ_eq_sum_range (fun j => residue_matrix_condition_6.affineHeight_1 ((G.coeff i).coeff j)) (δ + 1)
    rw [Fintype.sum_prod_type]
    dsimp only
    simp only [inner]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => ∑ j ∈ Finset.range (δ + 1), residue_matrix_condition_6.affineHeight_1 ((G.coeff i).coeff j)) (d + 1)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i _ _
      exact Finset.sum_nonneg fun j _ => AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_nonneg_2 _ (halg _ _)
  linarith

end

end AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

namespace AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

open AnalyticFieldExtensions_1

noncomputable section

theorem algebraic_number_map_is_algebraic (z : EllipticFunctionArithmetic.Alg_100) : IsAlgebraic ℚ (algebraMap EllipticFunctionArithmetic.Alg_100 ℂ z) :=
  mem_algebraicClosure_iff.1 z.2

theorem mem_complex_zero_locus {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ complex_zero_locus p) :
    P ∈ complex_ideal_zero_locus p := by
  obtain ⟨Q, hQ, -, rfl⟩ := hP
  intro F hF
  have h1 : MvPolynomial.aeval (fun v => algebraMap EllipticFunctionArithmetic.Alg_100 ℂ (Q v)) F =
      algebraMap EllipticFunctionArithmetic.Alg_100 ℂ (MvPolynomial.eval Q F) := by
    rw [MvPolynomial.aeval_def]
    show _ = algebraMap EllipticFunctionArithmetic.Alg_100 ℂ (MvPolynomial.eval₂ (RingHom.id _) Q F)
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  rw [h1, hQ F hF, map_zero]

theorem algebraic_coordinate_of_ideal_relation {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ complex_zero_locus p)
    (w : Fin n ⊕ Fin k) : IsAlgebraic ℚ (P w) := by
  obtain ⟨Q, -, -, rfl⟩ := hP
  exact algebraic_number_map_is_algebraic (Q w)

theorem aeval_var_not_mem_of_nonzero {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) (hp : p.IsPrime) (v : Fin n ⊕ Fin k)
    (wed_100 : v ∈ ideal_variable_locus p) (w : Polynomial EllipticFunctionArithmetic.Alg_100) (hw : w ≠ 0) :
    Polynomial.aeval (MvPolynomial.X v : polynomial_family_type_3 n k) w ∉ p := by
  have hv' : ∀ a : EllipticFunctionArithmetic.Alg_100, (MvPolynomial.X v - MvPolynomial.C a : polynomial_family_type_3 n k) ∉ p := wed_100
  intro h_loc_20749
  rw [(IsAlgClosed.splits w).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map] at h_loc_20749
  rcases hp.mem_or_mem h_loc_20749 with h | h
  · apply hp.ne_top
    refine p.eq_top_of_isUnit_mem h ?_
    rw [Polynomial.aeval_C]
    exact (isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hw)).map _
  · obtain ⟨q, hq, h_loc_1783⟩ := (hp.multiset_prod_mem_iff_exists_mem _).1 h
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
    exact hv' r (by simpa using h_loc_1783)

def transform_nested_polynomial_1 (wei_121 : Polynomial EllipticFunctionArithmetic.Alg_100) (period_function_space : Polynomial (Polynomial EllipticFunctionArithmetic.Alg_100)) :
    Polynomial (Polynomial EllipticFunctionArithmetic.Alg_100) :=
  Polynomial.C wei_121 - Polynomial.X * period_function_space

theorem exists_coordinate_exceptional_set (h_le_3236 : differential_continuity_condition_35) (h_loc_17884 : witt_lift_matrix_condition) (h5 : polynomial_descent_property) {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) (hp : is_curve_prime_avoiding_right_variables p)
    (v : Fin n ⊕ Fin k) (wed_100 : v ∈ ideal_variable_locus p) (w : Fin n ⊕ Fin k) :
    ∃ (δ : ℕ) (C : ℝ) (E : Set (Fin n ⊕ Fin k → ℂ)), E.Finite ∧
      ∀ P ∈ complex_zero_locus p, P ∉ E → residue_matrix_condition_6.affineHeight_1 (P w) ≤ δ * residue_matrix_condition_6.affineHeight_1 (P v) + C := by
  classical
  by_cases hw : (MvPolynomial.X w : polynomial_family_type_3 n k) ∈ p
  · refine ⟨0, residue_matrix_condition_6.affineHeight_1 (0 : ℂ), ∅, Set.finite_empty, fun P hP _ => ?_⟩
    have h0 : P w = 0 := by
      have := mem_complex_zero_locus p P hP _ hw
      simpa using this
    rw [h0]
    simp
  · obtain ⟨wei_121, period_function_space, hw0, hG⟩ := h_le_3236 n k p hp v wed_100 (MvPolynomial.X w) hw
    let H : Polynomial (Polynomial ℂ) :=
      (transform_nested_polynomial_1 wei_121 period_function_space).map (Polynomial.mapRingHom (algebraMap EllipticFunctionArithmetic.Alg_100 ℂ))
    let δ := H.support.sup fun i => (H.coeff i).natDegree
    have halg : ∀ i j : ℕ, IsAlgebraic ℚ ((H.coeff i).coeff j) := by
      intro i j
      simp only [H, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
      exact algebraic_number_map_is_algebraic _
    have exists_weighted_homogeneous_monic_relation : ∀ i : ℕ, (H.coeff i).natDegree ≤ δ := by
      intro i
      by_cases hi : i ∈ H.support
      · exact Finset.le_sup (f := fun i => (H.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp
    obtain ⟨C, hC⟩ := h5 H δ halg exists_weighted_homogeneous_monic_relation
    have hF := aeval_var_not_mem_of_nonzero p hp.1 v wed_100 wei_121 hw0
    refine ⟨δ, C, {P | P ∈ complex_ideal_zero_locus p ∧ MvPolynomial.aeval P
      (Polynomial.aeval (MvPolynomial.X v : polynomial_family_type_3 n k) wei_121) = 0}, (h_loc_17884 n k p hp _ hF).1, ?_⟩
    intro P hP h_ne_zero_828
    have hPG := mem_complex_zero_locus p P hP
    have hwv : Polynomial.aeval (P v) wei_121 ≠ 0 := by
      intro h0
      apply h_ne_zero_828
      refine ⟨hPG, ?_⟩
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
      exact h0
    have hrel := hPG _ hG
    rw [AnalyticFieldExtensions_1.EllipticFieldExtensions.PolynomialIntegration.aeval_polynomial_variable, MvPolynomial.aeval_X] at hrel
    have scaled_root_bound : Polynomial.evalEval (P v) (P w) H = 0 := by
      simp only [H]
      rw [AnalyticFieldExtensions_1.EllipticFieldExtensions.PolynomialIntegration.eval_map_coefficients]
      simp only [transform_nested_polynomial_1, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom]
      rw [← Polynomial.aeval_def]
      exact hrel
    have eva_108 : H.map (Polynomial.evalRingHom (P v)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff 0) h0
      simp only [H, transform_nested_polynomial_1, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coe_mapRingHom,
        Polynomial.coe_evalRingHom, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.eval_map] at h1
      apply hwv
      rw [Polynomial.aeval_def]
      exact h1
    exact hC (P v) (P w) (algebraic_coordinate_of_ideal_relation p P hP v) scaled_root_bound eva_108

theorem valuation_absolute_value_bound_1 (h_le_3236 : differential_continuity_condition_35) (h_loc_17884 : witt_lift_matrix_condition) (h5 : polynomial_descent_property) : AnalyticFieldExtensions_1.EllipticFieldExtensions.valuation_absolute_value_bound_2 := by
  intro n k p hp v wed_100
  classical
  choose δ C E hE hb using fun w => exists_coordinate_exceptional_set h_le_3236 h_loc_17884 h5 p hp v wed_100 w
  have hS : 0 ≤ ∑ w, ((δ w : ℝ) + |C w|) :=
    Finset.sum_nonneg fun w _ => add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  refine ⟨∑ w, ((δ w : ℝ) + |C w|) + 1, ⋃ w, E w, by linarith, Set.finite_iUnion hE, ?_⟩
  intro P hP h_ne_zero_828 w
  have h_loc_2631 : P ∉ E w := fun h => h_ne_zero_828 (Set.mem_iUnion.mpr ⟨w, h⟩)
  have h1 := hb w P hP h_loc_2631
  have h0 : 0 ≤ residue_matrix_condition_6.affineHeight_1 (P v) := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_nonneg_2 _ (algebraic_coordinate_of_ideal_relation p P hP v)
  have hle : (δ w : ℝ) + |C w| ≤ ∑ w, ((δ w : ℝ) + |C w|) :=
    Finset.single_le_sum (f := fun w => (δ w : ℝ) + |C w|)
      (fun w _ => add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (Finset.mem_univ w)
  have h_loc_13343 := le_abs_self (C w)
  have e1 := mul_nonneg (sub_nonneg.mpr hle) (by linarith : (0 : ℝ) ≤ residue_matrix_condition_6.affineHeight_1 (P v) + 1)
  have e2 := mul_nonneg (abs_nonneg (C w)) h0
  have spe_100 : (0 : ℝ) ≤ δ w := Nat.cast_nonneg _
  nlinarith

end

end AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

namespace AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

theorem valuation_absolute_value_estimate_1 : AnalyticFieldExtensions_1.EllipticFieldExtensions.valuation_absolute_value_bound_2 := valuation_absolute_value_bound_1 AnalyticFieldExtensions_1.EllipticFieldExtensions.PolynomialIntegration.elliptic_differential_continuity AnalyticFieldExtensions_1.EllipticFieldExtensions.PolynomialIntegration.elliptic_valuation_matrix_condition elliptic_polynomial_descent

end AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

namespace AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

open Polynomial

noncomputable section

theorem is_algebraic_of_mem_2 (z : ℂ) : IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.symm

theorem affine_height_one : residue_matrix_condition_6.affineHeight_1 (1 : ℂ) = 0 := by
  have h := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_zpow (1 : ℂ) 0 isAlgebraic_one
  simpa using h

theorem weighted_eval_height_le (u : ℂ) (j : ℕ) (hu : IsAlgebraic ℚ u) : residue_matrix_condition_6.affineHeight_1 (u ^ j) ≤ j * residue_matrix_condition_6.affineHeight_1 u := by
  have h := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_zpow u (j : ℤ) hu
  rw [zpow_natCast] at h
  rw [h]
  simp

theorem affine_height_multiset_prod_le (s : Multiset ℂ) (hs : ∀ z ∈ s, IsAlgebraic ℚ z) :
    residue_matrix_condition_6.affineHeight_1 s.prod ≤ (s.map residue_matrix_condition_6.affineHeight_1).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [affine_height_one]
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ z ∈ s, IsAlgebraic ℚ z := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    have hp : IsAlgebraic ℚ s.prod := by
      rw [is_algebraic_of_mem_2]
      exact multiset_prod_mem s fun z hz => (is_algebraic_of_mem_2 z).1 (hs' z hz)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_outer_product_le a s.prod ha hp
    linarith [ih hs']

theorem affine_height_nat_cast_le (a : ℕ) : residue_matrix_condition_6.affineHeight_1 (a : ℂ) ≤ (a : ℝ) + 1 := by
  have h1 := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_rat_cast_1 (a : ℚ)
  have h2 := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.log_height_int_le_of_abs_le (a : ℤ) (a + 1) (by simp) (by omega)
  have e1 : (((a : ℚ)) : ℂ) = (a : ℂ) := Rat.cast_natCast a
  have e2 : ((a : ℤ) : ℚ) = (a : ℚ) := Int.cast_natCast a
  rw [e1] at h1
  rw [e2] at h2
  rw [h1]
  have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ))
  push_cast at h2 h3
  linarith

theorem nat_degree_det_le_card_mul {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (D : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ m * D := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin m, D := Finset.sum_le_sum fun i _ => h _ _
    _ = m * D := by simp

theorem nat_degree_resultant_le_1 (f g : Polynomial (Polynomial ℂ)) (D : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (Polynomial.resultant f g).natDegree ≤ (f.natDegree + g.natDegree) * D := by
  unfold Polynomial.resultant
  apply nat_degree_det_le_card_mul
  intro i j
  simp only [Polynomial.sylvester, Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  | right j₁ =>
    simp only [Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp

theorem eval_resultant_eq_prod_roots (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (a : ℂ) :
    (Polynomial.resultant Φ G).eval a =
      ((Φ.map (evalRingHom a)).roots.map fun y => evalEval a y G).prod := by
  have hm : (Φ.map (evalRingHom a)).natDegree = Φ.natDegree := hΦ.natDegree_map _
  have h1 : (evalRingHom a) (Polynomial.resultant Φ G Φ.natDegree G.natDegree) =
      Polynomial.resultant (Φ.map (evalRingHom a)) (G.map (evalRingHom a)) Φ.natDegree
        G.natDegree := (Polynomial.resultant_map_map Φ G Φ.natDegree G.natDegree _).symm
  rw [← coe_evalRingHom, h1]
  conv_lhs => rw [← hm]
  rw [Polynomial.resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    (hΦ.map _).leadingCoeff, one_pow, one_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro y _
  exact (eval_eval_eq_map_eval_2 a y G).symm

theorem mem_roots_specialize_iff (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (a y : ℂ) :
    y ∈ (Φ.map (evalRingHom a)).roots ↔ evalEval a y Φ = 0 := by
  rw [Polynomial.mem_roots (hΦ.map _).ne_zero, Polynomial.IsRoot.def, eval_eval_eq_map_eval_2]

theorem resultant_vanishes_at_common_root (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (x y : ℂ)
    (h1 : evalEval x y Φ = 0) (h2 : evalEval x y G = 0) :
    (Polynomial.resultant Φ G).eval x = 0 := by
  rw [eval_resultant_eq_prod_roots Φ G hΦ]
  apply Multiset.prod_eq_zero
  exact Multiset.mem_map.mpr ⟨y, (mem_roots_specialize_iff Φ hΦ x y).mpr h1, h2⟩

theorem exists_common_root_of_resultant_zero (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (h0 : Polynomial.resultant Φ G = 0) (a : ℂ) :
    ∃ y : ℂ, evalEval a y Φ = 0 ∧ evalEval a y G = 0 := by
  have h := eval_resultant_eq_prod_roots Φ G hΦ a
  rw [h0, eval_zero] at h
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h.symm)
  exact ⟨y, (mem_roots_specialize_iff Φ hΦ a y).mp hy, hy0⟩

theorem resultant_diagonal_ne_zero (N : ℕ) (hN : 2 ≤ N) (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (hiff : ∀ x y : ℂ, evalEval x y Φ = 0 ↔ EllipticFunctionArithmetic.complex_polynomial_relation N x y) :
    Polynomial.resultant Φ (Polynomial.X - Polynomial.C Polynomial.X) ≠ 0 := by
  intro h0
  have szp_100 : ∀ a : ℂ, EllipticFunctionArithmetic.complex_polynomial_relation N a a := by
    intro a
    obtain ⟨y, h1, h2⟩ := exists_common_root_of_resultant_zero Φ _ hΦ h0 a
    have hy : y = a := by
      simp only [evalEval_sub, evalEval_X, evalEval_C, eval_X] at h2
      exact sub_eq_zero.mp h2
    rw [hy] at h1
    exact (hiff a a).mp h1
  have hfin := EllipticFunctionArithmetic.C.intermediate_field_polynomial_result N hN
  have : {x : ℂ | EllipticFunctionArithmetic.complex_polynomial_relation N x x} = Set.univ := Set.eq_univ_of_forall szp_100
  rw [this] at hfin
  exact Set.infinite_univ hfin

end

end AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

namespace AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

open Polynomial

noncomputable section

theorem algebraic_double_evaluation (G : Polynomial (Polynomial ℂ)) (δ : ℕ)
    (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) (exists_weighted_homogeneous_monic_relation : ∀ i, (G.coeff i).natDegree ≤ δ)
    (a y : ℂ) (ha : IsAlgebraic ℚ a) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (evalEval a y G) ∧
    residue_matrix_condition_6.affineHeight_1 (evalEval a y G) ≤ Real.log ((G.natDegree : ℝ) + 1) +
      ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      (∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        residue_matrix_condition_6.affineHeight_1 ((G.coeff l).coeff j)) +
      ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) * (δ * residue_matrix_condition_6.affineHeight_1 a + G.natDegree * residue_matrix_condition_6.affineHeight_1 y) := by
  classical
  set n := G.natDegree with hn
  have h_loc_14668 : ∀ l j : ℕ, IsAlgebraic ℚ ((G.coeff l).coeff j * a ^ j * y ^ l) := fun l j =>
    (is_algebraic_of_mem_2 _).2 (mul_mem (mul_mem ((is_algebraic_of_mem_2 _).1 (halg l j)) (pow_mem ((is_algebraic_of_mem_2 _).1 ha) _))
      (pow_mem ((is_algebraic_of_mem_2 _).1 hy) _))
  have h_loc_22930 : ∀ l : ℕ, IsAlgebraic ℚ
      (∑ j ∈ Finset.range (δ + 1), (G.coeff l).coeff j * a ^ j * y ^ l) := fun l =>
    (is_algebraic_of_mem_2 _).2 (sum_mem fun j _ => (is_algebraic_of_mem_2 _).1 (h_loc_14668 l j))
  have heq : evalEval a y G = ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (δ + 1),
      (G.coeff l).coeff j * a ^ j * y ^ l := by
    rw [eval_eval_eq_map_eval_2, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range' (Nat.lt_succ_of_le (exists_weighted_homogeneous_monic_relation l)),
      Finset.sum_mul]
  have ha0 := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_nonneg_2 a ha
  have hy0 := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_nonneg_2 y hy
  refine ⟨heq ▸ (is_algebraic_of_mem_2 _).2 (sum_mem fun l _ => (is_algebraic_of_mem_2 _).1 (h_loc_22930 l)), ?_⟩
  rw [heq]
  have h1 := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_sum_le (Finset.range (n + 1)) _ (fun l _ => h_loc_22930 l)
  have h2 : ∀ l ∈ Finset.range (n + 1),
      residue_matrix_condition_6.affineHeight_1 (∑ j ∈ Finset.range (δ + 1), (G.coeff l).coeff j * a ^ j * y ^ l) ≤
        Real.log ((δ : ℝ) + 1) + ∑ j ∈ Finset.range (δ + 1),
          (residue_matrix_condition_6.affineHeight_1 ((G.coeff l).coeff j) + (δ * residue_matrix_condition_6.affineHeight_1 a + n * residue_matrix_condition_6.affineHeight_1 y)) := by
    intro l hl
    have h3 := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_sum_le (Finset.range (δ + 1)) _ (fun j _ => h_loc_14668 l j)
    rw [Finset.card_range] at h3
    push_cast at h3
    refine h3.trans (add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_))
    have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hj' : j ≤ δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e1 := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_outer_product_le ((G.coeff l).coeff j * a ^ j) (y ^ l)
      ((is_algebraic_of_mem_2 _).2 (mul_mem ((is_algebraic_of_mem_2 _).1 (halg l j)) (pow_mem ((is_algebraic_of_mem_2 _).1 ha) j)))
      ((is_algebraic_of_mem_2 _).2 (pow_mem ((is_algebraic_of_mem_2 _).1 hy) l))
    have e2 := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_outer_product_le ((G.coeff l).coeff j) (a ^ j) (halg l j)
      ((is_algebraic_of_mem_2 _).2 (pow_mem ((is_algebraic_of_mem_2 _).1 ha) j))
    have spe_100 := weighted_eval_height_le a j ha
    have finite_prime_condition_of_max_valuation_diff := weighted_eval_height_le y l hy
    have integral_polynomial_hypothesis_of_aux_conditions : (j : ℝ) * residue_matrix_condition_6.affineHeight_1 a ≤ δ * residue_matrix_condition_6.affineHeight_1 a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj') ha0
    have eval_zero_combination_eq_sq : (l : ℝ) * residue_matrix_condition_6.affineHeight_1 y ≤ n * residue_matrix_condition_6.affineHeight_1 y :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl') hy0
    linarith
  rw [Finset.card_range] at h1
  push_cast at h1
  have h4 := Finset.sum_le_sum h2
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  push_cast at h4
  nlinarith [h1, h4]

end

end AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

namespace AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

open Polynomial

noncomputable section

theorem algebraic_eval_eval_height_bound (G : Polynomial (Polynomial ℂ))
    (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a z : ℂ, IsAlgebraic ℚ a → IsAlgebraic ℚ z →
      IsAlgebraic ℚ (evalEval a z G) ∧ residue_matrix_condition_6.affineHeight_1 (evalEval a z G) ≤ K * (1 + residue_matrix_condition_6.affineHeight_1 a + residue_matrix_condition_6.affineHeight_1 z) := by
  classical
  obtain ⟨δ, exists_weighted_homogeneous_monic_relation⟩ : ∃ δ : ℕ, ∀ i, (G.coeff i).natDegree ≤ δ :=
    ⟨G.support.sup fun i => (G.coeff i).natDegree, fun i => by
      by_cases hi : i ∈ G.support
      · exact Finset.le_sup (f := fun i => (G.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp⟩
  have h_le_6462 : 0 ≤ ∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
      residue_matrix_condition_6.affineHeight_1 ((G.coeff l).coeff j) :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ =>
      AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_nonneg_2 _ (halg l j)
  have form_nonneg_of_mem : (0 : ℝ) ≤ G.natDegree := Nat.cast_nonneg _
  have prime_bound_le : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have level_ne_one : 0 ≤ Real.log ((G.natDegree : ℝ) + 1) := Real.log_nonneg (by linarith)
  have exc_100 : 0 ≤ Real.log ((δ : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hP : (0 : ℝ) ≤ ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) := by positivity
  have hX : 0 ≤ Real.log ((G.natDegree : ℝ) + 1) + ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      ∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        residue_matrix_condition_6.affineHeight_1 ((G.coeff l).coeff j) := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ (G.natDegree : ℝ) + 1) exc_100
    linarith
  refine ⟨Real.log ((G.natDegree : ℝ) + 1) + ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      (∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        residue_matrix_condition_6.affineHeight_1 ((G.coeff l).coeff j)) +
      ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) * ((δ : ℝ) + G.natDegree),
    add_nonneg hX (mul_nonneg hP (by linarith)), ?_⟩
  intro a z ha hz
  obtain ⟨h1, h2⟩ := algebraic_double_evaluation G δ halg exists_weighted_homogeneous_monic_relation a z ha hz
  refine ⟨h1, h2.trans ?_⟩
  have ha0 := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_nonneg_2 a ha
  have h_loc_8439 := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_nonneg_2 z hz
  have s1 := le_mul_of_one_le_right hX (by linarith : (1 : ℝ) ≤ 1 + residue_matrix_condition_6.affineHeight_1 a + residue_matrix_condition_6.affineHeight_1 z)
  have s2 : (δ : ℝ) * residue_matrix_condition_6.affineHeight_1 a + G.natDegree * residue_matrix_condition_6.affineHeight_1 z ≤
      ((δ : ℝ) + G.natDegree) * (1 + residue_matrix_condition_6.affineHeight_1 a + residue_matrix_condition_6.affineHeight_1 z) := by
    linarith [mul_nonneg prime_bound_le h_loc_8439, mul_nonneg form_nonneg_of_mem ha0]
  have mul_vec_eq_zero_of_det_ne_zero := mul_le_mul_of_nonneg_left s2 hP
  linarith [s1, mul_vec_eq_zero_of_det_ne_zero]

theorem common_zero_height_estimate (card_common_zeros_le_of_not_dvd : ℝ) (finite_group_eq : 0 < card_common_zeros_le_of_not_dvd)
    (hle_122 : ∀ (N : ℕ) (x y : ℂ), EllipticFunctionArithmetic.complex_polynomial_relation N x y → IsAlgebraic ℚ x →
      residue_matrix_condition_6.affineHeight_1 y ≤ card_common_zeros_le_of_not_dvd * (residue_matrix_condition_6.affineHeight_1 x + Real.log (N : ℝ) + 1))
    (G : Polynomial (Polynomial ℂ)) (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Φ : Polynomial (Polynomial ℂ)), 1 ≤ N → Φ.Monic →
      Φ.natDegree ≤ N ^ 4 → (∀ i : ℕ, (Φ.coeff i).natDegree ≤ N ^ 4) →
      (∀ x y : ℂ, evalEval x y Φ = 0 ↔ EllipticFunctionArithmetic.complex_polynomial_relation N x y) → Polynomial.resultant Φ G ≠ 0 →
      ∀ x y : ℂ, EllipticFunctionArithmetic.complex_polynomial_relation N x y → evalEval x y G = 0 → residue_matrix_condition_6.affineHeight_1 x ≤ C * (N : ℝ) ^ 40 := by
  classical
  obtain ⟨SubspaceDivisorData, h_le_1259, h_loc_4064⟩ := AnalyticFieldExtensions_1.EllipticFieldExtensions.polynomial_log_estimate_2
  obtain ⟨δ, exists_weighted_homogeneous_monic_relation⟩ : ∃ δ : ℕ, ∀ i, (G.coeff i).natDegree ≤ δ :=
    ⟨G.support.sup fun i => (G.coeff i).natDegree, fun i => by
      by_cases hi : i ∈ G.support
      · exact Finset.le_sup (f := fun i => (G.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp⟩
  obtain ⟨K, hK0, h_le_5319⟩ := algebraic_eval_eval_height_bound G halg
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (1 + (G.natDegree : ℝ)) * (1 + (δ : ℝ)) := ⟨_, rfl⟩
  have h_le_5496 : 0 ≤ c0 := by rw [hc0]; positivity
  obtain ⟨exists_preimage_of_mem_degree_zero, h_ne_zero_861⟩ : ∃ exists_preimage_of_mem_degree_zero : ℝ, exists_preimage_of_mem_degree_zero = K * (2 + 3 * card_common_zeros_le_of_not_dvd) + 1 := ⟨_, rfl⟩
  have h_lt_395 : 0 < exists_preimage_of_mem_degree_zero := by
    have := mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ 2 + 3 * card_common_zeros_le_of_not_dvd)
    linarith
  refine ⟨SubspaceDivisorData * exists_preimage_of_mem_degree_zero * (c0 + 1) ^ 5 + (c0 + 1), by positivity, ?_⟩
  intro N Φ hN hΦ h_cont_57 h_cont_19 hiff hR x y hxy hG
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have dedekind_valuation : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = (Φ.natDegree + G.natDegree) * max (N ^ 4) δ := ⟨_, rfl⟩
  have h_loc_23105 : (Polynomial.resultant Φ G).natDegree ≤ e := by
    rw [he]
    exact nat_degree_resultant_le_1 Φ G _ (fun i => (h_cont_19 i).trans (le_max_left _ _))
      (fun i => (exists_weighted_homogeneous_monic_relation i).trans (le_max_right _ _))
  have hm : (Φ.natDegree : ℝ) ≤ (N : ℝ) ^ 4 := by exact_mod_cast h_cont_57
  have hE : (e : ℝ) ≤ c0 * ((N : ℝ) ^ 4) ^ 2 := by
    have hD : max (N ^ 4) δ ≤ N ^ 4 + δ := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hD' : ((max (N ^ 4) δ : ℕ) : ℝ) ≤ (N : ℝ) ^ 4 + δ := by exact_mod_cast hD
    have h1 : (e : ℝ) = ((Φ.natDegree : ℝ) + G.natDegree) * ((max (N ^ 4) δ : ℕ) : ℝ) := by
      rw [he]
      push_cast
      ring
    have form_nonneg_of_mem : (0 : ℝ) ≤ G.natDegree := Nat.cast_nonneg _
    have prime_bound_le : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
    have a1 : (Φ.natDegree : ℝ) + G.natDegree ≤ (1 + G.natDegree) * (N : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left dedekind_valuation form_nonneg_of_mem
      linarith
    have a2 : ((max (N ^ 4) δ : ℕ) : ℝ) ≤ (1 + δ) * (N : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left dedekind_valuation prime_bound_le
      linarith
    rw [h1, hc0]
    calc ((Φ.natDegree : ℝ) + G.natDegree) * ((max (N ^ 4) δ : ℕ) : ℝ)
        ≤ ((1 + G.natDegree) * (N : ℝ) ^ 4) * ((1 + δ) * (N : ℝ) ^ 4) :=
          mul_le_mul a1 a2 (Nat.cast_nonneg _) (by positivity)
      _ = (1 + (G.natDegree : ℝ)) * (1 + (δ : ℝ)) * ((N : ℝ) ^ 4) ^ 2 := by ring
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (N : ℝ) ^ 4 *
      (K * (1 + ((e : ℝ) + 1) + card_common_zeros_le_of_not_dvd * (((e : ℝ) + 1) + N + 1))) := ⟨_, rfl⟩
  have analytic_polynomial_condition_of_special_linear : 0 ≤ K * (1 + ((e : ℝ) + 1) + card_common_zeros_le_of_not_dvd * (((e : ℝ) + 1) + N + 1)) := by
    apply mul_nonneg hK0
    have : 0 ≤ card_common_zeros_le_of_not_dvd * (((e : ℝ) + 1) + N + 1) := mul_nonneg finite_group_eq.le (by positivity)
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (by positivity) analytic_polynomial_condition_of_special_linear
  have com_102 : ∀ a : ℕ, a ≤ e → IsAlgebraic ℚ ((Polynomial.resultant Φ G).eval (a : ℂ)) ∧
      residue_matrix_condition_6.affineHeight_1 ((Polynomial.resultant Φ G).eval (a : ℂ)) ≤ B := by
    intro a hae
    have ha : IsAlgebraic ℚ (a : ℂ) := (is_algebraic_of_mem_2 _).2 (natCast_mem _ a)
    have harnack_imaginary_part : residue_matrix_condition_6.affineHeight_1 (a : ℂ) ≤ (e : ℝ) + 1 := by
      have h1 := affine_height_nat_cast_le a
      have : (a : ℝ) ≤ e := by exact_mod_cast hae
      linarith
    have h_le_5243 : Real.log (N : ℝ) ≤ N := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
      linarith
    have scaled_root_bound : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, EllipticFunctionArithmetic.complex_polynomial_relation N a z :=
      fun z hz => (hiff _ _).mp ((mem_roots_specialize_iff Φ hΦ _ _).mp hz)
    have h_mem_2391 : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, IsAlgebraic ℚ z :=
      fun z hz => EllipticFunctionArithmetic.C.algebraic_relation_condition N _ _ (scaled_root_bound z hz) ha
    have hfac : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, IsAlgebraic ℚ (evalEval (a : ℂ) z G) ∧
        residue_matrix_condition_6.affineHeight_1 (evalEval (a : ℂ) z G) ≤
          K * (1 + ((e : ℝ) + 1) + card_common_zeros_le_of_not_dvd * (((e : ℝ) + 1) + N + 1)) := by
      intro z hz
      obtain ⟨h1, h2⟩ := h_le_5319 _ _ ha (h_mem_2391 z hz)
      refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hK0)⟩
      have hz' := hle_122 N _ _ (scaled_root_bound z hz) ha
      have blm_100 : residue_matrix_condition_6.affineHeight_1 z ≤ card_common_zeros_le_of_not_dvd * (((e : ℝ) + 1) + N + 1) :=
        hz'.trans (mul_le_mul_of_nonneg_left (by linarith) finite_group_eq.le)
      linarith
    rw [eval_resultant_eq_prod_roots Φ G hΦ]
    have h_mem_200 : ∀ w ∈ (Φ.map (evalRingHom (a : ℂ))).roots.map (fun z => evalEval (a : ℂ) z G),
        IsAlgebraic ℚ w := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      exact (hfac z hz).1
    refine ⟨(is_algebraic_of_mem_2 _).2 (multiset_prod_mem _ fun w hw => (is_algebraic_of_mem_2 w).1 (h_mem_200 w hw)), ?_⟩
    refine (affine_height_multiset_prod_le _ h_mem_200).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _
      (K * (1 + ((e : ℝ) + 1) + card_common_zeros_le_of_not_dvd * (((e : ℝ) + 1) + N + 1))) ?_).trans ?_
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      exact (hfac z hz).2
    · rw [Multiset.card_map, nsmul_eq_mul, hB]
      apply mul_le_mul_of_nonneg_right _ analytic_polynomial_condition_of_special_linear
      have h1 := Polynomial.card_roots' (Φ.map (evalRingHom (a : ℂ)))
      rw [hΦ.natDegree_map] at h1
      have h2 : (Multiset.card (Φ.map (evalRingHom (a : ℂ))).roots : ℝ) ≤ Φ.natDegree := by
        exact_mod_cast h1
      linarith
  have h_loc_16179 := h_loc_4064 e (Polynomial.resultant Φ G) B h_loc_23105 com_102
  have hx0 : (Polynomial.resultant Φ G).eval x = 0 :=
    resultant_vanishes_at_common_root Φ G hΦ x y ((hiff x y).mpr hxy) hG
  have hx := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.root_height_le_coeff_height_2 _ hR (fun i => (h_loc_16179 i).1) x hx0
  obtain ⟨eval_eq_zero_of_aeval_eq_zero_of_indep, hbc⟩ : ∃ eval_eq_zero_of_aeval_eq_zero_of_indep : ℝ, eval_eq_zero_of_aeval_eq_zero_of_indep = SubspaceDivisorData * ((e : ℝ) + 1) ^ 2 * (B + Real.log ((e : ℝ) + 2)) :=
    ⟨_, rfl⟩
  have hle_124 : 0 ≤ Real.log ((e : ℝ) + 2) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith)
  have h_le_213 : 0 ≤ eval_eq_zero_of_aeval_eq_zero_of_indep := by
    rw [hbc]
    exact mul_nonneg (mul_nonneg h_le_1259.le (by positivity)) (add_nonneg hB0 hle_124)
  have hsum : ∑ i ∈ Finset.range ((Polynomial.resultant Φ G).natDegree + 1),
      residue_matrix_condition_6.affineHeight_1 ((Polynomial.resultant Φ G).coeff i) ≤ ((e : ℝ) + 1) * eval_eq_zero_of_aeval_eq_zero_of_indep := by
    refine (Finset.sum_le_card_nsmul _ _ eval_eq_zero_of_aeval_eq_zero_of_indep fun i _ => ?_).trans ?_
    · rw [hbc]; exact (h_loc_16179 i).2
    · rw [Finset.card_range, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ h_le_213
      have : ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by exact_mod_cast h_loc_23105
      push_cast
      linarith
  have h_le_6383 : Real.log ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by
    have h1 : ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by exact_mod_cast h_loc_23105
    rcases Nat.eq_zero_or_pos (Polynomial.resultant Φ G).natDegree with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Nat.cast_nonneg _
    · have := Real.log_le_sub_one_of_pos (by exact_mod_cast hpos :
        (0 : ℝ) < (Polynomial.resultant Φ G).natDegree)
      linarith
  have hxb : residue_matrix_condition_6.affineHeight_1 x ≤ ((e : ℝ) + 1) * eval_eq_zero_of_aeval_eq_zero_of_indep + e := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (c0 + 1) * ((N : ℝ) ^ 4) ^ 2 := ⟨_, rfl⟩
  have double_le_scaled_pow : (1 : ℝ) ≤ ((N : ℝ) ^ 4) ^ 2 := one_le_pow₀ dedekind_valuation
  have h_loc_3196 : ((N : ℝ) ^ 4) ^ 2 ≤ Q := by
    rw [hQ]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have h_le_382 : 1 ≤ Q := double_le_scaled_pow.trans h_loc_3196
  have number_field_polynomial_4 : (e : ℝ) + 1 ≤ Q := by
    rw [hQ]
    have : (c0 + 1) * ((N : ℝ) ^ 4) ^ 2 = c0 * ((N : ℝ) ^ 4) ^ 2 + ((N : ℝ) ^ 4) ^ 2 := by ring
    linarith
  have h_loc_24503 : (N : ℝ) ^ 4 ≤ Q := by
    have : (N : ℝ) ^ 4 ≤ ((N : ℝ) ^ 4) ^ 2 := le_self_pow₀ dedekind_valuation (by norm_num)
    linarith
  have h_loc_1709 : (N : ℝ) ≤ Q := by
    have : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
      calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
    linarith
  have h_loc_969 : Q ≤ Q ^ 2 := le_self_pow₀ h_le_382 (by norm_num)
  have h_loc_22689 : B ≤ K * (2 + 3 * card_common_zeros_le_of_not_dvd) * Q ^ 2 := by
    rw [hB]
    have ist_101 : 1 + ((e : ℝ) + 1) + card_common_zeros_le_of_not_dvd * (((e : ℝ) + 1) + N + 1) ≤ (2 + 3 * card_common_zeros_le_of_not_dvd) * Q := by
      have : card_common_zeros_le_of_not_dvd * (((e : ℝ) + 1) + N + 1) ≤ card_common_zeros_le_of_not_dvd * (3 * Q) :=
        mul_le_mul_of_nonneg_left (by linarith) finite_group_eq.le
      have : (2 + 3 * card_common_zeros_le_of_not_dvd) * Q = 2 * Q + card_common_zeros_le_of_not_dvd * (3 * Q) := by ring
      linarith
    have ite_101 : K * (1 + ((e : ℝ) + 1) + card_common_zeros_le_of_not_dvd * (((e : ℝ) + 1) + N + 1)) ≤ K * ((2 + 3 * card_common_zeros_le_of_not_dvd) * Q) :=
      mul_le_mul_of_nonneg_left ist_101 hK0
    calc (N : ℝ) ^ 4 * (K * (1 + ((e : ℝ) + 1) + card_common_zeros_le_of_not_dvd * (((e : ℝ) + 1) + N + 1)))
        ≤ Q * (K * ((2 + 3 * card_common_zeros_le_of_not_dvd) * Q)) := mul_le_mul h_loc_24503 ite_101 analytic_polynomial_condition_of_special_linear (by linarith)
      _ = K * (2 + 3 * card_common_zeros_le_of_not_dvd) * Q ^ 2 := by ring
  have h_loc_2990 : Real.log ((e : ℝ) + 2) ≤ Q := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (e : ℝ) + 2)
    linarith
  have t1 : ((e : ℝ) + 1) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by positivity) number_field_polynomial_4 2
  have t2 : B + Real.log ((e : ℝ) + 2) ≤ exists_preimage_of_mem_degree_zero * Q ^ 2 := by
    rw [h_ne_zero_861]
    have : (K * (2 + 3 * card_common_zeros_le_of_not_dvd) + 1) * Q ^ 2 = K * (2 + 3 * card_common_zeros_le_of_not_dvd) * Q ^ 2 + Q ^ 2 := by ring
    linarith
  have h_le_8243 : eval_eq_zero_of_aeval_eq_zero_of_indep ≤ SubspaceDivisorData * (Q ^ 2 * (exists_preimage_of_mem_degree_zero * Q ^ 2)) := by
    rw [hbc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul t1 t2 (by positivity) (by positivity)) h_le_1259.le
  have hfin : ((e : ℝ) + 1) * eval_eq_zero_of_aeval_eq_zero_of_indep + e ≤ Q * (SubspaceDivisorData * (Q ^ 2 * (exists_preimage_of_mem_degree_zero * Q ^ 2))) + Q := by
    have := mul_le_mul number_field_polynomial_4 h_le_8243 h_le_213 (by linarith)
    linarith
  have h_loc_13823 : Q * (SubspaceDivisorData * (Q ^ 2 * (exists_preimage_of_mem_degree_zero * Q ^ 2))) = SubspaceDivisorData * exists_preimage_of_mem_degree_zero * (c0 + 1) ^ 5 * (N : ℝ) ^ 40 := by
    rw [hQ]
    ring
  have h_le_8093 : Q ≤ (c0 + 1) * (N : ℝ) ^ 40 := by
    rw [hQ]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    calc ((N : ℝ) ^ 4) ^ 2 = (N : ℝ) ^ 8 := by ring
      _ ≤ (N : ℝ) ^ 40 := pow_le_pow_right₀ hN1 (by norm_num)
  rw [h_loc_13823] at hfin
  have : (SubspaceDivisorData * exists_preimage_of_mem_degree_zero * (c0 + 1) ^ 5 + (c0 + 1)) * (N : ℝ) ^ 40 =
      SubspaceDivisorData * exists_preimage_of_mem_degree_zero * (c0 + 1) ^ 5 * (N : ℝ) ^ 40 + (c0 + 1) * (N : ℝ) ^ 40 := by ring
  linarith

end

end AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

namespace AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

open Polynomial AnalyticFieldExtensions_1

noncomputable section

def normalized_residue_map {n k : ℕ} (a b : Fin n ⊕ Fin k) : Polynomial (Polynomial EllipticFunctionArithmetic.Alg_100) →+* polynomial_family_type_3 n k :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (algebraMap EllipticFunctionArithmetic.Alg_100 (polynomial_family_type_3 n k)) (MvPolynomial.X a)) (MvPolynomial.X b)

theorem complexify_bivariate_identity {n k : ℕ} (a b : Fin n ⊕ Fin k) (P : Fin n ⊕ Fin k → ℂ)
    (Ψ : Polynomial (Polynomial EllipticFunctionArithmetic.Alg_100)) :
    MvPolynomial.aeval P (normalized_residue_map a b Ψ) = evalEval (P a) (P b) (EllipticFunctionArithmetic.C.complexify_bivariate_polynomial EllipticFunctionArithmetic.Alg_100 Ψ) := by
  simp only [EllipticFunctionArithmetic.C.complexify_bivariate_polynomial, Polynomial.coe_mapRingHom]
  rw [AnalyticFieldExtensions_1.EllipticFieldExtensions.PolynomialIntegration.eval_map_coefficients]
  have h := Polynomial.hom_eval₂ Ψ
    (Polynomial.eval₂RingHom (algebraMap EllipticFunctionArithmetic.Alg_100 (polynomial_family_type_3 n k)) (MvPolynomial.X a))
    ((MvPolynomial.aeval P : polynomial_family_type_3 n k →ₐ[EllipticFunctionArithmetic.Alg_100] ℂ) : polynomial_family_type_3 n k →+* ℂ) (MvPolynomial.X b)
  simp only [RingHom.coe_coe] at h
  simp only [normalized_residue_map, Polynomial.coe_eval₂RingHom]
  rw [h, MvPolynomial.aeval_X]
  congr 1
  apply Polynomial.ringHom_ext
  · intro c
    simp
  · simp

theorem coeff_complexify_bivariate_polynomial (G : Polynomial (Polynomial EllipticFunctionArithmetic.Alg_100)) (i j : ℕ) :
    IsAlgebraic ℚ (((EllipticFunctionArithmetic.C.complexify_bivariate_polynomial EllipticFunctionArithmetic.Alg_100 G).coeff i).coeff j) := by
  simp only [EllipticFunctionArithmetic.C.complexify_bivariate_polynomial, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact algebraic_number_map_is_algebraic _

theorem exists_algebraic_coordinate {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) (v : Fin n ⊕ Fin k) (wed_100 : v ∉ ideal_variable_locus p) :
    ∃ a : EllipticFunctionArithmetic.Alg_100, ∀ P ∈ complex_zero_locus p, P v = algebraMap EllipticFunctionArithmetic.Alg_100 ℂ a := by
  have hv' : ∃ a : EllipticFunctionArithmetic.Alg_100, (MvPolynomial.X v - MvPolynomial.C a : polynomial_family_type_3 n k) ∈ p := by
    by_contra hc
    push_neg at hc
    exact wed_100 hc
  obtain ⟨a, ha⟩ := hv'
  refine ⟨a, fun P hP => ?_⟩
  have h := mem_complex_zero_locus p P hP _ ha
  simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
  exact sub_eq_zero.mp h

theorem exists_irreducible_residue_relation {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) (hp : is_curve_prime_avoiding_right_variables p)
    (a b : Fin n ⊕ Fin k) (ha : a ∈ ideal_variable_locus p) (hb : b ∈ ideal_variable_locus p) :
    ∃ G : Polynomial (Polynomial EllipticFunctionArithmetic.Alg_100), Irreducible G ∧ G.natDegree ≠ 0 ∧ normalized_residue_map a b G ∈ p := by
  classical
  have hpr : p.IsPrime := hp.1
  have hI : (Ideal.comap (normalized_residue_map a b) p).IsPrime := Ideal.comap_isPrime _ _
  have h_le_6741 : (MvPolynomial.X b : polynomial_family_type_3 n k) ∉ p := by
    have hb' : ∀ c : EllipticFunctionArithmetic.Alg_100, (MvPolynomial.X b - MvPolynomial.C c : polynomial_family_type_3 n k) ∉ p := hb
    simpa using hb' 0
  obtain ⟨wei_121, period_function_space, hw0, hG⟩ := AnalyticFieldExtensions_1.EllipticFieldExtensions.PolynomialIntegration.elliptic_differential_continuity n k p hp a ha (MvPolynomial.X b) h_le_6741
  have exi_115 : normalized_residue_map a b (transform_nested_polynomial_1 wei_121 period_function_space) = Polynomial.aeval (MvPolynomial.X a : polynomial_family_type_3 n k) wei_121 -
      MvPolynomial.X b * evalEval (MvPolynomial.X a) (MvPolynomial.X b)
        (period_function_space.map (Polynomial.mapRingHom (algebraMap EllipticFunctionArithmetic.Alg_100 (polynomial_family_type_3 n k)))) := by
    rw [AnalyticFieldExtensions_1.EllipticFieldExtensions.PolynomialIntegration.eval_map_coefficients]
    simp [normalized_residue_map, transform_nested_polynomial_1, Polynomial.aeval_def]
  have hrel : transform_nested_polynomial_1 wei_121 period_function_space ∈ Ideal.comap (normalized_residue_map a b) p := by
    rw [Ideal.mem_comap, exi_115]
    exact hG
  have eva_108 : transform_nested_polynomial_1 wei_121 period_function_space ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => q.coeff 0) h0
    simp only [transform_nested_polynomial_1, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.coeff_zero] at h1
    exact hw0 h1
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod eva_108
  have height_bound_prod : (UniqueFactorizationMonoid.factors (transform_nested_polynomial_1 wei_121 period_function_space)).prod ∈
      Ideal.comap (normalized_residue_map a b) p := by
    have e : (UniqueFactorizationMonoid.factors (transform_nested_polynomial_1 wei_121 period_function_space)).prod =
        transform_nested_polynomial_1 wei_121 period_function_space * ↑u⁻¹ := (Units.eq_mul_inv_iff_mul_eq u).mpr hu
    rw [e]
    exact Ideal.mul_mem_right _ _ hrel
  obtain ⟨q, hq, h_mem_1049⟩ := (hI.multiset_prod_mem_iff_exists_mem _).1 height_bound_prod
  have h_loc_23957 := UniqueFactorizationMonoid.irreducible_of_factor q hq
  refine ⟨q, h_loc_23957, ?_, h_mem_1049⟩
  intro hd
  have hC := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hc0 : q.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hC
    exact h_loc_23957.ne_zero hC
  have hmem : normalized_residue_map a b (Polynomial.C (q.coeff 0)) ∈ p := by
    rw [← hC]
    exact h_mem_1049
  have : normalized_residue_map a b (Polynomial.C (q.coeff 0)) = Polynomial.aeval (MvPolynomial.X a : polynomial_family_type_3 n k) (q.coeff 0) := by
    simp [normalized_residue_map, Polynomial.aeval_def]
  rw [this] at hmem
  exact aeval_var_not_mem_of_nonzero p hpr a ha _ hc0 hmem

theorem exists_polynomial_bezout_identity (G Ψ : Polynomial (Polynomial EllipticFunctionArithmetic.Alg_100)) (hG : Irreducible G)
    (hd : G.natDegree ≠ 0) (hnd : ¬ G ∣ Ψ) :
    ∃ (u v : Polynomial (Polynomial EllipticFunctionArithmetic.Alg_100)) (w : Polynomial EllipticFunctionArithmetic.Alg_100), w ≠ 0 ∧
      G * u + Ψ * v = Polynomial.C w := by
  obtain ⟨u, v, -, -, huv⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant G Ψ le_rfl le_rfl (Or.inl hd)
  refine ⟨u, v, _, ?_, huv⟩
  intro h0
  have hinj := IsFractionRing.injective (Polynomial EllipticFunctionArithmetic.Alg_100) (FractionRing (Polynomial EllipticFunctionArithmetic.Alg_100))
  have hprim := hG.isPrimitive hd
  have h_irred_41 : Irreducible (G.map (algebraMap (Polynomial EllipticFunctionArithmetic.Alg_100)
      (FractionRing (Polynomial EllipticFunctionArithmetic.Alg_100)))) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (Polynomial EllipticFunctionArithmetic.Alg_100))).1 hG
  have h_loc_4843 : ¬ (G.map (algebraMap (Polynomial EllipticFunctionArithmetic.Alg_100) (FractionRing (Polynomial EllipticFunctionArithmetic.Alg_100)))) ∣
      (Ψ.map (algebraMap (Polynomial EllipticFunctionArithmetic.Alg_100) (FractionRing (Polynomial EllipticFunctionArithmetic.Alg_100)))) :=
    fun h => hnd (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  have hcop := (h_irred_41.coprime_iff_not_dvd).2 h_loc_4843
  have hres := Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map, h0, map_zero] at hres
  exact hres rfl

end

end AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

namespace AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

open Polynomial AnalyticFieldExtensions_1

noncomputable section

theorem residue_relation_of_positive_degree {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) (h_arg_6433 : admissible_polynomial_ideal p) (i i' : Fin n)
    (hii : i ≠ i') (G : Polynomial (Polynomial EllipticFunctionArithmetic.Alg_100)) (hG : Irreducible G) (hd : G.natDegree ≠ 0)
    (hlo_121 : normalized_residue_map (Sum.inl i) (Sum.inl i') G ∈ p) (N : ℕ) (hN : 1 ≤ N)
    (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (hiff : ∀ x y : ℂ, evalEval x y Φ = 0 ↔ EllipticFunctionArithmetic.complex_polynomial_relation N x y) :
    Polynomial.resultant Φ (EllipticFunctionArithmetic.C.complexify_bivariate_polynomial EllipticFunctionArithmetic.Alg_100 G) ≠ 0 := by
  intro h0
  obtain ⟨q, Ψ, hΨ⟩ := EllipticFunctionArithmetic.C.vanishing_of_many_curve_points N hN
  obtain ⟨Q, hQ, h_loc_10099⟩ := h_arg_6433.2.1 i i' N hii
  have hj : ∃ j, evalEval (Q (Sum.inl i)) (Q (Sum.inl i')) (EllipticFunctionArithmetic.C.complexify_bivariate_polynomial EllipticFunctionArithmetic.Alg_100 (Ψ j)) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h_loc_10099 ((hΨ _ _).2 hc)
  obtain ⟨j, hj⟩ := hj
  have hnd : ¬ G ∣ Ψ j := by
    rintro ⟨c, hc⟩
    apply hj
    rw [← complexify_bivariate_identity, hc, map_mul, map_mul, mem_complex_zero_locus p Q hQ _ hlo_121, zero_mul]
  obtain ⟨u, v, w, hw, huv⟩ := exists_polynomial_bezout_identity G (Ψ j) hG hd hnd
  have szp_100 : ∀ a : ℂ, (w.map (algebraMap EllipticFunctionArithmetic.Alg_100 ℂ)).eval a = 0 := by
    intro a
    obtain ⟨y, h1, h2⟩ := exists_common_root_of_resultant_zero Φ _ hΦ h0 a
    have hψ := (hΨ a y).mp ((hiff a y).mp h1) j
    have h3 : evalEval a y (EllipticFunctionArithmetic.C.complexify_bivariate_polynomial EllipticFunctionArithmetic.Alg_100 (G * u + Ψ j * v)) =
        evalEval a y (EllipticFunctionArithmetic.C.complexify_bivariate_polynomial EllipticFunctionArithmetic.Alg_100 (Polynomial.C w)) := by rw [huv]
    rw [map_add, map_mul, map_mul, evalEval_add, evalEval_mul, evalEval_mul, h2, hψ, zero_mul,
      zero_mul, add_zero] at h3
    have h4 : evalEval a y (EllipticFunctionArithmetic.C.complexify_bivariate_polynomial EllipticFunctionArithmetic.Alg_100 (Polynomial.C w)) =
        (w.map (algebraMap EllipticFunctionArithmetic.Alg_100 ℂ)).eval a := by
      simp [EllipticFunctionArithmetic.C.complexify_bivariate_polynomial, Polynomial.evalEval_C]
    rw [← h4, ← h3]
  have hw0 : w.map (algebraMap EllipticFunctionArithmetic.Alg_100 ℂ) = 0 :=
    Polynomial.funext (fun a => by rw [szp_100 a, eval_zero])
  exact hw ((Polynomial.map_eq_zero_iff (algebraMap EllipticFunctionArithmetic.Alg_100 ℂ).injective).mp hw0)

theorem one_le_of_complex_polynomial_relation {N : ℕ} {x y : ℂ} (h : EllipticFunctionArithmetic.complex_polynomial_relation N x y) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    exact absurd h (EllipticFunctionArithmetic.not_complex_relation_zero x y)
  · exact h0

theorem log_level_add_le_power_bound (N : ℕ) (hN : 1 ≤ N) (h0 : ℝ) (log_height_linear_family : 0 ≤ h0) :
    h0 + Real.log (N : ℝ) + 1 ≤ (h0 + 2) * (N : ℝ) ^ 40 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have exh_100 : Real.log (N : ℝ) ≤ N := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
    linarith
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ 40 := le_self_pow₀ hN1 (by norm_num)
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 40 := one_le_pow₀ hN1
  have := le_mul_of_one_le_right log_height_linear_family h1
  linarith

theorem exists_correspondence_endpoint (h2 : is_locally_admissible) {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) (hp : is_curve_prime_avoiding_right_variables p) (h_arg_6433 : admissible_polynomial_ideal p)
    (i i' : Fin n) :
    ∃ C : ℝ, 0 < C ∧ ∀ P ∈ complex_zero_locus p, ∀ N : ℕ, EllipticFunctionArithmetic.Bou_100 N (left_coordinates P) i i' →
      ∃ v : Fin n, (v = i ∨ v = i') ∧ Sum.inl v ∈ ideal_variable_locus p ∧
        residue_matrix_condition_6.affineHeight_1 (P (Sum.inl v)) ≤ C * (N : ℝ) ^ 40 := by
  classical
  obtain ⟨card_common_zeros_le_of_not_dvd, finite_group_eq, hle_122⟩ := h2
  by_cases hii : i = i'
  · subst hii
    by_cases hi : Sum.inl i ∈ ideal_variable_locus p
    · have h_loc_19712 : (Polynomial.X - Polynomial.C Polynomial.X : Polynomial (Polynomial ℂ)) =
          EllipticFunctionArithmetic.C.complexify_bivariate_polynomial EllipticFunctionArithmetic.Alg_100 (Polynomial.X - Polynomial.C Polynomial.X) := by
        simp [EllipticFunctionArithmetic.C.complexify_bivariate_polynomial]
      obtain ⟨C, hC, hlo_102⟩ := common_zero_height_estimate card_common_zeros_le_of_not_dvd finite_group_eq hle_122
        (Polynomial.X - Polynomial.C Polynomial.X) (by rw [h_loc_19712]; exact coeff_complexify_bivariate_polynomial _)
      refine ⟨C, hC, fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
      obtain ⟨orbit_height, hN2⟩ := hrel
      have h_loc_4942 := hN2 rfl
      obtain ⟨m, Φ, hm, h_monic_17, exists_weighted_homogeneous_monic_relation, h_loc_16179, hiff⟩ :=
        AnalyticFieldExtensions_1.EllipticFieldExtensions.PolynomialReduction_4.intermediate_field_relation_1 N (by omega)
      exact hlo_102 N Φ (by omega) h_monic_17 (exists_weighted_homogeneous_monic_relation.trans hm) (fun j => (h_loc_16179 j).trans hm) hiff
        (resultant_diagonal_ne_zero N h_loc_4942 Φ h_monic_17 hiff) _ _ orbit_height
        (by simp only [evalEval_sub, evalEval_X, evalEval_C, eval_X, left_coordinates, sub_self])
    · obtain ⟨a, ha⟩ := exists_algebraic_coordinate p _ hi
      refine ⟨1, one_pos, fun P hP N hrel => ?_⟩
      exfalso
      obtain ⟨orbit_height, hN2⟩ := hrel
      have hx : left_coordinates P i = algebraMap EllipticFunctionArithmetic.Alg_100 ℂ a := ha P hP
      rw [hx] at orbit_height
      have commute_adjoin_of_commute_pow : EllipticFunctionArithmetic.IsCM_1 (algebraMap EllipticFunctionArithmetic.Alg_100 ℂ a) := (EllipticFunctionArithmetic.J.polynomial_matrix_of_modular_independence _).2 ⟨N, hN2 rfl, orbit_height⟩
      obtain ⟨P', hP', eva_108⟩ := h_arg_6433.1 i _ commute_adjoin_of_commute_pow
      exact eva_108 (ha P' hP')
  · by_cases hi : Sum.inl i ∈ ideal_variable_locus p
    · by_cases hi' : Sum.inl i' ∈ ideal_variable_locus p
      · obtain ⟨G, hG, hd, hlo_121⟩ := exists_irreducible_residue_relation p hp _ _ hi hi'
        obtain ⟨C, hC, hlo_102⟩ := common_zero_height_estimate card_common_zeros_le_of_not_dvd finite_group_eq hle_122 (EllipticFunctionArithmetic.C.complexify_bivariate_polynomial EllipticFunctionArithmetic.Alg_100 G) (coeff_complexify_bivariate_polynomial G)
        refine ⟨C, hC, fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
        obtain ⟨orbit_height, -⟩ := hrel
        have hN := one_le_of_complex_polynomial_relation orbit_height
        obtain ⟨m, Φ, hm, h_monic_17, exists_weighted_homogeneous_monic_relation, h_loc_16179, hiff⟩ := AnalyticFieldExtensions_1.EllipticFieldExtensions.PolynomialReduction_4.intermediate_field_relation_1 N hN
        have h_loc_3456 : evalEval (P (Sum.inl i)) (P (Sum.inl i')) (EllipticFunctionArithmetic.C.complexify_bivariate_polynomial EllipticFunctionArithmetic.Alg_100 G) = 0 := by
          rw [← complexify_bivariate_identity]
          exact mem_complex_zero_locus p P hP _ hlo_121
        exact hlo_102 N Φ hN h_monic_17 (exists_weighted_homogeneous_monic_relation.trans hm) (fun j => (h_loc_16179 j).trans hm) hiff
          (residue_relation_of_positive_degree p h_arg_6433 i i' hii G hG hd hlo_121 N hN Φ h_monic_17 hiff) _ _ orbit_height h_loc_3456
      · obtain ⟨a', ha'⟩ := exists_algebraic_coordinate p _ hi'
        have h0 := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_nonneg_2 _ (algebraic_number_map_is_algebraic a')
        refine ⟨card_common_zeros_le_of_not_dvd * (residue_matrix_condition_6.affineHeight_1 (algebraMap EllipticFunctionArithmetic.Alg_100 ℂ a') + 2), mul_pos finite_group_eq (by linarith),
          fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
        obtain ⟨orbit_height, -⟩ := hrel
        have hN := one_le_of_complex_polynomial_relation orbit_height
        have hsym := EllipticFunctionArithmetic.J.polynomial_matrix_holds N _ _ orbit_height
        have hx : left_coordinates P i' = algebraMap EllipticFunctionArithmetic.Alg_100 ℂ a' := ha' P hP
        rw [hx] at hsym
        have hb := hle_122 N _ _ hsym (algebraic_number_map_is_algebraic a')
        have hl := log_level_add_le_power_bound N hN _ h0
        calc residue_matrix_condition_6.affineHeight_1 (P (Sum.inl i)) ≤
            card_common_zeros_le_of_not_dvd * (residue_matrix_condition_6.affineHeight_1 (algebraMap EllipticFunctionArithmetic.Alg_100 ℂ a') + Real.log (N : ℝ) + 1) := hb
          _ ≤ card_common_zeros_le_of_not_dvd * ((residue_matrix_condition_6.affineHeight_1 (algebraMap EllipticFunctionArithmetic.Alg_100 ℂ a') + 2) * (N : ℝ) ^ 40) :=
            mul_le_mul_of_nonneg_left hl finite_group_eq.le
          _ = card_common_zeros_le_of_not_dvd * (residue_matrix_condition_6.affineHeight_1 (algebraMap EllipticFunctionArithmetic.Alg_100 ℂ a') + 2) * (N : ℝ) ^ 40 := by ring
    · obtain ⟨a, ha⟩ := exists_algebraic_coordinate p _ hi
      by_cases hi' : Sum.inl i' ∈ ideal_variable_locus p
      · have h0 := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_nonneg_2 _ (algebraic_number_map_is_algebraic a)
        refine ⟨card_common_zeros_le_of_not_dvd * (residue_matrix_condition_6.affineHeight_1 (algebraMap EllipticFunctionArithmetic.Alg_100 ℂ a) + 2), mul_pos finite_group_eq (by linarith),
          fun P hP N hrel => ⟨i', Or.inr rfl, hi', ?_⟩⟩
        obtain ⟨orbit_height, -⟩ := hrel
        have hN := one_le_of_complex_polynomial_relation orbit_height
        have hx : left_coordinates P i = algebraMap EllipticFunctionArithmetic.Alg_100 ℂ a := ha P hP
        rw [hx] at orbit_height
        have hb := hle_122 N _ _ orbit_height (algebraic_number_map_is_algebraic a)
        have hl := log_level_add_le_power_bound N hN _ h0
        calc residue_matrix_condition_6.affineHeight_1 (P (Sum.inl i')) ≤
            card_common_zeros_le_of_not_dvd * (residue_matrix_condition_6.affineHeight_1 (algebraMap EllipticFunctionArithmetic.Alg_100 ℂ a) + Real.log (N : ℝ) + 1) := hb
          _ ≤ card_common_zeros_le_of_not_dvd * ((residue_matrix_condition_6.affineHeight_1 (algebraMap EllipticFunctionArithmetic.Alg_100 ℂ a) + 2) * (N : ℝ) ^ 40) :=
            mul_le_mul_of_nonneg_left hl finite_group_eq.le
          _ = card_common_zeros_le_of_not_dvd * (residue_matrix_condition_6.affineHeight_1 (algebraMap EllipticFunctionArithmetic.Alg_100 ℂ a) + 2) * (N : ℝ) ^ 40 := by ring
      · obtain ⟨a', ha'⟩ := exists_algebraic_coordinate p _ hi'
        refine ⟨1, one_pos, fun P hP N hrel => ?_⟩
        exfalso
        obtain ⟨orbit_height, -⟩ := hrel
        obtain ⟨Q, hQ, h_loc_10099⟩ := h_arg_6433.2.1 i i' N hii
        apply h_loc_10099
        have e1 : Q (Sum.inl i) = P (Sum.inl i) := (ha Q hQ).trans (ha P hP).symm
        have e2 : Q (Sum.inl i') = P (Sum.inl i') := (ha' Q hQ).trans (ha' P hP).symm
        rw [e1, e2]
        exact orbit_height

theorem local_admissibility_cubic_covariant (h2 : is_locally_admissible) : AnalyticFieldExtensions_1.EllipticFieldExtensions.binary_cubic_covariant := by
  intro n k p hp h_arg_6433
  classical
  choose C hC hb using fun ii : Fin n × Fin n => exists_correspondence_endpoint h2 p hp h_arg_6433 ii.1 ii.2
  have hS : 0 ≤ ∑ ii, C ii := Finset.sum_nonneg fun ii _ => (hC ii).le
  refine ⟨∑ ii, C ii + 1, by linarith, fun P hP i i' N hrel => ?_⟩
  obtain ⟨v, wed_100, h_arg_12717, hh⟩ := hb (i, i') P hP N hrel
  refine ⟨v, wed_100, h_arg_12717, hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  have := Finset.single_le_sum (f := C) (fun ii _ => (hC ii).le) (Finset.mem_univ (i, i'))
  linarith

end

end AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

namespace AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

theorem binary_cubic_covariant_exists : AnalyticFieldExtensions_1.EllipticFieldExtensions.binary_cubic_covariant := local_admissibility_cubic_covariant AnalyticFieldExtensions_1.EllipticFieldExtensions.elliptic_locally_admissible

end AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4
