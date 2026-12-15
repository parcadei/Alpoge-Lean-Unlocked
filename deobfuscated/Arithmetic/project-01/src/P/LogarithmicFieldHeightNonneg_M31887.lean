import P.ArithmeticVectorSubgroup_M13966

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module Matrix
open w_arith.AllDegreesForm_1 (logarithmic_field_height log_discriminant)
open w_arith.Roth_1.Subspace_1 (quotient_chart_hom)
open Fintype (card)
open scoped Classical

namespace linear_independence_reduction_1

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem logarithmic_field_height_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logarithmic_field_height F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have h1 := Real.log_nonneg hd
  have h2 := div_nonneg (Real.log_nonneg hD) (by positivity : (0 : ℝ) ≤ finrank ℚ F)
  simp only [w_arith.AllDegreesForm_1.logarithmic_field_height, w_arith.AllDegreesForm_1.log_discriminant]
  linarith

omit [NumberField F] [Fintype ι] [DecidableEq ι] in
theorem matrix_vector_height_nonneg (M : Matrix ι (Fin n) F) (z : Fin n → F) : 0 ≤ matrix_vector_height M z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun _ => AbsoluteValue.nonneg w.1 _

omit [NumberField F] in
theorem archimedean_matrix_height_nonneg (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (z : Fin n → F) :
    0 ≤ archimedean_matrix_height G z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun _ => AbsoluteValue.nonneg w.1 _

theorem apply_mul_vec_le_archimedean_matrix_height (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (z : Fin n → F)
    (w : InfinitePlace F) (r : Fin n) : w ((G w *ᵥ z) r) ≤ archimedean_matrix_height G z :=
  (le_ciSup (f := fun r => w ((G w *ᵥ z) r)) (Finite.bddAbove_range _) r).trans
    (le_ciSup (f := fun w => ⨆ r, w ((G w *ᵥ z) r)) (Finite.bddAbove_range _) w)

omit [NumberField F] [Fintype ι] [DecidableEq ι] in
theorem submatrix_height_le (M : Matrix ι (Fin n) F) (τ : InfinitePlace F → Fin n → ι)
    (z : Fin n → F) (hb : ∀ (w : InfinitePlace F) l, w ((M *ᵥ z) l) ≤ matrix_vector_height M z) :
    archimedean_matrix_height (fun w => M.submatrix (τ w) id) z ≤ matrix_vector_height M z :=
  Real.iSup_le (fun w => Real.iSup_le (fun r => hb w (τ w r)) (matrix_vector_height_nonneg M z))
    (matrix_vector_height_nonneg M z)

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_vector_height_le_archimedean (M : Matrix ι (Fin n) F) (τ : InfinitePlace F → Fin n → ι)
    (hc : ∀ (w : InfinitePlace F) l, ∃ c : Fin n → F, (∀ r, w.1 (c r) ≤ 1) ∧
      ∀ k, M l k = ∑ r, c r * M (τ w r) k) (z : Fin n → F) :
    matrix_vector_height M z ≤ n * archimedean_matrix_height (fun w => M.submatrix (τ w) id) z := by
  have h0 : 0 ≤ (n : ℝ) * archimedean_matrix_height (fun w => M.submatrix (τ w) id) z :=
    mul_nonneg (Nat.cast_nonneg _) (archimedean_matrix_height_nonneg _ z)
  refine Real.iSup_le (fun w => Real.iSup_le (fun l => ?_) h0) h0
  obtain ⟨c, hc1, hcM⟩ := hc w l
  have key : (M *ᵥ z) l = ∑ r, c r * ((M.submatrix (τ w) id) *ᵥ z) r := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, hcM, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
  calc w ((M *ᵥ z) l) = w.1 (∑ r, c r * ((M.submatrix (τ w) id) *ᵥ z) r) := by rw [key]; rfl
    _ ≤ ∑ r, w.1 (c r * ((M.submatrix (τ w) id) *ᵥ z) r) := AbsoluteValue.sum_le _ _ _
    _ ≤ ∑ _r : Fin n, archimedean_matrix_height (fun w => M.submatrix (τ w) id) z := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [AbsoluteValue.map_mul]
        have h1 := apply_mul_vec_le_archimedean_matrix_height (fun w => M.submatrix (τ w) id) z w r
        have h2 : 0 ≤ w.1 (((M.submatrix (τ w) id) *ᵥ z) r) := AbsoluteValue.nonneg _ _
        calc w.1 (c r) * w.1 (((M.submatrix (τ w) id) *ᵥ z) r)
            ≤ 1 * w.1 (((M.submatrix (τ w) id) *ᵥ z) r) := mul_le_mul_of_nonneg_right (hc1 r) h2
          _ ≤ _ := by rw [one_mul]; exact h1
    _ = _ := by simp

theorem single_not_mem_span_earlier {k k' : Fin n} (h : k ≤ k') :
    (Pi.single k' 1 : Fin n → F) ∉
      Submodule.span F ((fun j => (Pi.single j 1 : Fin n → F)) '' {j | j < k}) := by
  intro hmem
  have hle : Submodule.span F ((fun j => (Pi.single j 1 : Fin n → F)) '' {j | j < k}) ≤
      LinearMap.ker (LinearMap.proj k' : (Fin n → F) →ₗ[F] F) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have eva_108 : k' ≠ j := (lt_of_lt_of_le hj h).ne'
    simp [eva_108]
  have := hle hmem
  simp at this

omit [DecidableEq ι] in
theorem determinant_bound_empty_columns (M : Matrix ι (Fin 0) F) (Φ : FinitePlace F → Matrix ι ι F)
    (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ)
    (hT : ∀ w ∈ T, ∀ τ : Fin 0 → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w))
    (hI : ∀ (w : InfinitePlace F) (τ : Fin 0 → ι), w (M.submatrix τ id).det ≤ Real.exp (o' w)) :
    finrank ℚ F * ∑ k, Real.log (matrix_vector_height M (Pi.single k 1)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * logarithmic_field_height F) := by
  have h1 : 0 ≤ ∑ w ∈ T, o w := Finset.sum_nonneg fun w hw => by
    have := hT w hw Fin.elim0
    rw [Matrix.det_isEmpty, map_one, Real.one_le_exp_iff] at this
    exact this
  have h2 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * o' w := Finset.sum_nonneg fun w _ => by
    have := hI w Fin.elim0
    rw [Matrix.det_isEmpty, map_one, Real.one_le_exp_iff] at this
    exact mul_nonneg (Nat.cast_nonneg _) this
  have h3 : 0 ≤ (finrank ℚ F : ℝ) * (2 * (card ι + 1) ^ 2 * logarithmic_field_height F) := by
    have := logarithmic_field_height_nonneg F
    positivity
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
  linarith

end linear_independence_reduction_1

open linear_independence_reduction_1 in
theorem linear_independence_reduction_holds : linear_independence_reduction_1 := by
  intro h_loc_7044 h_arg_13044 h_arg_11273 h_loc_11661 h_loc_12504 h_le_6141 F ι _ _ _ _ n M Φ S hS hU T o o' hT hI
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact determinant_bound_empty_columns M Φ T o o' hT hI
  have hinj := hS.1
  obtain ⟨τ₀, h_loc_6163⟩ := h_arg_13044 F ι n M hinj
  have h_inj_96 : Function.Injective τ₀ := by
    intro r r' h
    by_contra eva_108
    exact h_loc_6163 (Matrix.det_zero_of_row_eq eva_108 (by funext k; simp [h]))
  have hnm : n ≤ card ι := by simpa using Fintype.card_le_of_injective τ₀ h_inj_96
  choose τ h_loc_1115 _ h_loc_6168 using fun w : InfinitePlace F => h_arg_11273 F ι w.1 n M ⟨τ₀, h_loc_6163⟩
  set G : InfinitePlace F → Matrix (Fin n) (Fin n) F := fun w => M.submatrix (τ w) id
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : ∀ k : Fin n, 0 < matrix_vector_height M (Pi.single k 1) := fun k =>
    (h_loc_7044 F ι n M _).2 hinj (by intro h; simpa using congr_fun h k)
  set lam : Fin n → ℝ := fun k => matrix_vector_height M (Pi.single k 1) / n with homogeneous_pred
  have hmono : Monotone lam := fun k k' h =>
    div_le_div_of_nonneg_right ((hU k).2 _ (hU k').1 (single_not_mem_span_earlier h)) hnR.le
  have h_le_6593 : ∀ k, 0 ≤ lam k := fun k => div_nonneg (matrix_vector_height_nonneg _ _) hnR.le
  have h_mem_1586 : ∀ k, ∀ z ∈ finite_place_lattice M Φ,
      z ∉ Submodule.span F ((fun k' => (Pi.single k' 1 : Fin n → F)) '' {i | i < k}) →
      lam k ≤ archimedean_matrix_height G z := fun k z hz hns => by
    have h1 := (hU k).2 z hz hns
    have h2 := matrix_vector_height_le_archimedean M τ h_loc_6168 z
    simp only [homogeneous_pred]
    rw [div_le_iff₀ hnR]
    linarith
  obtain ⟨L, _, _, hL, hcov⟩ := h_loc_12504 F ι n M Φ S hS (fun k => (hU k).1) T o hT
  have coefficient_linear_map_3 : LinearIndependent F (fun k : Fin n => (Pi.single k 1 : Fin n → F)) := by
    convert (Pi.basisFun F (Fin n)).linearIndependent using 1
    funext k
    exact (Pi.basisFun_apply F (Fin n) k).symm
  have height_bound_scaled_monomial := h_loc_11661 F n (finite_place_lattice M Φ) G (fun k => Pi.single k 1) lam L hn h_loc_1115 coefficient_linear_map_3
    hmono h_le_6593 h_mem_1586 hL
  set c : ℝ := 2 * n * n * 2 ^ n with hc
  have hc0 : 0 < c := by positivity
  have height_bound_prod : ∏ k, lam k / (2 * n * 2 ^ n) = (∏ k, matrix_vector_height M (Pi.single k 1)) / c ^ n := by
    have h : ∀ k, lam k / (2 * n * 2 ^ n) = matrix_vector_height M (Pi.single k 1) / c := fun k => by
      simp only [homogeneous_pred, hc]
      rw [div_div]
      congr 1
      ring
    simp only [h, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hP : 0 < ∏ k, matrix_vector_height M (Pi.single k 1) := Finset.prod_pos fun k _ => hpos k
  have dif_105 : ∏ w : InfinitePlace F, w (G w).det ^ w.mult ≤
      Real.exp (∑ w : InfinitePlace F, w.mult * o' w) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg w.1 _) _)
      fun w _ => ?_
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (AbsoluteValue.nonneg w.1 _) (hI w (τ w)) _
  have hD0 : (0 : ℝ) < |(discr F : ℝ)| := by exact_mod_cast abs_pos.2 (discr_ne_zero F)
  have hD : 0 < Real.sqrt |(discr F : ℝ)| ^ n * Real.exp (∑ w ∈ T, o w) := by positivity
  have h_loc_3471 : ((∏ k, matrix_vector_height M (Pi.single k 1)) / c ^ n) ^ finrank ℚ F ≤
      Real.exp (∑ w : InfinitePlace F, w.mult * o' w) *
        (Real.sqrt |(discr F : ℝ)| ^ n * Real.exp (∑ w ∈ T, o w)) := by
    rw [← height_bound_prod]
    refine height_bound_scaled_monomial.trans ?_
    have hA : 0 ≤ ∏ w : InfinitePlace F, w (G w).det ^ w.mult :=
      Finset.prod_nonneg fun w _ => pow_nonneg (AbsoluteValue.nonneg w.1 _) _
    calc _ ≤ (∏ w : InfinitePlace F, w (G w).det ^ w.mult) *
          (Real.sqrt |(discr F : ℝ)| ^ n * Real.exp (∑ w ∈ T, o w)) :=
          mul_le_mul_of_nonneg_left hcov hA
      _ ≤ _ := mul_le_mul_of_nonneg_right dif_105 hD.le
  have exh_100 := Real.log_le_log (pow_pos (div_pos hP (pow_pos hc0 _)) _) h_loc_3471
  rw [Real.log_pow, Real.log_div hP.ne' (pow_pos hc0 _).ne', Real.log_pow,
    Real.log_prod (fun k _ => (hpos k).ne'), Real.log_mul (Real.exp_pos _).ne' hD.ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
    Real.log_pow, Real.log_sqrt (abs_nonneg _)] at exh_100
  have hlo_101 := h_le_6141 F n (card ι) hn hnm
  rw [← hc] at hlo_101
  have e1 : (finrank ℚ F : ℝ) * (∑ k, Real.log (matrix_vector_height M (Pi.single k 1)) - n * Real.log c) =
      finrank ℚ F * ∑ k, Real.log (matrix_vector_height M (Pi.single k 1)) -
        finrank ℚ F * n * Real.log c := by ring
  have e2 : (n : ℝ) * (Real.log |(discr F : ℝ)| / 2) = n / 2 * Real.log |(discr F : ℝ)| := by ring
  linarith

end w_arith.FixedDegree_1
