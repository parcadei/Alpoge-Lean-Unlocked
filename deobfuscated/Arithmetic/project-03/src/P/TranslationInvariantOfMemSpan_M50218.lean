module
public import P.AffineRatioCover_M61271
public import P.Jump_M35996
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype Matrix
open scoped Nat

namespace AnalyticLocalSection

variable {σ κ : Type}

def polynomial_coordinate_matrix {ι : Type} (T : Finset σ) (e : ι → MvPolynomial σ ℤ) (x : σ → ℂ) : Matrix ι T ℂ :=
  Matrix.of fun i j => aeval x (pderiv (j : σ) (e i))

theorem pderiv_det_eq_coordinate_det [DecidableEq σ] (T : Finset σ) (e : T → MvPolynomial σ ℤ) (x : σ → ℂ) :
    aeval x (Matrix.of fun i j : T => pderiv (j : σ) (e i)).det = (polynomial_coordinate_matrix T e x).det := by
  rw [AlgHom.map_det]
  rfl

theorem translation_invariant_of_mem_span [Fintype κ] {f : κ → MvPolynomial σ ℤ} {x : σ → ℂ}
    (hf : ∀ j, aeval x (f j) = 0) {F : MvPolynomial σ ℤ} (hF : F ∈ Ideal.span (Set.range f)) :
    aeval x F = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hF
  simp [map_sum, hf]

theorem aeval_pderiv_sum_mul_of_vanishing [Fintype κ] {c Q : κ → MvPolynomial σ ℤ} {x : σ → ℂ}
    (hQ : ∀ k, aeval x (Q k) = 0) (v : σ) :
    aeval x (pderiv v (∑ k, c k * Q k)) = ∑ k, aeval x (c k) * aeval x (pderiv v (Q k)) := by
  simp [map_sum, hQ]

theorem det_mul_eq_sum_submatrix {n m R : Type} [Fintype n] [DecidableEq n] [Fintype m] [CommRing R]
    (C : Matrix n m R) (D : Matrix m n R) :
    (C * D).det = ∑ s : n → m, (∏ i, C i (s i)) * (D.submatrix s id).det := by
  classical
  have height_bihomogeneous_le : C * D = fun i => ∑ k, C i k • D k := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply]
  calc (C * D).det = Matrix.detRowAlternating (fun i => ∑ k, C i k • D k) := by rw [← height_bihomogeneous_le]; rfl
    _ = ∑ s : n → m, Matrix.detRowAlternating (fun i => C i (s i) • D (s i)) :=
        (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).toMultilinearMap.map_sum _
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← smul_eq_mul]
        exact (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).toMultilinearMap.map_smul_univ
          (fun i => C i (s i)) (fun i => D (s i))

theorem coordinate_criterion_of_det_ne_zero [DecidableEq σ] [Fintype κ] {T : Finset σ} {f : κ → MvPolynomial σ ℤ}
    {x : σ → ℂ} (hf : ∀ j, aeval x (f j) = 0) {e : T → MvPolynomial σ ℤ}
    (he : ∀ i, e i ∈ Ideal.span (Set.range f)) (dif_105 : (polynomial_coordinate_matrix T e x).det ≠ 0) :
    ∃ s : T → κ, (polynomial_coordinate_matrix T (f ∘ s) x).det ≠ 0 := by
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.mp (he i)
  have hM : polynomial_coordinate_matrix T e x = Matrix.of (fun i k => aeval x (c i k)) * polynomial_coordinate_matrix T f x := by
    ext i j
    simp only [polynomial_coordinate_matrix, Matrix.of_apply, Matrix.mul_apply]
    rw [← hc i]
    exact aeval_pderiv_sum_mul_of_vanishing hf j
  rw [hM, det_mul_eq_sum_submatrix] at dif_105
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero dif_105
  exact ⟨s, right_ne_zero_of_mul hs⟩

theorem coordinate_criterion_restriction [DecidableEq σ] [Fintype κ] {T : Finset σ} {f : κ → MvPolynomial σ ℤ} {x : σ → ℂ}
    (hf : ∀ j, aeval x (f j) = 0) {e : T → MvPolynomial σ ℤ} {h : MvPolynomial σ ℤ}
    (hc : polynomial_chart_condition_at_point (Ideal.span (Set.range f)) T e h x) {s : T → κ} (hs : (polynomial_coordinate_matrix T (f ∘ s) x).det ≠ 0) :
    ∃ u : MvPolynomial σ ℤ, aeval x u ≠ 0 ∧ ∀ j, f j * u ∈ Ideal.span (Set.range (f ∘ s)) := by
  obtain ⟨he, hh, hx⟩ := hc
  rw [map_mul, pderiv_det_eq_coordinate_det] at hx
  have hhx : aeval x h ≠ 0 := left_ne_zero_of_mul hx
  have h_ne_zero_593 : (polynomial_coordinate_matrix T e x).det ≠ 0 := right_ne_zero_of_mul hx
  have hex : ∀ i, aeval x (e i) = 0 := fun i => translation_invariant_of_mem_span hf (he i)
  choose a ha using fun t : T =>
    Ideal.mem_span_range_iff_exists_fun.mp (hh _ (Ideal.subset_span ⟨s t, rfl⟩))
  set A : Matrix T T (MvPolynomial σ ℤ) := Matrix.of a with hA
  have hM : aeval x h • polynomial_coordinate_matrix T (f ∘ s) x = A.map (aeval x) * polynomial_coordinate_matrix T e x := by
    ext t j
    have hd := aeval_pderiv_sum_mul_of_vanishing (c := a t) hex j
    rw [ha t] at hd
    simp only [pderiv_mul, map_add, map_mul, hf, mul_zero, zero_add] at hd
    simpa [polynomial_coordinate_matrix, Matrix.mul_apply, hA] using hd
  have hδ : aeval x A.det ≠ 0 := by
    have dif_105 := congrArg Matrix.det hM
    rw [Matrix.det_smul, Matrix.det_mul] at dif_105
    rw [AlgHom.map_det]
    intro h0
    have h_loc_23187 : (A.map (aeval x)).det = 0 := h0
    rw [h_loc_23187, zero_mul] at dif_105
    exact mul_ne_zero (pow_ne_zero _ hhx) hs dif_105
  have h_loc_4851 : A *ᵥ e = fun t => h * f (s t) := by
    funext t
    simp only [Matrix.mulVec, dotProduct, hA, Matrix.of_apply]
    exact ha t
  have hmem : ∀ i, A.det * e i ∈ Ideal.span (Set.range (f ∘ s)) := by
    intro i
    have wed_100 : A.det * e i = (A.adjugate *ᵥ fun t => h * f (s t)) i := by
      rw [← h_loc_4851, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [wed_100]
    exact Ideal.sum_mem _ fun t _ =>
      Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩))
  refine ⟨A.det * h, by rw [map_mul]; exact mul_ne_zero hδ hhx, fun j => ?_⟩
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hh _ (Ideal.subset_span ⟨j, rfl⟩))
  have hsum : f j * (A.det * h) = ∑ i, b i * (A.det * e i) := by
    rw [show f j * (A.det * h) = A.det * (h * f j) by ring, ← hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hmem i)

theorem eval_map_int_coefficients (x : σ → ℂ) (P : MvPolynomial σ ℤ) : eval x (map_int_coefficients ℂ P) = aeval x P := by
  simp [map_int_coefficients, MvPolynomial.eval_map, MvPolynomial.aeval_def, algebraMap_int_eq]

end AnalyticLocalSection

open AnalyticLocalSection in
theorem linear_independence_at_prime_2 : affine_ratio_cover_of_prime_independence := by
  intro G G' hGG' h_arg_2650 g σ κ _ _ _ f T x hcard hf hfx ⟨e, h, hc⟩
  have dif_105 : (polynomial_coordinate_matrix T e x).det ≠ 0 := by
    have hx := hc.2.2
    rw [map_mul, pderiv_det_eq_coordinate_det] at hx
    exact right_ne_zero_of_mul hx
  obtain ⟨s, hs⟩ := coordinate_criterion_of_det_ne_zero hfx hc.1 dif_105
  obtain ⟨u, h_loc_24253, hu⟩ := coordinate_criterion_restriction hfx hc hs
  have hT : card (↥T) ≤ g + 1 := by
    have := T.card_le_univ
    simp only [Fintype.card_coe]
    omega
  obtain ⟨m, B, hBs, hAB, hB⟩ := h_arg_2650 (g + 1) σ κ Unit (↥T) (Matrix.of fun j _ => f j) (f ∘ s)
    ⟨by simp only [Fintype.card_unit]; omega, fun j _ => (bombieri_lang_height_conjecture_holds_1 σ σ g (g + 1) (f j) (f j)).1 (Nat.le_succ g) (hf j)⟩ hT
    (fun t => (bombieri_lang_height_conjecture_holds_1 σ σ g (g + 1) (f (s t)) (f (s t))).1 (Nat.le_succ g) (hf (s t)))
  have hunit : IsUnit ((G (g + 1))! : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have is_unit_of_matrix_base_change : ∀ P ∈ Ideal.span (Set.range (f ∘ s)), map_int_coefficients ℂ P ∈ ideal_of_integer_polynomials ℂ (f ∘ s) := by
    intro P hP
    have hP' := Ideal.mem_map_of_mem (map_int_coefficients ℂ) hP
    rwa [Ideal.map_span, ← Set.range_comp] at hP'
  obtain ⟨z, hz⟩ := hB ℂ hunit (fun _ => map_int_coefficients ℂ u) fun j => by
    have hj := is_unit_of_matrix_base_change _ (hu j)
    simpa [Matrix.mulVec, dotProduct] using hj
  have h1 := congrArg (fun v => eval x (v ())) hz
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, eval_map_int_coefficients] at h1
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ h_loc_24253)
  have hl' : aeval x (B () l) ≠ 0 := left_ne_zero_of_mul hl
  refine ⟨s, B () l, (bombieri_lang_height_conjecture_holds_1 σ σ _ _ (B () l) (B () l)).1 ?_ (hBs.2 () l), fun i => Ideal.subset_span ⟨s i, rfl⟩, fun F hF => ?_, ?_⟩
  · exact hGG'.le (hGG'.1.apply_le_iterate_succ (i := 1) (by simpa using hGG'.1.weight_lt_of_boundary_bound g)) (by norm_num)
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hF
    rw [Finset.mul_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    have hj := hAB j l
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton] at hj
    rw [show B () l * (c j * f j) = c j * (f j * B () l) by ring]
    exact Ideal.mul_mem_left _ _ hj
  · rw [map_mul, pderiv_det_eq_coordinate_det]
    exact mul_ne_zero hl' hs

end w_arith.number_field_absolute_value_condition_33
