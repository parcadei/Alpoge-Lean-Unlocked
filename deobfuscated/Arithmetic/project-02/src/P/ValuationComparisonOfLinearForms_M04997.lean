import P.ExistsChartForParameterFiber_M53953
import P.EffectiveFormBoundMono_M13607

noncomputable section

namespace w_arith.ExtensionMatrices.small_row_combination

open AbcStatement_1 Matrix w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound w_arith.V.EffectiveHeightBounds w_arith.Variants_1.residue_model_polynomial_vector_condition

variable {X : AnalyticLocalSection} (A : LocalDerivationBasis X)

def valuation_comparison_of_linear_forms (X : AnalyticLocalSection) (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) : Fin (X.m + X.s) → X.K :=
  Fin.append (Function.update (X.c ∘ X.j) k f) I

@[simp] theorem linear_form_tuple_cast_add (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) :
    valuation_comparison_of_linear_forms X k f I (Fin.castAdd X.s k) = f := by
  simp [valuation_comparison_of_linear_forms]

theorem linear_form_cast_add {k i : Fin X.m} (h : i ≠ k) (f : X.K) (I : Fin X.s → X.K) :
    valuation_comparison_of_linear_forms X k f I (Fin.castAdd X.s i) = X.c (X.j i) := by
  simp [valuation_comparison_of_linear_forms, h]

@[simp] theorem linear_form_tuple_nat_add (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) (b : Fin X.s) :
    valuation_comparison_of_linear_forms X k f I (Fin.natAdd X.m b) = I b := by
  simp [valuation_comparison_of_linear_forms]

theorem iterated_derivation_constant (r : Fin (X.m + X.s)) (i : Fin X.m) :
    A.aev_100 r (X.c (X.j i)) = if r = Fin.castAdd X.s i then 1 else 0 := by
  simpa [exists_geometric_bound_of_generators, AnalyticLocalSection.y] using A.dual r (Fin.castAdd X.s i)

theorem coordinate_derivation_eq_delta (r : Fin (X.m + X.s)) (i : Fin X.m ⊕ Fin X.s) :
    A.aev_100 r (X.y i) = if r = finSumFinEquiv i then 1 else 0 := by
  simpa [exists_geometric_bound_of_generators] using A.dual r (finSumFinEquiv i)

include A in
theorem derivation_coordinate_eq_zero (a : Fin X.s) (i : Fin X.m) : X.D a (X.c (X.j i)) = 0 := by
  rw [← A.vertical a, iterated_derivation_constant, if_neg]
  intro h
  have hi := i.isLt
  have h' := congrArg Fin.val h
  simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h'
  omega

def rational_coordinate_matrix_1 (u : Fin (X.m + X.s) → X.K) : Matrix (Fin (X.m + X.s)) (Fin (X.m + X.s)) ℚ :=
  Matrix.of fun r i => X.z.val (A.aev_100 r (u i) / u i)

def section_coordinate_matrix (X : AnalyticLocalSection) (I : Fin X.s → X.K) : Matrix (Fin X.s) (Fin X.s) ℚ := Matrix.of fun a b => X.row X.D (I b) a

theorem jacobian_eq_matrix_det {u : Fin (X.m + X.s) → X.K} (hu : ∀ r i, A.aev_100 r (u i) / u i ∈ X.z.A) :
    X.z.val (der_108 (⇑A.aev_100) u) = (rational_coordinate_matrix_1 A u).det := by
  unfold der_108
  rw [AlgebraicComputation.det_mem_and_map_1 X.z (Matrix.of fun r i => A.aev_100 r (u i) / u i) fun r i => hu r i]
  rfl

theorem residue_jacobian_eq_det {I : Fin X.s → X.K} (hI : ∀ a b, X.D a (I b) / I b ∈ X.z.A) :
    X.z.val (der_108 X.D I) = (section_coordinate_matrix X I).det := by
  unfold der_108
  rw [AlgebraicComputation.det_mem_and_map_1 X.z (Matrix.of fun a b => X.D a (I b) / I b) fun a b => hI a b]
  rfl

theorem transformed_jacobian_factorization (hS : number_field_tower_condition) (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) (c : Fin X.s → ℚ)
    (hc : ∀ b, X.row A.aev_100 (I b) (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D (I b) a = 0) :
    (rational_coordinate_matrix_1 A (valuation_comparison_of_linear_forms X k f I)).det = (∏ i ∈ Finset.univ.erase k, X.z.val (X.c (X.j i))⁻¹) * (section_coordinate_matrix X I).det *
      (X.row A.aev_100 f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) := by
  have h1 : ∀ i ≠ k, ∀ r, rational_coordinate_matrix_1 A (valuation_comparison_of_linear_forms X k f I) r (Fin.castAdd X.s i) =
      if r = Fin.castAdd X.s i then X.z.val (X.c (X.j i))⁻¹ else 0 := by
    intro i hi r
    simp only [rational_coordinate_matrix_1, Matrix.of_apply, linear_form_cast_add hi, iterated_derivation_constant]
    split_ifs <;> simp [AlgebraicComputation.place_val_zero]
  have h2 : ∀ b, rational_coordinate_matrix_1 A (valuation_comparison_of_linear_forms X k f I) (Fin.castAdd X.s k) (Fin.natAdd X.m b) +
      ∑ a, c a * rational_coordinate_matrix_1 A (valuation_comparison_of_linear_forms X k f I) (Fin.natAdd X.m a) (Fin.natAdd X.m b) = 0 := by
    intro b
    simpa [rational_coordinate_matrix_1, AnalyticLocalSection.row, A.vertical] using hc b
  have hsub : (rational_coordinate_matrix_1 A (valuation_comparison_of_linear_forms X k f I)).submatrix (Fin.natAdd X.m) (Fin.natAdd X.m) = section_coordinate_matrix X I := by
    ext a b
    simp [rational_coordinate_matrix_1, section_coordinate_matrix, AnalyticLocalSection.row, A.vertical]
  rw [hS ℚ X.m X.s k _ _ c h1 h2, hsub]
  congr 1
  simp [rational_coordinate_matrix_1, AnalyticLocalSection.row, A.vertical]

include A in
theorem jacobian_eq_zero_of_constant_coordinate (v : Fin X.s → X.K) (b : Fin X.s) (i : Fin X.m) (wed_100 : v b = X.c (X.j i)) :
    der_108 X.D v = 0 := by
  unfold der_108
  exact Matrix.det_eq_zero_of_column_eq_zero b fun a => by simp [wed_100, derivation_coordinate_eq_zero A]

theorem jacobian_ne_zero_of_nonzero_parameters (hT : ∀ b, X.T b ≠ 0) : der_108 X.D X.T ≠ 0 := by
  have h : (Matrix.of fun a b => X.D a (X.T b) / X.T b) = Matrix.diagonal fun b => (X.T b)⁻¹ := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [X.dual]
    · simp [X.dual, hab]
  unfold der_108
  rw [h, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun b _ => inv_ne_zero (hT b)

end w_arith.ExtensionMatrices.small_row_combination
