module
public import P.RowPolynomialDegreeLeOne_M23811
public import P.PairedWeightedOrderEstimates_M58930
public import P.ExistsMarkedCurveFamily_M13905

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PolynomialMatrixGroup
open Ari_102 Ari_102.weighted_atlas_transform Ari_102.PrimeLocalAnalysis ExtendedRiemannHypothesis_1.ring_lift_compatible

variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem transform_symmetric_power_family (g : GL (Fin 2) K) (a : Inv_100 M) (e : ℕ) :
    (a.transform_siegel_family e).map (symmetric_power_matrix (g : Matrix (Fin 2) (Fin 2) K) e) ≤
      Inv_100.transform_siegel_family (fun e => (a e).map (symmetric_power_matrix (g : Matrix (Fin 2) (Fin 2) K) e)) e := by
  rw [MatrixPolynomials.transform_eq_supremum_family, Fin_101.map_isup]
  refine iSup_le fun x => ?_
  obtain ⟨⟨q, m⟩, hq⟩ := x
  simp only [MatrixPolynomials.exists_marked_curve_family]
  have h_loc_21243 : rectangular_polynomial_matrix q e (e + m) * symmetric_power_matrix ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e =
      symmetric_power_matrix ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) (e + m) *
        rectangular_polynomial_matrix (submatrix_linear_map m (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 1) q) e
          (e + m) := by
    have exists_weighted_homogeneous_monic_relation := nat_degree_submatrix_linear_map_le (D := m) (row_polynomial_degree_le_one (g : Matrix (Fin 2) (Fin 2) K) 0)
      (row_polynomial_degree_le_one (g : Matrix (Fin 2) (Fin 2) K) 1) q
    rw [row_substitution_eq_sum _ (by omega), show e + m - e = m by omega]
    have := submatrix_action_inverse g⁻¹ (D := m) (u := q) hq.minpoly_nat_degree_le_of_size
    rw [inv_inv] at this
    rw [this]
  rw [MatrixPolynomials.symmetric_power_inverse_action, int_102.Sub.matrix_pullback_comp, h_loc_21243, ← int_102.Sub.matrix_pullback_comp,
    ← MatrixPolynomials.symmetric_power_inverse_action]
  exact MatrixPolynomials.coefficient_matrix_bound (a := fun e => (a e).map (symmetric_power_matrix (g : Matrix (Fin 2) (Fin 2) K) e))
    (symmetric_power_entry_eq_coeff g hq) rfl

theorem symmetric_power_family_map (g : GL (Fin 2) K) (a : Inv_100 M) (e : ℕ) :
    (a.transform_siegel_family e).map (symmetric_power_matrix (g : Matrix (Fin 2) (Fin 2) K) e) =
      Inv_100.transform_siegel_family (fun e => (a e).map (symmetric_power_matrix (g : Matrix (Fin 2) (Fin 2) K) e)) e := by
  refine le_antisymm (transform_symmetric_power_family g a e) ?_
  have h1 := transform_symmetric_power_family g⁻¹ (fun e => (a e).map (symmetric_power_matrix (g : Matrix (Fin 2) (Fin 2) K) e)) e
  have h2 : (fun e => ((a e).map (symmetric_power_matrix (g : Matrix (Fin 2) (Fin 2) K) e)).map
      (symmetric_power_matrix ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e)) = a := by
    funext e
    rw [int_102.Sub.ring_map_comp_compatible, ← symmetric_power_matrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, symmetric_power_matrix_one,
      int_102.Sub.map_one_1]
  simp only [h2] at h1
  calc Inv_100.transform_siegel_family (fun e => (a e).map (symmetric_power_matrix (g : Matrix (Fin 2) (Fin 2) K) e)) e
      = ((Inv_100.transform_siegel_family (fun e => (a e).map (symmetric_power_matrix (g : Matrix (Fin 2) (Fin 2) K) e)) e).map
          (symmetric_power_matrix ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e)).map
          (symmetric_power_matrix (g : Matrix (Fin 2) (Fin 2) K) e) := by
        rw [int_102.Sub.ring_map_comp_compatible, ← symmetric_power_matrix_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, symmetric_power_matrix_one,
          int_102.Sub.map_one_1]
    _ ≤ (a.transform_siegel_family e).map (symmetric_power_matrix (g : Matrix (Fin 2) (Fin 2) K) e) := int_102.Sub.map_monomial_1 _ h1

theorem matrix_row_polynomial_transform (α β : GL (Fin 2) K) {F G F' G' : K[X]} {δ : ℕ} (hF : F.natDegree ≤ δ)
    (hG : G.natDegree ≤ δ)
    (hF' : F' = C ((α⁻¹ : GL (Fin 2) K) 1 0) * submatrix_linear_map δ (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
        (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 1) G +
      C ((α⁻¹ : GL (Fin 2) K) 1 1) * submatrix_linear_map δ (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
        (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 1) F)
    (hG' : G' = C ((α⁻¹ : GL (Fin 2) K) 0 0) * submatrix_linear_map δ (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
        (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 1) G +
      C ((α⁻¹ : GL (Fin 2) K) 0 1) * submatrix_linear_map δ (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
        (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 1) F)
    (a : Inv_100 M) (e : ℕ) :
    (transform_siegel_family_1 F G δ a e).map (symmetric_power_matrix (β : Matrix (Fin 2) (Fin 2) K) e) =
      transform_siegel_family_1 F' G' δ (fun n => (a n).map (symmetric_power_matrix (α : Matrix (Fin 2) (Fin 2) K) n)) e := by
  subst hF' hG'
  simp only [transform_siegel_family_1, Fin_101.map_isup, int_102.Sub.ring_map_comp_compatible]
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
    have hd := nat_degree_submatrix_linear_map_le (D := e - (δ * (n - 1) + 1))
      (row_polynomial_degree_le_one (β : Matrix (Fin 2) (Fin 2) K) 0) (row_polynomial_degree_le_one (β : Matrix (Fin 2) (Fin 2) K) 1) u
    refine le_iSup_of_le n (le_iSup_of_le (submatrix_linear_map (e - (δ * (n - 1) + 1)) (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
      (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 1) u) (le_iSup_of_le (by omega) (le_of_eq ?_)))
    rw [symmetric_power_mul_polynomial α β hF hG hu]
  · refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
    have hd := nat_degree_submatrix_linear_map_le (D := e - (δ * (n - 1) + 1))
      (row_polynomial_degree_le_one ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
      (row_polynomial_degree_le_one ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u
    have hu2 : (submatrix_linear_map (e - (δ * (n - 1) + 1)) (matrix_row_polynomial ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
        (matrix_row_polynomial ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u).natDegree + (δ * (n - 1) + 1) ≤ e := by
      omega
    refine le_iSup_of_le n (le_iSup_of_le _ (le_iSup_of_le hu2 (le_of_eq ?_)))
    rw [symmetric_power_mul_polynomial α β hF hG hu2, submatrix_action_inverse β (by omega)]


theorem exists_gl_smul_zero [DecidableEq K] (t : OnePoint K) :
    ∃ g : GL (Fin 2) K, g • ((0 : K) : OnePoint K) = t := by
  cases t with
  | infty =>
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [Matrix.det_fin_two]), ?_⟩
    rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
  | coe v =>
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, v; 0, 1] (by simp [Matrix.det_fin_two]), ?_⟩
    rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem weighted_order_empty {ι : Type} (a : ι → ℕ) (b l : ι → OnePoint K) (f g : K[X]) :
    weighted_order_difference a ∅ b l f g = -(2 * (polynomial_pair_index f g : ℤ)) := by
  simp [weighted_order_difference]

theorem unit_weight_eq_sub_twice_index (a : Unit → ℕ) (b l : Unit → OnePoint K) (f g : K[X]) :
    weighted_order_difference a Finset.univ b l f g = submodule_le_of_prime_scale (a ()) (b ()) (l ()) f g - 2 * (polynomial_pair_index f g : ℤ) := by
  simp [weighted_order_difference]

theorem projective_combination_ne_zero_1 {f g : K[X]} (h : IsCoprime f g) (hδ : 1 ≤ polynomial_pair_index f g) (l : OnePoint K) :
    projective_polynomial_combination l f g ≠ 0 := by
  have key : ¬ (f.natDegree = 0 ∧ g.natDegree = 0) := by
    rintro ⟨h1, h2⟩
    simp [polynomial_pair_index, h1, h2] at hδ
  intro h0
  cases l with
  | infty =>
    have hf : f = 0 := h0
    subst hf
    exact key ⟨natDegree_zero, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 h)⟩
  | coe v =>
    have hg : g = C v * f := sub_eq_zero.1 h0
    subst hg
    have h1 := natDegree_eq_zero_of_isUnit (isCoprime_self.1 h.of_mul_right_right)
    exact key ⟨h1, Nat.le_zero.1 ((natDegree_C_mul_le v f).trans h1.le)⟩

theorem coefficient_submodule_compatibility {f g f' g' : K[X]} {b l b' l' : OnePoint K} (h : projective_polynomial_combination l f g ≠ 0)
    (h' : projective_polynomial_combination l' f' g' ≠ 0)
    (hc : submodule_le_of_prime_scale (finite_place_order b (polynomial_pair_index f g) (projective_polynomial_combination l f g) + finite_place_order b' (polynomial_pair_index f' g') (projective_polynomial_combination l' f' g')) b l f g =
      submodule_le_of_prime_scale (finite_place_order b (polynomial_pair_index f g) (projective_polynomial_combination l f g) + finite_place_order b' (polynomial_pair_index f' g') (projective_polynomial_combination l' f' g')) b' l' f' g') :
    finite_place_order b (polynomial_pair_index f g) (projective_polynomial_combination l f g) = finite_place_order b' (polynomial_pair_index f' g') (projective_polynomial_combination l' f' g') := by
  simp only [submodule_le_of_prime_scale, h, h', ite_false] at hc
  rw [min_eq_right (by push_cast; omega), min_eq_right (by push_cast; omega)] at hc
  omega

end ExtendedRiemannHypothesis_1.PolynomialMatrixGroup
