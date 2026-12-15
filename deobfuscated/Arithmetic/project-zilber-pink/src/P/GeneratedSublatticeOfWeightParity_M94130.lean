module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.SublatticeWeightTop_M83406
public import P.ExistsBoundAfterMatrixMap_M80787
public import P.ExistsFiniteFiberOffExceptionalSet_M49581
public import P.IsUnitOfSpecializedBlockMatrix_M20613
public import P.ArithmeticCompatibilityOfThreeComparis_M54693
public import P.MatrixMulActionEqCompApply_M68111

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102
namespace GaloisSubgroup
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

def fin_succ_equiv_unit_sum (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv u := by rcases u with _ | j <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem reindexing_matrix_mul_symm {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σ : ι ≃ κ) : reindexing_matrix L σ * reindexing_matrix L σ.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, reindexing_matrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ.symm k')]
  · by_cases hk : k = k'
    · simp [hk]
    · simp [hk, Ne.symm hk]
  · intro i _ hi
    have : σ.symm k' ≠ i := fun h' => hi h'.symm
    simp [this]
  · simp

omit [NumberField L] [IsGalois ℚ L] in
theorem map_matrix_eq_linear_form_matrix (e : ℕ) :
    reindexing_matrix L (fin_succ_equiv_unit_sum e).symm * (inr_matrix Unit (Fin e)).map (Int.castRingHom L) = weighted_atlas_transform.linear_form_mul_matrix (1 : L) 0 e := by
  ext i j
  simp only [Matrix.mul_apply, reindexing_matrix, inr_matrix, Matrix.map_apply, weighted_atlas_transform.linear_form_mul_matrix, Fintype.sum_sum_type]
  cases i using Fin.cases with
  | zero =>
    simp [fin_succ_equiv_unit_sum]
    exact (ite_self _).symm
  | succ i =>
    simp [fin_succ_equiv_unit_sum]
    by_cases hij : j = i
    · subst hij; simp
    · have eva_108 : (i : ℕ) ≠ j := fun h' => hij (Fin.ext h').symm
      simp [hij, eva_108]

omit [NumberField L] [IsGalois ℚ L] in
theorem matrix_eq_binary_monomial_row (e : ℕ) :
    (left_projection_matrix Unit (Fin e)).map (Int.castRingHom L) * reindexing_matrix L (fin_succ_equiv_unit_sum e) = weighted_atlas_transform.binary_monomial_row ((0 : L), (1 : L)) (e + 1) := by
  ext u i
  simp only [Matrix.mul_apply, reindexing_matrix, left_projection_matrix, Matrix.map_apply, weighted_atlas_transform.binary_monomial_row, Fintype.sum_sum_type]
  cases i using Fin.cases with
  | zero => simp [fin_succ_equiv_unit_sum]
  | succ i => simp [fin_succ_equiv_unit_sum]

theorem generated_sublattice_of_weight_parity {k : ℕ} (E : h.IntegralUnimodularLifts k) (e : ℕ) : h.W.GeneratedSublattice (E.map_111 e) := by
  unfold weighted_atlas_transform.Data_1.map_111
  exact weighted_atlas_transform.PolynomialMatrices_2.generated_sublattice_finset_inf fun v =>
    int_102.GeneratedSublattice.map _ (weighted_atlas_transform.PolynomialMatrixFamilies.generated_sublattice_product fun _ => (E.fin v).2 _)

theorem exists_statistic_increment_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k), E.uniform_polynomial_criterion (0, 1) → ∀ e : ℕ,
    h.finite_model_statistic (E.map_111 (e + 1)) ≤ h.finite_model_statistic (E.map_111 e) + h.finite_model_statistic ((E.map_111 (e + 1)).map (weighted_atlas_transform.binary_monomial_row ((0 : L), (1 : L)) (e + 1))) +
      c * ((e : ℝ) + 1) * Real.log (2 * ((e : ℝ) + 1)) := by
  refine ⟨1, zero_le_one, fun {k} E h₀ e => ?_⟩
  have hw := generated_sublattice_of_weight_parity h E (e + 1)
  set S := E.map_111 (e + 1) with hS
  set σ := fin_succ_equiv_unit_sum e
  have h_loc_2631 : h.W.GeneratedSublattice (S.map (reindexing_matrix L σ)) := int_102.GeneratedSublattice.map _ hw
  have h_loc_11894 := h.toExt.corrected_statistic_le_inr_statistic_add_error (κ := Unit) (κ' := Fin e) (S.map (reindexing_matrix L σ)) h_loc_2631
  have twisted_real_part_cosine_bound : h.finite_model_statistic (S.map (reindexing_matrix L σ)) = h.finite_model_statistic S := h.toExt.statistic_reindex σ S hw
  have residue_pair_value_1 : E.uniform_polynomial_criterion (0, -(1 : L)) := by
    refine ⟨by simp, fun v => ?_⟩
    have := h₀.2 v
    simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, mul_zero, zero_add, mul_one, mul_neg] at this ⊢
    exact neg_ne_zero.mpr this
  have hcomap : (S.map (reindexing_matrix L σ)).exi_108 ((inr_matrix Unit (Fin e)).map (Int.castRingHom L)) = E.map_111 e := by
    rw [int_102.Sub.map_eq_comap_of_inverse_2 (reindexing_matrix_mul_symm σ)
      (by simpa using reindexing_matrix_mul_symm (L := L) σ.symm), int_102.Sub.matrix_pullback_comp,
      map_matrix_eq_linear_form_matrix, hS]
    exact E.toData_1.pullback_degree_filtration_eq residue_pair_value_1 e
  have is_unit_of_matrix_base_change : (S.map (reindexing_matrix L σ)).map ((left_projection_matrix Unit (Fin e)).map (Int.castRingHom L)) =
      S.map (weighted_atlas_transform.binary_monomial_row ((0 : L), (1 : L)) (e + 1)) := by
    rw [int_102.Sub.ring_map_comp_compatible, matrix_eq_binary_monomial_row]
  rw [hcomap, is_unit_of_matrix_base_change, twisted_real_part_cosine_bound] at h_loc_11894
  have h_loc_6126 : 0 ≤ h.A.local_component_lifting (derivation_frame_base_change h.ω (toPol_101 (left_projection_matrix Unit (Fin e)))) (h.e (Unit ⊕ Fin e) (S.map (reindexing_matrix L σ))) /
      Fintype.card h.D :=
    div_nonneg (FiniteMatrixWeights.local_component_lifting_nonneg_1 _ (h.generated_sublattice_restrict_scalars _ h_loc_2631)) (Nat.cast_nonneg _)
  have hcard : (Fintype.card (Unit ⊕ Fin e) : ℝ) = (e : ℝ) + 1 := by
    simp [Fintype.card_sum]; ring
  rw [hcard] at h_loc_11894
  have he : (0 : ℝ) ≤ (e : ℝ) + 1 := by positivity
  have exh_100 : Real.log 2 ≤ Real.log (2 * ((e : ℝ) + 1)) :=
    Real.log_le_log (by norm_num) (by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  have := mul_le_mul_of_nonneg_left exh_100 he
  nlinarith

end GaloisSubgroup
end com_125.Field
