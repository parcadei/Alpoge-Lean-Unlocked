module
public import P.PairSubspaceProjection_M37875
import P.EtaleSolutionProductRatio_M96269
import P.ExistsBoundAfterMatrixMap_M80787
import P.SmulEqLeftMulMatrix_M44585
import P.ArithmeticAction_M64373
import P.SubspaceBoundOfTrivialKernel_M29584
import P.TendstoNormalizedDepthWeight_M17947
import P.MatrixRowPowerShift_M73053

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial.ArithmeticHypotheses

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

variable {K : Type} [Field K] {M : Fin_101.{0} K}

namespace ArithmeticPolynomialData

theorem rank_subadditive {ι : Type} [Fintype ι] (X Y : M.Sub ι) :
    Fin_101.eta_100 (X ⊔ Y) + Fin_101.eta_100 (X ⊓ Y) = Fin_101.eta_100 X + Fin_101.eta_100 Y := by
  have e := Con_101.sym_101 X Y
  rw [Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier] at e
  exact e

theorem monomial_action_shift {local_pair_relation k q : ℕ} (x : Fin (2 * local_pair_relation) → M.W) (i : Fin (2 * local_pair_relation)) (hi : (i : ℕ) + k < q) :
    arithmeticAction_1 M.W (rectangular_polynomial_matrix ((X : K[X]) ^ k) (2 * local_pair_relation) q) x ⟨(i : ℕ) + k, hi⟩ = x i := by
  rw [binary_map_apply_eq_sum]
  simp only [rectangular_polynomial_matrix, ← pow_add, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · rw [if_pos (by omega), one_smul]
  · intro b _ hb
    have : (i : ℕ) + k ≠ k + (b : ℕ) := fun e => hb (Fin.ext (by omega))
    rw [if_neg this, zero_smul]
  · simp

theorem monomial_action_eq_zero {local_pair_relation k q : ℕ} (x : Fin (2 * local_pair_relation) → M.W) (j : Fin q) (hj : k + 2 * local_pair_relation ≤ (j : ℕ)) :
    arithmeticAction_1 M.W (rectangular_polynomial_matrix ((X : K[X]) ^ k) (2 * local_pair_relation) q) x j = 0 := by
  rw [binary_map_apply_eq_sum]
  simp only [rectangular_polynomial_matrix, ← pow_add, coeff_X_pow]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : (j : ℕ) ≠ k + (i : ℕ) := by have := i.isLt; omega
  rw [if_neg this, zero_smul]

theorem monomial_map_bot {local_pair_relation k q : ℕ} (h_le_5788 : k + 2 * local_pair_relation ≤ q) :
    int_102.Sub.exi_108 (rectangular_polynomial_matrix ((X : K[X]) ^ k) (2 * local_pair_relation) q) (⊥ : M.Sub (Fin q)) = ⊥ := by
  ext x
  rw [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.bot_val, int_102.Sub.bot_val, Submodule.mem_bot, Submodule.mem_bot]
  constructor
  · intro h
    funext i
    have hi : (i : ℕ) + k < q := by have := i.isLt; omega
    rw [← monomial_action_shift x i hi, h]
    rfl
  · intro h
    rw [h]
    funext j
    rw [binary_map_apply_eq_sum]
    simp

theorem monomial_inf_filtration_eq_bot {local_pair_relation k q : ℕ} :
    (⊤ : M.Sub (Fin (2 * local_pair_relation))).map (rectangular_polynomial_matrix ((X : K[X]) ^ k) (2 * local_pair_relation) q) ⊓
      (subspace_complexity_filtration (0 : M.F) q).step ((k + 2 * local_pair_relation : ℕ) : ℝ) = ⊥ := by
  ext y
  rw [int_102.Sub.inf_val, Submodule.mem_inf, int_102.Sub.variable_pow_eq_sum_iff_map, int_102.Sub.bot_val, Submodule.mem_bot, step_eq_sum_shifted_steps,
    com_125.mem_product_subspace_iff]
  constructor
  · rintro ⟨⟨x, -, rfl⟩, hT⟩
    funext j
    by_cases hj : k + 2 * local_pair_relation ≤ (j : ℕ)
    · exact monomial_action_eq_zero x j hj
    · have hpos : ¬ (((k + 2 * local_pair_relation : ℕ) : ℝ) - ((j : ℕ) : ℝ) ≤ 0) := by
        have : ((j : ℕ) : ℝ) < ((k + 2 * local_pair_relation : ℕ) : ℝ) := by exact_mod_cast (show (j : ℕ) < k + 2 * local_pair_relation by omega)
        linarith
      have h := hT j
      rw [Mri_100.zero_step, if_neg hpos, int_102.Sub.bot_val, Submodule.mem_bot] at h
      exact congrFun h ()
  · intro h
    subst h
    refine ⟨⟨0, Submodule.zero_mem _, ?_⟩, fun j => ?_⟩
    · funext j
      rw [binary_map_apply_eq_sum]
      simp
    · exact Submodule.zero_mem _

theorem even_shift_step_eq {local_pair_relation k q : ℕ} {Y : M.Sub (Fin q)}
    (hY : Y ≤ (⊤ : M.Sub (Fin (2 * local_pair_relation))).map (rectangular_polynomial_matrix ((X : K[X]) ^ k) (2 * local_pair_relation) q)) :
    Fin_101.eta_100 (Y ⊔ (subspace_complexity_filtration (0 : M.F) q).step ((k + 2 * local_pair_relation : ℕ) : ℝ)) =
      Fin_101.eta_100 Y + Fin_101.eta_100 ((subspace_complexity_filtration (0 : M.F) q).step ((k + 2 * local_pair_relation : ℕ) : ℝ)) := by
  have e := rank_subadditive Y ((subspace_complexity_filtration (0 : M.F) q).step ((k + 2 * local_pair_relation : ℕ) : ℝ))
  have hb : Y ⊓ (subspace_complexity_filtration (0 : M.F) q).step ((k + 2 * local_pair_relation : ℕ) : ℝ) = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf_right _ hY).trans (monomial_inf_filtration_eq_bot (local_pair_relation := local_pair_relation) (k := k) (q := q)).le)
  rw [hb, Fin_101.bottom_weight_eq_zero] at e
  linarith

end ArithmeticPolynomialData

theorem local_pair_rank_difference {local_pair_relation k q : ℕ} (h_le_5788 : k + 2 * local_pair_relation ≤ q) (A B : M.Sub (Fin (2 * local_pair_relation))) :
    Fin_101.eta_100 (pair_subspace_projection q local_pair_relation k A) - Fin_101.eta_100 (pair_subspace_projection q local_pair_relation k A ⊓ pair_subspace_projection q local_pair_relation k B) =
      Fin_101.eta_100 A - Fin_101.eta_100 (A ⊓ B) := by
  set φ := rectangular_polynomial_matrix ((X : K[X]) ^ k) (2 * local_pair_relation) q
  set T := (subspace_complexity_filtration (0 : M.F) q).step ((k + 2 * local_pair_relation : ℕ) : ℝ)
  have hU : ∀ C : M.Sub (Fin (2 * local_pair_relation)), C.map φ ≤ (⊤ : M.Sub (Fin (2 * local_pair_relation))).map φ :=
    fun C => int_102.Sub.map_monomial_1 φ le_top
  have exists_det_difference_representation := ArithmeticPolynomialData.monomial_map_bot (M := M) h_le_5788
  have e1 := ArithmeticPolynomialData.rank_subadditive (pair_subspace_projection q local_pair_relation k A) (pair_subspace_projection q local_pair_relation k B)
  have hsup : pair_subspace_projection q local_pair_relation k A ⊔ pair_subspace_projection q local_pair_relation k B = (A ⊔ B).map φ ⊔ T := by
    simp only [pair_subspace_projection]
    rw [int_102.Sub.subspace_correspondence_map_sup]
    rw [sup_sup_sup_comm, sup_idem]
  rw [hsup] at e1
  have e2 := ArithmeticPolynomialData.even_shift_step_eq (hU (A ⊔ B))
  have spe_100 : Fin_101.eta_100 (pair_subspace_projection q local_pair_relation k B) = Fin_101.eta_100 (B.map φ) + Fin_101.eta_100 T := ArithmeticPolynomialData.even_shift_step_eq (hU B)
  have finite_prime_condition_of_max_valuation_diff := ArithmeticPolynomialData.rank_subadditive A B
  rw [PolynomialMatrixAction.subspace_bound_of_trivial_kernel exists_det_difference_representation] at e2 spe_100
  linarith

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial.ArithmeticHypotheses
