module
public import P.PairSubspaceProjection_M37875
public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.TendstoNormalizedDepthWeight_M17947
public import P.MemBotOfEmptyVariables_M47759
public import P.SmulEqLeftMulMatrix_M44585
public import P.AlgebraicIndependentOfAdjoinEqTop_M59505

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial.ArithmeticHypotheses

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem step_eq_bot_of_large {z : M.F} {local_pair_relation : ℕ} (hz : is_bounded_integral_filtration z local_pair_relation) {a : ℝ} (ha : (local_pair_relation : ℝ) + 1 ≤ a) :
    z.step a = ⊥ := by
  have h := z.anti ha
  rw [hz.2.2] at h
  exact le_bot_iff.1 h

theorem step_eq_top_of_small {z : M.F} {local_pair_relation : ℕ} (hz : is_bounded_integral_filtration z local_pair_relation) {a : ℝ} (ha : a ≤ -(local_pair_relation : ℝ)) :
    z.step a = ⊤ := by
  have h := z.anti ha
  rw [hz.2.1] at h
  exact top_le_iff.1 h

theorem step_sum_shift (z : M.F) (local_pair_relation q : ℕ) (a : ℝ) :
    (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step a = deriv_eq_sum_of_weighted_sum fun i : Fin q => z.step (a - (i : ℕ) - local_pair_relation) := by
  rw [step_eq_sum_shifted_steps]
  congr 1

theorem monomial_matrix_apply (k e q : ℕ) (y : Fin e → M.W) (i : Fin q) :
    arithmeticAction_1 M.W (rectangular_polynomial_matrix ((X : K[X]) ^ k) e q) y i =
      if h : k ≤ (i : ℕ) ∧ (i : ℕ) - k < e then y ⟨(i : ℕ) - k, h.2⟩ else 0 := by
  rw [binary_map_apply_eq_sum]
  simp only [rectangular_polynomial_matrix, ← pow_add, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - k, h.2⟩]
    · rw [if_pos (by simp only; omega), one_smul]
    · intro j _ hj
      rw [if_neg, zero_smul]
      intro hij
      apply hj
      ext
      simp only
      omega
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg, zero_smul]
    intro hij
    exact h ⟨by omega, by have := j.isLt; omega⟩

theorem eq_zero_of_const_mem_bot {S : M.Sub Unit} (hS : S = ⊥) {w : M.W} (hw : (fun _ : Unit => w) ∈ S.1) :
    w = 0 := by
  subst hS
  exact congrFun (int_102.Sub.mem_bot_of_empty_variables.1 hw) ()

theorem local_pair_basis_comparison {z : M.F} {local_pair_relation : ℕ} (hz : is_bounded_integral_filtration z local_pair_relation) {q c : ℕ} (hc : 2 * local_pair_relation ≤ c) (h_loc_4405 : c ≤ q) :
    (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step (c : ℝ) = pair_subspace_projection q local_pair_relation (c - 2 * local_pair_relation) (exists_common_integral_basis z local_pair_relation) := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 * local_pair_relation := ⟨c - 2 * local_pair_relation, by omega⟩
  rw [Nat.add_sub_cancel]
  unfold pair_subspace_projection exists_common_integral_basis
  rw [step_sum_shift, step_eq_sum_shifted_steps]
  apply int_102.Sub.ext_apply_of_mem
  intro x
  rw [weighted_atlas_transform.mem_coordinate_product_iff, int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem]
  constructor
  · intro hx
    refine ⟨arithmeticAction_1 M.W (rectangular_polynomial_matrix ((X : K[X]) ^ k) (2 * local_pair_relation) q)
      (fun j => if h : k + (j : ℕ) < q then x ⟨k + j, h⟩ else 0), ?_,
      fun i => if k + 2 * local_pair_relation ≤ (i : ℕ) then x i else 0, ?_, ?_⟩
    · refine Submodule.mem_map_of_mem ((weighted_atlas_transform.mem_coordinate_product_iff _ _).2 fun j => ?_)
      have h : k + (j : ℕ) < q := by have := j.isLt; omega
      have hj := hx ⟨k + j, h⟩
      have e : ((k + 2 * local_pair_relation : ℕ) : ℝ) - (((⟨k + j, h⟩ : Fin q) : ℕ) : ℝ) - local_pair_relation = local_pair_relation - ((j : ℕ) : ℝ) := by
        push_cast
        ring
      rw [e] at hj
      simpa only [dif_pos h] using hj
    · rw [weighted_atlas_transform.mem_coordinate_product_iff]
      intro i
      by_cases hi : k + 2 * local_pair_relation ≤ (i : ℕ)
      · have hle : ((k + 2 * local_pair_relation : ℕ) : ℝ) - ((i : ℕ) : ℝ) ≤ 0 := by
          have : ((k + 2 * local_pair_relation : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hi
          linarith
        rw [Mri_100.zero_step, if_pos hle]
        exact int_102.Sub.subfield_condition_top _
      · simp only [if_neg hi]
        exact Submodule.zero_mem _
    · funext i
      rw [Pi.add_apply, monomial_matrix_apply]
      by_cases hi : k + 2 * local_pair_relation ≤ (i : ℕ)
      · rw [dif_neg (by omega), if_pos hi, zero_add]
      · rw [if_neg hi, add_zero]
        by_cases hk : k ≤ (i : ℕ)
        · rw [dif_pos ⟨hk, by omega⟩, dif_pos (by omega)]
          congr 1
          ext
          simp only
          omega
        · rw [dif_neg (by omega)]
          refine (eq_zero_of_const_mem_bot (step_eq_bot_of_large hz ?_) (hx i)).symm
          have : ((i : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : (i : ℕ) + 1 ≤ k)
          push_cast
          linarith
  · rintro ⟨u, hu, w, hw, rfl⟩ i
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hu
    rw [weighted_atlas_transform.mem_coordinate_product_iff] at hy hw
    have hsplit : (fun _ : Unit => (arithmeticAction_1 M.W (rectangular_polynomial_matrix ((X : K[X]) ^ k) (2 * local_pair_relation) q) y + w) i) =
        (fun _ : Unit => arithmeticAction_1 M.W (rectangular_polynomial_matrix ((X : K[X]) ^ k) (2 * local_pair_relation) q) y i) + fun _ : Unit => w i := rfl
    rw [hsplit]
    refine Submodule.add_mem _ ?_ ?_
    · rw [monomial_matrix_apply]
      split_ifs with h
      · have h_loc_23498 := hy ⟨(i : ℕ) - k, h.2⟩
        have e : (local_pair_relation : ℝ) - (((⟨(i : ℕ) - k, h.2⟩ : Fin (2 * local_pair_relation)) : ℕ) : ℝ) =
            ((k + 2 * local_pair_relation : ℕ) : ℝ) - ((i : ℕ) : ℝ) - local_pair_relation := by
          simp only [Nat.cast_sub h.1]
          push_cast
          ring
        rw [e] at h_loc_23498
        exact h_loc_23498
      · exact Submodule.zero_mem _
    · have hle : (0 : M.F).step (((k + 2 * local_pair_relation : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ≤
          z.step (((k + 2 * local_pair_relation : ℕ) : ℝ) - ((i : ℕ) : ℝ) - local_pair_relation) := by
        rw [Mri_100.zero_step]
        split_ifs with h0
        · rw [step_eq_top_of_small hz (by linarith)]
        · exact bot_le
      exact int_102.Sub.subobject_le_iff.1 hle _ (hw i)

theorem shifted_filtration_step_ceil {z : M.F} {local_pair_relation : ℕ} (hz : is_bounded_integral_filtration z local_pair_relation) (q : ℕ) (a : ℝ) :
    (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step a = (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [step_sum_shift, step_sum_shift]
  congr 1
  funext i
  rw [hz.1 (a - ((i : ℕ) : ℝ) - local_pair_relation), hz.1 (((⌈a⌉ : ℤ) : ℝ) - ((i : ℕ) : ℝ) - local_pair_relation)]
  simp only [Int.ceil_sub_natCast, Int.ceil_intCast]

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial.ArithmeticHypotheses
