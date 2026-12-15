module

public import P.ShiftedQuotientCoeffApply_M79036
public import P.ValueDirectSumGeLogCard_M55779
public import P.PeriodDiscriminantNeZero_M45787
public import P.MulVecInjectiveOfDetNeZero_M50673

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PrimePolynomialReduction

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

namespace vanishes_to_order

theorem mem_comap_bot_iff_action_eq_zero {R : Type} [CommRing R] {M : int_102.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (r : Matrix κ ι R) (x : ι → M.W) :
    x ∈ (int_102.Sub.exi_108 r (⊥ : M.Sub κ)).1 ↔ arithmeticAction_1 M.W r x = 0 := by
  rw [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.bot_val, Submodule.mem_bot]

theorem complementary_matrices_add (m : ℕ) : local_pair_block_matrix F m + local_block_matrix F m = 1 := by
  ext p q
  simp only [local_pair_block_matrix, local_block_matrix, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> omega

theorem diagonal_action_apply_1 {R : Type} [CommRing R] {M : int_102.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (x : ι → M.W) (q : ι) : arithmeticAction_1 M.W (Matrix.diagonal d) x q = d q • x q := by
  rw [binary_map_apply_eq_sum]
  simp [Matrix.diagonal_apply, ite_smul]

theorem diagonal_indicator_apply {R : Type} [CommRing R] {M : int_102.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P] (x : ι → M.W) (q : ι) :
    arithmeticAction_1 M.W (Matrix.diagonal fun p => if P p then (1 : R) else 0) x q = if P q then x q else 0 := by
  rw [diagonal_action_apply_1]
  split_ifs <;> simp

theorem mem_preimage_bot_iff {R : Type} [CommRing R] {M : int_102.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : κ → ι) (x : ι → M.W) : x ∈ (int_102.Sub.exi_108 (complexity_select_option R f) (⊥ : M.Sub κ)).1 ↔ x ∘ f = 0 := by
  rw [mem_comap_bot_iff_action_eq_zero, action_select_eq_comp]

theorem matrix_action_of_mem_kernel {R : Type} [CommRing R] {M : int_102.{0} R} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (l h : Matrix ι ι R) (hlh : l + h = 1) (r : Matrix κ ι R) (x : ι → M.W)
    (hl : arithmeticAction_1 M.W l x = 0) : arithmeticAction_1 M.W (r * h) x = arithmeticAction_1 M.W r x := by
  rw [matrix_mul_action_eq_comp_apply]
  congr 1
  have := witt_action_add l h x
  rw [hlh, one_matrix_action, hl, zero_add] at this
  exact this.symm

def eval_sum_elim_eq_algebra_map_mul (b m : ℕ) : Matrix (Fin b × Fin k) (Fin b × Fin k) ℤ :=
  Matrix.of fun transform_germ_unique h_arg_1647 => if transform_germ_unique.2 = h_arg_1647.2 then
    (((F.indexed_int_polynomial transform_germ_unique.2).comp (Polynomial.X + Polynomial.C (F.node transform_germ_unique.2))) ^ (2 * F.local_pair_relation - m) *
      (Polynomial.X : ℤ[X]) ^ (h_arg_1647.1 : ℕ)).coeff transform_germ_unique.1 else 0

theorem block_det_ne_zero (b m : ℕ) : (eval_sum_elim_eq_algebra_map_mul F b m).det ≠ 0 := by
  rw [← Matrix.det_reindex_self (toLex : Fin b × Fin k ≃ Lex (Fin b × Fin k)),
    Matrix.det_of_lowerTriangular]
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eval_sum_elim_eq_algebra_map_mul, Matrix.of_apply, if_true,
      Polynomial.coeff_mul_X_pow', le_refl, Nat.sub_self]
    rw [PrimePolynomial_1.shifted_polynomial_pow_coeff_zero F]
    exact pow_ne_zero _ (PrimePolynomial_1.period_discriminant_ne_zero F _)
  · intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    have h := Prod.Lex.lt_iff.1 hij
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eval_sum_elim_eq_algebra_map_mul, Matrix.of_apply,
      Polynomial.coeff_mul_X_pow']
    split_ifs with h1 h2
    · exfalso
      rcases h with h | ⟨_, h'⟩
      · exact absurd h2 (not_le.2 (Fin.lt_def.1 h))
      · have h_loc_21736 : (ofLex i).2 = (ofLex j).2 := h1
        rw [h_loc_21736] at h'
        exact lt_irrefl _ h'
    · rfl
    · rfl

def single_variable_substitution (b m : ℕ) (h : m + b ≤ 2 * F.local_pair_relation) (transform_germ_unique : Fin b × Fin k) : Fin (2 * F.local_pair_relation) × Fin k :=
  (⟨m + transform_germ_unique.1, by have := transform_germ_unique.1.isLt; omega⟩, transform_germ_unique.2)

theorem single_variable_substitution_injective {b m : ℕ} (h : m + b ≤ 2 * F.local_pair_relation) : Function.Injective (single_variable_substitution F b m h) := by
  intro c c' he
  simp only [single_variable_substitution, Prod.mk.injEq, Fin.mk.injEq] at he
  exact Prod.ext (Fin.ext (by omega)) he.2

theorem block_matrix_mul_selection {b m : ℕ} (h : m + b ≤ 2 * F.local_pair_relation) :
    integer_block_matrix F b m = eval_sum_elim_eq_algebra_map_mul F b m * complexity_select_option ℤ (single_variable_substitution F b m h) := by
  classical
  ext transform_germ_unique q
  rw [Matrix.mul_apply]
  by_cases hq : ∃ h_arg_1647, single_variable_substitution F b m h h_arg_1647 = q
  · obtain ⟨h_arg_1647, rfl⟩ := hq
    rw [Finset.sum_eq_single h_arg_1647]
    · simp [integer_block_matrix, eval_sum_elim_eq_algebra_map_mul, complexity_select_option, single_variable_substitution]
    · intro c _ hc
      simp only [complexity_select_option]
      rw [if_neg, mul_zero]
      intro he
      exact hc (single_variable_substitution_injective F h he.symm)
    · simp
  · rw [Finset.sum_eq_zero]
    · simp only [integer_block_matrix, Matrix.of_apply]
      split_ifs with h1
      · rw [Polynomial.coeff_mul_X_pow', if_neg]
        intro hle
        have hj := transform_germ_unique.1.isLt
        apply hq
        refine ⟨(⟨(q.1 : ℕ) - m, by omega⟩, q.2), ?_⟩
        exact Prod.ext (Fin.ext (by simp only [single_variable_substitution]; omega)) rfl
      · rfl
    · intro c _
      simp only [complexity_select_option]
      rw [if_neg, mul_zero]
      intro he
      exact hq ⟨c, he.symm⟩

end vanishes_to_order

open vanishes_to_order in
theorem local_direct_sum_bound (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * F.local_pair_relation)
    {B : ℕ → SaturatedSiegelFamilyData A.M} (hB : Antitone B) (hfin : ∀ i, (B i).polynomial_measure_principle) {t : ℕ} (ht : t < 2 * F.local_pair_relation / b) :
    PolynomialMatrixMinors.value_direct_sum_ge_log_card (A.pl ℓ).T ((A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B)).map F.lie_coordinate_transform) (fun s => PolynomialMatrixMinors.block_coefficient_matrix_1 F b (s * b)) t ≤
      (A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B) ⊓ int_102.Sub.exi_108 (local_pair_block_matrix F (t * b)) ⊥).map F.lie_coordinate_transform := by
  classical
  have hX : A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B) ∈ (A.pl ℓ).T.C _ := (A.prime_congruence_1 ℓ _).1.1
  induction t with
  | zero =>
    have h0 : local_pair_block_matrix F (0 * b) = 0 := by
      ext p q
      simp [local_pair_block_matrix, Matrix.diagonal_apply]
    rw [h0, int_102.Sub.matrix_preimage_zero, inf_top_eq]
    exact le_rfl
  | succ t ih =>
    have ht' : t < 2 * F.local_pair_relation / b := by omega
    have hle : t * b + b ≤ 2 * F.local_pair_relation :=
      calc t * b + b = (t + 1) * b := (add_one_mul t b).symm
        _ ≤ 2 * F.local_pair_relation / b * b := Nat.mul_le_mul_right _ ht.le
        _ ≤ 2 * F.local_pair_relation := Nat.div_mul_le_self _ _
    rw [PolynomialMatrixMinors.value_direct_sum_ge_log_card]
    refine (inf_le_inf_right _ (ih ht')).trans ?_
    rw [← int_102.Sub.map_inf_comap, int_102.Sub.matrix_pullback_comp]
    refine int_102.Sub.map_monomial_1 _ ?_
    have hZC : A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B) ⊓ int_102.Sub.exi_108 (local_pair_block_matrix F (t * b)) ⊥ ⊓
        int_102.Sub.exi_108 (PolynomialMatrixMinors.block_coefficient_matrix_1 F b (t * b) * F.lie_coordinate_transform) ⊥ ∈ (A.pl ℓ).T.C _ :=
      (A.pl ℓ).T.subspace_correspondence_inf_matrix _ _ ((A.pl ℓ).T.subspace_correspondence_inf_matrix _ _ hX _ ((A.pl ℓ).T.bot_mem' _)) _
        ((A.pl ℓ).T.bot_mem' _)
    have ha : A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B) ⊓ int_102.Sub.exi_108 (local_pair_block_matrix F (t * b)) ⊥ ⊓
        int_102.Sub.exi_108 (PolynomialMatrixMinors.block_coefficient_matrix_1 F b (t * b) * F.lie_coordinate_transform) ⊥ ≤
        int_102.Sub.exi_108 (eval_sum_elim_eq_algebra_map_mul F b (t * b) * complexity_select_option ℤ (single_variable_substitution F b (t * b) hle)) ⊥ := by
      rw [int_102.Sub.le_iff_pointwise]
      intro x hx
      rw [int_102.Sub.inf_val, int_102.Sub.inf_val] at hx
      have hx1 := (mem_comap_bot_iff_action_eq_zero _ _).1 hx.1.2
      have hx2 := (mem_comap_bot_iff_action_eq_zero _ _).1 hx.2
      rw [mem_comap_bot_iff_action_eq_zero, ← block_matrix_mul_selection, ← coordinate_transform_mul_matrix F hle,
        matrix_action_of_mem_kernel _ _ (complementary_matrices_add F (t * b)) _ x hx1]
      exact hx2
    have analytic_polynomial_condition_of_special_linear : (A.disjoint_average_norm_dist_bounds ℓ (F.model_pair_submodule b B) ⊓ int_102.Sub.exi_108 (local_pair_block_matrix F (t * b)) ⊥ ⊓
        int_102.Sub.exi_108 (PolynomialMatrixMinors.block_coefficient_matrix_1 F b (t * b) * F.lie_coordinate_transform) ⊥).map (complexity_select_option ℤ (single_variable_substitution F b (t * b) hle)) = ⊥ := by
      have hY := (A.pl ℓ).T.matrix_mem_1 (complexity_select_option ℤ (single_variable_substitution F b (t * b) hle)) _ hZC
      have hk := Ari_102.polynomial_matrix_compatibility.inf_kernel_eq_bot_of_injective A ℓ (Ari_102.polynomial_matrix_compatibility.mul_vec_injective_of_det_ne_zero (block_det_ne_zero F b (t * b))) hY
      rwa [inf_eq_left.2 (int_102.Sub.map_le_iff_le_comap_2.2 (by rw [int_102.Sub.matrix_pullback_comp]; exact ha))] at hk
    have hc := int_102.Sub.map_le_iff_le_comap_2.1 analytic_polynomial_condition_of_special_linear.le
    refine le_inf (inf_le_left.trans inf_le_left) ?_
    rw [int_102.Sub.le_iff_pointwise]
    intro x hx
    have hx' := hx
    rw [int_102.Sub.inf_val, int_102.Sub.inf_val] at hx'
    have hx1 := (mem_comap_bot_iff_action_eq_zero _ _).1 hx'.1.2
    have hx3 := (mem_preimage_bot_iff _ x).1 (int_102.Sub.le_iff_pointwise.1 hc hx)
    rw [mem_comap_bot_iff_action_eq_zero]
    funext q
    unfold local_pair_block_matrix
    simp only [diagonal_indicator_apply, Pi.zero_apply]
    split_ifs with hq
    · by_cases hq' : (q.1 : ℕ) < t * b
      · have := congrFun hx1 q
        unfold local_pair_block_matrix at this
        simp only [diagonal_indicator_apply, if_pos hq', Pi.zero_apply] at this
        exact this
      · have rat_norm_inv_two_le_one : (q.1 : ℕ) < t * b + b := by rwa [add_one_mul] at hq
        have e : single_variable_substitution F b (t * b) hle (⟨(q.1     : ℕ) - t * b, by omega⟩, q.2) = q :=
          Prod.ext (Fin.ext (by simp only [single_variable_substitution]; omega)) rfl
        have := congrFun hx3 (⟨(q.1 : ℕ) - t * b,   by omega⟩, q.2)
        rw [Function.comp_apply, e] at this
        exact this
    · rfl

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PrimePolynomialReduction
