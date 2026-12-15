import P.CastIntMatrixMul_M33068

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Matrix

namespace has_prime_above

theorem mul_vec_injective_of_left_inverse_smul {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec :=
        fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this

theorem inv_smul_cast_mul_eq_one {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) :
    ((c : F)⁻¹ • cast_int_matrix F s) * cast_int_matrix F g = 1 := by
  have hmul : cast_int_matrix F s * cast_int_matrix F g = (c : F) • 1 := by
    calc cast_int_matrix F s * cast_int_matrix F g = cast_int_matrix F (s * g) := (Matrix.map_mul (f := Int.castRingHom F)).symm
      _ = (c : F) • 1 := by
        rw [hs]
        ext i j
        simp only [cast_int_matrix, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc), one_smul]

end has_prime_above

theorem has_prime_above_of_splitting (zero : degree_bot_and_top_eq_zero) : has_prime_above := by
  intro A ι κ _ _ _ g s c q S hS hc hs hq
  have h_loc_2541 := A.dg.prime_degree_bounds_map_cast_int_matrix g S hS (has_prime_above.mul_vec_injective_of_left_inverse_smul hc hs)
  have exh_100 := mul_le_mul_of_nonneg_left (has_hilbert_growth.log_linear_size_le hq) (Fin_101.subspace_measure_nonneg_1 S)
  rw [hilbert_growth_and_card_bound, int_102.Sub.map_bot_of_left_inverse (has_prime_above.inv_smul_cast_mul_eq_one hc hs), inf_bot_eq, (zero A).1]
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace sum_index_log_bound

theorem left_projection_matrix_action {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : arithmeticAction_1 W (cast_int_matrix R (left_projection_matrix ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [binary_map_apply_eq_sum, cast_int_matrix, left_projection_matrix]

theorem right_inclusion_matrix_action_1 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype κ]
    (x : κ → W) : arithmeticAction_1 W (cast_int_matrix R (inr_matrix ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [binary_map_apply_eq_sum, cast_int_matrix, inr_matrix]

theorem bottom_right_inclusion_submodule (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (left_projection_matrix ι κ)) (⊥ : A.M.Sub ι) =
      int_102.Sub.sum_index_submodule (⊥ : A.M.Sub ι) (X.exi_108 (cast_int_matrix A.F (inr_matrix ι κ))) := by
  ext x
  simp only [int_102.Sub.inf_val, Submodule.mem_inf, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.bot_val,
    Submodule.mem_bot, left_projection_matrix_action, right_inclusion_matrix_action_1]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x :=
      fun h => by
    ext (i | k)
    · exact (congrFun h i).symm
    · rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, by rwa [elim h]⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rwa [elim h] at hx, h⟩

end sum_index_log_bound

open sum_index_log_bound in
theorem sum_index_log_bound_of_splitting : ∀ (_ : degree_bot_and_top_eq_zero), sum_index_log_bound := by
  intro zero A ι κ _ _ X hX
  have cut := A.dg.cut X hX
  have exists_det_difference_representation := A.dg.sum_index_submodule (⊥ : A.M.Sub ι) (X.exi_108 (cast_int_matrix A.F (inr_matrix ι κ))) (int_102.GeneratedSublattice.bot ι)
      (int_102.GeneratedSublattice.comap _ hX)
  rw [(zero A).1] at exists_det_difference_representation
  rw [hilbert_growth_and_card_bound, bottom_right_inclusion_submodule, exists_det_difference_representation]
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

variable {A : MaskedCoefficientBounds} {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
private theorem right_inclusion_matrix_action (x : ι → A.M.W) :
    arithmeticAction_1 A.M.W (cast_int_matrix A.F (inr_matrix κ ι)) x = Sum.elim (0 : κ → A.M.W) x := by
  classical
  ext (k | i) <;> simp [binary_map_apply_eq_sum, inr_matrix]

private theorem map_inr_eq_bot_sum (K : A.M.Sub ι) : K.map (cast_int_matrix A.F (inr_matrix κ ι)) =
    (⊥ : A.M.Sub κ).sum_index_submodule K :=
  int_102.Sub.ext_apply_of_mem fun y => by
    simp only [int_102.Sub.variable_pow_eq_sum_iff_map, int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.mem_bot_of_empty_variables, right_inclusion_matrix_action]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, hx⟩
    · rintro ⟨e, h⟩
      refine ⟨_, h, funext fun j => ?_⟩
      rcases j with k | i
      · exact (congrFun e k).symm
      · rfl

omit [Fintype ι] [Fintype κ] in
private theorem cast_int_matrix_smul_1 (q : ℤ) (t : Matrix κ ι ℤ) : cast_int_matrix A.F (q • t) =
    (q : A.F) • cast_int_matrix A.F t := by
  ext
  simp

private theorem from_cols_mul_inr [DecidableEq ι] :
    Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * inr_matrix κ ι = 1 := by
  ext i j
  simp [Matrix.mul_apply, inr_matrix, Matrix.one_apply]

private theorem inf_ker_smul_inr_eq_bot {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    K ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (q • inr_matrix κ ι)) (⊥ : A.M.Sub (κ ⊕ ι)) = ⊥ := by
  refine le_bot_iff.1 fun x hx => int_102.Sub.mem_bot_of_empty_variables.2 ?_
  have h := int_102.Sub.mem_bot_of_empty_variables.1 (int_102.Sub.mem_matrix_preimage_iff.1 hx.2)
  rw [cast_int_matrix_smul_1, matrix_action_smul, right_inclusion_matrix_action] at h
  funext i
  simpa [Int.cast_ne_zero.2 hq] using congrFun h (.inr i)

private theorem local_pairing_smul_inr (smul : local_pairing_int_smul) (split : local_matrix_error_zero_of_left_inverse) {q : ℤ} (hq : q ≠ 0)
    (K : A.M.Sub ι) :
    A.B.local_component_lifting (q • inr_matrix κ ι) K = Fin_101.eta_100 K * Real.log |(q : ℝ)| := by
  classical
  have hlg : Fin_101.eta_100 (K.map (cast_int_matrix A.F (inr_matrix κ ι))) = Fin_101.eta_100 K := by
    rw [map_inr_eq_bot_sum, Fin_101.measure_sum_index_submodule, Fin_101.bottom_weight_eq_zero, zero_add]
  have term : ∀ ℓ : Nat.Primes, Real.log ℓ * (A.B.local_matrix_error ℓ (q • inr_matrix κ ι) K).toReal =
      Real.log ℓ * padicValInt ℓ q * Fin_101.eta_100 K := fun ℓ => by
    rw [smul A ℓ q _ K hq, split A ℓ _ _ K from_cols_mul_inr, zero_add, hlg,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (Fin_101.subspace_measure_nonneg_1 _)), mul_assoc]
  rw [PrimeLocalModels.local_component_lifting, funext term, ((has_sum_log_prime_mul_valuation q).mul_right (Fin_101.eta_100 K)).tsum_eq,
      mul_comm]

theorem log_estimate_of_local_pairing (smul : local_pairing_int_smul) (split : local_matrix_error_zero_of_left_inverse) (zero : degree_bot_and_top_eq_zero) : hilbert_growth_at_scaled_inr := by
  intro A ι κ _ _ K q hK hq
  rw [hilbert_growth_and_card_bound, inf_ker_smul_inr_eq_bot hq, cast_int_matrix_smul_1,
      int_102.Sub.map_unit_smul (Int.cast_ne_zero.2 hq).isUnit,
    local_pairing_smul_inr smul split hq, map_inr_eq_bot_sum, A.dg.sum_index_submodule _ _ (int_102.GeneratedSublattice.bot κ) hK, (zero A).1,
    (zero A).1]
  ring

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1

end

end
