import Mathlib
import P.ExistsIntegralAdjointSeparator_M11158
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.F.AffineWeierstrassArithmetic

open Polynomial WeierstrassCurve.Affine

noncomputable section

set_option linter.unusedSectionVars false

def weierstrass_frame_map_additivity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : Frame W)
    (P Q : WittCoordinateLift W), fr.field_range_le_of_ratios_generate (P + Q) = fr.field_range_le_of_ratios_generate P + fr.field_range_le_of_ratios_generate Q

variable {K : Type} [Field K] [CharZero K]

local notation "padic_matrix_set_transform" => AlgebraicClosure K

theorem marked_label_algebra_map {l : padic_matrix_set_transform} (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (hl : σ l = l) :
    (MarkedLabel l).toAffine.map (σ : padic_matrix_set_transform →+* padic_matrix_set_transform) = MarkedLabel l := by
  ext <;> simp [MarkedLabel, exists_adjoin_generator_smul_sq, hl]

theorem nonsingular_automorphism_iff {l : padic_matrix_set_transform} (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (hl : σ l = l) (x y : padic_matrix_set_transform) :
    (MarkedLabel l).toAffine.Nonsingular (σ x) (σ y) ↔ (MarkedLabel l).toAffine.Nonsingular x y := by
  have := map_nonsingular (MarkedLabel l).toAffine (f := (σ : padic_matrix_set_transform →+* padic_matrix_set_transform)) σ.injective x y
  rw [marked_label_algebra_map σ hl] at this
  exact this

def conj {l : padic_matrix_set_transform} (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (hl : σ l = l) :
    (MarkedLabel l).toAffine.Point → (MarkedLabel l).toAffine.Point
  | .zero => 0
  | .some x y h => .some (σ x) (σ y) ((nonsingular_automorphism_iff σ hl x y).2 h)

theorem conj_zero {l : padic_matrix_set_transform} (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (hl : σ l = l) : conj σ hl 0 = 0 := rfl

theorem symm_fixes_of_fixes {l : padic_matrix_set_transform} (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (hl : σ l = l) : σ.symm l = l := by
  rw [AlgEquiv.symm_apply_eq]; exact hl.symm

theorem conj_symm_cancel {l : padic_matrix_set_transform} (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (hl : σ l = l) (Q : (MarkedLabel l).toAffine.Point) :
    conj σ hl (conj σ.symm (symm_fixes_of_fixes σ hl) Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h => simp [conj]

theorem conj_symm_conj_1 {l : padic_matrix_set_transform} (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (hl : σ l = l) (Q : (MarkedLabel l).toAffine.Point) :
    conj σ.symm (symm_fixes_of_fixes σ hl) (conj σ hl Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h => simp [conj]

theorem coordinate_conj {l : padic_matrix_set_transform} (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (hl : σ l = l) (Q : (MarkedLabel l).toAffine.Point) :
    definable_exists_of_reindexing (conj σ hl Q) = σ (definable_exists_of_reindexing Q) := by
  cases Q with
  | zero => simp [conj, definable_exists_of_reindexing]
  | some x y h => rfl


variable {W : WeierstrassCurve K}

theorem frame_lambda_fixed (fr : Frame W) (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (he : ∀ i, σ (fr.e i) = fr.e i) :
    σ fr.lam = fr.lam := by
  simp [Frame.lam, map_div₀, he]

theorem first_period_ne_zero_of_im_div_pos (fr : Frame W) : fr.exists_integral_adjoint_separator ≠ 0 := by
  intro h
  have hlo_156 : fr.e 1 = fr.e 0 := sub_eq_zero.1 h
  exact absurd (fr.inj hlo_156) (by decide)

theorem section_ne_zero_of_interpolation (fr : Frame W) : fr.s ≠ 0 := by
  intro h
  have := fr.sq
  rw [h] at this
  exact first_period_ne_zero_of_im_div_pos fr (by rw [Frame.exists_integral_adjoint_separator, ← this]; ring)

theorem fixed_roots_imply_fixed_or_neg (fr : Frame W) (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (he : ∀ i, σ (fr.e i) = fr.e i) :
    σ fr.s = fr.s ∨ σ fr.s = -fr.s := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, fr.sq, map_sub, he, he]

theorem frame_coordinate_equivariant (fr : Frame W) (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (he : ∀ i, σ (fr.e i) = fr.e i) (x : padic_matrix_set_transform) :
    σ (fr.X x) = fr.X (σ x) := by
  simp [Frame.X, Frame.exists_integral_adjoint_separator, map_div₀, he]

theorem map_frame_y (fr : Frame W) (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (he : ∀ i, σ (fr.e i) = fr.e i)
    (hs : σ fr.s = fr.s) (x y : padic_matrix_set_transform) : σ (fr.Y x y) = fr.Y (σ x) (σ y) := by
  simp [Frame.Y, Frame.exists_integral_adjoint_separator, map_div₀, map_ofNat, he, hs]

theorem map_frame_y_of_neg (fr : Frame W) (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (he : ∀ i, σ (fr.e i) = fr.e i)
    (hs : σ fr.s = -fr.s) (x y : padic_matrix_set_transform) : σ (fr.Y x y) = -fr.Y (σ x) (σ y) := by
  have hom : σ fr.exists_integral_adjoint_separator = fr.exists_integral_adjoint_separator := by simp [Frame.exists_integral_adjoint_separator, he]
  rw [Frame.Y, Frame.Y, map_div₀, map_mul, hs, hom, mul_neg, div_neg]
  congr 2
  simp [map_ofNat, map_div₀]

theorem descent_map_affine_point (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (x y : padic_matrix_set_transform) (h : (W.toAffine⁄padic_matrix_set_transform).Nonsingular x y) :
    ∃ h' : (W.toAffine⁄padic_matrix_set_transform).Nonsingular (σ x) (σ y), exists_independent_descent W σ (.some x y h) = .some (σ x) (σ y) h' :=
  ⟨_, Point.map_some (σ : padic_matrix_set_transform →ₐ[K] padic_matrix_set_transform) h⟩

theorem nonsingular_neg_iff (l : padic_matrix_set_transform) (a b : padic_matrix_set_transform) :
    (MarkedLabel l).toAffine.Nonsingular a (-b) ↔ (MarkedLabel l).toAffine.Nonsingular a b := by
  rw [← nonsingular_neg a b]
  simp [negY, MarkedLabel]

theorem frame_map_neg (fr : Frame W) (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (he : ∀ i, σ (fr.e i) = fr.e i) (R : WittCoordinateLift W) :
    conj σ (frame_lambda_fixed fr σ he) (fr.field_range_le_of_ratios_generate R) = fr.field_range_le_of_ratios_generate (exists_independent_descent W σ R) ∨
      conj σ (frame_lambda_fixed fr σ he) (fr.field_range_le_of_ratios_generate R) = -fr.field_range_le_of_ratios_generate (exists_independent_descent W σ R) := by
  cases R with
  | zero =>
    left
    change conj σ _ (fr.field_range_le_of_ratios_generate 0) = fr.field_range_le_of_ratios_generate (exists_independent_descent W σ 0)
    rw [map_zero]
    rfl
  | some x y h =>
    obtain ⟨h', hg⟩ := descent_map_affine_point σ x y h
    rw [hg]
    rcases fixed_roots_imply_fixed_or_neg fr σ he with hs | hs
    · left
      simp only [Frame.field_range_le_of_ratios_generate]
      by_cases hN : (MarkedLabel fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)
      · have hN' : (MarkedLabel fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          rw [← frame_coordinate_equivariant fr σ he, ← map_frame_y fr σ he hs]
          exact (nonsingular_automorphism_iff σ (frame_lambda_fixed fr σ he) _ _).2 hN
        rw [dif_pos hN, dif_pos hN']
        simp [conj, frame_coordinate_equivariant fr σ he, map_frame_y fr σ he hs]
      · have hN' : ¬ (MarkedLabel fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          rw [← frame_coordinate_equivariant fr σ he, ← map_frame_y fr σ he hs, nonsingular_automorphism_iff σ (frame_lambda_fixed fr σ he)]
          exact hN
        rw [dif_neg hN, dif_neg hN']
        rfl
    · right
      simp only [Frame.field_range_le_of_ratios_generate]
      by_cases hN : (MarkedLabel fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)
      · have hN' : (MarkedLabel fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          have := (nonsingular_automorphism_iff σ (frame_lambda_fixed fr σ he) _ _).2 hN
          rw [frame_coordinate_equivariant fr σ he, map_frame_y_of_neg fr σ he hs] at this
          exact (nonsingular_neg_iff _ _ _).1 this
        rw [dif_pos hN, dif_pos hN', Point.neg_some]
        simp [conj, frame_coordinate_equivariant fr σ he, map_frame_y_of_neg fr σ he hs, negY, MarkedLabel]
      · have hN' : ¬ (MarkedLabel fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          intro h2
          apply hN
          rw [← nonsingular_automorphism_iff σ (frame_lambda_fixed fr σ he), frame_coordinate_equivariant fr σ he, map_frame_y_of_neg fr σ he hs]
          exact (nonsingular_neg_iff _ _ _).2 h2
        rw [dif_neg hN, dif_neg hN']
        rfl

section Main

variable [NumberField K] [W.IsElliptic]

theorem map_point_smul (log_height_add_le_of_finrank_le : weierstrass_frame_map_additivity) (fr : Frame W) (k : ℤ) (R : WittCoordinateLift W) : fr.field_range_le_of_ratios_generate (k • R) = k • fr.field_range_le_of_ratios_generate R :=
  map_zsmul (AddMonoidHom.mk' fr.field_range_le_of_ratios_generate (log_height_add_le_of_finrank_le K W fr)) k R

theorem marked_points_equiv (log_height_add_le_of_finrank_le : weierstrass_frame_map_additivity) {N : ℕ} {T : WittCoordinateLift W} (hS : SmoothHomogeneousPresentation W N T) (fr : Frame W) (n : ℕ)
    (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (he : ∀ i, σ (fr.e i) = fr.e i) :
    Set.MapsTo (conj σ (frame_lambda_fixed fr σ he)) (marked_points fr.lam (fr.PeriodGrowthBounds N T n))
      (marked_points fr.lam (fr.PeriodGrowthBounds N T n)) := by
  intro Q hQ
  obtain ⟨h_loc_15488, h_ne_zero_368⟩ := hQ
  refine ⟨?_, ?_⟩
  · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 h_loc_15488
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hS.2.2 σ)
    have hσ : exists_independent_descent W σ (k • ((N / n) • T)) = (k * m) • ((N / n) • T) := by
      rw [map_zsmul, map_nsmul, ← hm, mul_smul, smul_comm (N / n) m T]
    rw [← map_point_smul log_height_add_le_of_finrank_le fr k]
    rcases frame_map_neg fr σ he (k • ((N / n) • T)) with h | h
    · rw [h, hσ, map_point_smul log_height_add_le_of_finrank_le fr]
      exact AddSubgroup.zsmul_mem_zmultiples _ _
    · rw [h, hσ, map_point_smul log_height_add_le_of_finrank_le fr]
      exact neg_mem (AddSubgroup.zsmul_mem_zmultiples _ _)
  · intro h0
    apply h_ne_zero_368
    rw [Set.mem_singleton_iff] at h0 ⊢
    rw [← conj_symm_conj_1 σ (frame_lambda_fixed fr σ he) Q, h0]
    rfl

theorem bij_on_marked_points_conj (log_height_add_le_of_finrank_le : weierstrass_frame_map_additivity) {N : ℕ} {T : WittCoordinateLift W} (hS : SmoothHomogeneousPresentation W N T) (fr : Frame W) (n : ℕ)
    (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (he : ∀ i, σ (fr.e i) = fr.e i) :
    Set.BijOn (conj σ (frame_lambda_fixed fr σ he)) (marked_points fr.lam (fr.PeriodGrowthBounds N T n))
      (marked_points fr.lam (fr.PeriodGrowthBounds N T n)) := by
  have lie_bracket_eq_zero_of_ne : ∀ i, σ.symm (fr.e i) = fr.e i := fun i => by
    rw [AlgEquiv.symm_apply_eq]; exact (he i).symm
  refine ⟨marked_points_equiv log_height_add_le_of_finrank_le hS fr n σ he, fun a _ b _ hab => ?_, fun Q hQ => ?_⟩
  · rw [← conj_symm_conj_1 σ (frame_lambda_fixed fr σ he) a, hab, conj_symm_conj_1]
  · exact ⟨conj σ.symm (symm_fixes_of_fixes σ (frame_lambda_fixed fr σ he)) Q, marked_points_equiv log_height_add_le_of_finrank_le hS fr n σ.symm lie_bracket_eq_zero_of_ne hQ,
      conj_symm_cancel σ (frame_lambda_fixed fr σ he) Q⟩

theorem finite_marked_points (log_height_add_le_of_finrank_le : weierstrass_frame_map_additivity) {N : ℕ} {T : WittCoordinateLift W} (hS : SmoothHomogeneousPresentation W N T) (fr : Frame W) {n : ℕ}
    (hn : n ∣ N) : (marked_points fr.lam (fr.PeriodGrowthBounds N T n)).Finite := by
  apply Set.Finite.subset _ Set.sdiff_subset
  apply IsOfFinAddOrder.finite_zmultiples
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨n, Nat.pos_of_dvd_of_pos hn hS.1, ?_⟩
  have h0 : N • T = 0 := hS.2.1 ▸ addOrderOf_nsmul_eq_zero T
  rw [← natCast_zsmul, ← map_point_smul log_height_add_le_of_finrank_le fr, natCast_zsmul, smul_smul, Nat.mul_div_cancel' hn, h0]
  rfl

theorem period_polynomial_coeff_galois_action (log_height_add_le_of_finrank_le : weierstrass_frame_map_additivity) {N : ℕ} {T : WittCoordinateLift W} (hS : SmoothHomogeneousPresentation W N T) (fr : Frame W) {n : ℕ}
    (hn : n ∣ N) (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (he : ∀ i, σ (fr.e i) = fr.e i) (i : ℕ) :
    σ ((polynomial_ideal_point_set_condition fr.lam (fr.PeriodGrowthBounds N T n)).coeff i) = (polynomial_ideal_point_set_condition fr.lam (fr.PeriodGrowthBounds N T n)).coeff i := by
  have is_unit_of_matrix_base_change : (polynomial_ideal_point_set_condition fr.lam (fr.PeriodGrowthBounds N T n)).map (σ : padic_matrix_set_transform →+* padic_matrix_set_transform) = polynomial_ideal_point_set_condition fr.lam (fr.PeriodGrowthBounds N T n) := by
    have e1 := MulEquiv.map_finprod_mem (Polynomial.mapEquiv (σ : padic_matrix_set_transform ≃+* padic_matrix_set_transform)).toMulEquiv
      (fun Q => X - C (definable_exists_of_reindexing Q)) (finite_marked_points log_height_add_le_of_finrank_le hS fr hn)
    show (Polynomial.mapEquiv (σ : padic_matrix_set_transform ≃+* padic_matrix_set_transform)).toMulEquiv
        (∏ᶠ Q ∈ marked_points fr.lam (fr.PeriodGrowthBounds N T n), (X - C (definable_exists_of_reindexing Q))) =
      ∏ᶠ Q ∈ marked_points fr.lam (fr.PeriodGrowthBounds N T n), (X - C (definable_exists_of_reindexing Q))
    rw [e1]
    apply finprod_mem_eq_of_bijOn (conj σ (frame_lambda_fixed fr σ he)) (bij_on_marked_points_conj log_height_add_le_of_finrank_le hS fr n σ he)
    intro Q _
    simp [coordinate_conj]
  have := congrArg (fun p => p.coeff i) is_unit_of_matrix_base_change
  simpa [Polynomial.coeff_map] using this

end Main

theorem weierstrass_height_bound_of_add (log_height_add_le_of_finrank_le : weierstrass_frame_map_additivity) : period_growth_coeff_mem := by
  intro K _ _ W _ N T hS fr n hn i
  rw [← InfiniteGalois.fixedField_fixingSubgroup (preserves_product_and_polynomial W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact period_polynomial_coeff_galois_action log_height_add_le_of_finrank_le hS fr hn σ (fun j => hσ _ (fr.measurable_event_mem_matrix_space j)) i

end

end residue_matrix_condition_6.F.AffineWeierstrassArithmetic
