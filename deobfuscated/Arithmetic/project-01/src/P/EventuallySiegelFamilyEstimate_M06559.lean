import Mathlib
import P.LogProductRatioLeMatrixBound_M18978
import P.NoetherianSetSystem_M14070
import P.ExistsCountableCompatibleExtension_M87864
import P.BoundedEliminantAdd_M94408

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.G.WeierstrassBounds

open WeierstrassCurve.Affine

noncomputable section

theorem eventually_siegel_family_estimate (singleton_height_bound_iff polynomial_differentiation_condition_1 : WeierstrassCurve.Affine ℂ) (e : singleton_height_bound_iff = polynomial_differentiation_condition_1) :
    ∃ m : singleton_height_bound_iff.Point →+ polynomial_differentiation_condition_1.Point, Function.Injective m ∧
      ∀ (x y : ℂ) (h : singleton_height_bound_iff.Nonsingular x y), ∃ h' : polynomial_differentiation_condition_1.Nonsingular x y,
        m (.some x y h) = .some x y h' := by
  subst e
  exact ⟨AddMonoidHom.id _, Function.injective_id, fun x y h => ⟨h, rfl⟩⟩

theorem marked_affine_point_transport (a b : ℂ) (e : a = b) (x y : ℂ) (h : (residue_matrix_condition_6.MarkedLabel a).toAffine.Nonsingular x y) :
    ∃ h' : (residue_matrix_condition_6.MarkedLabel b).toAffine.Nonsingular x y,
      cast (congrArg (fun m : ℂ => (residue_matrix_condition_6.MarkedLabel m).toAffine.Point) e) (Point.some x y h) =
        Point.some x y h' := by
  subst e
  exact ⟨h, rfl⟩

theorem marked_curve_complex_base_change (F : IntermediateField ℚ ℂ) (l : F) :
    ((residue_matrix_condition_6.MarkedLabel l).toAffine⁄ℂ) = (residue_matrix_condition_6.MarkedLabel (l : ℂ)).toAffine := by
  ext <;> simp [residue_matrix_condition_6.MarkedLabel, residue_matrix_condition_6.exists_adjoin_generator_smul_sq, WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem dual_pairing_dimension_bound (F : IntermediateField ℚ ℂ) (ι : AlgebraicClosure F →ₐ[F] ℂ) (z : ℂ)
    (hz : IsAlgebraic F z) : ∃ z0 : AlgebraicClosure F, ι z0 = z := by
  have hi : IsIntegral F z := hz.isIntegral
  set f := (minpoly F z).map (algebraMap F (AlgebraicClosure F)) with hf
  have hs : f.Splits := IsAlgClosed.splits f
  have eq_zero_of_rat_mul_integral : f ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hi)
  have hr : (f.map (ι : AlgebraicClosure F →+* ℂ)).IsRoot z := by
    rw [hf, Polynomial.map_map, AlgHom.comp_algebraMap_of_tower]
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval F z
  obtain ⟨z0, h_loc_8439⟩ := hs.mem_range_of_isRoot eq_zero_of_rat_mul_integral hr
  exact ⟨z0, h_loc_8439⟩

theorem affine_point_congr_2 {W : WeierstrassCurve.Affine ℂ} {x y x' y' : ℂ} (hx : x = x') (hy : y = y')
    (h : W.Nonsingular x y) : ∃ h' : W.Nonsingular x' y', Point.some x y h = Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, rfl⟩

theorem weierstrass_series_ideal_condition : EllipticFunctionArithmetic.G.weierstrass_series_ideal := by
  intro F hF l _ _ T N hN hT hstab
  classical
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have hE := marked_curve_complex_base_change F l
  obtain ⟨dot_product_singleton_words, h_arg_844, h_le_765⟩ := eventually_siegel_family_estimate _ _ hE
  let m : residue_matrix_condition_6.WittCoordinateLift (residue_matrix_condition_6.MarkedLabel l) →+ (residue_matrix_condition_6.MarkedLabel (l : ℂ)).toAffine.Point :=
    dot_product_singleton_words.comp (Point.map (W' := (residue_matrix_condition_6.MarkedLabel l).toAffine) ι)
  have hmi : Function.Injective m := h_arg_844.comp (Point.map_injective _)
  have hms : ∀ (x0 frame_residual : AlgebraicClosure F)
      (h : ((residue_matrix_condition_6.MarkedLabel l).toAffine⁄(AlgebraicClosure F)).Nonsingular x0 frame_residual),
      ∃ h', m (.some x0 frame_residual h) = .some (ι x0) (ι frame_residual) h' := by
    intro x0 frame_residual h
    obtain ⟨h', e⟩ := h_le_765 _ _ ((WeierstrassCurve.Affine.baseChange_nonsingular
      (W := (residue_matrix_condition_6.MarkedLabel l).toAffine) ι.injective x0 frame_residual).mpr h)
    exact ⟨h', by
      show dot_product_singleton_words (Point.map ι (.some x0 frame_residual h)) = _
      rw [Point.map_some]
      exact e⟩
  rcases T with _ | ⟨x, y, hxy⟩
  · change addOrderOf (0 : (residue_matrix_condition_6.MarkedLabel (l : ℂ)).toAffine.Point) = N at hT
    rw [addOrderOf_zero] at hT
    subst hT
    refine ⟨0, addOrderOf_zero, fun σ => ?_⟩
    rw [map_zero]
    exact AddSubgroup.zero_mem _
  · have hl' : IsAlgebraic ℚ (l : ℂ) :=
      IsAlgebraic.algHom F.val (Algebra.IsAlgebraic.isAlgebraic l)
    have h_loc_11950 : addOrderOf (Point.some x y hxy : (residue_matrix_condition_6.MarkedLabel (l : ℂ)).toAffine.Point) ≠ 0 := by
      rw [hT]; omega
    obtain ⟨hx, hy⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_algebraic_relation (l : ℂ) hl' x y hxy h_loc_11950
    obtain ⟨x0, rfl⟩ := dual_pairing_dimension_bound F ι x (hx.extendScalars (algebraMap ℚ F).injective)
    obtain ⟨frame_residual, rfl⟩ := dual_pairing_dimension_bound F ι y (hy.extendScalars (algebraMap ℚ F).injective)
    have h0 : ((residue_matrix_condition_6.MarkedLabel l).toAffine⁄(AlgebraicClosure F)).Nonsingular x0 frame_residual :=
      (WeierstrassCurve.Affine.baseChange_nonsingular (W := (residue_matrix_condition_6.MarkedLabel l).toAffine)
        ι.injective x0 frame_residual).mp (hE ▸ hxy)
    obtain ⟨h_loc_23187, hm0⟩ := hms x0 frame_residual h0
    have h_le_4108 : m (.some x0 frame_residual h0) = .some (ι x0) (ι frame_residual) hxy := hm0
    refine ⟨.some x0 frame_residual h0, ?_, fun σ => ?_⟩
    · rw [← addOrderOf_injective m hmi, h_le_4108, hT]
    · obtain ⟨τ, hτ⟩ := EllipticFunctionArithmetic.C.elliptic_field_extension F (AlgebraicClosure F) ι (ι.comp (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F))
      have hF' : ∀ z ∈ F, (τ : ℂ →+* ℂ) z = z := fun z hz => by
        have := τ.commutes ⟨z, hz⟩
        simpa using this
      have hs := hstab (τ : ℂ →+* ℂ) hF'
      obtain ⟨h1, e1⟩ := EllipticFunctionArithmetic.G.map_affine_some (τ : ℂ →+* ℂ) (l : ℂ) (ι x0) (ι frame_residual) hxy
      obtain ⟨h2, e2⟩ := marked_affine_point_transport _ _ (hF' (l : ℂ) l.2) _ _ h1
      have hx' : (τ : ℂ →+* ℂ) (ι x0) = ι (σ x0) := by
        have := congrArg (fun g : AlgebraicClosure F →ₐ[F] ℂ => g x0) hτ
        simpa using this
      have hy' : (τ : ℂ →+* ℂ) (ι frame_residual) = ι (σ frame_residual) := by
        have := congrArg (fun g : AlgebraicClosure F →ₐ[F] ℂ => g frame_residual) hτ
        simpa using this
      obtain ⟨h3, spe_100⟩ := affine_point_congr_2 hx' hy' h2
      have hg0 : ((residue_matrix_condition_6.MarkedLabel l).toAffine⁄(AlgebraicClosure F)).Nonsingular (σ x0) (σ frame_residual) :=
        (WeierstrassCurve.Affine.baseChange_nonsingular (W := (residue_matrix_condition_6.MarkedLabel l).toAffine)
          (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).injective x0 frame_residual).mpr h0
      have h_loc_1237 : residue_matrix_condition_6.exists_independent_descent (residue_matrix_condition_6.MarkedLabel l) σ (.some x0 frame_residual h0) = .some (σ x0) (σ frame_residual) hg0 := rfl
      obtain ⟨h4, finite_prime_condition_of_max_valuation_diff⟩ := hms (σ x0) (σ frame_residual) hg0
      have h_loc_19729 : m (residue_matrix_condition_6.exists_independent_descent (residue_matrix_condition_6.MarkedLabel l) σ (.some x0 frame_residual h0)) =
          EllipticFunctionArithmetic.G.marked_affine_point_map (τ : ℂ →+* ℂ) (l : ℂ) (hF' (l : ℂ) l.2) (.some (ι x0) (ι frame_residual) hxy) := by
        rw [h_loc_1237, finite_prime_condition_of_max_valuation_diff]
        unfold EllipticFunctionArithmetic.G.marked_affine_point_map
        rw [e1, e2, spe_100]
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hs
      rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨k, hmi ?_⟩
      rw [map_zsmul, h_le_4108, hk, ← h_loc_19729]

end

end EllipticFunctionArithmetic.G.WeierstrassBounds

namespace EllipticFunctionArithmetic.G

theorem weierstrass_series_ideal_1 : EllipticFunctionArithmetic.G.weierstrass_series_ideal := EllipticFunctionArithmetic.G.WeierstrassBounds.weierstrass_series_ideal_condition

end EllipticFunctionArithmetic.G
