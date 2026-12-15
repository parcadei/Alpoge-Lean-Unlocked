import P.PointTransferHypotheses_M36082
import P.AevalScaledAlgebraMapOfHomogeneous_M69612
import P.ExistsHomogeneousSubstitution_M56481

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1

namespace w_arith.dyadic_derivation_condition.IntegralSubextension

open Ramification_1 HomogeneousFieldRelations

theorem fg_top_of_finite_extension (k F : Type) [Field k] [Field F] [Algebra k F]
    [FiniteDimensional k F] : (⊤ : IntermediateField k F).FG :=
  IntermediateField.fg_of_fg_toSubalgebra _ (by
    rw [IntermediateField.top_toSubalgebra]
    exact Algebra.FiniteType.out)

theorem projective_tuple_extension (hFI : point_transfer_valuation_condition) {k K : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] (hk : (⊤ : IntermediateField ℚ k).FG) (Y : ProjectiveImageCriterion k K) {p m : ℕ} (τ : Fin p → K)
    (f : Fin (p + 1) → K) (hf : (projective_graded_equations Y).projective_tuple_condition_1 m τ f) (F : Type) [Field F]
    [Algebra k F] [FiniteDimensional k F] :
    ∃ (H : MvPolynomial (Fin (Y.M + 1)) k) (d : ℕ), H.IsHomogeneous d ∧ aeval Y.x H ≠ 0 ∧
      ∀ y : Fin (Y.M + 1) → F, point_character_compatible Y y → aeval y H = 0 := by
  obtain ⟨hp, ⟨h_loc_968, g, hg, h_le_6218⟩, -⟩ := id hf
  let i₀ : Fin p := ⟨0, hp⟩
  let j : Fin (p + 1) := i₀.succ
  have eq_zero_of_rat_mul_integral : f 0 ≠ 0 := by
    rintro h
    apply h_loc_968
    simp [exists_joint_modular_model, h]
  have hT : (PiTensorProduct.tprod K fun _ => wedgeD_1 k p τ : PluriForm_1 k K p m) ≠ 0 := by
    rintro h
    apply h_loc_968
    simp [exists_joint_modular_model, h]
  have h_loc_7991 : f j = g i₀ * f 0 := by
    have h := h_le_6218 i₀
    simp only [exists_joint_modular_model, smul_smul] at h
    exact smul_left_injective K hT h
  obtain ⟨e, q, c, hc, hq⟩ := exists_common_homogeneous_denominator Y f
  obtain ⟨G, g_of_lefschetz_and_symmetric_operators, hG, h_ne_zero_1114, hfin⟩ := hFI k K Y (projective_graded_equations Y) p m e τ f q c hk hf hc hq
  have hS := hfin F ∅ (fg_top_of_finite_extension k F)
  let T := (hS.image fun v => v i₀).toFinset
  refine ⟨G * q 0 * ∏ a ∈ T, binary_poly_substitution (minpoly k a) (q j) (q 0),
    g_of_lefschetz_and_symmetric_operators + e + ∑ a ∈ T, e * (minpoly k a).natDegree, ?_, ?_, ?_⟩
  · exact (hG.mul (hq 0).1).mul (IsHomogeneous.prod _ _ _ fun a _ => homogeneous_binary_substitution _ (hq j).1 (hq 0).1)
  · have h0 : aeval Y.x (q 0) ≠ 0 := by
      rw [(hq 0).2]
      exact mul_ne_zero hc eq_zero_of_rat_mul_integral
    simp only [map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero h_ne_zero_1114 h0) (Finset.prod_ne_zero_iff.mpr fun a _ => ?_)
    rw [aeval_homogenization_1 Y.x _ _ _ h0]
    refine mul_ne_zero (pow_ne_zero _ h0) fun h => ?_
    have ha : IsIntegral k a := Algebra.IsIntegral.isIntegral a
    have h_loc_12721 : aeval Y.x (q j) / aeval Y.x (q 0) = g i₀ := by
      rw [(hq j).2, (hq 0).2, h_loc_7991]
      field_simp
    rw [h_loc_12721] at h
    exact hg.transcendental i₀ ⟨minpoly k a, minpoly.ne_zero ha, h⟩
  · intro y hy
    by_contra eva_108
    simp only [map_mul, map_prod] at eva_108
    have h_loc_7876 : aeval y G ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul eva_108)
    have h0 : aeval y (q 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul eva_108)
    have height_bound_prod := right_ne_zero_of_mul eva_108
    let v : Fin p → F := fun i => aeval y (q i.succ) / aeval y (q 0)
    have wed_100 : ∃ y, point_character_compatible Y y ∧ aeval y G ≠ 0 ∧ (projective_graded_equations Y).finite_parameter_condition ∅ y ∧
        ∀ i, v i * aeval y (q 0) = aeval y (q i.succ) :=
      ⟨y, hy, h_loc_7876, fun _ _ l => l.elim0, fun i => div_mul_cancel₀ _ h0⟩
    have ha : v i₀ ∈ T := (Set.Finite.mem_toFinset _).mpr ⟨v, wed_100, rfl⟩
    apply Finset.prod_ne_zero_iff.mp height_bound_prod (v i₀) ha
    rw [aeval_homogenization_1 y _ _ _ h0, minpoly.aeval, mul_zero]

end w_arith.dyadic_derivation_condition.IntegralSubextension

namespace w_arith.dyadic_derivation_condition

open Ramification_1 IntegralSubextension in
theorem number_field_valuation_integrality : point_transfer_global_height_condition := by
  intro hFI k _ _ V F _ _ _ hk h_loc_17519 hspec
  apply h_loc_17519
  obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hspec
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := exists_local_uniform_crt V
  have hc : V.exists_geometric_bound_of_generators (ι 0) ≠ 0 := (coordinate_eq_zero_iff_mem V _).not.2 (hι 0)
  have hlo_133 : (projective_graded_equations Y).projective_tuple_condition_1 m τ f :=
    ⟨hp, hind, fun i O hO => plane_parameter_condition_of_multipliers Y O (hreg i O hO)⟩
  obtain ⟨H, d, hH, h_loc_17913, h_mem_1209⟩ := projective_tuple_extension hFI hk Y τ f hlo_133 F
  refine ⟨rename ι H, d, hH.rename_isHomogeneous,
    fun hmem => h_loc_17913 ((projective_image_homogeneous_test V Y ι hx hc hH).2 hmem), fun y hy => ?_⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : point_character_compatible Y (y ∘ ι) := by
    refine ⟨fun h0 => ?_, fun P e hP hPx => ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
      have h_loc_15161 : X i ∉ V.ideal := fun h_loc_15161 => hi (by simpa using hy.2 _ h_loc_15161)
      obtain ⟨j, rfl⟩ := hsurj i h_loc_15161
      exact hi (congrFun h0 j)
    · rw [← aeval_rename]
      exact hy.2 _ ((projective_image_homogeneous_test V Y ι hx hc hP).1 hPx)
  rw [aeval_rename]
  exact h_mem_1209 (y ∘ ι) exists_ad_nilpotent_eigenvector_of_row_pairings

end w_arith.dyadic_derivation_condition
