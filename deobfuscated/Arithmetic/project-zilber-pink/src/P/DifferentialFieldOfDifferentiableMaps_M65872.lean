import Mathlib
import P.CompareCompatibleMatrixImages_M70059
import P.ExistsUniformValuationBoundOfIsAlgebra_M68187
import P.NumberFieldLocalConditionHolds_M68368
import P.IntegralMulShiftBound_M05344
import P.LogHeightIntLeOfAbsLe_M37046
import P.CoefficientNormEstimate_M83500
import P.NondegenerateMatrixConditionsHold_M24568
import P.AffineHeightNonneg_M98202

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace differentiable_map_condition_3.height_condition_finitely_generated_subfield

noncomputable section

theorem log_height_extend_coordinates_le_sum {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] (ξ : ι → K) :
    Height.logHeight (residue_matrix_condition_6.G.extend_coordinates_1 ξ) ≤ ∑ i, Height.logHeight₁ (ξ i) := by
  classical
  have hx : ∀ a : ι, (![ξ a, 1] : Fin 2 → K) ≠ 0 := fun a h => by simpa using congrFun h 1
  have h_loc_11017 := Height.logHeight_fun_prod_eq (x := fun a : ι => (![ξ a, 1] : Fin 2 → K)) hx
  let f : Option ι → (ι → Fin 2) := fun o => o.elim (fun _ => 1) (fun i a => if a = i then 0 else 1)
  have hcomp : residue_matrix_condition_6.G.extend_coordinates_1 ξ =
      (fun I : ι → Fin 2 => ∏ a, (fun a : ι => (![ξ a, 1] : Fin 2 → K)) a (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [residue_matrix_condition_6.G.extend_coordinates_1, f]
    | some i => simp [residue_matrix_condition_6.G.extend_coordinates_1, f, apply_ite, Finset.prod_ite_eq']
  rw [hcomp]
  calc _ ≤ _ := Height.logHeight_comp_le f _
    _ = ∑ a, Height.logHeight ((fun a : ι => (![ξ a, 1] : Fin 2 → K)) a) := h_loc_11017
    _ = ∑ a, Height.logHeight₁ (ξ a) := by simp [Height.logHeight₁_eq_logHeight]

theorem differential_field_of_differentiable_maps : differentiable_map_condition_3.differential_field_condition_1 := by
  intro F _ _ _
  classical
  let φ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hφ : ∀ x : F, residue_matrix_condition_6.affineHeight_1 (φ x) = residue_matrix_condition_6.affineHeight_1 x := fun x => residue_matrix_condition_6.G.number_field_local_condition_holds_1 F ℂ (φ : F →+* ℂ) x
  have halg : ∀ x : F, IsAlgebraic ℚ (φ x) := fun x => (Algebra.IsAlgebraic.isAlgebraic x).algHom φ
  obtain ⟨h_arg_10234, h_arg_8205, h_arg_10322, -, -, -⟩ := AnalyticFieldExtensions_1.EllipticFieldExtensions.exists_integral_differential_tensor_lattice
  have h_loc_1828 : residue_matrix_condition_6.affineHeight_1 (1 : ℂ) = 0 := by
    have h := h_arg_10322 1 2 isAlgebraic_one
    rw [one_zpow] at h
    norm_num at h
    linarith
  have h_loc_2471 : residue_matrix_condition_6.affineHeight_1 (-1 : ℂ) = 0 := by
    have h := h_arg_10322 (-1) 2 (by simpa using halg (-1))
    have e : ((-1 : ℂ) ^ (2 : ℤ)) = 1 := by norm_num
    rw [e, h_loc_1828] at h
    norm_num at h
    linarith
  have h_mem_1437 : residue_matrix_condition_6.affineHeight_1 (1 : F) = 0 := by rw [← hφ, map_one, h_loc_1828]
  have hmul : ∀ u v : F, residue_matrix_condition_6.affineHeight_1 (u * v) ≤ residue_matrix_condition_6.affineHeight_1 u + residue_matrix_condition_6.affineHeight_1 v := by
    intro u v
    have h := h_arg_10234 (φ u) (φ v) (halg u) (halg v)
    rw [← map_mul, hφ, hφ, hφ] at h
    exact h
  have ten_101 : ∀ (u : F) (r : ℤ), residue_matrix_condition_6.affineHeight_1 (u ^ r) = |(r : ℝ)| * residue_matrix_condition_6.affineHeight_1 u := by
    intro u r
    have h := h_arg_10322 (φ u) r (halg u)
    rw [← map_zpow₀, hφ, hφ] at h
    exact h
  have hnn : ∀ x : F, 0 ≤ residue_matrix_condition_6.affineHeight_1 x := fun x => AnalyticFieldExtensions_1.EllipticFieldExtensions.IntegralLinearForms_1.affine_height_nonneg x
  have height_bound_prod : ∀ {ι : Type} (s : Finset ι) (g : ι → F),
      residue_matrix_condition_6.affineHeight_1 (∏ i ∈ s, g i) ≤ ∑ i ∈ s, residue_matrix_condition_6.affineHeight_1 (g i) := by
    intro ι s g
    induction s using Finset.induction_on with
    | empty => simp [h_mem_1437]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact le_trans (hmul _ _) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    refine ⟨hnn u, hmul u v, ?_, ?_, ten_101 u⟩
    · have e2 : residue_matrix_condition_6.affineHeight_1 ((φ v)⁻¹) = residue_matrix_condition_6.affineHeight_1 v := by
        have h := h_arg_10322 (φ v) (-1) (halg v)
        rw [zpow_neg_one] at h
        rw [h, hφ]
        norm_num
      have h := h_arg_10234 (φ u) ((φ v)⁻¹) (halg u) (by rw [← map_inv₀]; exact halg v⁻¹)
      rw [e2, hφ, ← map_inv₀, ← map_mul, hφ, ← div_eq_mul_inv] at h
      exact h
    · have h := h_arg_8205 (φ u) (-1) (halg u) (by simpa using halg (-1))
      have e : φ u + -1 = φ (u - 1) := by simp [sub_eq_add_neg]
      rw [e, hφ, hφ, h_loc_2471] at h
      have := Real.log_two_lt_d9
      linarith
  · intro ι _ y G
    let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range y)
    haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
    haveI : NumberField K := {}
    let ξ : ι → K := fun i => ⟨y i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    have h_loc_8166 : y = algebraMap K F ∘ ξ := rfl
    have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
      have := Module.finrank_pos (R := ℚ) (M := K); exact_mod_cast this
    have exi_115 : residue_matrix_condition_6.affineHeight_1 (MvPolynomial.aeval y G) = residue_matrix_condition_6.affineHeight_1 (MvPolynomial.aeval ξ G) := by
      rw [h_loc_8166, MvPolynomial.aeval_algebraMap_apply]
      exact residue_matrix_condition_6.G.number_field_local_condition_holds_1 K F (algebraMap K F) _
    have hξ : ∀ i, residue_matrix_condition_6.affineHeight_1 (ξ i) = residue_matrix_condition_6.affineHeight_1 (y i) := fun i =>
      (residue_matrix_condition_6.G.number_field_local_condition_holds_1 K F (algebraMap K F) (ξ i)).symm
    have polynomial_matrix_identity_2 := residue_matrix_condition_6.G.modular_height_bound K ι G ξ
    rw [residue_matrix_condition_6.G.dedekind_height_condition_holds_2 K] at polynomial_matrix_identity_2
    have hpj := log_height_extend_coordinates_le_sum ξ
    have hsum : ∑ i, Height.logHeight₁ (ξ i) = (Module.finrank ℚ K : ℝ) * differentiable_map_condition_3.perfect_field_interpolant y := by
      unfold differentiable_map_condition_3.perfect_field_interpolant
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [residue_matrix_condition_6.G.dedekind_height_condition_holds_2 K, hξ]
    have exh_100 : Real.log (residue_matrix_condition_6.G.coefficient_complexity G : ℝ) ≤ (residue_matrix_condition_6.G.coefficient_complexity G : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
    have exists_weighted_homogeneous_monic_relation : (0 : ℝ) ≤ (G.totalDegree : ℝ) := Nat.cast_nonneg _
    rw [exi_115]
    have h1 : (Module.finrank ℚ K : ℝ) * residue_matrix_condition_6.affineHeight_1 (MvPolynomial.aeval ξ G) ≤
        (Module.finrank ℚ K : ℝ) * ((G.totalDegree : ℝ) * differentiable_map_condition_3.perfect_field_interpolant y + (residue_matrix_condition_6.G.coefficient_complexity G : ℝ)) := by
      have h2 : (G.totalDegree : ℝ) * Height.logHeight (residue_matrix_condition_6.G.extend_coordinates_1 ξ) ≤
          (G.totalDegree : ℝ) * ((Module.finrank ℚ K : ℝ) * differentiable_map_condition_3.perfect_field_interpolant y) := by
        rw [← hsum]; exact mul_le_mul_of_nonneg_left hpj exists_weighted_homogeneous_monic_relation
      have h3 : (Module.finrank ℚ K : ℝ) * Real.log (residue_matrix_condition_6.G.coefficient_complexity G : ℝ) ≤
          (Module.finrank ℚ K : ℝ) * (residue_matrix_condition_6.G.coefficient_complexity G : ℝ) :=
        mul_le_mul_of_nonneg_left exh_100 hd.le
      nlinarith
    exact le_of_mul_le_mul_left h1 hd
  · intro ι _ y a T ha
    unfold differentiable_map_condition_3.exi_136 differentiable_map_condition_3.perfect_field_interpolant
    calc residue_matrix_condition_6.affineHeight_1 (∏ i, y i ^ a i) ≤ ∑ i, residue_matrix_condition_6.affineHeight_1 (y i ^ a i) := height_bound_prod _ _
      _ = ∑ i, |(a i : ℝ)| * residue_matrix_condition_6.affineHeight_1 (y i) := Finset.sum_congr rfl fun i _ => ten_101 _ _
      _ ≤ ∑ i, T * residue_matrix_condition_6.affineHeight_1 (y i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (hnn _)
      _ = T * ∑ i, residue_matrix_condition_6.affineHeight_1 (y i) := (Finset.mul_sum _ _ _).symm
  · intro n y a H Q hy h_loc_3987 ha0 harnack_imaginary_part hQ
    let P : Fin 0 ⊕ Fin n → ℂ := fun s => Sum.elim (fun i : Fin 0 => Fin.elim0 i) (fun j => φ (y j)) s
    have h_loc_21592 : ∀ j, P (Sum.inr j) = φ (y j) := fun j => rfl
    have h_loc_22316 : ∀ b : Fin n → ℤ, AnalyticFieldExtensions_1.weighted_coordinate_eval b P = φ (differentiable_map_condition_3.exi_136 b y) := by
      intro b
      unfold AnalyticFieldExtensions_1.weighted_coordinate_eval differentiable_map_condition_3.exi_136
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => by rw [h_loc_21592, map_zpow₀]
    have hP0 : ∀ j, P (Sum.inr j) ≠ 0 := fun j => by
      rw [h_loc_21592]; exact (map_ne_zero φ).mpr (hy j)
    have h_loc_10405 : ∀ j, IsAlgebraic ℚ (P (Sum.inr j)) := fun j => by rw [h_loc_21592]; exact halg _
    have h_loc_14008 : ∀ j, residue_matrix_condition_6.affineHeight_1 (P (Sum.inr j)) ≤ H := fun j => by rw [h_loc_21592, hφ]; exact h_loc_3987 j
    have hPa : AnalyticFieldExtensions_1.weighted_coordinate_eval a P = 1 := by rw [h_loc_22316, harnack_imaginary_part, map_one]
    refine ⟨?_, ?_⟩
    · obtain ⟨b, analytic_polynomial_condition_of_special_linear, h_loc_24222, hbz, -, h_loc_13085⟩ :=
        AnalyticFieldExtensions_1.EllipticFieldExtensions.IntegralLinearForms_1.elliptic_extension_finite_condition 0 n P a H Q hP0 h_loc_10405 h_loc_14008 ha0 hPa hQ
      refine ⟨b, analytic_polynomial_condition_of_special_linear, h_loc_24222, hbz, ?_⟩
      rw [h_loc_22316, hφ] at h_loc_13085
      exact h_loc_13085
    · intro h_le_1278
      let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range y)
      haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
        (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
      let K' : IntermediateField ℚ ℂ := K.map φ
      let eK : K ≃ₐ[ℚ] K' := IntermediateField.equivMap K φ
      haveI : FiniteDimensional ℚ K' := LinearEquiv.finiteDimensional eK.toLinearEquiv
      have hr : Module.finrank ℚ K' = differentiable_map_condition_3.coefficient_bound_of_algebraic_independence y := (LinearEquiv.finrank_eq eK.toLinearEquiv).symm
      have h_loc_22416 : ∀ j, P (Sum.inr j) ∈ K' := fun j => by
        rw [h_loc_21592]
        exact ⟨y j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩, rfl⟩
      obtain ⟨c, hc0, hc1, hcb, hcz, -⟩ :=
        AnalyticFieldExtensions_1.EllipticFieldExtensions.IntegralLinearForms_1.elliptic_extension_of_matrix_conditions AnalyticFieldExtensions_1.EllipticFieldExtensions.coefficient_norm_estimate AnalyticFieldExtensions_1.EllipticFieldExtensions.nondegenerate_matrix_conditions_hold 0 n P a H Q (differentiable_map_condition_3.coefficient_bound_of_algebraic_independence y) K'
          inferInstance hr.le h_loc_22416 hP0 h_loc_14008 ha0 hPa hQ h_le_1278
      refine ⟨c, hc0, ?_, hcb, hcz⟩
      rw [h_loc_22316] at hc1
      exact φ.toRingHom.injective (by simpa using hc1)

end

end differentiable_map_condition_3.height_condition_finitely_generated_subfield
