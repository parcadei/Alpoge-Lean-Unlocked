module
public import P.MultivariatePolynomialCondition_M84517
import P.DifferentiableThetaValue_M84769
import P.MatrixDifferentiationConditionHolds_M23634
import P.MatrixDifferentialProperty_M07088
import P.RealMatrixCondition_M11308
import P.ExistsPowEqOneOfSiegelFixedPoint_M89654
import P.NatCastMatrixMulApply_M91283
import P.DifferentialIntegralityPropertyHolds_M13012
import P.IntegerMatrixBound_M91067
import P.DifferentialIntegralConditionHolds_M75147

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private lemma matrix_ext_mul_vec_single {X Y : Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ j, X *ᵥ Pi.single j 1 = Y *ᵥ Pi.single j 1) : X = Y := by
  ext i j
  have := congrFun (h j) i
  simpa [mulVec_single_one] using this

private lemma int_matrix_cast_injective {X Y : Matrix (Fin g) (Fin g) ℤ}
    (h : X.map (Int.cast : ℤ → ℂ) = Y.map Int.cast) : X = Y :=
  Matrix.map_injective Int.cast_injective h

private lemma rat_cast_matrix_mul (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map (Int.cast : ℤ → ℂ) = X.map Int.cast * Y.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private lemma cast_complex_matrix_sub (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X - Y).map (Int.cast : ℤ → ℂ) = X.map Int.cast - Y.map Int.cast := by
  ext; simp

private lemma map_int_cast_one_matrix : (1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

private lemma siegel_matrix_symmetry_relation (τ τ' R B : Matrix (Fin g) (Fin g) ℂ)
    (P Q S T : Matrix (Fin g) (Fin g) ℤ) (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hB : B.IsSymm)
    (hBS : B = -(Rᵀ * S.map (Int.cast : ℤ → ℂ)))
    (h_le_5717 : B * τ = 1 - Rᵀ * P.map (Int.cast : ℤ → ℂ))
    (h_arg_7993 : R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ))
    (hR : R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ)) :
    fromBlocks T (-Q) (-S) P ∈ symplecticGroup (Fin g) ℤ ∧
      τ' = siegel_action (fromBlocks T (-Q) (-S) P) τ ∧
      Rᵀ * (P.map (Int.cast : ℤ → ℂ) - S.map (Int.cast : ℤ → ℂ) * τ) = 1 := by
  set projections_preserve_neg_eigenspace := P.map (Int.cast : ℤ → ℂ) with hPc
  set integral_transform_congruence := Q.map (Int.cast : ℤ → ℂ) with one_sub_commutes_ad
  set Sc := S.map (Int.cast : ℤ → ℂ) with hSc
  set relation_witness_compatible := T.map (Int.cast : ℤ → ℂ) with hme_102
  have h_loc_7742 : Rᵀ = Scᵀ * τ' + relation_witness_compatibleᵀ := by rw [hR, transpose_add, transpose_mul, hτ'.eq]
  have e1 : Rᵀ * Sc = Scᵀ * R := by
    have h := congrArg transpose hBS
    rw [hB.eq, transpose_neg, transpose_mul, transpose_transpose, hBS] at h
    exact neg_inj.mp h
  have h1 : relation_witness_compatibleᵀ * Sc = Scᵀ * relation_witness_compatible := by
    rw [h_loc_7742, hR, add_mul, mul_add, Matrix.mul_assoc] at e1
    exact add_left_cancel e1
  have h2 : Rᵀ * (projections_preserve_neg_eigenspace - Sc * τ) = 1 := by
    rw [hBS, neg_mul, neg_eq_iff_eq_neg, neg_sub] at h_le_5717
    rw [mul_sub, ← Matrix.mul_assoc, h_le_5717, sub_sub_cancel]
  have h3 : τ' * (projections_preserve_neg_eigenspace - Sc * τ) = relation_witness_compatible * τ - integral_transform_congruence := by
    rw [mul_sub, ← Matrix.mul_assoc, eq_sub_of_add_eq h_arg_7993.symm, eq_sub_of_add_eq hR.symm, sub_mul]
    abel
  have h4 : relation_witness_compatibleᵀ * projections_preserve_neg_eigenspace - Scᵀ * integral_transform_congruence = 1 := by
    calc relation_witness_compatibleᵀ * projections_preserve_neg_eigenspace - Scᵀ * integral_transform_congruence = Scᵀ * (relation_witness_compatible * τ - integral_transform_congruence) + relation_witness_compatibleᵀ * (projections_preserve_neg_eigenspace - Sc * τ) := by
          rw [mul_sub, mul_sub, ← Matrix.mul_assoc relation_witness_compatibleᵀ Sc τ, h1, ← Matrix.mul_assoc]
          abel
      _ = Rᵀ * (projections_preserve_neg_eigenspace - Sc * τ) := by rw [← h3, h_loc_7742, add_mul, Matrix.mul_assoc]
      _ = 1 := h2
  have h_loc_2751 : projections_preserve_neg_eigenspaceᵀ * relation_witness_compatible - integral_transform_congruenceᵀ * Sc = 1 := by
    have := congrArg transpose h4
    rwa [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      transpose_one] at this
  have hsym : (projections_preserve_neg_eigenspace - Sc * τ)ᵀ * (relation_witness_compatible * τ - integral_transform_congruence) = (relation_witness_compatible * τ - integral_transform_congruence)ᵀ * (projections_preserve_neg_eigenspace - Sc * τ) := by
    rw [← h3, transpose_mul, hτ'.eq, Matrix.mul_assoc]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (projections_preserve_neg_eigenspace - Sc * τ)ᵀ * (relation_witness_compatible * τ - integral_transform_congruence) - (relation_witness_compatible * τ - integral_transform_congruence)ᵀ * (projections_preserve_neg_eigenspace - Sc * τ) =
      (integral_transform_congruenceᵀ * projections_preserve_neg_eigenspace - projections_preserve_neg_eigenspaceᵀ * integral_transform_congruence) + (projections_preserve_neg_eigenspaceᵀ * relation_witness_compatible - integral_transform_congruenceᵀ * Sc - 1) * τ - τ * (relation_witness_compatibleᵀ * projections_preserve_neg_eigenspace - Scᵀ * integral_transform_congruence - 1) -
        τ * (Scᵀ * relation_witness_compatible - relation_witness_compatibleᵀ * Sc) * τ := by
    rw [transpose_sub, transpose_sub, transpose_mul, transpose_mul, hτ.eq]
    noncomm_ring
  rw [hsym, h4, h_loc_2751, h1] at parabolic_lie_automorphism_exp_of_nilpotent_ad
  simp only [sub_self, zero_mul, mul_zero, add_zero, sub_zero] at parabolic_lie_automorphism_exp_of_nilpotent_ad
  rw [eq_comm, sub_eq_zero] at parabolic_lie_automorphism_exp_of_nilpotent_ad
  have map_zeta_ratio_inv_action : Tᵀ * S = Sᵀ * T := int_matrix_cast_injective (by
    rw [rat_cast_matrix_mul, rat_cast_matrix_mul, transpose_map, transpose_map]; exact h1)
  have four_tuple_coordinates : Tᵀ * P - Sᵀ * Q = 1 := int_matrix_cast_injective (by
    rw [cast_complex_matrix_sub, rat_cast_matrix_mul, rat_cast_matrix_mul, transpose_map, transpose_map, map_int_cast_one_matrix]; exact h4)
  have h_loc_6351 : Qᵀ * P = Pᵀ * Q := int_matrix_cast_injective (by
    rw [rat_cast_matrix_mul, rat_cast_matrix_mul, transpose_map, transpose_map]; exact parabolic_lie_automorphism_exp_of_nilpotent_ad)
  refine ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨?_, ?_, ?_⟩, ?_, h2⟩
  · simp [transpose_neg, map_zeta_ratio_inv_action]
  · simp [transpose_neg, h_loc_6351]
  · simpa [transpose_neg] using four_tuple_coordinates
  · have hXR : (projections_preserve_neg_eigenspace - Sc * τ) * Rᵀ = 1 := mul_eq_one_comm.mp h2
    simp only [siegel_action, siegel_action_denominator, fromBlocks_map, toBlocks_fromBlocks₁₁,
      toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    have hn : ∀ X : Matrix (Fin g) (Fin g) ℤ, (-X).map (Int.cast : ℤ → ℂ) = -X.map Int.cast := by
      intro X; ext; simp
    rw [hn, hn, neg_mul, neg_add_eq_sub, ← hPc, ← hSc, ← one_sub_commutes_ad, ← hme_102, ← sub_eq_add_neg,
      inv_eq_right_inv hXR, ← h3, Matrix.mul_assoc, hXR, mul_one]

private lemma complex_cast_int_vector_add (p r : Fin g → ℤ) :
    (fun j => (((p + r) j : ℤ) : ℂ)) = (fun j => (p j : ℂ)) + fun j => (r j : ℂ) := by
  ext; simp

private lemma complex_cast_int_smul (k : ℤ) (p : Fin g → ℤ) :
    (fun j => (((k • p) j : ℤ) : ℂ)) = (k : ℂ) • fun j => (p j : ℂ) := by
  ext; simp

private lemma int_cast_single_one (j : Fin g) :
    (fun i => (((Pi.single j (1 : ℤ) : Fin g → ℤ) i : ℤ) : ℂ)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

private lemma cast_zero_vector : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) = 0 := by
  ext; simp

private lemma weierstrass_map_add (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    weierstrass_uniformization_point τ (p + r) (q + s) = weierstrass_uniformization_point τ p q + weierstrass_uniformization_point τ r s := by
  simp only [weierstrass_uniformization_point, complex_cast_int_vector_add, mulVec_add]
  abel

private lemma uniformization_point_smul (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    weierstrass_uniformization_point τ (k • p) (k • q) = (k : ℂ) • weierstrass_uniformization_point τ p q := by
  simp only [weierstrass_uniformization_point, complex_cast_int_smul, mulVec_smul, smul_add]

private def matrix_of_pair (v : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun i j => v j i

private lemma cast_column_matrix_mul_vec_single (v : Fin g → Fin g → ℤ) (j : Fin g) :
    (matrix_of_pair v).map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (v j i : ℂ) := by
  ext i; simp [matrix_of_pair]

private lemma cast_matrix_mul_vec_single (X : Matrix (Fin g) (Fin g) ℤ) (j : Fin g) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (X i j : ℂ) := by
  ext i; simp

private lemma uniformization_point_exp_identity (hq : differential_continuity_condition_9) {N : ℕ} (hN : N ≠ 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : Der_100 g N) :
    the_102 N τ (z + (N : ℂ) • weierstrass_uniformization_point τ p q) c =
      exp (-(Real.pi * I * ((N : ℂ) ^ 2 * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ)))) -
        2 * Real.pi * I * ((N : ℂ) * ((fun j => (p j : ℂ)) ⬝ᵥ z))) * the_102 N τ z c := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have h := hq g N τ z ((N : ℤ) • p) ((N : ℤ) • q) c hτ
  rw [uniformization_point_smul, Int.cast_natCast, complex_cast_int_smul, complex_cast_int_smul, Int.cast_natCast] at h
  rw [h]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(∑ j, p j * ((c.2 j : ℕ) : ℤ)) + ∑ j, ((c.1 j : ℕ) : ℤ) * q j, ?_⟩
  have exists_root_action_scalar : ((N : ℂ) • fun j => (p j : ℂ)) ⬝ᵥ (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      (N : ℂ) * ((fun j => (p j : ℂ)) ⬝ᵥ z) + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have grading_compatibility_of_conjugation : (fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ ((N : ℂ) • fun j => (q j : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [exists_root_action_scalar, grading_compatibility_of_conjugation, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

private lemma slope_eq_zero_of_exp_affine_eq_one {a C : ℂ} (h : ∀ t : ℂ, exp (t * a + C) = 1) : a = 0 := by
  by_contra ha
  have h0 := h 0
  have h1 := h (Real.pi * I / a)
  rw [zero_mul, zero_add] at h0
  rw [exp_add, h0, mul_one, div_mul_cancel₀ _ ha, exp_pi_mul_I] at h1
  norm_num at h1

private lemma theta_coordinates_affine_rigidity (hq : differential_continuity_condition_9) (hnz : uniformization_differentiability_condition) {N : ℕ}
    (h_le_1119 : 0 < N) (hN2 : 2 ∣ N) {τ τ' R A : Matrix (Fin g) (Fin g) ℂ} {b l : Fin g → ℂ} {c0 : ℂ}
    (hτ : Siegel_1 τ) (hτ' : Siegel_1 τ')
    (hF : ∀ z, theta_coordinates N τ' (R *ᵥ z + b) =
      exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0) • theta_coordinates N τ z)
    (p q p' q' : Fin g → ℤ) (hl : R *ᵥ weierstrass_uniformization_point τ p q = weierstrass_uniformization_point τ' p' q') :
    ((2 * Real.pi * I)⁻¹ • (A + Aᵀ)) *ᵥ weierstrass_uniformization_point τ p q =
      (fun j => (p j : ℂ)) - Rᵀ *ᵥ fun j => (p' j : ℂ) := by
  have lie_103 : N ≠ 0 := by omega
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast lie_103
  set pc : Fin g → ℂ := fun j => (p j : ℂ) with hpc
  set h_loc_11374 : Fin g → ℂ := fun j => (p' j : ℂ) with h_cont_29
  set lam : Fin g → ℂ := (N : ℂ) • weierstrass_uniformization_point τ p q with homogeneous_pred
  let F : (Fin g → ℂ) → ℂ := fun z => z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0
  let E : (Fin g → ℂ) → ℂ := fun z =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (pc ⬝ᵥ τ *ᵥ pc))) - 2 * Real.pi * I * ((N : ℂ) * (pc ⬝ᵥ z))
  let E' : (Fin g → ℂ) → ℂ := fun w =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (h_loc_11374 ⬝ᵥ τ' *ᵥ h_loc_11374))) - 2 * Real.pi * I * ((N : ℂ) * (h_loc_11374 ⬝ᵥ w))
  have rational_function_derivation_identity : ∀ z, exp (F (z + lam) + E z - (E' (R *ᵥ z + b) + F z)) = 1 := by
    intro z
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g N τ z h_le_1119 hN2 hτ)
    have e1 := congrFun (hF (z + lam)) c
    have e2 := congrFun (hF z) c
    have h_loc_10868 : R *ᵥ (z + lam) + b = (R *ᵥ z + b) + (N : ℂ) • weierstrass_uniformization_point τ' p' q' := by
      rw [mulVec_add, homogeneous_pred, mulVec_smul, hl]
      abel
    simp only [theta_coordinates, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 hc
    rw [h_loc_10868, uniformization_point_exp_identity hq lie_103 τ' hτ'.1, e2, homogeneous_pred, uniformization_point_exp_identity hq lie_103 τ hτ.1] at e1
    have key : exp (F (z + lam)) * exp (E z) = exp (E' (R *ᵥ z + b)) * exp (F z) := by
      apply mul_right_cancel₀ hc
      simp only [F, E, E', homogeneous_pred, hpc, h_cont_29]
      linear_combination (-1 : ℂ) * e1
    rw [exp_sub, div_eq_one_iff_eq (exp_ne_zero _), exp_add (F (z + lam)) (E z),
      exp_add (E' (R *ᵥ z + b)) (F z), key]
  have rat_func_derivation_identity : ∀ (v : Fin g → ℂ) (t : ℂ),
      F (t • v + lam) + E (t • v) - (E' (R *ᵥ (t • v) + b) + F (t • v)) =
        t * (v ⬝ᵥ A *ᵥ lam + lam ⬝ᵥ A *ᵥ v - 2 * Real.pi * I * N * (pc ⬝ᵥ v) +
          2 * Real.pi * I * N * (h_loc_11374 ⬝ᵥ R *ᵥ v)) +
        (F lam + E 0 - (E' (R *ᵥ 0 + b) + F 0)) := by
    intro v t
    simp only [F, E, E', mulVec_add, mulVec_smul, mulVec_zero, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_zero, zero_add]
    ring
  have hW : ∀ v : Fin g → ℂ, v ⬝ᵥ ((A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ h_loc_11374)) = 0 := by
    intro v
    have h := slope_eq_zero_of_exp_affine_eq_one fun t => by rw [← rat_func_derivation_identity v t]; exact rational_function_derivation_identity (t • v)
    rw [← h, dotProduct_add, dotProduct_sub, add_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, mulVec_transpose, mulVec_transpose,
      dotProduct_comm v (lam ᵥ* A), ← dotProduct_mulVec, dotProduct_comm v (h_loc_11374 ᵥ* R),
      ← dotProduct_mulVec, dotProduct_comm v pc]
  have h_ne_zero_699 : (A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ h_loc_11374) = 0 := by
    funext j
    simpa using hW (Pi.single j 1)
  rw [homogeneous_pred, mulVec_smul] at h_ne_zero_699
  rw [smul_mulVec]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  funext j
  have h := congrFun h_ne_zero_699 j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
  have hX : ((A + Aᵀ) *ᵥ weierstrass_uniformization_point τ p q) j =
      2 * Real.pi * I * (pc j - (Rᵀ *ᵥ h_loc_11374) j) := by
    apply mul_left_cancel₀ hN'
    linear_combination h
  rw [hX]
  field_simp

private lemma exp_sub_add (U V W : ℂ) : exp (U - V + W) = exp U * exp (W - V) := by
  rw [← exp_add]
  ring_nf

private lemma exists_lattice_image_of_theta_equivalence (hInj : finite_matrix_condition_6) {M : ℕ} (first_period_eq : 0 < M)
    (hM2 : 2 ∣ M)
    {τ τ' R : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (hτ' : Siegel_1 τ')
    (h_loc_758 : ∀ z, theta_data_equivalent M τ τ' z (R *ᵥ z)) (p q : Fin g → ℤ) :
    ∃ p'' q'' : Fin g → ℤ, R *ᵥ weierstrass_uniformization_point τ p q =
      weierstrass_uniformization_point τ' (p + (M : ℤ) • p'') (q + (M : ℤ) • q'') := by
  obtain ⟨κ, hκ, h_loc_8836⟩ := h_loc_758 (weierstrass_uniformization_point τ p q)
  obtain ⟨infinite_place_bounds_1, h_ne_zero_697, h_arg_11677⟩ := h_loc_758 0
  set pc : Fin g → ℂ := fun j => (p j : ℂ) with hpc
  have key : theta_data_equivalent M τ' τ' (weierstrass_uniformization_point τ' p q) (R *ᵥ weierstrass_uniformization_point τ p q) := by
    refine ⟨κ * exp (-(Real.pi * I * (pc ⬝ᵥ τ *ᵥ pc))) /
      (infinite_place_bounds_1 * exp (-(Real.pi * I * (pc ⬝ᵥ τ' *ᵥ pc)))),
      div_ne_zero (mul_ne_zero hκ (exp_ne_zero _)) (mul_ne_zero h_ne_zero_697 (exp_ne_zero _)), ?_⟩
    funext c
    have e1 := congrFun h_loc_8836 c
    have e0 := congrFun h_arg_11677 c
    have bracket_quadratic_form_le := real_matrix_condition_1 g M τ 0 p q c hτ.1
    have definable_formula_exists_arrays := real_matrix_condition_1 g M τ' 0 p q c hτ'.1
    simp only [theta_coordinates, Pi.smul_apply, smul_eq_mul, mulVec_zero, zero_add]
      at e1 e0 bracket_quadratic_form_le definable_formula_exists_arrays ⊢
    rw [exp_sub_add] at bracket_quadratic_form_le definable_formula_exists_arrays
    rw [e1, bracket_quadratic_form_le, definable_formula_exists_arrays, e0, hpc]
    field_simp
  obtain ⟨p'', q'', he⟩ := hInj g M τ' _ _ first_period_eq hM2 hτ' key
  refine ⟨p'', q'', ?_⟩
  rw [he, weierstrass_map_add, uniformization_point_smul]
  push_cast
  rfl

private lemma exists_congruence_blocks_of_theta_equivalence (hInj : finite_matrix_condition_6) {M : ℕ}
    (first_period_eq : 0 < M) (hM2 : 2 ∣ M)
    {τ τ' R : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (hτ' : Siegel_1 τ')
    (h_loc_758 : ∀ z, theta_data_equivalent M τ τ' z (R *ᵥ z)) :
    ∃ P Q S T : Matrix (Fin g) (Fin g) ℤ, matrix_congruence_condition_2 M (fromBlocks T (-Q) (-S) P) ∧
      R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ) ∧
      R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ) := by
  choose sum_range_mul_projector projective_realization_bound hf using exists_lattice_image_of_theta_equivalence hInj first_period_eq hM2 hτ hτ' h_loc_758
  refine ⟨matrix_of_pair fun j => Pi.single j 1 + (M : ℤ) • sum_range_mul_projector (Pi.single j 1) 0,
    matrix_of_pair fun j => 0 + (M : ℤ) • projective_realization_bound (Pi.single j 1) 0,
    matrix_of_pair fun j => 0 + (M : ℤ) • sum_range_mul_projector 0 (Pi.single j 1),
    matrix_of_pair fun j => Pi.single j 1 + (M : ℤ) • projective_realization_bound 0 (Pi.single j 1), ?_, ?_, ?_⟩
  · intro i j
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
      simp [h, matrix_of_pair, Pi.single_apply, one_apply, fromBlocks, Matrix.sub_apply]
  · refine matrix_ext_mul_vec_single fun j => ?_
    rw [← mulVec_mulVec, add_mulVec, ← mulVec_mulVec, cast_column_matrix_mul_vec_single,
      cast_column_matrix_mul_vec_single]
    have := hf (Pi.single j 1) 0
    unfold weierstrass_uniformization_point at this
    rw [int_cast_single_one, cast_zero_vector, add_zero] at this
    exact this
  · refine matrix_ext_mul_vec_single fun j => ?_
    rw [add_mulVec, ← mulVec_mulVec, cast_column_matrix_mul_vec_single, cast_column_matrix_mul_vec_single]
    have := hf 0 (Pi.single j 1)
    unfold weierstrass_uniformization_point at this
    rw [int_cast_single_one, cast_zero_vector, mulVec_zero, zero_add] at this
    exact this

private lemma congruence_condition_comp {M : ℕ} (hM : 3 ≤ M)
    {γ γ' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ) (hc : matrix_congruence_condition_2 M γ) (hc' : matrix_congruence_condition_2 M γ')
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (he : siegel_action γ' τ = siegel_action γ τ) :
    γ' = γ := by
  let G : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
  set rational_matrix_algebra_extension_condition : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) with h_ne_zero_631
  have h_mem_1094 : rational_matrix_algebra_extension_condition ∈ symplecticGroup (Fin g) ℤ := (G⁻¹).2
  have hl : rational_matrix_algebra_extension_condition * γ = 1 := by
    have := congrArg Subtype.val (inv_mul_cancel G)
    rwa [Submonoid.coe_mul, Submonoid.coe_one] at this
  have hr : γ * rational_matrix_algebra_extension_condition = 1 := by
    have := congrArg Subtype.val (mul_inv_cancel G)
    rwa [Submonoid.coe_mul, Submonoid.coe_one] at this
  set δ := rational_matrix_algebra_extension_condition * γ' with hδ
  have h_mem_15 : δ ∈ symplecticGroup (Fin g) ℤ := Submonoid.mul_mem _ h_mem_1094 hγ'
  have hfix : siegel_action δ τ = τ := by
    have h_loc_18423 : Siegel_1 (siegel_action δ τ) := (differential_integral_condition_holds g δ τ h_mem_15 hτ).2
    have h1 : siegel_action γ (siegel_action δ τ) = siegel_action γ τ := by
      rw [← (differential_integrality_property_holds g γ δ τ hγ h_mem_15 hτ).1, hδ, ← Matrix.mul_assoc, hr,
        Matrix.one_mul, he]
    have h2 := congrArg (siegel_action rational_matrix_algebra_extension_condition) h1
    rw [← (differential_integrality_property_holds g rational_matrix_algebra_extension_condition γ _ h_mem_1094 hγ h_loc_18423).1,
      ← (differential_integrality_property_holds g rational_matrix_algebra_extension_condition γ τ h_mem_1094 hγ hτ).1, hl, integer_matrix_bound,
      integer_matrix_bound] at h2
    exact h2
  obtain ⟨k, hk, ten_101⟩ := exists_pow_eq_one_of_siegel_fixed_point g δ τ h_mem_15 hτ hfix
  have h_loc_23814 : matrix_congruence_condition_2 M δ := by
    intro i j
    have hsub : δ - 1 = rational_matrix_algebra_extension_condition * ((γ' - 1) - (γ - 1)) := by
      rw [hδ, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, hl, Matrix.mul_one]
      abel
    rw [hsub, Matrix.mul_apply]
    exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left (by
      rw [Matrix.sub_apply]; exact dvd_sub (hc' l j) (hc l j)) _
  have h1 := derivative_integral_condition_holds (Fin g ⊕ Fin g) δ M k hM hk ten_101 h_loc_23814
  calc γ' = γ * δ := by rw [hδ, ← Matrix.mul_assoc, hr, Matrix.one_mul]
    _ = γ := by rw [h1, Matrix.mul_one]

private def scaled_frequency (N : ℕ) (p : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (((N : ℤ) * p j : ℤ) : ℂ)

private def theta_term_1 (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * (scaled_frequency N p ⬝ᵥ τ *ᵥ scaled_frequency N p)) -
    2 * Real.pi * I * (scaled_frequency N p ⬝ᵥ z)

private lemma theta_coordinate_translation (hQ : differential_continuity_condition_9) {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) :
    theta_coordinates N τ (z + (N : ℂ) • weierstrass_uniformization_point τ p q) =
      exp (theta_term_1 N τ p z) • theta_coordinates N τ z := by
  funext c
  simp only [theta_coordinates, Pi.smul_apply, smul_eq_mul]
  rw [uniformization_point_exp_identity hQ hN τ hτ z p q c]
  have wed_100 : scaled_frequency N p = (N : ℂ) • fun j => (p j : ℂ) := by
    funext j; simp [scaled_frequency]
  simp only [theta_term_1, wed_100, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring_nf

private lemma exists_affine_complex_representation (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ) :
    Differentiable ℂ fun z : Fin g → ℂ => R *ᵥ z + b :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin R)).differentiable.add_const b

private lemma exists_matrix_of_theta_equivalence (hV : uniformization_differentiability_condition) (hI : finite_matrix_condition_6)
    {N : ℕ} (h_le_1119 : 0 < N) (hN2 : 2 ∣ N) {τ τ' R : Matrix (Fin g) (Fin g) ℂ} {b : Fin g → ℂ}
    (hτ : Siegel_1 τ) (hτ' : Siegel_1 τ') (h_loc_758 : ∀ z, theta_data_equivalent N τ τ' z (R *ᵥ z + b)) :
    ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
      theta_coordinates N τ' (R *ᵥ z + b) = exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) •
        theta_coordinates N τ z := by
  have hD := matrix_differential_property
  have hQ := real_matrix_condition_1
  have hE := matrix_differentiation_condition_holds
  have lie_103 : N ≠ 0 := by omega
  choose κ h_loc_8506 hκ using h_loc_758
  have hθ : ∀ z, theta_coordinates N τ z ≠ 0 := fun z => hV g N τ z h_le_1119 hN2 hτ
  have hcomp : ∀ z c, the_102 N τ z c ≠ 0 →
      κ z = the_102 N τ' (R *ᵥ z + b) c / the_102 N τ z c := by
    intro z c hc
    have h := congrFun (hκ z) c
    simp only [theta_coordinates, Pi.smul_apply, smul_eq_mul] at h
    rw [h, mul_div_cancel_right₀ _ hc]
  have hdiff : Differentiable ℂ κ := by
    intro z0
    obtain ⟨c, hc⟩ : ∃ c, the_102 N τ z0 c ≠ 0 := by
      by_contra h
      push Not at h
      exact hθ z0 (funext h)
    have exi_115 : ∀ᶠ z in nhds z0, the_102 N τ z c ≠ 0 :=
      (hD g N τ c hτ z0).continuousAt.eventually_ne hc
    have hnum : DifferentiableAt ℂ (fun z => the_102 N τ' (R *ᵥ z + b) c) z0 :=
      ((hD g N τ' c hτ').comp (exists_affine_complex_representation R b)) z0
    have hden : DifferentiableAt ℂ (fun z => the_102 N τ z c) z0 := hD g N τ c hτ z0
    refine (hnum.mul (hden.inv hc)).congr_of_eventuallyEq ?_
    filter_upwards [exi_115] with z hz
    rw [hcomp z c hz, div_eq_mul_inv]
    rfl
  have hper : ∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + (N : ℂ) • weierstrass_uniformization_point τ p q) = exp (a ⬝ᵥ z + c) * κ z := by
    intro p q
    have hshift : ∀ z,
        theta_coordinates N τ' (R *ᵥ z + b + R *ᵥ ((N : ℂ) • weierstrass_uniformization_point τ p q)) =
        (κ (z + (N : ℂ) • weierstrass_uniformization_point τ p q) * exp (theta_term_1 N τ p z) / κ z) •
          theta_coordinates N τ' (R *ᵥ z + b) := by
      intro z
      have h1 : R *ᵥ z + b + R *ᵥ ((N : ℂ) • weierstrass_uniformization_point τ p q) =
          R *ᵥ (z + (N : ℂ) • weierstrass_uniformization_point τ p q) + b := by
        rw [mulVec_add]
        abel
      rw [h1, hκ, theta_coordinate_translation hQ lie_103 hτ.1 z p q, hκ z, smul_smul, smul_smul]
      congr 1
      field_simp [h_loc_8506 z]
    obtain ⟨p', q', hpq⟩ := hI g N τ' (R *ᵥ 0 + b)
      (R *ᵥ 0 + b + R *ᵥ ((N : ℂ) • weierstrass_uniformization_point τ p q)) h_le_1119 hN2 hτ'
      ⟨_, div_ne_zero (mul_ne_zero (h_loc_8506 _) (exp_ne_zero _)) (h_loc_8506 0), hshift 0⟩
    have h_loc_10868 : R *ᵥ ((N : ℂ) • weierstrass_uniformization_point τ p q) = (N : ℂ) • weierstrass_uniformization_point τ' p' q' :=
      add_left_cancel hpq
    refine ⟨(-(2 * Real.pi * I)) • (scaled_frequency N p' ᵥ* R) +
        (2 * Real.pi * I) • scaled_frequency N p,
      -(Real.pi * I * (scaled_frequency N p' ⬝ᵥ τ' *ᵥ scaled_frequency N p')) -
        2 * Real.pi * I * (scaled_frequency N p' ⬝ᵥ b) +
        Real.pi * I * (scaled_frequency N p ⬝ᵥ τ *ᵥ scaled_frequency N p), fun z => ?_⟩
    have hz := hshift z
    rw [h_loc_10868, theta_coordinate_translation hQ lie_103 hτ'.1] at hz
    have aev_102 := smul_left_injective ℂ (hV g N τ' (R *ᵥ z + b) h_le_1119 hN2 hτ') hz
    have hlo_102 : κ (z + (N : ℂ) • weierstrass_uniformization_point τ p q) =
        exp (theta_term_1 N τ' p' (R *ᵥ z + b) - theta_term_1 N τ p z) * κ z := by
      rw [exp_sub, aev_102]
      field_simp [h_loc_8506 z, exp_ne_zero]
    rw [hlo_102]
    congr 2
    simp only [theta_term_1, dotProduct_add, dotProduct_mulVec, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    ring
  obtain ⟨A, l, c, h_loc_3500⟩ := hE g N τ κ (by omega) hτ hdiff h_loc_8506 hper
  exact ⟨A, l, c, fun z => by rw [hκ z, h_loc_3500 z]⟩

private lemma siegel_action_of_congruence (hInj : finite_matrix_condition_6)
    (hnz : uniformization_differentiability_condition) {M : ℕ} (hM : 3 ≤ M) (hM2 : 2 ∣ M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hcong : matrix_congruence_condition_2 M γ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    {A : Matrix (Fin g) (Fin g) ℂ} {h : (Fin g → ℂ) → ℂ}
    (hθ : ∀ z c, the_102 M (siegel_action γ τ) (A *ᵥ z) c = h z * the_102 M τ z c) :
    A = (siegel_action_denominator γ τ)⁻¹ᵀ := by
  have first_period_eq : 0 < M := by omega
  have hτ' : Siegel_1 (siegel_action γ τ) := (differential_integral_condition_holds g γ τ hγ hτ).2
  have h_loc_758 : ∀ z, theta_data_equivalent M τ (siegel_action γ τ) z (A *ᵥ z) := by
    intro z
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g M (siegel_action γ τ) (A *ᵥ z) first_period_eq hM2 hτ')
    have hz : h z ≠ 0 := by
      intro h0
      apply hc
      simp only [theta_coordinates, Pi.zero_apply]
      rw [hθ z c, h0, zero_mul]
    refine ⟨h z, hz, funext fun c => ?_⟩
    simp only [theta_coordinates, Pi.smul_apply, smul_eq_mul]
    exact hθ z c
  obtain ⟨local_transform_compatibility, l, c0, hF⟩ := exists_matrix_of_theta_equivalence hnz hInj first_period_eq hM2 (b := 0) hτ hτ'
    (by simpa only [add_zero] using h_loc_758)
  obtain ⟨P, Q, S, T, h_arg_3025, h_arg_7993, hR⟩ := exists_congruence_blocks_of_theta_equivalence hInj first_period_eq hM2 hτ hτ' h_loc_758
  set B : Matrix (Fin g) (Fin g) ℂ := (2 * Real.pi * I)⁻¹ • (local_transform_compatibility + local_transform_compatibilityᵀ) with h_arg_4920
  have h_loc_243 : B.IsSymm := by
    rw [IsSymm, h_arg_4920, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have coefficient_linear_map_3 := theta_coordinates_affine_rigidity real_matrix_condition_1 hnz first_period_eq hM2 hτ hτ' hF
  have h_loc_12114 : ∀ j, weierstrass_uniformization_point τ (Pi.single j 1) 0 = τ *ᵥ Pi.single j 1 := by
    intro j; rw [weierstrass_uniformization_point, int_cast_single_one, cast_zero_vector, add_zero]
  have h_loc_11300 : ∀ j, weierstrass_uniformization_point τ 0 (Pi.single j 1) = Pi.single j 1 := by
    intro j; rw [weierstrass_uniformization_point, int_cast_single_one, cast_zero_vector, mulVec_zero, zero_add]
  have h_le_5717 : B * τ = 1 - Aᵀ * P.map (Int.cast : ℤ → ℂ) := by
    refine matrix_ext_mul_vec_single fun j => ?_
    have h := coefficient_linear_map_3 (Pi.single j 1) 0 (fun i => P i j) (fun i => Q i j) (by
      rw [h_loc_12114, mulVec_mulVec, h_arg_7993, add_mulVec, ← mulVec_mulVec, cast_matrix_mul_vec_single,
        cast_matrix_mul_vec_single]
      rfl)
    rw [h_loc_12114, mulVec_mulVec, int_cast_single_one] at h
    rw [h, sub_mulVec, one_mulVec, ← mulVec_mulVec, cast_matrix_mul_vec_single]
  have hBS : B = -(Aᵀ * S.map (Int.cast : ℤ → ℂ)) := by
    refine matrix_ext_mul_vec_single fun j => ?_
    have h := coefficient_linear_map_3 0 (Pi.single j 1) (fun i => S i j) (fun i => T i j) (by
      rw [h_loc_11300, hR, add_mulVec, ← mulVec_mulVec, cast_matrix_mul_vec_single, cast_matrix_mul_vec_single]
      rfl)
    rw [h_loc_11300, cast_zero_vector, zero_sub] at h
    rw [h, neg_mulVec, ← mulVec_mulVec, cast_matrix_mul_vec_single]
  obtain ⟨h_arg_3721, hact, hinv⟩ :=
    siegel_matrix_symmetry_relation τ (siegel_action γ τ) A B P Q S T hτ.1 hτ'.1 h_loc_243 hBS h_le_5717 h_arg_7993 hR
  have heq := congruence_condition_comp hM hγ h_arg_3721 hcong h_arg_3025 hτ hact.symm
  have hn : ∀ X : Matrix (Fin g) (Fin g) ℤ, (-X).map (Int.cast : ℤ → ℂ) = -X.map Int.cast := by
    intro X; ext; simp
  have hden : siegel_action_denominator (fromBlocks T (-Q) (-S) P) τ =
      P.map (Int.cast : ℤ → ℂ) - S.map (Int.cast : ℤ → ℂ) * τ := by
    simp only [siegel_action_denominator, fromBlocks_map, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    rw [hn, neg_mul, neg_add_eq_sub]
  have h_loc_14065 : Aᵀ = (siegel_action_denominator γ τ)⁻¹ := by
    rw [← heq, hden]
    exact (inv_eq_left_inv hinv).symm
  rw [← h_loc_14065, transpose_transpose]

theorem differentiable_polynomial_condition_1 : congruence_action_of_differentiability := by
  intro hInj hnz g
  refine ⟨6, by norm_num, fun M hM hK γ hγ hcong τ hτ A h hθ => ⟨?_, ?_⟩⟩
  · exact isUnit_iff_ne_zero.2 (differential_integral_condition_holds g γ τ hγ hτ).1
  · have abv_100 : 6 ≤ M := Nat.le_of_dvd hM hK
    exact siegel_action_of_congruence hInj hnz (by omega)
      (dvd_trans (by norm_num : (2 : ℕ) ∣ 6) hK) hγ hcong hτ hθ

end w_arith.AbelianHeights_1

