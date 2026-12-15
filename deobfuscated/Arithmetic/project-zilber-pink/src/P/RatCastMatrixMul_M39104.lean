module
public import P.MultivariatePolynomialCondition_M84517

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
      τ' = siegel_action (fromBlocks T (-Q) (-S) P) τ := by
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
  refine ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩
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

private lemma complex_cast_vector_sub (p r : Fin g → ℤ) :
    (fun j => (((p - r) j : ℤ) : ℂ)) = (fun j => (p j : ℂ)) - fun j => (r j : ℂ) := by
  ext; simp

private lemma int_cast_single_one (j : Fin g) :
    (fun i => (((Pi.single j (1 : ℤ) : Fin g → ℤ) i : ℤ) : ℂ)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

private lemma cast_zero_vector : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) = 0 := by
  ext; simp

private lemma uniformization_zero_zero (τ : Matrix (Fin g) (Fin g) ℂ) : weierstrass_uniformization_point τ 0 0 = 0 := by
  rw [weierstrass_uniformization_point, cast_zero_vector, mulVec_zero, add_zero]

private lemma weierstrass_map_add (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    weierstrass_uniformization_point τ (p + r) (q + s) = weierstrass_uniformization_point τ p q + weierstrass_uniformization_point τ r s := by
  simp only [weierstrass_uniformization_point, complex_cast_int_vector_add, mulVec_add]
  abel

private lemma weierstrass_uniformization_sub (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    weierstrass_uniformization_point τ (p - r) (q - s) = weierstrass_uniformization_point τ p q - weierstrass_uniformization_point τ r s := by
  simp only [weierstrass_uniformization_point, complex_cast_vector_sub, mulVec_sub]
  abel

private lemma uniformization_point_smul (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    weierstrass_uniformization_point τ (k • p) (k • q) = (k : ℂ) • weierstrass_uniformization_point τ p q := by
  simp only [weierstrass_uniformization_point, complex_cast_int_smul, mulVec_smul, smul_add]

private lemma exists_transformed_period {N M : ℕ} (hM : 0 < M) (τ τ' R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ)
    (h_loc_13670 : ∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ scaled_period_vector τ M p q + b = scaled_period_vector τ' M p q + (N : ℂ) • weierstrass_uniformization_point τ' p' q')
    (p q : Fin g → ℤ) : ∃ p'' q'' : Fin g → ℤ, R *ᵥ weierstrass_uniformization_point τ p q =
      weierstrass_uniformization_point τ' (p + ((M : ℤ) * N) • p'') (q + ((M : ℤ) * N) • q'') := by
  obtain ⟨p0, q0, h0⟩ := h_loc_13670 0 0
  have hb : b = (N : ℂ) • weierstrass_uniformization_point τ' p0 q0 := by
    rwa [scaled_period_vector, scaled_period_vector, uniformization_zero_zero, uniformization_zero_zero, smul_zero, mulVec_zero,
      zero_add, zero_add] at h0
  obtain ⟨p', q', h⟩ := h_loc_13670 p q
  refine ⟨p' - p0, q' - q0, ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [scaled_period_vector, mulVec_smul, hb] at h
  have h' : (M : ℂ)⁻¹ • (R *ᵥ weierstrass_uniformization_point τ p q) = (M : ℂ)⁻¹ • weierstrass_uniformization_point τ' p q +
      (N : ℂ) • (weierstrass_uniformization_point τ' p' q' - weierstrass_uniformization_point τ' p0 q0) := by
    rw [eq_sub_of_add_eq h, smul_sub]
    abel
  have h'' := congrArg (fun v => (M : ℂ) • v) h'
  simp only [smul_add, smul_smul, mul_inv_cancel₀ hM', one_smul] at h''
  rw [h'', weierstrass_map_add, uniformization_point_smul, weierstrass_uniformization_sub]
  push_cast
  rfl

private def matrix_of_pair (v : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun i j => v j i

private lemma cast_column_matrix_mul_vec_single (v : Fin g → Fin g → ℤ) (j : Fin g) :
    (matrix_of_pair v).map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (v j i : ℂ) := by
  ext i; simp [matrix_of_pair]

private lemma exists_period_block_matrix {N M : ℕ} (hM : 0 < M)
    (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ)
    (h_loc_13670 : ∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ scaled_period_vector τ M p q + b = scaled_period_vector τ' M p q + (N : ℂ) • weierstrass_uniformization_point τ' p' q') :
    ∃ P Q S T : Matrix (Fin g) (Fin g) ℤ, matrix_congruence_condition_2 (M * N) (fromBlocks T (-Q) (-S) P) ∧
      R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ) ∧
      R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ) := by
  choose sum_range_mul_projector projective_realization_bound hf using exists_transformed_period hM τ τ' R b h_loc_13670
  set k : ℤ := (M : ℤ) * N with hk
  refine ⟨matrix_of_pair fun j => Pi.single j 1 + k • sum_range_mul_projector (Pi.single j 1) 0,
    matrix_of_pair fun j => 0 + k • projective_realization_bound (Pi.single j 1) 0,
    matrix_of_pair fun j => 0 + k • sum_range_mul_projector 0 (Pi.single j 1),
    matrix_of_pair fun j => Pi.single j 1 + k • projective_realization_bound 0 (Pi.single j 1), ?_, ?_, ?_⟩
  · have hdvd : ((M * N : ℕ) : ℤ) = k := by rw [hk]; push_cast; rfl
    intro i j
    rw [hdvd]
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
      simp [h, matrix_of_pair, Pi.single_apply,     one_apply, fromBlocks, Matrix.sub_apply]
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
    (hN : 0 < N) (hN2 : 2 ∣ N) {τ τ' R A : Matrix (Fin g) (Fin g) ℂ} {b l : Fin g → ℂ} {c0 : ℂ}
    (hτ : Siegel_1 τ) (hτ' : Siegel_1 τ')
    (hF : ∀ z, theta_coordinates N τ' (R *ᵥ z + b) =
      exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0) • theta_coordinates N τ z)
    (p q p' q' : Fin g → ℤ) (hl : R *ᵥ weierstrass_uniformization_point τ p q = weierstrass_uniformization_point τ' p' q') :
    ((2 * Real.pi * I)⁻¹ • (A + Aᵀ)) *ᵥ weierstrass_uniformization_point τ p q =
      (fun j => (p j : ℂ)) - Rᵀ *ᵥ fun j => (p' j : ℂ) := by
  have lie_103 : N ≠ 0 := hN.ne'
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
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g N τ z hN hN2 hτ)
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

theorem finite_matrix_polynomial_bound : symplectic_congruence_of_affine_theta_descent := by
  intro hq hnz hfac g M τ τ' R b hM _ hτ hτ' h_loc_758 h_loc_13670
  obtain ⟨A, l, c0, hF⟩ := hfac g τ τ' R b hτ hτ' h_loc_758
  obtain ⟨P, Q, S, T, hcong, h_arg_7993, hR⟩ := exists_period_block_matrix hM τ τ' R b h_loc_13670
  set B : Matrix (Fin g) (Fin g) ℂ := (2 * Real.pi * I)⁻¹ • (A + Aᵀ) with h_arg_4920
  have h_loc_243 : B.IsSymm := by
    rw [IsSymm, h_arg_4920, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have coefficient_linear_map_3 := theta_coordinates_affine_rigidity hq hnz two_pos (dvd_refl 2) hτ hτ' hF
  have h_loc_12114 : ∀ j, weierstrass_uniformization_point τ (Pi.single j 1) 0 = τ *ᵥ Pi.single j 1 := by
    intro j; rw [weierstrass_uniformization_point, int_cast_single_one, cast_zero_vector, add_zero]
  have h_loc_11300 : ∀ j, weierstrass_uniformization_point τ 0 (Pi.single j 1) = Pi.single j 1 := by
    intro j; rw [weierstrass_uniformization_point, int_cast_single_one, cast_zero_vector, mulVec_zero, zero_add]
  have h_le_5717 : B * τ = 1 - Rᵀ * P.map (Int.cast : ℤ → ℂ) := by
    refine matrix_ext_mul_vec_single fun j => ?_
    have h := coefficient_linear_map_3 (Pi.single j 1) 0 (fun i => P i j) (fun i => Q i j) (by
      rw [h_loc_12114, mulVec_mulVec, h_arg_7993, add_mulVec, ← mulVec_mulVec, cast_matrix_mul_vec_single,
        cast_matrix_mul_vec_single]
      rfl)
    rw [h_loc_12114, mulVec_mulVec, int_cast_single_one] at h
    rw [h, sub_mulVec, one_mulVec, ← mulVec_mulVec, cast_matrix_mul_vec_single]
  have hBS : B = -(Rᵀ * S.map (Int.cast : ℤ → ℂ)) := by
    refine matrix_ext_mul_vec_single fun j => ?_
    have h := coefficient_linear_map_3 0 (Pi.single j 1) (fun i => S i j) (fun i => T i j) (by
      rw [h_loc_11300, hR, add_mulVec, ← mulVec_mulVec, cast_matrix_mul_vec_single, cast_matrix_mul_vec_single]
      rfl)
    rw [h_loc_11300, cast_zero_vector, zero_sub] at h
    rw [h, neg_mulVec, ← mulVec_mulVec, cast_matrix_mul_vec_single]
  obtain ⟨h_arg_3721, hact⟩ :=
    siegel_matrix_symmetry_relation τ τ' R B P Q S T hτ.1 hτ'.1 h_loc_243 hBS h_le_5717 h_arg_7993 hR
  exact ⟨_, h_arg_3721, hcong, hact⟩

end w_arith.AbelianHeights_1


