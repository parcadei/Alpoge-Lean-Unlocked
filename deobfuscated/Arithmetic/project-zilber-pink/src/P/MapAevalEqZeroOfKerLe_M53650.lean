import P.ExistsChartForParameterFiber_M26249
set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.continuous_polynomial_bound
open Matrix Complex SiegelGeometry
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r G : ℕ}

def block_sum_equiv (g r : ℕ) : Matrix (Fin (g + r)) (Fin g) ℂ := (1 : WittCoordinateLift (g + r)).submatrix (Equiv.refl _) (Fin.castAdd r)
theorem mul_block_inclusion_eq_submatrix {κ : Type} (A : Matrix κ (Fin (g + r)) ℂ) : A * block_sum_equiv g r = A.submatrix id (Fin.castAdd r) :=
  mul_submatrix_one _ _ _
theorem block_inclusion_compression (T : WittCoordinateLift (g + r)) : (block_sum_equiv g r)ᵀ * T * block_sum_equiv g r = T.submatrix (Fin.castAdd r) (Fin.castAdd r) := by
  rw [mul_block_inclusion_eq_submatrix, ← transpose_transpose T, ← transpose_mul, mul_block_inclusion_eq_submatrix]; rfl
theorem transpose_inclusion_mul_inclusion : (block_sum_equiv g r)ᵀ * block_sum_equiv g r = 1 := by
  rw [← Matrix.mul_one (block_sum_equiv g r)ᵀ, block_inclusion_compression, submatrix_one _ (Fin.castAdd_injective _ _)]
theorem conj_block_sum_equiv : (block_sum_equiv g r).map (starRingEnd ℂ) = block_sum_equiv g r := congrArg (submatrix · _ _) (map_one (smooth_mollifier_commutator_deriv_bound (n := Fin (g + r))))
theorem normalized_coordinates_mem_adjoin (T : WittCoordinateLift (g + r)) (Q : Matrix (power_series_order_ideal (g + r)) (Fin (g + r)) ℂ)
    (h1 : ∀ a i, Q a (Fin.castAdd r i) = star (stacked_period_matrix T a (Fin.castAdd r i)))
    (h2 : ∀ a j, Q a (Fin.natAdd g j) = (Pi.single (.inl (Fin.natAdd g j)) 1 : power_series_order_ideal (g + r) → ℂ) a) :
    fromCols (stacked_period_matrix T) Q = exists_fraction_of_adjoin_eq (block_sum_equiv g r * (block_sum_equiv g r)ᵀ) T := by
  have a : ∀ (A : WittCoordinateLift (g + r)) i j, (A * (block_sum_equiv g r * (block_sum_equiv g r)ᵀ)) i (Fin.castAdd r j) = A i (Fin.castAdd r j) := fun A i j =>
    congrFun₂ ((mul_block_inclusion_eq_submatrix (A * (block_sum_equiv g r * (block_sum_equiv g r)ᵀ))).symm.trans (Eq.trans (by rw [Matrix.mul_assoc, Matrix.mul_assoc, transpose_inclusion_mul_inclusion, Matrix.mul_one]) (mul_block_inclusion_eq_submatrix A))) i j
  have b : ∀ (A : WittCoordinateLift (g + r)) i j, (A * (block_sum_equiv g r * (block_sum_equiv g r)ᵀ)) i (Fin.natAdd g j) = 0 := fun A i j => by
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (one_apply_ne (i := Fin.natAdd g j) (j := Fin.castAdd r k)
      (Fin.ne_of_val_ne (by simp; omega)))
  have a1 := a 1
  have evr_100 := b 1
  rw [one_mul] at a1 evr_100
  ext (i | i) (j | j)
  · rfl
  · induction j using Fin.addCases <;> simp [exists_fraction_of_adjoin_eq, h1, h2, a, b, a1, evr_100, stacked_period_matrix, Matrix.one_apply, Pi.single_apply]
  · rfl
  · induction j using Fin.addCases <;> simp [exists_fraction_of_adjoin_eq, h1, h2, a1, evr_100, stacked_period_matrix, Matrix.one_apply]
theorem exists_inverse_with_denominator_1 {F : upper_half_plane_relation G ℂ} (h : F.det ≠ 0) : (-I • (F * fromBlocks (I • 1) 0 0 (-I • 1) * F⁻¹)) * F = F * integral_differential_tensor_lattice := by
  rw [smul_mul_assoc, nonsing_inv_mul_cancel_right _ _ h.isUnit, ← mul_smul_comm, fromBlocks_smul]
  simp [smul_smul]

abbrev intermediate_field_of_polynomial_hypotheses : upper_half_plane_relation G ℚ →+* upper_half_plane_relation G ℂ := (Rat.castHom ℂ).mapMatrix
abbrev map_aeval_eq_zero_of_ker_le (𝔨 : Lie G) : Submodule ℂ (upper_half_plane_relation G ℂ) := Submodule.span ℂ (intermediate_field_of_polynomial_hypotheses '' (𝔨 : Set (upper_half_plane_relation G ℚ)))
theorem lie_chart_closed_under_commutator {𝔨 : Lie G} {A : upper_half_plane_relation G ℂ} (h : ∀ B ∈ 𝔨, A * intermediate_field_of_polynomial_hypotheses B - intermediate_field_of_polynomial_hypotheses B * A ∈ map_aeval_eq_zero_of_ker_le 𝔨) : ∀ B ∈ map_aeval_eq_zero_of_ker_le 𝔨, A * B - B * A ∈ map_aeval_eq_zero_of_ker_le 𝔨 :=
  (Submodule.span_le (p := (map_aeval_eq_zero_of_ker_le 𝔨).comap (LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A))).2 (Set.image_subset_iff.2 h)
theorem g_of_lefschetz_and_symmetric_operators {𝔨 : Lie G} {A : upper_half_plane_relation G ℂ} (h : ∀ B ∈ 𝔨, A * intermediate_field_of_polynomial_hypotheses B - intermediate_field_of_polynomial_hypotheses B * A ∈ map_aeval_eq_zero_of_ker_le 𝔨) : PairedRepresentationBounds (-I • A) (map_aeval_eq_zero_of_ker_le 𝔨) := by
  refine ⟨fun A a => lie_chart_closed_under_commutator fun B b => neg_sub (intermediate_field_of_polynomial_hypotheses B * A) _ ▸ neg_mem (lie_chart_closed_under_commutator (fun C c => Submodule.subset_span
    ⟨_, 𝔨.lie_mem b c, by rw [Ring.lie_def, map_sub, map_mul, map_mul]⟩) A a), fun A a => ?_, fun B b => ?_⟩
  · induction a using Submodule.span_induction with
    | mem x h => obtain ⟨B, b, rfl⟩ := h; exact Submodule.subset_span ⟨B, b, by ext; simp⟩
    | zero => simp
    | add x y _ _ a b => exact (map_add smooth_mollifier_commutator_deriv_bound x y).symm ▸ add_mem a b
    | smul c x _ a => exact (show smooth_mollifier_commutator_deriv_bound (c • x) = starRingEnd ℂ c • smooth_mollifier_commutator_deriv_bound x by ext; simp) ▸ Submodule.smul_mem _ _ a
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ (lie_chart_closed_under_commutator h B b)
theorem linearized_chart_map_eval (𝔨 : Lie G) (T : WittCoordinateLift G) :
    Submodule.span ℂ ((fun A => derivation_to_triples T * intermediate_field_of_polynomial_hypotheses A * stacked_period_matrix T) '' (𝔨 : Set (upper_half_plane_relation G ℚ))) = (map_aeval_eq_zero_of_ker_le 𝔨).map (ev T) := by
  rw [Submodule.map_span, Set.image_image]; rfl
theorem period_product_symmetric {𝔨 : Lie G} (h : ∀ A ∈ 𝔨, PlaceSpecialization A) {T : WittCoordinateLift G} (s : T.IsSymm) : ∀ Z ∈ (map_aeval_eq_zero_of_ker_le 𝔨).map (ev T), Z.IsSymm := by
  rw [← linearized_chart_map_eval]
  refine (Submodule.span_le (p := LinearMap.eqLocus (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap .id)).2
    (Set.image_subset_iff.2 fun A a => ?_)
  have e : derivation_to_triples T = (stacked_period_matrix T)ᵀ * J (Fin G) ℂ := by simp [derivation_to_triples, stacked_period_matrix, J, transpose_fromRows, fromCols_mul_fromBlocks, s.eq]
  have := congrArg intermediate_field_of_polynomial_hypotheses (h A a)
  rw [map_add, map_mul, map_mul, map_zero, show intermediate_field_of_polynomial_hypotheses (J _ ℚ) = J _ ℂ by simp [J, fromBlocks_map, Matrix.map_neg],
    add_eq_zero_iff_neg_eq] at this
  change (derivation_to_triples T * intermediate_field_of_polynomial_hypotheses A * stacked_period_matrix T)ᵀ = derivation_to_triples T * intermediate_field_of_polynomial_hypotheses A * stacked_period_matrix T
  rw [e, Matrix.mul_assoc _ (J _ ℂ), transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, mul_neg,
    Matrix.mul_assoc]
  exact congrArg (_ * ·) (congrArg (· * stacked_period_matrix T) this)

end is_admissible_matrix.continuous_polynomial_bound
