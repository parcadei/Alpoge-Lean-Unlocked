import P.LieRepresentationOfAdjointGeneration_M84997
import P.ExistsBoundedEliminantOfInvariantFamil_M35441
set_option autoImplicit false

namespace TorsionPoints_1.P.ResidueMatrix
open Matrix SiegelGeometry SiegelGeometry.number_field_prime_condition_16 Sum
section
variable {ι κ μ ι' κ' μ' ι'' h_arg_14523 μ'' R R' : Type} [CommRing R] [CommRing R'] (e : ι ⊕ κ ≃ μ) (e' : ι' ⊕ κ' ≃ μ') (e'' : ι'' ⊕ h_arg_14523 ≃ μ'')
  (A A' : Matrix ι ι' R) (B B' : Matrix κ κ' R)
def block_diagonal_adjoint : Matrix μ μ' R := (fromBlocks A 0 0 B).submatrix e.symm e'.symm
theorem map_block_diagonal_adjoint {f : R → R'} (h : f 0 = 0) : (block_diagonal_adjoint e e' A B).map f = block_diagonal_adjoint e e' (A.map f) (B.map f) := by
  rw [block_diagonal_adjoint, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ h, Matrix.map_zero _ h, block_diagonal_adjoint]
theorem transpose_block_diagonal_adjoint : (block_diagonal_adjoint e e' A B)ᵀ = block_diagonal_adjoint e' e Aᵀ Bᵀ := by rw [block_diagonal_adjoint, transpose_submatrix, fromBlocks_transpose]; rfl
theorem block_adjoint_add : block_diagonal_adjoint e e' A B + block_diagonal_adjoint e e' A' B' = block_diagonal_adjoint e e' (A + A') (B + B') :=
  congrArg (submatrix · e.symm e'.symm) ((fromBlocks_add A 0 0 B A' 0 0 B').trans (by rw [add_zero, add_zero]))
theorem smul_mem_polar_bilinear_form (c : R) : c • block_diagonal_adjoint e e' A B = block_diagonal_adjoint e e' (c • A) (c • B) :=
  congrArg (submatrix · e.symm e'.symm) ((fromBlocks_smul c A 0 0 B).trans (by rw [smul_zero, smul_zero]))
theorem neg_block_diagonal_adjoint : -block_diagonal_adjoint e e' A B = block_diagonal_adjoint e e' (-A) (-B) := by simpa using smul_mem_polar_bilinear_form e e' A B (-1)
theorem block_diagonal_adjoint_zero : block_diagonal_adjoint e e' (0 : Matrix ι ι' R) 0 = 0 := by simp [block_diagonal_adjoint]
theorem dvd_block_adjoint_sub {N : R} (a : ∀ i j, N ∣ (A - A') i j) (b : ∀ i j, N ∣ (B - B') i j) (i : μ) (j : μ') : N ∣ (block_diagonal_adjoint e e' A B - block_diagonal_adjoint e e' A' B') i j := by
  rw [Matrix.sub_apply, block_diagonal_adjoint, block_diagonal_adjoint, submatrix_apply, submatrix_apply]
  rcases e.symm i with i | i <;> rcases e'.symm j with j | j
  exacts [a i j, by simp, by simp, b i j]
variable [Fintype ι'] [Fintype κ'] [Fintype μ']
theorem block_diagonal_adjoint_mul (C : Matrix ι' ι'' R) (D : Matrix κ' h_arg_14523 R) : block_diagonal_adjoint e e' A B * block_diagonal_adjoint e' e'' C D = block_diagonal_adjoint e e'' (A * C) (B * D) := by
  simp [block_diagonal_adjoint, fromBlocks_multiply]
theorem dot_singleton_coordinate (x y : μ' → R) : x ⬝ᵥ y = x ∘ e' ∘ inl ⬝ᵥ y ∘ e' ∘ inl + x ∘ e' ∘ inr ⬝ᵥ y ∘ e' ∘ inr := (e'.sum_comp _).symm.trans (Fintype.sum_sum_type _)
theorem exi_110 (y : μ' → R) : (block_diagonal_adjoint e e' A B *ᵥ y) ∘ e ∘ inl = A *ᵥ y ∘ e' ∘ inl ∧ (block_diagonal_adjoint e e' A B *ᵥ y) ∘ e ∘ inr = B *ᵥ y ∘ e' ∘ inr := by
  constructor <;> funext i <;> simp [block_diagonal_adjoint, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_def]
variable [DecidableEq ι'] [DecidableEq κ'] [DecidableEq μ']
theorem block_diagonal_adjoint_one : block_diagonal_adjoint e' e' (1 : Matrix ι' ι' R) 1 = 1 := by simp [block_diagonal_adjoint]
end
variable {g g' G : ℕ} (ε : Fin g ⊕ Fin g' ≃ Fin G) {τ : WittCoordinateLift g} {τ' : WittCoordinateLift g'}
def eval_product_coeff_relation : power_series_order_ideal g ⊕ power_series_order_ideal g' ≃ power_series_order_ideal G := (Equiv.sumSumSumComm _ _ _ _).trans (ε.sumCongr ε)
theorem block_adjoint_from_blocks {R : Type} [CommRing R] (a b c d : Matrix (Fin g) (Fin g) R) (a' b' c' d' : Matrix (Fin g') (Fin g') R) :
    block_diagonal_adjoint (eval_product_coeff_relation ε) (eval_product_coeff_relation ε) (fromBlocks a b c d) (fromBlocks a' b' c' d') = fromBlocks (block_diagonal_adjoint ε ε a a') (block_diagonal_adjoint ε ε b b') (block_diagonal_adjoint ε ε c c') (block_diagonal_adjoint ε ε d d') := by
  ext (i | i) (j | j) <;> obtain ⟨i | i, rfl⟩ := ε.surjective i <;> obtain ⟨j | j, rfl⟩ := ε.surjective j <;> simp [block_diagonal_adjoint, eval_product_coeff_relation]
theorem block_adjoint_symplectic_form (R : Type) [CommRing R] : J (Fin G) R = block_diagonal_adjoint (eval_product_coeff_relation ε) (eval_product_coeff_relation ε) (J (Fin g) R) (J (Fin g') R) := by
  rw [J, J, J, block_adjoint_from_blocks, ← neg_block_diagonal_adjoint, block_diagonal_adjoint_one, block_diagonal_adjoint_zero]
variable (h : τ ∈ exi_130 g) (h' : τ' ∈ exi_130 g')
include h h'
theorem exists_combined_theta_data : block_diagonal_adjoint ε ε τ τ' ∈ exi_130 G := by
  refine ⟨(transpose_block_diagonal_adjoint _ _ _ _).trans (by rw [h.1, h'.1]), ?_⟩
  rw [map_block_diagonal_adjoint _ _ _ _ Complex.zero_im]
  refine .of_dotProduct_mulVec_pos ((transpose_block_diagonal_adjoint _ _ _ _).trans (congrArg₂ _ h.2.1 h'.2.1)) fun x n => ?_
  rw [dot_singleton_coordinate ε, (exi_110 _ _ _ _ _).1, (exi_110 _ _ _ _ _).2]
  by_cases z : x ∘ ε ∘ inl = 0
  · exact add_pos_of_nonneg_of_pos (h.2.posSemidef.dotProduct_mulVec_nonneg _) (h'.2.dotProduct_mulVec_pos fun z' =>
      n (funext (ε.surjective.forall.2 (Sum.rec (congrFun z) (congrFun z')))))
  · exact add_pos_of_pos_of_nonneg (h.2.dotProduct_mulVec_pos z) (h'.2.posSemidef.dotProduct_mulVec_nonneg _)
theorem exists_linear_matrix_bound : complex_of_rooted_direction_system (block_diagonal_adjoint ε ε τ τ') = block_diagonal_adjoint (eval_product_coeff_relation ε) (eval_product_coeff_relation ε) (complex_of_rooted_direction_system τ) (complex_of_rooted_direction_system τ') := by
  have : (block_diagonal_adjoint ε ε (τ.map Complex.im) (τ'.map Complex.im))⁻¹ = block_diagonal_adjoint ε ε _ _ := inv_eq_right_inv (by
    rw [block_diagonal_adjoint_mul, mul_nonsing_inv _ h.2.det_pos.ne'.isUnit, mul_nonsing_inv _ h'.2.det_pos.ne'.isUnit, block_diagonal_adjoint_one])
  simp only [complex_of_rooted_direction_system, block_adjoint_from_blocks, map_block_diagonal_adjoint _ _ _ _ Complex.zero_im, map_block_diagonal_adjoint _ _ _ _ Complex.zero_re, this, block_diagonal_adjoint_mul, block_adjoint_add, neg_block_diagonal_adjoint]
theorem analytic_polynomial_condition_of_reduction (y : power_series_order_ideal G → ℚ) : exists_rational_intertwiner_of_weight_vanishing (block_diagonal_adjoint ε ε τ τ') y = exists_rational_intertwiner_of_weight_vanishing τ (y ∘ eval_product_coeff_relation ε ∘ inl) * exists_rational_intertwiner_of_weight_vanishing τ' (y ∘ eval_product_coeff_relation ε ∘ inr) := by
  rw [theta_translate_eq_exp_mul, theta_translate_eq_exp_mul, theta_translate_eq_exp_mul, period_point_functional, period_point_functional, period_point_functional, tsum_mul_tsum_of_summable_norm (summable_norm_theta_term h _) (summable_norm_theta_term h' _),
    ← ((ε.arrowCongr (.refl ℤ)).symm.trans (.sumArrowEquivProdArrow _ _ _)).tsum_eq]
  refine tsum_congr fun n => Eq.trans (congrArg ex ?_) (determinant_product_equations_add _ _)
  rw [dot_singleton_coordinate ε, dot_singleton_coordinate ε (_ - _), dot_singleton_coordinate ε (_ ∘ inr), (exi_110 _ _ _ _ _).1, (exi_110 _ _ _ _ _).2, add_div, add_div, add_add_add_comm (_ / 2), add_add_add_comm]
  rfl
omit h h'
theorem sum_abs_log_finite_places_le {σ : ℂ ≃+* ℂ} {u : ℕ → upper_half_plane_relation g ℤ} {u' : ℕ → upper_half_plane_relation g' ℤ} (m : GaloisLevelCompatibility σ τ τ u) (m' : GaloisLevelCompatibility σ τ' τ' u') :
    GaloisLevelCompatibility σ (block_diagonal_adjoint ε ε τ τ') (block_diagonal_adjoint ε ε τ τ') fun N => block_diagonal_adjoint (eval_product_coeff_relation ε) (eval_product_coeff_relation ε) (u N) (u' N) := by
  obtain ⟨⟨c, c0, v⟩, c', h_loc_2249, v'⟩ := And.intro m.val m'.val
  refine ⟨exists_combined_theta_data ε m.src m'.src, exists_combined_theta_data ε m.src m'.src, fun N N' a b => dvd_block_adjoint_sub _ _ _ _ _ _ (m.cyclotomic_exponents_compatible N N' a b) (m'.cyclotomic_exponents_compatible N N' a b), fun N a => (m.mul N a).imp fun k p => ⟨p.1, ?_⟩,
    c * c', mul_ne_zero c0 h_loc_2249, fun N N' a b y => ?_⟩
  · obtain ⟨k', q, r⟩ := m'.mul N a
    rw [block_adjoint_symplectic_form ε, transpose_block_diagonal_adjoint, block_diagonal_adjoint_mul, block_diagonal_adjoint_mul, smul_mem_polar_bilinear_form]
    refine dvd_block_adjoint_sub _ _ _ _ _ _ p.2 fun i j => ?_
    simpa only [sub_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_add_sub_cancel] using dvd_add (r i j) (((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (zmod_eq_of_exponential_eq a (p.1.symm.trans q))).mul_right (J (Fin g') ℤ i j))
  · rw [analytic_polynomial_condition_of_reduction ε m.src m'.src, analytic_polynomial_condition_of_reduction ε m.src m'.src, map_mul, mul_mul_mul_comm]
    exact congrArg₂ _ ((v N N' a b (y ∘ eval_product_coeff_relation ε ∘ inl)).trans (by rw [← (exi_110 (eval_product_coeff_relation ε) _ _ (u' N') y).1]; rfl)) ((v' N N' a b (y ∘ eval_product_coeff_relation ε ∘ inr)).trans (by rw [← (exi_110 (eval_product_coeff_relation ε) _ (u N') _ y).2]; rfl))
end TorsionPoints_1.P.ResidueMatrix
