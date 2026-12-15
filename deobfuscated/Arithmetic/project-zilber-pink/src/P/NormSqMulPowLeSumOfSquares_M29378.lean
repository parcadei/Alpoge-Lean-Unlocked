import P.ArithmeticFunctionFamily_M02216
import P.ExistsBoundedEliminantOfInvariantFamil_M35441

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.U.mv_polynomial_degree_bound_1
open SiegelGeometry Matrix Complex SiegelGeometry.number_field_prime_condition_16
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

section
variable {n κ R : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [CommRing R] (e : n × Fin j ≃ κ)
def norm_sq_mul_pow_le_sum_of_squares (R : Type) [CommRing R] : (Fin j → Matrix n n R) →ₐ[R] Matrix κ κ R := .ofLinearMap
  { toFun := fun A => (blockDiagonal A).submatrix e.symm e.symm
    map_add' := fun A B => by rw [blockDiagonal_add]; rfl
    map_smul' := fun c A => by rw [blockDiagonal_smul]; rfl }
  (by show (blockDiagonal 1).submatrix _ _ = 1; rw [blockDiagonal_one, submatrix_one_equiv])
  fun A B => by
    show (blockDiagonal fun k => A k * B k).submatrix _ _ = (blockDiagonal A).submatrix _ _ * (blockDiagonal B).submatrix _ _
    rw [blockDiagonal_mul, submatrix_mul_equiv]
theorem block_diagonal_entry_2 (A : Fin j → Matrix n n R) (p q : n) (i k : Fin j) :
    norm_sq_mul_pow_le_sum_of_squares e R A (e (p, i)) (e (q, k)) = if i = k then A i p q else 0 := by
  show blockDiagonal A (e.symm (e _)) (e.symm (e _)) = _
  rw [e.symm_apply_apply, e.symm_apply_apply, blockDiagonal_apply]
theorem arithmetic_bound_sq (A : Fin j → Matrix n n R) : (norm_sq_mul_pow_le_sum_of_squares e R A)ᵀ = norm_sq_mul_pow_le_sum_of_squares e R fun i => (A i)ᵀ := by
  show ((blockDiagonal A).submatrix _ _)ᵀ = _
  rw [transpose_submatrix, blockDiagonal_transpose]; rfl
theorem normalized_inverse_map {R' : Type} [CommRing R'] (f : R → R') (h : f 0 = 0) (A : Fin j → Matrix n n R) :
    (norm_sq_mul_pow_le_sum_of_squares e R A).map f = norm_sq_mul_pow_le_sum_of_squares e R' fun i => (A i).map f := by
  show ((blockDiagonal A).map f).submatrix e.symm e.symm = _
  rw [blockDiagonal_map _ _ h]; rfl
theorem extension_map_injective : Function.Injective (norm_sq_mul_pow_le_sum_of_squares e R) := fun A B h => funext fun i => Matrix.ext fun p q => by
  simpa [block_diagonal_entry_2] using congrFun (congrFun h (e (p, i))) (e (q, i))
theorem arithmetic_action_invariant {A : Fin j → Matrix n n R} (h : ∀ i, IsUnit (A i).det) : (norm_sq_mul_pow_le_sum_of_squares e R A)⁻¹ = norm_sq_mul_pow_le_sum_of_squares e R fun i => (A i)⁻¹ :=
  inv_eq_right_inv (by rw [← map_mul, ← map_one (norm_sq_mul_pow_le_sum_of_squares e R)]; exact congrArg _ (funext fun i => mul_nonsing_inv _ (h i)))
omit [DecidableEq n] [DecidableEq κ] in
theorem dot_product_equiv_prod (x y : κ → R) : x ⬝ᵥ y = ∑ i, (fun p => x (e (p, i))) ⬝ᵥ fun p => y (e (p, i)) := by
  rw [dotProduct, ← e.sum_comp, Fintype.sum_prod_type_right]; rfl
theorem block_pairing_eq_sum (A : Fin j → Matrix n n R) (x y : κ → R) :
    x ⬝ᵥ norm_sq_mul_pow_le_sum_of_squares e R A *ᵥ y = ∑ i, (fun p => x (e (p, i))) ⬝ᵥ A i *ᵥ fun p => y (e (p, i)) := by
  rw [dot_product_equiv_prod e]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun p => ?_)
  rw [mulVec, dot_product_equiv_prod e, Finset.sum_eq_single i (fun k _ h => by simp [dotProduct, block_diagonal_entry_2, h.symm]) (by simp)]
  simp [dotProduct, mulVec, block_diagonal_entry_2]
theorem block_diagonal_pos_def {A : Fin j → Matrix n n ℝ} (h : ∀ i, (A i).PosDef) : (norm_sq_mul_pow_le_sum_of_squares e ℝ A).PosDef := by
  refine .of_dotProduct_mulVec_pos ((arithmetic_bound_sq e A).trans (congrArg _ (funext fun i => (h i).1))) fun x hx => ?_
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
  obtain ⟨⟨p, i⟩, rfl⟩ := e.surjective a
  rw [block_pairing_eq_sum]
  exact Finset.sum_pos' (fun i _ => (h i).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ i, (h i).dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p, ha⟩)⟩
end

def map_bilinear_expression (g j : ℕ) : Fin g × Fin j ≃ Fin (j * g) := (Equiv.prodComm _ _).trans finProdFinEquiv
def e2 (g j : ℕ) : power_series_order_ideal g × Fin j ≃ power_series_order_ideal (j * g) := (Equiv.sumProdDistrib _ _ _).trans ((map_bilinear_expression g j).sumCongr (map_bilinear_expression g j))
abbrev φ (R : Type) [CommRing R] : (Fin j → upper_half_plane_relation g R) →ₐ[R] upper_half_plane_relation (j * g) R := norm_sq_mul_pow_le_sum_of_squares (e2 g j) R
theorem block_diagonal_adjoint_eq_pair (τ : Fin j → WittCoordinateLift g) : block_diagonal_adjoint τ = norm_sq_mul_pow_le_sum_of_squares (map_bilinear_expression g j) ℂ τ := rfl
variable {R : Type} [CommRing R]
theorem map_from_blocks (a b c d : Fin j → Matrix (Fin g) (Fin g) R) : φ R (fun i => fromBlocks (a i) (b i) (c i) (d i)) =
    fromBlocks (norm_sq_mul_pow_le_sum_of_squares (map_bilinear_expression g j) R a) (norm_sq_mul_pow_le_sum_of_squares (map_bilinear_expression g j) R b) (norm_sq_mul_pow_le_sum_of_squares (map_bilinear_expression g j) R c) (norm_sq_mul_pow_le_sum_of_squares (map_bilinear_expression g j) R d) := by
  ext (x | x) (y | y) <;> rfl
theorem block_symplectic_form : φ R (fun _ : Fin j => J (Fin g) R) = J (Fin (j * g)) R :=
  (map_from_blocks 0 (-1) 1 0).trans (by rw [map_zero, map_neg, map_one]; rfl)
theorem block_specialization_iff (A : Fin j → upper_half_plane_relation g R) : PlaceSpecialization (φ R A) ↔ ∀ i, PlaceSpecialization (A i) := by
  rw [PlaceSpecialization, arithmetic_bound_sq, ← block_symplectic_form, ← map_mul, ← map_mul, ← map_add, map_eq_zero_iff _ (extension_map_injective _), funext_iff]; rfl
theorem realify_matrix_family (A : Fin j → upper_half_plane_relation g ℚ) : toR (φ ℚ A) = φ ℝ fun i => toR (A i) := normalized_inverse_map _ _ Rat.cast_zero A
theorem block_matrix_pos_def {τ : Fin j → WittCoordinateLift g} (h : ∀ i, τ i ∈ exi_130 g) : block_diagonal_adjoint τ ∈ exi_130 (j * g) :=
  ⟨(arithmetic_bound_sq (map_bilinear_expression g j) τ).trans (congrArg _ (funext fun i => (h i).1)), by rw [block_diagonal_adjoint_eq_pair, normalized_inverse_map _ _ zero_im]; exact block_diagonal_pos_def _ fun i => (h i).2⟩
theorem local_components_realize_algebra {τ : Fin j → WittCoordinateLift g} (h : ∀ i, τ i ∈ exi_130 g) : complex_of_rooted_direction_system (block_diagonal_adjoint τ) = φ ℝ fun i => complex_of_rooted_direction_system (τ i) := by
  refine Eq.trans ?_ (map_from_blocks _ _ _ _).symm
  rw [complex_of_rooted_direction_system, block_diagonal_adjoint_eq_pair, normalized_inverse_map _ _ zero_im, normalized_inverse_map _ _ zero_re, arithmetic_action_invariant _ fun i => (h i).2.det_pos.ne'.isUnit]
  simp only [← map_mul, ← map_add, ← map_neg]
  rfl
def combine_germ_bounds (γ : Fin j → GermExpressionBound g) : GermExpressionBound (j * g) := ⟨φ ℤ fun i => (γ i).1, SymplecticGroup.mem_iff.2 (by
  rw [← block_symplectic_form, arithmetic_bound_sq, ← map_mul, ← map_mul]; exact congrArg _ (funext fun i => SymplecticGroup.mem_iff.1 (γ i).2))⟩
theorem arithmetic_action_block_diagonal (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (γ : Fin j → GermExpressionBound g) {τ : Fin j → WittCoordinateLift g} (h : ∀ i, τ i ∈ exi_130 g) :
    arithmeticAction_1 (combine_germ_bounds γ).1 (block_diagonal_adjoint τ) = block_diagonal_adjoint fun i => arithmeticAction_1 (γ i).1 (τ i) := by
  have e : (combine_germ_bounds γ).1.map (Int.cast : ℤ → ℂ) = _ := (normalized_inverse_map _ _ Int.cast_zero _).trans
    ((congrArg _ (funext fun i => (fromBlocks_toBlocks _).symm)).trans (map_from_blocks _ _ _ _))
  rw [arithmeticAction_1, den, e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, block_diagonal_adjoint_eq_pair, block_diagonal_adjoint_eq_pair]
  simp only [← map_mul, ← map_add]
  rw [arithmetic_action_invariant, ← map_mul]
  · rfl
  · exact fun i => (((exists_square_decomposition_of_quartic g).2.1 (γ i)).2 _ (h i)).1.isUnit
theorem summable_and_tsum_fin_product {κ : Type} (j : ℕ) (f : Fin j → κ → ℂ) (h : ∀ i, Summable fun k => ‖f i k‖) :
    (Summable fun n : Fin j → κ => ‖∏ i, f i (n i)‖) ∧ ∑' n : Fin j → κ, ∏ i, f i (n i) = ∏ i, ∑' k, f i k := by
  induction j with
  | zero => exact ⟨.of_finite, by simp⟩
  | succ j ih =>
    obtain ⟨a, b⟩ := ih (fun i => f i.succ) fun i => h _
    rw [← (Fin.consEquiv fun _ => κ).summable_iff, ← (Fin.consEquiv fun _ => κ).tsum_eq, Fin.prod_univ_succ, ← b,
      tsum_mul_tsum_of_summable_norm (h 0) a]
    have e : ∀ x : κ × (Fin j → κ), f 0 x.1 * ∏ i : Fin j, f i.succ (x.2 i) = ∏ i, f i (Fin.consEquiv (fun _ => κ) x i) :=
      fun x => by rw [Fin.prod_univ_succ]; rfl
    have s := Summable.mul_norm (f := f 0) (g := fun n : Fin j → κ => ∏ i : Fin j, f i.succ (n i)) (h 0) a
    exact ⟨s.congr fun x => congrArg norm (e x), tsum_congr fun x => (e x).symm⟩
theorem block_diagonal_slice_relation {τ : Fin j → WittCoordinateLift g} (h : ∀ i, τ i ∈ exi_130 g) (y : power_series_order_ideal (j * g) → ℂ) :
    period_point_functional (block_diagonal_adjoint τ) y = ∏ i, period_point_functional (τ i) (y ∘ Sum.map (height_estimate_of_quartic_duplication i) (height_estimate_of_quartic_duplication i)) := by
  refine Eq.trans ?_ (summable_and_tsum_fin_product j _ fun i => summable_norm_theta_term (h i) _).2
  rw [← ((finProdFinEquiv.symm.arrowCongr (Equiv.refl ℤ)).trans (Equiv.curry _ _ _)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [term, block_diagonal_adjoint_eq_pair, block_pairing_eq_sum, dot_product_equiv_prod (map_bilinear_expression g j), dot_product_equiv_prod (map_bilinear_expression g j) (y ∘ .inr), Finset.sum_div, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ex, Finset.mul_sum, exp_sum]
  rfl

theorem eval_sum_elim_eq_algebra_map_mul (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) : mv_polynomial_degree_bound_1 := fun _ _ => ⟨fun _ h => ⟨block_matrix_pos_def h, fun M c => by
    simp only [number_field_evaluation_estimate, theta_translate_eq_exp_mul]; exact block_diagonal_slice_relation h _⟩,
  ⟨fun R _ => φ R, fun _ _ => ⟨extension_map_injective _, block_specialization_iff⟩, realify_matrix_family, fun _ => local_components_realize_algebra⟩, fun γ => ⟨combine_germ_bounds γ, fun _ => arithmetic_action_block_diagonal exists_square_decomposition_of_quartic γ⟩⟩

theorem mem_real_span_of_rational_duals (𝔩 : Lie g) (Y : upper_half_plane_relation g ℝ) : Y ∈ derivation_residue_set 𝔩 ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      intro l
      convert 𝔩.smul_mem (l 1) hA using 1
      ext a b
      simp only [map_apply, Matrix.smul_apply, smul_eq_mul]
      rw [mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_one_eq_cast]
    | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact zero_mem _
    | add x y _ _ a b => intro l; rw [Matrix.map_add _ (map_add l)]; exact add_mem (a l) (b l)
    | smul c x _ a => exact fun l => a (l.comp (LinearMap.mulLeft ℚ c))
  · let b := Module.Basis.ofVectorSpace ℚ ℝ
    have e : Y = ∑ k ∈ Finset.univ.biUnion fun q : power_series_order_ideal g × power_series_order_ideal g => (b.repr (Y q.1 q.2)).support, b k • toR (Y.map (b.coord k)) := by
      ext p q
      conv_lhs => rw [← b.linearCombination_repr (Y p q), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun q : power_series_order_ideal g × power_series_order_ideal g => (b.repr (Y q.1 q.2)).support) (Finset.mem_univ (p, q)))
        (fun i a => a • b i) fun _ _ => zero_smul _ _]
      simp only [Matrix.sum_apply, Matrix.smul_apply, toR, map_apply, smul_eq_mul, Rat.smul_def, mul_comm]
      rfl
    rw [e]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)
theorem derivation_residue_set_mono_1 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : derivation_residue_set 𝔩 ≤ derivation_residue_set 𝔪 := Submodule.span_mono (Set.image_mono h)
theorem to_real_mem_of_mem (𝔩 : Lie g) (A : upper_half_plane_relation g ℚ) (h : A ∈ 𝔩) : toR A ∈ derivation_residue_set 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem mem_block_diagonal_iff {τ : Fin j → WittCoordinateLift g} (h : ∀ i, τ i ∈ exi_130 g) (Y : Fin j → upper_half_plane_relation g ℝ) :
    φ ℝ Y ∈ dist_le_of_approximates_linear (block_diagonal_adjoint τ) ↔ ∀ i, Y i ∈ dist_le_of_approximates_linear (τ i) := by
  show complex_of_rooted_direction_system (block_diagonal_adjoint τ) * φ ℝ Y + φ ℝ Y * complex_of_rooted_direction_system (block_diagonal_adjoint τ) = 0 ↔ _
  rw [local_components_realize_algebra h, ← map_mul, ← map_mul, ← map_add, map_eq_zero_iff _ (extension_map_injective _), funext_iff]; rfl

end PolynomialMatrix_4.U.mv_polynomial_degree_bound_1
