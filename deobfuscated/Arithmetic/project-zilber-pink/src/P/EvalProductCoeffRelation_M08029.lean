import P.GermValueMul_M27053

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Complex SiegelGeometry SiegelGeometry.number_field_prime_condition_16
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  (e : μ ≃ ι × κ)
def det_linear_evaluations_eq_det_mul_det (R : Type) [CommRing R] : Matrix ι ι R →ₐ[R] Matrix μ μ R :=
  AlgHom.ofLinearMap
    { toFun A := (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e
      map_add' A B := by rw [add_kronecker]; rfl
      map_smul' c A := by rw [smul_kronecker]; rfl }
    (by change ((1 : Matrix ι ι R) ⊗ₖ (1 : Matrix κ κ R)).submatrix e e = 1
        rw [one_kronecker_one, submatrix_one_equiv])
    fun A B => by
      change ((A * B) ⊗ₖ (1 : Matrix κ κ R)).submatrix e e =
        (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e * (B ⊗ₖ (1 : Matrix κ κ R)).submatrix e e
      rw [submatrix_mul_equiv, ← mul_kronecker_mul, mul_one]
variable {R R' : Type} [CommRing R] [CommRing R']
theorem det_transform_identity (A : Matrix ι ι R) : det_linear_evaluations_eq_det_mul_det e R A = (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e := rfl
theorem block_matrix_apply (A : Matrix ι ι R) (i j : μ) : det_linear_evaluations_eq_det_mul_det e R A i j = if (e i).2 = (e j).2 then A (e i).1 (e j).1 else 0 := by
  simp [det_transform_identity, one_apply]
theorem map_coordinate_derivative_equivariant (f : R → R') (h : f 0 = 0) (A : Matrix ι ι R) : (det_linear_evaluations_eq_det_mul_det e R A).map f = det_linear_evaluations_eq_det_mul_det e R' (A.map f) := by
  ext i j; simp only [map_apply, block_matrix_apply]; split_ifs <;> simp [h]
theorem transpose_reindex_1 (A : Matrix ι ι R) : (det_linear_evaluations_eq_det_mul_det e R A)ᵀ = det_linear_evaluations_eq_det_mul_det e R Aᵀ := by
  ext i j; simp only [transpose_apply, block_matrix_apply, eq_comm]
theorem trace_repeated_matrix (A : Matrix ι ι R) : (det_linear_evaluations_eq_det_mul_det e R A).trace = Fintype.card κ * A.trace := by
  refine (Equiv.sum_comp e fun p => (A ⊗ₖ (1 : Matrix κ κ R)) p p).trans ((trace_kronecker _ _).trans ?_)
  rw [trace_one, mul_comm]
theorem block_embedding_injective (k : ι → κ) : Function.Injective (det_linear_evaluations_eq_det_mul_det e R) := fun A B h => by
  ext i j
  simpa [block_matrix_apply] using congrFun (congrFun h (e.symm (i, k i))) (e.symm (j, k i))
theorem block_embedding_inv {A : Matrix ι ι R} (h : IsUnit A.det) : (det_linear_evaluations_eq_det_mul_det e R A)⁻¹ = det_linear_evaluations_eq_det_mul_det e R A⁻¹ :=
  inv_eq_right_inv (by rw [← map_mul, mul_nonsing_inv _ h, map_one])
def is_algebraic_of_mem_adjoin_1 {X : Type} (y : μ → X) (k : κ) : ι → X := fun j => y (e.symm (j, k))
theorem block_projection_mul_vec_2 (A : Matrix ι ι R) (y : μ → R) (k : κ) : is_algebraic_of_mem_adjoin_1 e (det_linear_evaluations_eq_det_mul_det e R A *ᵥ y) k = A *ᵥ is_algebraic_of_mem_adjoin_1 e y k := by
  ext i
  simp only [is_algebraic_of_mem_adjoin_1, mulVec, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp [block_matrix_apply]
omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
theorem dot_product_eq_sum_block_products (x y : μ → R) : x ⬝ᵥ y = ∑ k, is_algebraic_of_mem_adjoin_1 e x k ⬝ᵥ is_algebraic_of_mem_adjoin_1 e y k := by
  simp only [is_algebraic_of_mem_adjoin_1, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
theorem block_embedding_pos_def {Y : Matrix ι ι ℝ} (h : Y.PosDef) : (det_linear_evaluations_eq_det_mul_det e ℝ Y).PosDef := (h.kronecker PosDef.one).submatrix e.injective
theorem complexify_block_matrix_1 (A : Matrix ι ι ℤ) : com_124 (det_linear_evaluations_eq_det_mul_det e ℤ A) = det_linear_evaluations_eq_det_mul_det e ℂ (com_124 A) := map_coordinate_derivative_equivariant e _ (map_zero _) A
theorem complexification_repeated_matrix (A : Matrix ι ι ℝ) : exists_nonzero_twisted_power_sum (det_linear_evaluations_eq_det_mul_det e ℝ A) = det_linear_evaluations_eq_det_mul_det e ℂ (exists_nonzero_twisted_power_sum A) := map_coordinate_derivative_equivariant e _ (map_zero _) A
theorem separator_of_lift (Ω : Matrix ι ι ℤ) (x y : μ → ℂ) : exists_integral_adjoint_separator (det_linear_evaluations_eq_det_mul_det e ℤ Ω) x y = ∑ k, exists_integral_adjoint_separator Ω (is_algebraic_of_mem_adjoin_1 e x k) (is_algebraic_of_mem_adjoin_1 e y k) := by
  simp only [exists_integral_adjoint_separator, complexify_block_matrix_1, dot_product_eq_sum_block_products e, block_projection_mul_vec_2]
omit [DecidableEq κ] in
theorem ex_sum_le_sum (f : κ → ℂ) : ex (∑ k, f k) = ∏ k, ex (f k) := by simp only [ex, Finset.mul_sum, exp_sum]
theorem lattice_congruence_of_coordinates {N : ℕ} {A B : Matrix ι ι ℤ} (h : ConjugatePeriodLattice N A B) : ConjugatePeriodLattice N (det_linear_evaluations_eq_det_mul_det e ℤ A) (det_linear_evaluations_eq_det_mul_det e ℤ B) := fun i j => by
  rw [← map_sub, block_matrix_apply]; split_ifs
  exacts [h _ _, dvd_zero _]

variable {Ω : Matrix ι ι ℤ} {χ : (ι → ℤ) → ℂ} {χ' : (μ → ℤ) → ℂ} {J : Matrix ι ι ℝ} {Θ h_arg_14000 : (ι → ℂ) → ℂ}
  {scale_eq_1 h_arg_850 : (μ → ℂ) → ℂ}
theorem block_projection_scale (D : ApproximateRootTranslations Ω χ J Θ) (D' : ApproximateRootTranslations (det_linear_evaluations_eq_det_mul_det e ℤ Ω) χ' (det_linear_evaluations_eq_det_mul_det e ℝ J) scale_eq_1) (h : ∀ m, χ' m = ∏ k, χ (is_algebraic_of_mem_adjoin_1 e m k)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ (is_algebraic_of_mem_adjoin_1 e y k) = c * scale_eq_1 y := by
  suffices H : ∃ c : ℂ, (fun y => ∏ k, Θ (is_algebraic_of_mem_adjoin_1 e y k)) = c • scale_eq_1 by
    obtain ⟨c, hc⟩ := H
    obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
    refine ⟨c, ?_, fun y => congrFun hc y⟩
    rintro rfl
    have := congrFun hc fun i => y₀ (e i).1
    rw [zero_smul] at this
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 this
    exact hy (Eq.trans (by congr 1; ext j; simp [is_algebraic_of_mem_adjoin_1]) hk)
  refine D'.uniq _ ⟨⟨?_, fun p q => ?_⟩, fun v wed_100 y => ?_⟩ fun m => translation_eigenvector_iff.2 fun y => ?_
  · exact continuous_finset_prod _ fun k _ => D.integral_of_derivation_valuation_bounds.1.1.comp (by unfold is_algebraic_of_mem_adjoin_1; fun_prop)
  · exact Differentiable.fun_finset_prod fun k _ => D.integral_of_derivation_valuation_bounds.1.2 (is_algebraic_of_mem_adjoin_1 e p k) (is_algebraic_of_mem_adjoin_1 e q k)
  · rw [separator_of_lift, ← Finset.sum_neg_distrib, Finset.sum_div, ex_sum_le_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => D.integral_of_derivation_valuation_bounds.2 (is_algebraic_of_mem_adjoin_1 e v k) ?_ (is_algebraic_of_mem_adjoin_1 e y k)
    rw [← block_projection_mul_vec_2, ← complexification_repeated_matrix, wed_100]; rfl
  · rw [separator_of_lift, Finset.sum_div, ex_sum_le_sum, h, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => D.theta_transform_formula (is_algebraic_of_mem_adjoin_1 e m k) (is_algebraic_of_mem_adjoin_1 e y k)
theorem theta_conjugacy_of_scalar_relation {σ : ℂ ≃+* ℂ} {u : ℕ → Matrix ι ι ℤ} (h : ThetaConjugacySystem Ω σ Θ h_arg_14000 u)
    (h1 : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ (is_algebraic_of_mem_adjoin_1 e y k) = c * scale_eq_1 y) (h2 : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, h_arg_14000 (is_algebraic_of_mem_adjoin_1 e y k) = c * h_arg_850 y) :
    ThetaConjugacySystem (det_linear_evaluations_eq_det_mul_det e ℤ Ω) σ scale_eq_1 h_arg_850 fun N => det_linear_evaluations_eq_det_mul_det e ℤ (u N) := by
  obtain ⟨c, c0, hc⟩ := h1
  obtain ⟨d, d0, hd⟩ := h2
  obtain ⟨a, a0, wed_100⟩ := h.val
  have s0 : σ c ≠ 0 := by simpa using c0
  refine ⟨fun N N' x y => lattice_congruence_of_coordinates e (h.cyclotomic_exponents_compatible N N' x y), fun N hN => (h.mul N hN).imp fun k hk => ⟨hk.1, ?_⟩,
    (σ c)⁻¹ * ((∏ _k : κ, a) * d), mul_ne_zero (inv_ne_zero s0) (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => a0) d0),
    fun N N' x y z ⟨m, hm⟩ => ?_⟩
  · rw [transpose_reindex_1, ← map_mul, ← map_mul, ← map_smul]; exact lattice_congruence_of_coordinates e hk.2
  · rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ s0, ← map_mul, ← hc, map_prod, mul_assoc, ← hd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [complexify_block_matrix_1, block_projection_mul_vec_2]
    exact wed_100 N N' x y _ ⟨is_algebraic_of_mem_adjoin_1 e m k, funext fun j => congrFun hm _⟩
end

variable {g G : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (ε : Fin G ≃ Fin g × κ)
def eval_product_coeff_relation : power_series_order_ideal G ≃ power_series_order_ideal g × κ := (ε.sumCongr ε).trans (Equiv.sumProdDistrib _ _ _).symm
theorem block_matrix_reindex_1 {R : Type} [CommRing R] (a b c d : Matrix (Fin g) (Fin g) R) :
    det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) R (fromBlocks a b c d) = fromBlocks (det_linear_evaluations_eq_det_mul_det ε R a) (det_linear_evaluations_eq_det_mul_det ε R b) (det_linear_evaluations_eq_det_mul_det ε R c) (det_linear_evaluations_eq_det_mul_det ε R d) := by
  ext (i | i) (j | j) <;> rfl
theorem reindex_symplectic_form (R : Type) [CommRing R] : det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) R (J (Fin g) R) = J (Fin G) R := by
  rw [J, block_matrix_reindex_1, map_zero, map_neg, map_one, J]
theorem derivative_equivariant {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : det_linear_evaluations_eq_det_mul_det ε ℂ τ ∈ exi_130 G ∧ complex_of_rooted_direction_system (det_linear_evaluations_eq_det_mul_det ε ℂ τ) = det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℝ (complex_of_rooted_direction_system τ) := by
  refine ⟨⟨by rw [Matrix.IsSymm, transpose_reindex_1, h.1.eq], by rw [map_coordinate_derivative_equivariant ε _ zero_im]; exact block_embedding_pos_def ε h.2⟩, ?_⟩
  rw [complex_of_rooted_direction_system, complex_of_rooted_direction_system, block_matrix_reindex_1, map_coordinate_derivative_equivariant ε _ zero_im, map_coordinate_derivative_equivariant ε _ zero_re, block_embedding_inv ε h.2.det_pos.ne'.isUnit]
  simp only [map_mul, map_neg, map_add]
theorem transform_equivariant (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, period_point_functional τ (is_algebraic_of_mem_adjoin_1 (eval_product_coeff_relation ε) y k) = c * period_point_functional (det_linear_evaluations_eq_det_mul_det ε ℂ τ) y := by
  refine block_projection_scale (eval_product_coeff_relation ε) (χ' := exists_bounded_eliminant_of_invariant_family) (approximate_translations_of_small_range l1 h) ?_ fun m => ?_
  · rw [reindex_symplectic_form, ← (derivative_equivariant ε h).2]; exact approximate_translations_of_small_range l1 (derivative_equivariant ε h).1
  · rw [exists_bounded_eliminant_of_invariant_family, dot_product_eq_sum_block_products ε, Finset.sum_div, ex_sum_le_sum]; rfl
theorem coordinate_derivative_equivariance (l1 : coefficientNorm_1) {σ : ℂ ≃+* ℂ} {τ τ' : WittCoordinateLift g} {u : ℕ → upper_half_plane_relation g ℤ} (h : GaloisLevelCompatibility σ τ τ' u) :
    GaloisLevelCompatibility σ (det_linear_evaluations_eq_det_mul_det ε ℂ τ) (det_linear_evaluations_eq_det_mul_det ε ℂ τ') fun N => det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℤ (u N) := by
  refine galois_level_compatibility_iff.2 ⟨(derivative_equivariant ε h.src).1, (derivative_equivariant ε h.tgt).1, ?_⟩
  rw [← reindex_symplectic_form ε]
  exact theta_conjugacy_of_scalar_relation (eval_product_coeff_relation ε) (galois_level_compatibility_iff.1 h).2.2 (transform_equivariant ε l1 h.src) (transform_equivariant ε l1 h.tgt)

theorem real_cast_block_embedding (A : upper_half_plane_relation g ℚ) : toR (det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℚ A) = det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℝ (toR A) := map_coordinate_derivative_equivariant _ _ Rat.cast_zero A
theorem rational_repeated_matrix_comparison (A : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℤ A) = det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℚ (exists_derivation_over_algebraic_extension A) := map_coordinate_derivative_equivariant _ _ Int.cast_zero A
abbrev inst_normalized_inverse_data_linear : upper_half_plane_relation g ℚ →ₗ⁅ℚ⁆ upper_half_plane_relation G ℚ := (det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℚ).toLieHom
theorem map_mem_of_generators_mem (𝔩 : Lie g) : derivation_residue_set (𝔩.map (inst_normalized_inverse_data_linear ε)) = (derivation_residue_set 𝔩).map (det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℝ).toLinearMap := by
  rw [derivation_residue_set, derivation_residue_set, real_span_of_rational_matrices, real_span_of_rational_matrices, Submodule.map_span, Set.image_image]
  congr 1; ext Y
  exact ⟨fun ⟨_, ⟨A, a, b⟩, c⟩ => ⟨A, a, by rw [← c, ← b]; exact (real_cast_block_embedding ε A).symm⟩,
    fun ⟨A, a, b⟩ => ⟨_, ⟨A, a, rfl⟩, (real_cast_block_embedding ε A).trans b⟩⟩
theorem mem_residue_set_comap_1 (exists_affine_fourth_power_repr : exponential_coordinate_list) (k : power_series_order_ideal g → κ) (𝔥 : Lie G) {Y : upper_half_plane_relation g ℝ} (h : det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℝ Y ∈ derivation_residue_set 𝔥) :
    Y ∈ derivation_residue_set (𝔥.comap (inst_normalized_inverse_data_linear ε)) := by
  have t : derivation_residue_set (⊤ : Lie g) = ⊤ := by simpa using (exists_affine_fourth_power_repr g).1 ∅
  have i := (exists_affine_fourth_power_repr G).1 {𝔥, (⊤ : Lie g).map (inst_normalized_inverse_data_linear ε)}
  have j : 𝔥 ⊓ (⊤ : Lie g).map (inst_normalized_inverse_data_linear ε) = (𝔥.comap (inst_normalized_inverse_data_linear ε)).map (inst_normalized_inverse_data_linear ε) := by
    ext A
    exact ⟨fun ⟨a, B, _, b⟩ => ⟨B, by subst b; exact a, b⟩, fun ⟨B, a, b⟩ => ⟨by subst b; exact a, B, trivial, b⟩⟩
  rw [sInf_pair, iInf_pair, j, map_mem_of_generators_mem, map_mem_of_generators_mem, t] at i
  obtain ⟨Y', a, b⟩ := i.ge ⟨h, Y, trivial, rfl⟩
  rwa [← block_embedding_injective (eval_product_coeff_relation ε) k b]
theorem repeated_matrix_subobject_bound (exists_affine_fourth_power_repr : exponential_coordinate_list) (k : power_series_order_ideal g → κ) {τ : WittCoordinateLift g} {𝔩 : Lie g} (h : ultrafilter_bounded 𝔩 τ) :
    ultrafilter_bounded (𝔩.map (inst_normalized_inverse_data_linear ε)) (det_linear_evaluations_eq_det_mul_det ε ℂ τ) ∧ (𝔩 ≤ subobject_of_weighted_submodule τ → 𝔩.map (inst_normalized_inverse_data_linear ε) ≤ subobject_of_weighted_submodule (det_linear_evaluations_eq_det_mul_det ε ℂ τ)) := by
  obtain ⟨p1, p2⟩ := derivative_equivariant ε h.1.1
  refine ⟨⟨⟨p1, ?_, ?_⟩, fun h_arg_6425 b => LieSubalgebra.map_le_iff_le_comap.2 (h.2 _ fun Y y => mem_residue_set_comap_1 ε exists_affine_fourth_power_repr k _ (b ⟨?_, ?_⟩))⟩,
    fun a => LieSubalgebra.map_le_iff_le_comap.2 (a.trans (((exists_affine_fourth_power_repr g).2.2.2.2 τ h.1.1).2 _ (mem_residue_set_comap_1 ε exists_affine_fourth_power_repr k _ ?_)))⟩
  · rintro _ ⟨A, a, rfl⟩
    change (det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℚ A)ᵀ * _ + _ * det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℚ A = 0
    rw [transpose_reindex_1, ← reindex_symplectic_form ε, ← map_mul, ← map_mul, ← map_add, h.1.2.1 A a, map_zero]
  · rintro _ ⟨A, a, rfl⟩
    change _ * toR (det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℚ A) - toR (det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℚ A) * _ ∈ _
    rw [map_mem_of_generators_mem, real_cast_block_embedding, p2, ← map_mul, ← map_mul, ← map_sub]
    exact ⟨_, h.1.2.2 A a, rfl⟩
  · rw [map_mem_of_generators_mem]; exact ⟨Y, y.1, rfl⟩
  · change complex_of_rooted_direction_system _ * det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℝ Y + det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℝ Y * complex_of_rooted_direction_system _ = 0
    rw [p2, ← map_mul, ← map_mul, ← map_add, show complex_of_rooted_direction_system τ * Y + Y * complex_of_rooted_direction_system τ = 0 from y.2, map_zero]
  · rw [← p2]; exact ((exists_affine_fourth_power_repr G).2.2.2.2 _ p1).1.2.2

end finite_scale_index.ClosedProjectiveEmbedding
