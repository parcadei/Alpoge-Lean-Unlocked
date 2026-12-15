import P.TendstoOfFlatValuationTransfer_M97952

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.ProjectiveVarieties_1
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S Kronecker
open SiegelGeometry (power_series_order_ideal PlaceSpecialization upper_half_plane_relation complex_of_rooted_direction_system exists_derivation_over_algebraic_extension GermExpressionBound ThresholdIndexedPath)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound eval_sum_elim_eq_algebra_map_mul rel_index_bound_and_finite_cover spe_100 is_projective_tensor_power IteratedIdealBounds local_component_lifting exists_nonzero_twisted_power_sum laurent_series_compatible map_matrix_projector_formulas)
variable {n g r : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ μ' : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲)

theorem positive_coordinate_scaling {β δ} (h : ∀ x, ∃ y, e.ρ y * β = β * e.ρ x ∧ e.α *ᵥ y = δ *ᵥ e.α *ᵥ x) : ∃ γ, Bou_100 e β δ γ := by
  choose y p q using h
  have c : ∀ k, (of fun i k => y (Pi.single k 1) i) *ᵥ Pi.single k 1 = y (Pi.single k 1) := fun k => mulVec_single_one _ k
  refine ⟨of fun i k => y (Pi.single k 1) i, toLin'.injective ((Pi.basisFun ℚ _).ext fun k => ?_), fun x =>
    LinearMap.congr_fun (f := LinearMap.mulRight ℚ β ∘ₗ e.ρ ∘ₗ mulVecLin _) (g := LinearMap.mulLeft ℚ β ∘ₗ e.ρ)
      ((Pi.basisFun ℚ _).ext fun k => ?_) x⟩
  · simp only [Pi.basisFun_apply, toLin'_apply, ← mulVec_mulVec, c, q]
  · simp only [Pi.basisFun_apply, LinearMap.comp_apply, mulVecLin_apply, c]; exact p _
theorem is_algebraic_of_forall_valuation_subrings : ThresholdIndexedPath fun M => ∀ β β' δ γ, Bou_100 e β δ γ → β * β' = 1 → GeneratedFunctionAlgebra M (β - 1) → GeneratedFunctionAlgebra 2⁻¹ β' → GeneratedFunctionAlgebra M (δ - 1) → GeneratedFunctionAlgebra 1 γ := by
  obtain ⟨l, hl⟩ := (e.ρ.prod e.α.mulVecLin).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun x y h => inj e (congrArg Prod.fst h) (congrArg Prod.snd h))
  obtain ⟨N, hN, h1⟩ := exists_positive_of_backward_orbit (backward_orbit_generated_algebra (f := fun X => of fun i (_ : Unit) => (l ∘ₗ .inl ℚ _ _) X i)
    ⟨fun _ _ => by rw [map_add]; rfl, fun _ _ => by rw [map_smul]; rfl⟩ one_pos)
  refine supported_mono_of_le (polynomial_backward_orbit_and (backward_orbit_generated_algebra (f := fun X : transform_compatible B.D.n ℚ => LinearMap.toMatrix' (l ∘ₗ .inr ℚ _ _) * X * e.α)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos) (backward_orbit_bounded_forall fun k => backward_orbit_generated_algebra
      (f := fun X => X * e.ρ (Pi.single k 1) - e.ρ (Pi.single k 1) * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ (Nat.mul_pos hN two_pos)))
    ?_
  rintro M - ⟨h2, h3⟩ β β' δ γ h i p p' q
  suffices GeneratedFunctionAlgebra (1 : ℕ) (γ - 1) by simpa using this.tendsto_of_flat_valuation_transfer.add exists_bounded_weight_map
  intro j k
  have := LinearMap.congr_fun hl ((γ - 1) *ᵥ Pi.single k 1)
  change l (e.ρ _, e.α.mulVecLin _) = _ at this
  rw [← Prod.fst_add_snd (_, _), map_add] at this
  convert add_mem (h1 _ (((h3 k _ p).mul p').mono 1 (by simp)) j ()) (h2 _ q j k) using 1
  have c1 : ∀ v, e.ρ ((γ - 1) *ᵥ v) = ((β - 1) * e.ρ v - e.ρ v * (β - 1)) * β' := fun v => by
    rw [show (β - 1) * e.ρ v - e.ρ v * (β - 1) = (e.ρ (γ *ᵥ v) - e.ρ v) * β by rw [sub_mul (e.ρ _), h.2]; noncomm_ring, mul_assoc, i, mul_one,
      sub_mulVec, one_mulVec, map_sub]
  have c2 : ∀ v, (LinearMap.toMatrix' (l ∘ₗ .inr ℚ _ _) * (δ - 1) * e.α) *ᵥ v = l (0, e.α *ᵥ (γ - 1) *ᵥ v) := fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← toLin'_apply (LinearMap.toMatrix' _), toLin'_toMatrix', sub_mulVec, sub_mulVec, mulVec_sub, h.exists_bounded_projective_scaling,
      one_mulVec, one_mulVec]; rfl
  exact .trans (by simp) ((congrFun this j).symm.trans (congrArg₂ (· + ·) (congrArg (fun X => l (X, 0) j) (c1 _))
    ((congrFun (c2 _) j).symm.trans (congrFun (mulVec_single_one _ k) j))))
def uniform_lie_comparison : Matrix (power_series_order_ideal g × power_series_order_ideal g) (Fin n) ℚ :=
  LinearMap.toMatrix' (⟨⟨vec, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ theta_polynomial_criterion e)
theorem mul_vec_eq_vec_mul_symplectic (x : complex_coordinate_condition n ℚ) : uniform_lie_comparison e *ᵥ x = vec (theta_polynomial_criterion e x * J (Fin g) ℚ) := by rw [← toLin'_apply, uniform_lie_comparison, toLin'_toMatrix']; rfl
theorem map_block_diagonal {a b : Type} (X : Matrix a a ℚ) (Y : Matrix b b ℚ) :
    minpoly_eq_of_monic_irreducible ℝ (fromBlocks (X ⊗ₖ X) 0 0 Y) = fromBlocks (minpoly_eq_of_monic_irreducible ℝ X ⊗ₖ minpoly_eq_of_monic_irreducible ℝ X) 0 0 (minpoly_eq_of_monic_irreducible ℝ Y) := by
  ext (i | i) (j | j) <;> simp [minpoly_eq_of_monic_irreducible]
theorem generated_algebra_tensor_blocks {a b : Type} [DecidableEq a] [DecidableEq b] {q} {X : Matrix a a ℚ} {Y : Matrix b b ℚ} (p : GeneratedFunctionAlgebra q (X - 1)) (p' : GeneratedFunctionAlgebra 1 X)
    (h : GeneratedFunctionAlgebra q (Y - 1)) : GeneratedFunctionAlgebra q (fromBlocks (X ⊗ₖ X) 0 0 Y - 1) := by
  rw [← fromBlocks_one, ← one_kronecker_one]
  rintro (i | i) (j | j)
  · convert add_mem (matrix_integrality_of_dvd (q' := q) 1 (by simp) (map_int_matrix_mul_1 (p i.1 j.1) (p' i.2 j.2)))
      (matrix_integrality_of_dvd 1 (by simp) (map_int_matrix_mul_1 (exists_bounded_weight_map i.1 j.1) (p i.2 j.2))) using 1
    change X i.1 j.1 * X i.2 j.2 - (1 : Matrix a a ℚ) i.1 j.1 * (1 : Matrix a a ℚ) i.2 j.2 = _
    simp only [Matrix.sub_apply]; ring
  exacts [sub_mem (zero_mem _) (zero_mem _), sub_mem (zero_mem _) (zero_mem _), h i j]
variable (a : EmbeddingWeightHypotheses) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D)
include a
section
variable {e} {F : Fin r → Matrix (Fin n) (power_series_order_ideal g) ℚ} (hF : compatible_presentation_maps e F)
include hF
theorem compatible_presentation_maps.bracket_eq_zero_of_fixed_by_pow {A : upper_half_plane_relation g ℚ} : (∃ u : transform_compatible n ℚ, ∀ j, A * is_algebraic_of_mem_adjoin_1 e j = is_algebraic_of_mem_adjoin_1 e j * u) ↔ ∀ i j, A * (is_algebraic_of_mem_adjoin_1 e i * F j) = is_algebraic_of_mem_adjoin_1 e i * F j * A := by
  refine ⟨fun ⟨u, h⟩ i j => ?_, fun h => ?_⟩
  · rw [← mul_one (_ * A), ← hF.1, Finset.mul_sum, ← Matrix.mul_assoc, h, Finset.sum_eq_single j (fun k _ o => ?_) (by simp)]
    all_goals rw [mul_assoc, ← Matrix.mul_assoc A, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (is_algebraic_of_mem_adjoin_1 e i) (F j), hF.2.2]
    exacts [by rw [if_pos rfl, correction_mul_eq_intertwiner e a], by simp [o.symm]]
  · rcases isEmpty_or_nonempty (Fin r) with o | ⟨⟨k⟩⟩
    · exact ⟨0, o.elim⟩
    · refine ⟨F k * A * is_algebraic_of_mem_adjoin_1 e k, fun j => ?_⟩
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, Matrix.mul_assoc, hF.2.2, if_pos rfl, correction_mul_eq_intertwiner e a]
include h₀
theorem compatible_presentation_maps.real_lift_commutes_with_period (m : μ ∈ prime_quotient_substitution_relations D μ₀) (i j) : minpoly_eq_of_monic_irreducible ℝ (is_algebraic_of_mem_adjoin_1 e i * F j) * complex_of_rooted_direction_system (local_component_lifting (e.σ μ).1) = complex_of_rooted_direction_system (local_component_lifting (e.σ μ).1) * minpoly_eq_of_monic_irreducible ℝ (is_algebraic_of_mem_adjoin_1 e i * F j) :=
  eq_of_rat_linear_forms fun φ => by
    rw [map_mul_rational, map_mul_algebra_map_matrix, map_theta_polynomial e a m]
    refine ((hF.bracket_eq_zero_of_fixed_by_pow a).1 ⟨(ad D.L ℚ (φ ∘ ad_intertwine_mul_vec μ) - exists_ring_maps_with_nilpotent_images D ℚ (φ ∘ ad_intertwine_mul_vec μ) • 1) * scaled_corrections_mem_valuation_subring D ℚ, fun j => matrix_ext_of_eval_eq fun v => ?_⟩ i j).symm
    conv_lhs => rw [← correction_mul_eq_intertwiner e a]
    simp only [← mulVec_mulVec, (saturation_of_divisor_data e).1 (measure_estimate_of_continuous_graph e a h₀ _ (matrix_actions_of_mem_middle (supported_monomial_degree_bound v)).1), sub_mulVec, smul_mulVec, one_mulVec]
end
theorem symplectic_product_pos_def (m : μ ∈ prime_quotient_substitution_relations D μ₀) : (minpoly_eq_of_monic_irreducible ℝ (-J (Fin g) ℚ) * complex_of_rooted_direction_system (local_component_lifting (e.σ μ).1)).PosDef := by
  rw [show minpoly_eq_of_monic_irreducible ℝ (-J (Fin g) ℚ) = -minpoly_eq_of_monic_irreducible ℝ (J (Fin g) ℚ) from Matrix.ext fun _ _ => Rat.cast_neg _, rat_cast_symplectic_matrix, neg_mul]
  exact ((a.G.f.coefficient_norm_1 g).1 _ (derivation_tower_empty_tail e m).1.1.2).2.2.1
include h₀
theorem block_form_base_change_identity (m : μ ∈ prime_quotient_substitution_relations D μ₀) {θ} (h : θ = fromBlocks (complex_of_rooted_direction_system (local_component_lifting (e.σ μ).1) ⊗ₖ complex_of_rooted_direction_system (local_component_lifting (e.σ μ).1)) 0 0 (affine_map_intertwines B.D.L (e.σ μ).2)) :
    (minpoly_eq_of_monic_irreducible ℝ (fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-scaled_mul_mem_filtration B.D.L ℚ)) * θ).PosDef ∧
      θ * minpoly_eq_of_monic_irreducible ℝ (fromRows (uniform_lie_comparison e) e.α) = minpoly_eq_of_monic_irreducible ℝ (fromRows (uniform_lie_comparison e) e.α) * (1 + (2 : ℝ)⁻¹ • ad D.L ℝ (ad_intertwine_mul_vec μ) ^ 2) := by
  subst h
  have sq : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} {A : Matrix ι (Fin n) ℝ}, N * A = A * ad D.L ℝ (ad_intertwine_mul_vec μ) →
      (1 + (2 : ℝ)⁻¹ • N ^ 2) * A = A * (1 + (2 : ℝ)⁻¹ • ad D.L ℝ (ad_intertwine_mul_vec μ) ^ 2) := fun h => by
    simp only [pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  constructor
  · simp only [map_block_diagonal, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul]
    refine pos_def_from_blocks ((symplectic_product_pos_def e a m).kronecker (symplectic_product_pos_def e a m)) ?_
    rw [show minpoly_eq_of_monic_irreducible ℝ (-scaled_mul_mem_filtration B.D.L ℚ) = -minpoly_eq_of_monic_irreducible ℝ (scaled_mul_mem_filtration B.D.L ℚ) from Matrix.ext fun _ _ => Rat.cast_neg _, S.filtration_base_change, neg_mul]
    exact (connectedComponentIn_subset _ _ (derivation_tower_empty_tail e m).1.2).2
  · rw [show minpoly_eq_of_monic_irreducible ℝ (fromRows (uniform_lie_comparison e) e.α) = fromRows (minpoly_eq_of_monic_irreducible ℝ (uniform_lie_comparison e)) (minpoly_eq_of_monic_irreducible ℝ e.α) by ext (i | i) j <;> rfl, fromBlocks_mul_fromRows, fromRows_mul]
    simp only [Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [← sq (N := 1 ⊗ₖ complex_of_rooted_direction_system (local_component_lifting (e.σ μ).1) + complex_of_rooted_direction_system (local_component_lifting (e.σ μ).1) ⊗ₖ 1) (eq_of_rat_linear_forms fun φ => ?_)]
      · congr 1
        simp only [pow_two, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one, ((a.G.f.coefficient_norm_1 g).1 _ (derivation_tower_empty_tail e m).1.1.2).1, local_component_lifting]
        rw [← neg_one_smul ℝ (1 : upper_half_plane_relation g ℝ), kronecker_smul, smul_kronecker, one_kronecker_one]
        module
      · rw [map_mul_rational, map_mul_algebra_map_matrix, S.linear_map_ad_mul_vec, show Matrix.map _ φ = 1 ⊗ₖ (complex_of_rooted_direction_system (local_component_lifting (e.σ μ).1)).map φ + (complex_of_rooted_direction_system (local_component_lifting (e.σ μ).1)).map φ ⊗ₖ 1 by
          ext; simp [one_apply, apply_ite φ], map_theta_polynomial e a m]
        refine matrix_ext_of_eval_eq fun v => ?_
        simp only [← mulVec_mulVec, mul_vec_eq_vec_mul_symplectic, add_mulVec, kronecker_mulVec_vec, (coordinate_components_linear_combination e a h₀ _ _).1, mul_assoc, symplectic_mul_transpose_eq_neg (translated_form_symmetric e a _).2.1, ← vec_add]
        congr 1
        simp [sub_mul, sub_eq_add_neg, add_mul, mul_assoc]
    · rw [← sq (N := ad B.D.L ℝ (minpoly_eq_of_monic_irreducible ℝ e.α *ᵥ ad_intertwine_mul_vec μ)) (eq_of_rat_linear_forms fun φ => by rw [map_mul_rational, map_mul_algebra_map_matrix, S.linear_map_ad_mul_vec, S.linear_map_ad_mul_vec, map_sum_mul_of_mem_subfield, (e.exists_integral_commutator_expansion _).2.1]),
        matrix_mul_vec_eq_twice_component e m, ad_smul_of_comm_ring, smul_pow, smul_smul, affine_map_intertwines]
      norm_num
theorem con_101 : ThresholdIndexedPath fun M => ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, ∀ (γ : GermExpressionBound g) δ, finite_scale_index.real_matrix_condition B.D.L B.D.y₀ δ → SiegelGeometry.congruent_at_prime M γ.1 1 → ConjugatePeriodLattice M δ.1 1 →
    minpoly_eq_of_monic_irreducible ℝ (exists_derivation_over_algebraic_extension γ.1) * complex_of_rooted_direction_system (local_component_lifting (e.σ μ).1) = complex_of_rooted_direction_system (local_component_lifting (e.σ μ').1) * minpoly_eq_of_monic_irreducible ℝ (exists_derivation_over_algebraic_extension γ.1) → (e.σ μ').2 = arithmeticAction_1 δ (e.σ μ).2 → ∀ x,
      (∃ y, theta_polynomial_criterion e y = exists_derivation_over_algebraic_extension γ.1 * theta_polynomial_criterion e x * (exists_derivation_over_algebraic_extension γ.1)⁻¹ ∧ e.α *ᵥ y = inv_height_bound_iff_mul_mem δ *ᵥ e.α *ᵥ x) ∧ exists_derivation_over_algebraic_extension γ.1 * complex_coordinate_components e x ∈ LinearMap.range (complex_coordinate_components e) := by
  obtain ⟨F, hF⟩ := ordered_iso_mul_inv e a
  refine supported_mono_of_le (polynomial_backward_orbit_and (backward_orbit_of_symmetric_matrix (fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-scaled_mul_mem_filtration B.D.L ℚ)) ?_ (fromRows (uniform_lie_comparison e) e.α))
    (backward_orbit_bounded_forall fun i => backward_orbit_bounded_forall fun j => congruence_orbit_bound (-J (Fin g) ℚ) (is_algebraic_of_mem_adjoin_1 e i * F j))) ?_
  · rw [fromBlocks_transpose, ← kroneckerMap_transpose, transpose_neg, transpose_neg, scaled_mul_mem_filtration_transpose, J_transpose]
    ext (i | i) (j | j) <;> simp
  rintro M - ⟨h, h'⟩ μ m μ' m' γ δ d p q c y x
  have s := ((a.G.f.matrix_nondegenerate g).2.1 γ).1
  have s' : (exists_derivation_over_algebraic_extension γ.1)ᵀ * -J (Fin g) ℚ * exists_derivation_over_algebraic_extension γ.1 = -J (Fin g) ℚ := by rw [mul_neg, neg_mul, SymplecticGroup.mem_iff'.1 s]
  have p : GeneratedFunctionAlgebra M (exists_derivation_over_algebraic_extension γ.1 - 1) := rational_congruence_of_entrywise_dvd p
  constructor
  · obtain ⟨u, hu⟩ := h (fromBlocks (exists_derivation_over_algebraic_extension γ.1 ⊗ₖ exists_derivation_over_algebraic_extension γ.1) 0 0 (inv_height_bound_iff_mul_mem δ)) (fromBlocks (exists_derivation_over_algebraic_extension γ⁻¹.1 ⊗ₖ exists_derivation_over_algebraic_extension γ⁻¹.1) 0 0 (inv_height_bound_iff_mul_mem δ⁻¹)) _ _ _ _
      (by simp [fromBlocks_multiply, ← mul_kronecker_mul, (germ_inverse_identities γ).1, (matrix_mul_inv_and_inv_mul δ).1, -SymplecticGroup.coe_inv]) (generated_algebra_tensor_blocks p (generated_algebra_of_integral _) (rational_congruence_of_entrywise_dvd q))
      (.eval_sum_elim_eq_algebra_map_mul (((generated_algebra_of_integral _).exists_bounded_integer_kernel_generators (generated_algebra_of_integral _)).mono 1 (by simp)) generated_algebra_zero generated_algebra_zero (generated_algebra_of_integral _))
      (by simp only [fromBlocks_transpose, ← kroneckerMap_transpose, fromBlocks_multiply, ← mul_kronecker_mul, s', transpose_zero,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rw [mul_neg, neg_mul, (parabolic_automorphism_of_scale d).scaled_mul_mem_filtration (matrix_mul_inv_and_inv_mul δ).1])
      (block_form_base_change_identity e a h₀ m rfl).1 (block_form_base_change_identity e a h₀ m' rfl).1 (block_form_base_change_identity e a h₀ m rfl).2 (block_form_base_change_identity e a h₀ m' rfl).2 (by
        simp only [map_block_diagonal, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, c]
        rw [y, arithmeticAction_1, ← cast_group_matrix_eq, (parabolic_lie_automorphism_iff_real.1 (parabolic_automorphism_of_scale d)).affine_map_intertwines (g' := minpoly_eq_of_monic_irreducible ℝ (inv_height_bound_iff_mul_mem δ⁻¹)) (by rw [← map_rational_matrix_mul_1, (matrix_mul_inv_and_inv_mul δ).1, matrix_invariant_one]), mul_assoc, ← map_rational_matrix_mul_1,
          (matrix_mul_inv_and_inv_mul δ).2, matrix_invariant_one, mul_one])
    rw [fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at hu
    simp only [Matrix.zero_mul, add_zero, zero_add] at hu
    refine ⟨u *ᵥ x, ?_, by rw [mulVec_mulVec, ← hu.2, mulVec_mulVec]⟩
    have := congrArg (· *ᵥ x) hu.1
    simp only [← mulVec_mulVec, mul_vec_eq_vec_mul_symplectic, kronecker_mulVec_vec, vec_inj] at this
    rw [SymplecticGroup.inv_eq_symplectic_inv _ s]
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ + theta_polynomial_criterion e (u *ᵥ x) * J_squared (Fin g) ℚ
  · obtain ⟨u, hu⟩ := (hF.bracket_eq_zero_of_fixed_by_pow a).2 fun i j => h' i j _ _ _ _ (germ_inverse_identities γ).1 p (generated_algebra_of_integral _) s' (symplectic_product_pos_def e a m') (hF.real_lift_commutes_with_period a h₀ m i j) (hF.real_lift_commutes_with_period a h₀ m' i j) c
    exact ⟨u *ᵥ x, ((saturation_of_divisor_data e).2 fun j => by rw [mulVec_mulVec, hu, mulVec_mulVec]).symm⟩
theorem adjoint_linear_approximation {s} (h : s ∈ G D ℚ 2) : Bou_100 e (rel_index_bound_and_finite_cover 1 0 (zero_free_polydisc_iff_ring_bifiltration e s)) 1 (1 + ad D.L ℚ s) := by
  refine ⟨by rw [Matrix.mul_add, (e.exists_integral_commutator_expansion s).2.1, mul_vec_eq_zero_of_higher_grade e h, ad_zero_2]; simp, fun x => ?_⟩
  rw [add_mulVec, one_mulVec, ad_mul_vec_eq_neg_swap, refinement_smul_identity (iterated_derivation_property h₀) x h, ← neg_smul, map_add, map_smul, gram_form_eq_quadratic_of_sum e a h₀ x, prod_ratio_le_of_pointwise_le e a h,
    ((a.l.scalar_field_condition g r).1 ℚ _ _ _ _ _ _ _ _ _).1, exists_alg_equiv_of_fixed_values a (one_mem _) _ _ _ _ _ (translated_form_symmetric e a x).2.1]
  simp [bilinear_operation_bound]
theorem bounded_generated_family_transfer : ThresholdIndexedPath fun M => ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, ∀ (β : GermExpressionBound (g + r)) δ, laurent_series_compatible β → finite_scale_index.real_matrix_condition B.D.L B.D.y₀ δ →
    SiegelGeometry.congruent_at_prime M (is_admissible_matrix.algebraic_descent_of_valuation_tests β.1) 1 → (∀ i j, (M : ℤ) ∣ β.1 (spe_100 g r (.inl i)) (.inr (Fin.natAdd g j))) → ConjugatePeriodLattice M δ.1 1 →
      e.σ μ' = (SiegelGeometry.arithmeticAction_1 β.1 (e.σ μ).1, arithmeticAction_1 δ (e.σ μ).2) → ∃ γ, GeneratedFunctionAlgebra 1 γ ∧ Bou_100 e (exists_derivation_over_algebraic_extension β.1) (inv_height_bound_iff_mul_mem δ) γ := by
  refine supported_mono_of_le (polynomial_backward_orbit_and (polynomial_backward_orbit_and (con_101 e a h₀) (is_algebraic_of_forall_valuation_subrings e)) (Q := (2 ∣ ·)) ⟨2, two_pos, fun _ _ h => h⟩)
    ?_
  rintro M - ⟨⟨h, h'⟩, k, hk⟩ μ m μ' m' β δ p d c1 c2 curve_point_vanishing_of_fiber_hypotheses w
  obtain ⟨-, γ, b, c, e1, e2⟩ := (a.l.group_field_condition g r).2.2.1 β p
  have s := ((a.G.f.matrix_nondegenerate g).2.1 γ).1
  have hb : GeneratedFunctionAlgebra M (b.map (Int.cast : ℤ → ℚ)) := by
    rw [← (congrArg (submatrix_linear_map_1 _ _) e2).trans (specialize_sum_coordinates ..)]
    exact integral_cast_mem_of_dvd (Z := β.1.submatrix _ _) c2
  have hc := generated_algebra_of_integral c
  generalize b.map (Int.cast : ℤ → ℚ) = b, c.map (Int.cast : ℤ → ℚ) = c at e2 hb hc
  have key := fun (φ : ℂ →ₗ[ℚ] ℚ) t A v S (u : e.ρ (φ ∘ ((2 * I) • μ)) = bounded_aeval_of_common_denominator t A v S) (i : PlaceSpecialization A) => commuting_nilpotent_derivation_reduction e a (x := φ ∘ ((2 * I) • μ'))
    ((IsUnit.of_mul_eq_one _ (e2 ▸ (germ_inverse_identities β).1)).mul_right_cancel (.trans (by
      have := congrArg (Matrix.map · φ) (transfer_product_identity a p (derivation_tower_empty_tail e m).1.1).2
      simp only [map_mul_rational, map_mul_algebra_map_matrix, show SiegelGeometry.arithmeticAction_1 β.1 (e.σ μ).1 = _ from (congrArg Prod.fst w).symm, (derivation_tower_empty_tail e m).2.2, (derivation_tower_empty_tail e m').2.2, map_extended_matrix] at this
      rwa [← e2, ← u]) (exists_alg_equiv_of_fixed_values a s b ((2 : ℚ)⁻¹ • c) t v S i)))
  replace h := h μ m μ' m' γ δ d (e1 ▸ c1) curve_point_vanishing_of_fiber_hypotheses (eq_of_rat_linear_forms fun φ => by
    rw [map_mul_rational, map_mul_algebra_map_matrix, map_theta_polynomial e a m, map_theta_polynomial e a m', show theta_polynomial_criterion e (φ ∘ ad_intertwine_mul_vec μ') = _ from (key (φ ∘ₗ reLm.restrictScalars ℚ) _ _ _ _ (gram_form_eq_quadratic_of_sum e a h₀ _)
      (translated_form_symmetric e a _).2.1).1, inv_eq_right_inv (germ_inverse_identities γ).1, mul_assoc, (germ_inverse_identities γ).2, mul_one]; rfl) (congrArg Prod.snd w)
  have r1 : ∀ x, ∀ v ∈ LinearMap.range (complex_coordinate_components e), theta_polynomial_criterion e x * v ∈ LinearMap.range (complex_coordinate_components e) := by
    rintro x _ ⟨y, rfl⟩
    exact ⟨_, by rw [← measure_estimate_of_continuous_graph e a h₀ x (matrix_actions_of_mem_middle (supported_monomial_degree_bound y)).1, (coordinate_components_invariant_1 e a y).2.1]⟩
  have r2 : ∀ v ∈ LinearMap.range (complex_coordinate_components e), ∀ v' ∈ LinearMap.range (complex_coordinate_components e), bilinear_operation_bound v v' ∈ LinearMap.range (zero_free_polydisc_iff_ring_bifiltration e) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, by rw [← abs_sum_le_of_forall_le e a h₀ (matrix_actions_of_mem_middle (supported_monomial_degree_bound x)).1 (matrix_actions_of_mem_middle (supported_monomial_degree_bound y)).1, (coordinate_components_invariant_1 e a y).2.1, (coordinate_components_invariant_1 e a x).2.1]⟩
  obtain ⟨φ, q⟩ := exists_rational_functional_and_solution e a
  obtain ⟨-, shifted_commutator_sandwich_eq_zero, mul_106⟩ := key φ _ _ _ _ (q μ m _ rfl).1 (by simp [PlaceSpecialization])
  simp only [mul_zero, zero_mul, Matrix.zero_mul, sub_zero, one_smul, (bilinear_zero_and_self _).2.1, smul_zero, mul_one, smul_smul] at shifted_commutator_sandwich_eq_zero mul_106
  have combine_algebra_blocks : b ∈ LinearMap.range (complex_coordinate_components e) := by
    rw [← sub_eq_iff_eq_add'.2 shifted_commutator_sandwich_eq_zero]; exact sub_mem ⟨_, rfl⟩ (h _).2
  obtain ⟨z, hz⟩ : (2 : ℚ)⁻¹ • c ∈ LinearMap.range (zero_free_polydisc_iff_ring_bifiltration e) := Submodule.smul_mem _ _ (by
    rw [mul_inv_cancel₀ two_ne_zero, one_smul] at mul_106
    rw [← sub_eq_iff_eq_add'.2 mul_106]; exact sub_mem ⟨_, rfl⟩ (add_mem ⟨_, rfl⟩ (r2 _ combine_algebra_blocks _ (h _).2)))
  rw [← (coordinate_components_invariant_1 e a z).2.2] at hz
  have dot_product_singleton_words := dot_product_singleton_words (D := D) z
  generalize BinaryPolynomial_1 D ℚ *ᵥ z = z at hz dot_product_singleton_words
  obtain ⟨u, hu⟩ := positive_coordinate_scaling e (β := rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension γ.1) b 0) (δ := inv_height_bound_iff_mul_mem δ) fun x => by
    obtain ⟨⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩, h_le_4472⟩ := h x
    obtain ⟨v, wed_100⟩ := add_mem (sub_mem h_le_4472 (r1 y _ combine_algebra_blocks)) (Submodule.smul_mem _ (-exists_ring_maps_with_nilpotent_images D ℚ x) combine_algebra_blocks)
    obtain ⟨t, ht⟩ := sub_mem (add_mem (LinearMap.mem_range_self _ x) (r2 _ combine_algebra_blocks _ h_le_4472)) (Submodule.smul_mem _ (2 : ℚ)⁻¹ (r2 _ combine_algebra_blocks _ (r1 y _ combine_algebra_blocks)))
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := mk e a (-exists_ring_maps_with_nilpotent_images D ℚ x) y v t
    exact ⟨u, by rw [gram_form_eq_quadratic_of_sum e a h₀ x, exists_alg_equiv_of_fixed_values a s _ _ _ _ _ (translated_form_symmetric e a x).2.1, u1, wed_100, ht, mixed_anticommutator_eq_scaled_delta, smul_zero, add_zero], mem_subfield_of_algebraic_sequence.trans y2⟩
  have spe_100 : rel_index_bound_and_finite_cover 1 0 (zero_free_polydisc_iff_ring_bifiltration e z) * rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension γ.1) b 0 = exists_derivation_over_algebraic_extension β.1 := by
    rw [(((a.l.group_field_condition g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, e2, hz]; simp [bilinear_operation_bound]
  have ist_101 : GeneratedFunctionAlgebra 2⁻¹ (rel_index_bound_and_finite_cover 1 (0 : is_projective_tensor_power g r ℚ) (zero_free_polydisc_iff_ring_bifiltration e z) - 1) :=
    block_matrix_entries_mem_algebra (by simpa using generated_algebra_zero) generated_algebra_zero (by simpa using generated_algebra_zero) (by simpa [hz] using hc.cont_diff_at_smul_fderiv_apply 2⁻¹)
  have polynomial_index_of_pair : GeneratedFunctionAlgebra 1 (ad D.L ℚ z) := by
    have := e.exists_kernel_vector_or_bounded_multiplier z dot_product_singleton_words fun i j => by
      obtain ⟨k, hk⟩ := ist_101 i j
      rw [prod_ratio_le_of_pointwise_le e a dot_product_singleton_words, show bounded_aeval_of_common_denominator 0 0 0 (zero_free_polydisc_iff_ring_bifiltration e z) i j = (rel_index_bound_and_finite_cover 1 (0 : is_projective_tensor_power g r ℚ) (zero_free_polydisc_iff_ring_bifiltration e z) - 1) i j by
        obtain ⟨i, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective i
        obtain ⟨j, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective j
        rcases i with i | i | i <;> rcases j with j | j | j <;> simp [rel_index_bound_and_finite_cover, bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul, one_apply], ← hk]
      simp [mul_left_comm]
    intro i j
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_mem fun k _ => ⟨(z k).num * D.L.c k i j, by simp [Rat.coe_int_num_of_den_eq_one (this k)]⟩
  refine ⟨_, (exists_bounded_weight_map.add polynomial_index_of_pair).bifiltration_and_deriv_compatibility_of_over (h' _ (exists_derivation_over_algebraic_extension β⁻¹.1 * rel_index_bound_and_finite_cover 1 0 (zero_free_polydisc_iff_ring_bifiltration e z)) _ _ hu (mul_eq_one_comm.1 (by rw [mul_assoc, spe_100, (germ_inverse_identities β).2]))
    (block_matrix_entries_mem_algebra (rational_congruence_of_entrywise_dvd (e1 ▸ c1)) hb ((hb.trdeg_of_independent_coordinate_polynomials.bifiltration_and_deriv_compatibility_of_over symplectic_matrix_mem_generated_algebra).bifiltration_and_deriv_compatibility_of_over (generated_algebra_of_integral _)) (generated_algebra_zero.fg_adjoin_and_is_transcendence_basis ((((hb.trdeg_of_independent_coordinate_polynomials.bifiltration_and_deriv_compatibility_of_over symplectic_matrix_mem_generated_algebra).mul hb).cont_diff_at_smul_fderiv_apply _).mono k ?_)))
    ((generated_algebra_of_integral _).scaled_det_eq_of_mem_span ?_) (rational_congruence_of_entrywise_dvd curve_point_vanishing_of_fiber_hypotheses)), by simpa [spe_100] using (adjoint_linear_approximation e a h₀ dot_product_singleton_words).mul hu⟩
  · rw [hk]; push_cast; ring
  · simpa using ist_101.add (exists_bounded_weight_map.mono 2 (by simp))
end ArithmeticMatrix.ProjectiveVarieties_1
