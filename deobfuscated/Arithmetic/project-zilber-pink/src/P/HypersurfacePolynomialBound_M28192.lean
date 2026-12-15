import P.LocalCongruenceOfIntertwining_M56834
import P.MatrixBoundsOfEntrywiseApprox_M46554
import P.ExistsHomogeneousAuxiliaryFamily_M40130
import P.SquareCornerBounds_M28939

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

namespace is_admissible_matrix.B.BlockMatrixModel
theorem exists_bounded_laurent_representatives (X : BlockMatrixModel) (hM : 0 < M) (h2 : 2 ∣ M) : ∃ G : Finset (GermExpressionBound (g + r)),
    G.card ≤ (Fintype.card (FiniteRelationWitnesses g M)).factorial * (4 * M) ^ Fintype.card (is_admissible_complex_matrix g r M) ∧
      ∀ γ, laurent_series_compatible γ → ∃ γ' ∈ G, laurent_series_compatible γ' ∧ γ'⁻¹ * γ ∈ iterated_ratio_analytic_criterion g r M := by
  classical
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  haveI : NeZero (4 * M) := ⟨by omega⟩
  haveI : Nonempty {γ : GermExpressionBound (g + r) // laurent_series_compatible γ} := ⟨⟨1, X.laurent_series_compatible_one⟩⟩
  choose π n H using fun γ : {γ : GermExpressionBound (g + r) // laurent_series_compatible γ} => X.exists_scalar_theta_transform (M := M) hM h2 γ.2
  let d : {γ : GermExpressionBound (g + r) // laurent_series_compatible γ} → (FiniteRelationWitnesses g M ≃ FiniteRelationWitnesses g M) × (is_admissible_complex_matrix g r M → ZMod (4 * M)) := fun γ => (π γ, fun k => n γ k)
  refine ⟨Finset.univ.image fun t => (Function.invFun d t).1, Finset.card_image_le.trans (by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun (α := is_admissible_complex_matrix g r M), ZMod.card]), fun γ h => ?_⟩
  have e : d (Function.invFun d (d ⟨γ, h⟩)) = d ⟨γ, h⟩ := Function.invFun_eq ⟨_, rfl⟩
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (d ⟨γ, h⟩)), ?_⟩
  generalize Function.invFun d (d ⟨γ, h⟩) = γ' at e
  have hi := X.admissible_inv γ'.2
  refine ⟨γ'.2, (X.homogeneous_theta_relation_of_action _).2 ⟨X.germ_condition_mul hi h, fun T hT => ?_⟩⟩
  obtain ⟨s, hs, eval_sum_smul_basis⟩ := H ⟨γ, h⟩ T hT
  obtain ⟨s', hs', es'⟩ := H γ' T hT
  have := X.arithmetic_action_compatibility hM h2 hi (X.matrix_action_mem_of_maps_le γ'.2 hT) (X.matrix_action_mem_of_maps_le h hT) ⟨s / s', div_ne_zero hs hs', funext fun ⟨o, k⟩ => by
    obtain ⟨k, rfl⟩ := (π γ').surjective k
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.snd e) (o, k))
    have e2 : ex (n ⟨γ, h⟩ (o, k) / (4 * M)) = ex (n γ' (o, k) / (4 * M)) := by
      rw [sub_eq_iff_eq_add.1 hq, ← one_mul (ex (n γ' (o, k) / _)), ← quadratic_exp_invariant_int_shift q, ← determinant_product_equations_add]
      congr 1
      push_cast; field_simp
    rw [Pi.smul_apply, es' (o, k), show π γ' = π ⟨γ, h⟩ from congrArg Prod.fst e, eval_sum_smul_basis (o, k), e2, smul_eq_mul]
    field_simp⟩
  rwa [← X.matrix_mul_action_eq_comp_apply hi γ'.2 hT, inv_mul_cancel, X.one_matrix_action, ← X.matrix_mul_action_eq_comp_apply hi h hT] at this

open MvPolynomial in
theorem exists_homogeneous_polynomial_representative (X : BlockMatrixModel) (hM : 0 < M) (h2 : 2 ∣ M) {γ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) {n : ℕ} {P : MvPolynomial (is_admissible_complex_matrix g r M) ℂ}
    (hP : P.IsHomogeneous n) : ∃ P' : MvPolynomial (is_admissible_complex_matrix g r M) ℂ, P'.IsHomogeneous n ∧
      ∀ T ∈ theta_coordinate_value_pow_four_transform g r, eval (co M T) P' = 0 ↔ eval (co M (arithmeticAction_1 γ.1 T)) P = 0 := by
  obtain ⟨π, m, H⟩ := X.exists_scalar_theta_transform hM h2 h
  refine ⟨bind₁ (fun k => C (ex (m (k.1, π.symm k.2) / (4 * M))) * MvPolynomial.X (k.1, π.symm k.2)) P,
    by simpa using! hP.aeval _ fun k => isHomogeneous_C_mul_X (ex (m (k.1, π.symm k.2) / (4 * M))) (k.1, π.symm k.2),
    fun T hT => ?_⟩
  obtain ⟨s, s0, e⟩ := H T hT
  rw [eval_bind_2]
  refine (vanishes_iff_of_homogeneous_elimination (θ := id) (K := Set.univ) ⟨n, P, hP, fun _ => trivial, rfl⟩ ⟨s, s0, funext fun k => ?_⟩).symm
  have := e (k.1, π.symm k.2)
  simp only [Equiv.apply_symm_apply] at this
  refine this.trans ?_
  simp only [id, Pi.smul_apply, smul_eq_mul, map_mul, eval_C, eval_X, mul_assoc]
end is_admissible_matrix.B.BlockMatrixModel

namespace is_admissible_matrix.period_coordinate_list
theorem hypersurface_polynomial_bound (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (weighted_product_pos_and_bound : N.reduced_period_matrix_criterion) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    ∃ δ : GermExpressionBound (g + r), laurent_series_compatible δ ∧ differentiable_function_integral_estimate.witt_coordinate_lift_condition (arithmeticAction_1 δ.1 T) := by
  obtain ⟨γ, hc⟩ := (weighted_product_pos_and_bound g).1 (local_component_lifting T) hT.2
  obtain ⟨a1, a2, -, commuting_span_involution_bound, cs, -⟩ := ad_cube_apply_eq_ad_apply g r
  obtain ⟨b, hb⟩ : ∃ b : is_projective_tensor_power g r ℤ, ∀ i j, |(toR (exists_derivation_over_algebraic_extension γ.1) * elliptic_quotient_parameter T + exists_positive_trace_ratio (rational_box_approximation_of_definable_1 ℚ b)) i j| ≤ 1 / 2 :=
    ⟨of fun i j => -_root_.round ((toR (exists_derivation_over_algebraic_extension γ.1) * elliptic_quotient_parameter T) i j), fun i j => by
      simpa [exists_positive_trace_ratio, sub_eq_add_neg] using abs_sub_round ((toR (exists_derivation_over_algebraic_extension γ.1) * elliptic_quotient_parameter T) i j)⟩
  obtain ⟨δ, hδ, s, e, hs⟩ := (dot_product_singleton_words g r).2.2.2 γ b _ (((a1 T hT).2.1.map re).add
    ((transpose_bilinear_operation (exists_positive_trace_ratio (rational_box_approximation_of_definable_1 ℚ b)) (toR (exists_derivation_over_algebraic_extension γ.1) * elliptic_quotient_parameter T) m1).smul (2 : ℝ)⁻¹))
  have hγ := ((exists_square_decomposition_of_quartic g).2.1 γ).1
  have auxiliary_polynomial_substitution_1 : s.IsSymm := by
    obtain ⟨γ', -, b', s', h1, e'⟩ := (((dot_product_singleton_words g r).1 ℚ).1 _).1 ((dot_product_singleton_words g r).2.2.1 δ hδ).1
    rw [e] at e'
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => (specialize_block_matrix ..).symm.trans
      ((congrFun (congrFun (congrArg (relation_term_family ℚ) e') i) j).trans (specialize_block_matrix ..))
    have h2 : s - _ = s' - _ := Matrix.ext fun i j => (specialize_block_matrix ..).symm.trans
      ((congrFun (congrFun (congrArg (lower_block_projection_1 ℚ) e') i) j).trans (specialize_block_matrix ..))
    exact sub_left_injective h2 ▸ h1
  refine ⟨δ, hδ, ?_⟩
  have h4 := (a2 (local_component_lifting T) hT.2 (elliptic_quotient_parameter T) (is_semisimple_ad_of_commuting T) (a1 T hT).2.1).2.2.2.2 _ hγ (rational_box_approximation_of_definable_1 ℚ b) s auxiliary_polynomial_substitution_1
  rw [show field_range_le_of_ratios_generate _ _ _ = T from (a1 T hT).1, ← e, ← (exists_square_decomposition_of_quartic _).1, ← (exists_square_decomposition_of_quartic _).1] at h4
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, -⟩ := a2 _ hc.1 (toR (exists_derivation_over_algebraic_extension γ.1) * elliptic_quotient_parameter T + exists_positive_trace_ratio (rational_box_approximation_of_definable_1 ℚ b)) _ ((a1 T hT).2.1.add (((auxiliary_polynomial_substitution_1.map Rat.cast).add
    ((transpose_bilinear_operation (exists_positive_trace_ratio (rational_box_approximation_of_definable_1 ℚ b)) (toR (exists_derivation_over_algebraic_extension γ.1) * elliptic_quotient_parameter T) m1).smul (2 : ℝ)⁻¹)).map ofReal))
  rw [h4]
  refine ⟨shifted_commutator_sandwich_eq_zero, mul_106.symm ▸ hc, ad_mul_vec_eq_inclusion_mul_ad_mul_projection.symm ▸ fun i j => (hb i j).trans (by norm_num),
    fun i j => le_of_eq_of_le (congrArg abs ?_) ((hs i j).trans (by norm_num))⟩
  exact (congrArg re (congrFun (congrFun scaled_product_le_scaled_sq i) j)).trans
    ((add_assoc (is_semisimple_ad_of_commuting T i j).re (exists_positive_trace_ratio s i j) _).symm.trans (add_right_comm _ _ _))
end is_admissible_matrix.period_coordinate_list

namespace is_admissible_matrix.C
theorem mem_polynomial_atlas_of_nonzero {𝔲 : Sub r} (auxiliary_polynomial_substitution_1 : ∀ S ∈ 𝔲, S.IsSymm) (c : analytic_index_space r → FiniteRelationWitnesses g M) : ∃ Z : FilteredRationalSection g r M 𝔲, (∀ i, (Z.β' i).degree = 1) ∧
    ∀ T ∈ theta_coordinate_value_pow_four_transform g r, (∀ o, co M T (o, c o) ≠ 0) → T ∈ Z.Pol_101 := by
  obtain ⟨κ, a, a1, a2, a3⟩ := exists_linearIndependent' ℚ
    fun o : analytic_index_space r => (LinearMap.proj o ∘ₗ index_evaluation r ∘ₗ 𝔲.subtype : Module.Dual ℚ 𝔲)
  have := Fintype.ofInjective a a1
  obtain ⟨e⟩ : Nonempty (κ ↪ Fin (Module.finrank ℚ 𝔲)) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Subspace.dual_finrank_eq]; exact a3.fintype_card_le_finrank)
  obtain ⟨o, ho⟩ : ∃ o : Fin (Module.finrank ℚ 𝔲) → analytic_index_space r, ∀ k, o (e k) = a k :=
    ⟨Function.extend e a fun _ => none, e.injective.extend_apply _ _⟩
  refine ⟨⟨fun i => Finsupp.single (o i, c (o i)) 1, fun _ => Finsupp.single (none, c none) 1,
    fun i => by simp only [Finsupp.degree_single], fun S m h => symmetric_matrix_zero_of_invariant_zero (auxiliary_polynomial_substitution_1 _ m) (funext fun k => ?_)⟩,
    fun i => Finsupp.degree_single _ _, fun T hT h => ⟨hT, fun i => ?_⟩⟩
  · refine (Submodule.span_le (p := LinearMap.ker (Module.Dual.eval ℚ 𝔲 ⟨S, m⟩))).2 ?_
      (a2.ge (Submodule.subset_span ⟨k, rfl⟩))
    rintro _ ⟨k, rfl⟩
    have := (auxiliary_family_congr.1 (h (e k))).2 S (Submodule.mem_span_singleton_self S)
    rw [weight_eq_rational_weight, weight_eq_rational_weight, weight_single_3, weight_single_3, show cartier_operator_of_perfect_field S none = 0 by simp [cartier_operator_of_perfect_field, exi_110, dotProduct], mul_zero, Nat.cast_one,
      one_mul, ho] at this
    exact this
  · constructor <;> exact (monomial_single_eq_pow _ _ _).trans_ne (pow_ne_zero _ (h _))
end is_admissible_matrix.C
