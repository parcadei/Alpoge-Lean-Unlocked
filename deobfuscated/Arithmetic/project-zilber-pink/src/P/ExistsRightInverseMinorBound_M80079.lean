import P.IntermediateFieldOfPolynomialHypothese_M50717
import P.ExtensionOfMatrixHypotheses_M49578

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.A
open Matrix finite_scale_index.L finite_scale_index.Lie Complex
variable {n m r : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket m} {E E' : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : complex_coordinate_condition m ℝ}

theorem eq_zero_of_pairing_zero_1 (h : J ∈ homogeneous_system_of_integral_extension L') {x : complex_coordinate_condition m ℂ} (z : ∀ y, B L' x y = 0) : x = 0 :=
  eq_zero_of_ad_eq_zero h (ext_iff_mulVec.2 fun y => (z y).trans (zero_mulVec y).symm)
theorem proj_comp_smul_add (h : J ∈ homogeneous_system_of_integral_extension L') (P : ComplexVectorPairData L' J E' A ⊤) (t : IndicatorDecomposition L' E A P.e P.f P.c) (cm : complex_matrix_function_condition E) : ∃ π : complex_coordinate_condition m ℂ →ₗ[ℂ] complex_coordinate_condition m ℂ,
    (∀ x, π x ∈ eventually_zero_of_wronskian_eq_zero L' P.e P.f) ∧ (∀ w ∈ eventually_zero_of_wronskian_eq_zero L' P.e P.f, π w = w) ∧ (∀ x y, B L' (π x) (π y) = B L' x (π y)) ∧
      (∀ x y, π (B L' x y) = B L' (π x) (π y)) ∧ ∀ σ, PadicComplexValuation E σ (.refl ℂ) → ∀ x, π (S σ x) = S σ (π x) := by
  have i : ∀ x, ∀ w ∈ eventually_zero_of_wronskian_eq_zero L' P.e P.f, B L' x w ∈ eventually_zero_of_wronskian_eq_zero L' P.e P.f := fun x w => eval_eq_zero_of_mapped_theta_vanishing P (mem_cell_iff_scaled_bounds.2 fun _ => trivial)
  choose u u1 mem_subfield_of_algebraic_sequence using fun j => exists_approx_of_decomposition_invariant h (fun _ => t.specialization_mem_wronskian_locus) (i _) mem_span_pow_mono (i (Pi.single j 1))
  obtain ⟨π, p1, p2⟩ : ∃ π : complex_coordinate_condition m ℂ →ₗ[ℂ] complex_coordinate_condition m ℂ, (∀ x, π x ∈ eventually_zero_of_wronskian_eq_zero L' P.e P.f) ∧ ∀ x, ∀ w ∈ eventually_zero_of_wronskian_eq_zero L' P.e P.f, B L' (π x) w = B L' x w :=
    ⟨Fintype.linearCombination ℂ u, fun x => show ∑ j, x j • u j ∈ _ from sum_mem fun j _ => Submodule.smul_mem _ _ (u1 j), fun x w a => LinearMap.congr_fun
      (f := (B L').flip w ∘ₗ Fintype.linearCombination ℂ u) (g := (B L').flip w) ((Pi.basisFun ℂ _).ext fun j => by
        have := mem_subfield_of_algebraic_sequence j w a
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
        simpa using this.symm) x⟩
  have ch : ∀ x, ∀ v ∈ eventually_zero_of_wronskian_eq_zero L' P.e P.f, (∀ w ∈ eventually_zero_of_wronskian_eq_zero L' P.e P.f, B L' v w = B L' x w) → π x = v := fun x v a b =>
    sub_eq_zero.1 (eq_zero_of_pairing_zero_1 h fun y => by
      rw [prod_linear_combinations_eq_det_smul, ← p2 y _ (sub_mem (p1 x) a), prod_linear_combinations_eq_det_smul, map_sub, LinearMap.sub_apply, p2 x _ (p1 y), b _ (p1 y), sub_self, neg_neg])
  refine ⟨π, p1, fun w a => ch w w a fun _ _ => rfl, fun x y => p2 x _ (p1 y), fun x y => ch _ _ (i _ _ (p1 y)) fun w a => ?_,
    fun σ p x => ch _ _ (t.wronskian_locus_stable cm p (p1 x)) fun w a => ?_⟩
  · rw [eq_sub_of_add_eq (eval_complexity_bound x y w).symm, eq_sub_of_add_eq (eval_complexity_bound (π x) (π y) w).symm, p2 x w a, p2 y w a, p2 x _ (i y w a),
      p2 y _ (i x w a)]
  · rw [← action_symm_cancel σ w, ← action_map_binary_operation, ← action_map_binary_operation, p2 _ _ (t.wronskian_locus_stable cm (fun u v w => σ.symm_apply_eq.2 (p u v w).symm) a)]

theorem exists_idempotent_of_prime_components {Θ : Matrix (Fin m) (Fin n) ℂ} {Ω : transform_compatible n ℤ} {θ : ℂ} (h : ∀ x, Θ *ᵥ not_mem_of_residue_relations Ω *ᵥ x = θ • Θ *ᵥ x) (h_le_4518 : θ ∈ E)
    (s : Finset ℂ) (a : ∀ z ∈ s, z ∈ E) : ∃ Q : complex_coordinate_condition n ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ, (∀ v, GeneratedFunctionAlgebra E v → GeneratedFunctionAlgebra E (Q v)) ∧
      ∀ (σ : InvariantTensorStabilizer) v, Θ *ᵥ S σ (Q v) = (∏ z ∈ s, (θ - σ z) / (σ θ - σ z)) • Θ *ᵥ S σ v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.id, fun _ => id, by simp⟩
  | insert z s d ih =>
    obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := ih fun y b => a y (Finset.mem_insert_of_mem b)
    have b := a z (Finset.mem_insert_self _ _)
    refine ⟨(θ - z)⁻¹ • ((not_mem_of_residue_relations Ω).mulVecLin ∘ₗ Q + -z • Q), fun v c => (((bracket_quadratic_form_le v c).not_mem_of_residue_relations Ω).add ((bracket_quadratic_form_le v c).smul (neg_mem b))).smul
      (inv_mem (sub_mem h_le_4518 b)), fun σ v => ?_⟩
    change Θ *ᵥ S σ ((θ - z)⁻¹ • (not_mem_of_residue_relations Ω *ᵥ Q v + -z • Q v)) = _
    rw [map_smul_semilinear, map_add, map_smul_semilinear, scalar_action_mul_vec, mulVec_smul, mulVec_add, mulVec_smul, h, definable_formula_exists_arrays, Finset.prod_insert d, map_inv₀, map_sub, map_neg,
      div_eq_mul_inv (θ - σ z)]
    module

theorem finite_generation_of_power_span (π : complex_coordinate_condition m ℂ →ₗ[ℂ] complex_coordinate_condition m ℂ) {θ : ℂ} (i : IsIntegral ℤ θ) {Λ : Submodule ℤ (complex_coordinate_condition m ℂ)}
    (le : ∀ N : AddSubgroup (complex_coordinate_condition m ℂ), (∀ (k : ℕ) x, θ ^ k • π (local_parameter x) ∈ N) → ∀ v ∈ Λ, v ∈ N) : Λ.FG := by
  obtain ⟨F, constraint_indicator_product, joint_observable_filtration⟩ : ∃ F : Fin m → Submodule ℤ (complex_coordinate_condition m ℂ), (∀ j, (F j).FG) ∧ ∀ j, ∀ a ∈ Algebra.adjoin ℤ {θ},
      a • π (Pi.single j 1) ∈ F j := ⟨_, fun j => i.fg_adjoin_singleton.map
    ((LinearMap.toSpanSingleton ℂ _ (π (Pi.single j 1))).restrictScalars ℤ), fun j a u => ⟨a, u, rfl⟩⟩
  refine isNoetherian_submodule.1 (isNoetherian_of_fg_of_noetherian _ (Submodule.fg_iSup F constraint_indicator_product)) Λ fun v u =>
    (le (iSup F).toAddSubgroup (fun k x => ?_) v u :)
  rw [pi_eq_sum_univ' (local_parameter x), map_sum, Finset.smul_sum]
  refine sum_mem fun j _ => ?_
  rw [map_smul, smul_smul]
  exact Submodule.mem_iSup_of_mem j (joint_observable_filtration j _ (mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton ℤ θ) k) (intCast_mem _ (x j))))
theorem exi_138 {π : complex_coordinate_condition m ℂ →ₗ[ℂ] complex_coordinate_condition m ℂ} (p : ∀ x y, π (B L' x y) = B L' (π x) (π y)) {θ : ℂ} (i : IsIntegral ℤ θ) :
    ∃ (n : ℕ) (L : IntegralLieBracket n) (Θ : Matrix (Fin m) (Fin n) ℂ) (φ : Matrix (Fin n) (Fin m) ℤ) (Ω : transform_compatible n ℤ),
      (Function.Injective fun x => Θ *ᵥ local_parameter x) ∧ (∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y)) ∧ (∀ x, Θ *ᵥ not_mem_of_residue_relations φ *ᵥ x = π x) ∧
      (∀ x, Θ *ᵥ not_mem_of_residue_relations Ω *ᵥ x = θ • Θ *ᵥ x) ∧ ∀ N : AddSubgroup (complex_coordinate_condition m ℂ), (∀ (k : ℕ) x, θ ^ k • π (local_parameter x) ∈ N) →
        ∀ j, Θ *ᵥ Pi.single j 1 ∈ N := by
  obtain ⟨Λ, le, g⟩ : ∃ Λ : Submodule ℤ (complex_coordinate_condition m ℂ), (∀ N : AddSubgroup (complex_coordinate_condition m ℂ), (∀ (k : ℕ) x, θ ^ k • π (local_parameter x) ∈ N) →
      ∀ v ∈ Λ, v ∈ N) ∧ ∀ (k : ℕ) x, θ ^ k • π (local_parameter x) ∈ Λ := by
    refine ⟨.span ℤ (Set.range fun q : ℕ × complex_coordinate_condition m ℤ => θ ^ q.1 • π (local_parameter q.2)), fun N a v u => ?_,
      fun k x => Submodule.subset_span ⟨(k, x), rfl⟩⟩
    induction u using Submodule.span_induction with
    | mem x b => obtain ⟨q, rfl⟩ := b; exact a _ _
    | zero => exact zero_mem _
    | add _ _ _ _ b c => exact add_mem b c
    | smul _ _ _ b => exact zsmul_mem b _
  have cl : ∀ ψ : complex_coordinate_condition m ℂ →ₗ[ℂ] complex_coordinate_condition m ℂ, (∀ (k : ℕ) x, ψ (θ ^ k • π (local_parameter x)) ∈ Λ) → ∀ v ∈ Λ, ψ v ∈ Λ := fun ψ a v u =>
    AddSubgroup.mem_comap.1 (le (Λ.toAddSubgroup.comap ψ.toAddMonoidHom) (fun k x => AddSubgroup.mem_comap.2 (a k x)) v u)
  have fg := finite_generation_of_power_span π i le
  have c1 := fun (k : ℕ) x => cl (B L' (θ ^ k • π (local_parameter x))) fun l y => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← pow_add, ← p, ← local_parameter_ad_mul_vec]; exact g _ _
  have c2 := cl (θ • .id) fun k x => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_succ']; exact g _ _
  obtain ⟨n, L, Θ, a, b, c⟩ := exists_kernel_vector_or_bounded_multiplier (L' := L') fg fun x u y v => by
    simpa only [LinearMap.flip_apply] using cl ((B L').flip y) (fun k x => by rw [LinearMap.flip_apply]; exact c1 k x y v) x u
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (local_parameter_one_1 j)⟩
  obtain ⟨φ, hφ⟩ := exists_invertible_matrix_of_embeddings π fun j => (b _).1 (by simpa only [pow_zero, one_smul, local_parameter_one_1] using g 0 (Pi.single j 1))
  obtain ⟨Ω, h_mem_2487⟩ := exists_invertible_matrix_of_embeddings (θ • Θ.mulVecLin) fun j => (b _).1 (by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, mulVecLin_apply] using c2 _ (d j))
  exact ⟨n, L, Θ, φ, Ω, a, c, hφ, h_mem_2487, fun N e j => le N e _ (d j)⟩

theorem exists_endomorphism_of_transcendence_basis (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) : Top.exists_full_vector_pair_same_mu := fun m L' J h E' r A P E _ cm le => by
  classical
  have t : IndicatorDecomposition L' E A P.e P.f P.c := { exi_200 P with mul_idempotent_both := fun i k => le ((exi_200 P).mul_idempotent_both i k), matrix_coordinate_polynomial_of_nondegenerate := fun i k => le ((exi_200 P).matrix_coordinate_polynomial_of_nondegenerate i k) }
  obtain ⟨π, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := proj_comp_smul_add h P t cm
  obtain ⟨θ, h_le_4518, exists_theta_ne_zero, h_loc_18791, h_loc_8123, T, T1, adjoint_translation_formula⟩ := height_data_reindex cm
  obtain ⟨n, L, Θ, φ, Ω, inj, hm, hφ, h_mem_2487, ind⟩ := exi_138 transpose_mul_form_eq_form_mul exists_theta_ne_zero
  have ex : ∀ u v, (∀ σ, Θ *ᵥ S σ u = Θ *ᵥ S σ v) → u = v := fun u v a =>
    sub_eq_zero.1 (bounded_generated_family_transfer a2 inj _ fun σ => by rw [map_sub, mulVec_sub, a, sub_self])
  have exists_separating_vanishing_polynomial := bounded_generated_family_transfer a2 inj
  have h_loc_12265 : ∀ v, π (Θ *ᵥ v) = Θ *ᵥ v := fun v => p2 _
    (mul_vec_mem_of_columns_mem (ind (eventually_zero_of_wronskian_eq_zero L' P.e P.f).toAddSubgroup fun k x => Submodule.smul_mem _ _ (p1 _)) v)
  have fx : ∀ σ : InvariantTensorStabilizer, σ θ = θ → ∀ i j, σ (Θ i j) = Θ i j := fun σ a i j => by
    have := ind ((S σ).toAddMonoidHom.eqLocus (.id _)) (fun k x => show S σ _ = θ ^ k • π (local_parameter x) by
      rw [map_smul_semilinear, map_pow, a, ← closed_pair_orbit_bound σ (h_loc_8123 _ _ a), local_parameter_fixed]) j
    rw [mulVec_single_one] at this
    exact congrFun this i
  have fx' : ∀ σ : InvariantTensorStabilizer, σ θ = θ → ∀ v, S σ (Θ *ᵥ v) = Θ *ᵥ S σ v := fun σ a v =>
    (apply_mul_vec σ v Θ).trans (congrArg (· *ᵥ _) (Matrix.ext (fx σ a)))
  have pl : ∀ σ ρ : InvariantTensorStabilizer, σ θ = ρ θ → ∀ i j, σ (Θ i j) = ρ (Θ i j) := fun σ ρ a i j =>
    ρ.symm_apply_eq.1 (fx (σ.trans ρ.symm) (ρ.symm_apply_eq.2 a) i j)
  have h_loc_12043 : ∀ σ x, Θ *ᵥ S σ (not_mem_of_residue_relations φ *ᵥ x) = π (S σ x) := fun σ x => by rw [scalar_action_mul_vec, hφ]
  have degree_weight_3 : ∀ σ x y, Θ *ᵥ S σ (B L x y) = B L' (Θ *ᵥ S σ x) (Θ *ᵥ S σ y) := fun σ x y => by rw [action_map_binary_operation, hm]
  have h_loc_3649 : ∀ σ x y, Θ *ᵥ S σ (B L (not_mem_of_residue_relations φ *ᵥ x) y) = B L' (S σ x) (Θ *ᵥ S σ y) := fun σ x y => by
    rw [degree_weight_3, h_loc_12043, ← h_loc_12265, projection_eq_of_bracket_eq_zero]
  obtain ⟨ι, h_loc_21267, ι2⟩ : ∃ ι : complex_coordinate_condition m ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ, (∀ x, GeneratedFunctionAlgebra E x → GeneratedFunctionAlgebra E (ι x)) ∧
      ∀ (σ : InvariantTensorStabilizer) x, Θ *ᵥ S σ (ι x) = if σ θ = θ then π (S σ x) else 0 := by
    obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_idempotent_of_prime_components h_mem_2487 h_le_4518 ((T.image fun τ => τ θ).erase θ) fun z a => by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase a)
      exact (cm.2.2 τ θ h_le_4518).1
    refine ⟨Q ∘ₗ (not_mem_of_residue_relations φ).mulVecLin, fun x a => bracket_quadratic_form_le _ (a.not_mem_of_residue_relations φ), fun σ x => (definable_formula_exists_arrays σ (not_mem_of_residue_relations φ *ᵥ x)).trans ?_⟩
    rw [h_loc_12043]
    split_ifs with a
    · rw [Finset.prod_eq_one fun z b => by
        rw [a]; exact div_self (sub_ne_zero.2 (a.symm.trans_ne (σ.injective.ne (Finset.ne_of_mem_erase b).symm))), one_smul]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun b => a (σ.symm_apply_eq.1 b).symm, Finset.mem_image.2 (T1 σ.symm)⟩)
        (by simp), zero_smul]
  have ιB : ∀ x y, ι (B L' x y) = B L (ι x) (ι y) := fun x y => ex _ _ fun σ => by
    rw [degree_weight_3, ι2, ι2, ι2]
    split_ifs
    exacts [by rw [action_map_binary_operation, transpose_mul_form_eq_form_mul], by simp]
  have t' : IndicatorDecomposition L E A (ι ∘ P.e) (ι ∘ P.f) P.c := ⟨t.two, fun i z => t.e0 i (by
      have := ι2 (.refl ℂ) (P.e i)
      rw [show ι _ = 0 from z, map_zero, mulVec_zero, if_pos (RingEquiv.refl_apply _ θ)] at this
      exact (this.trans (p2 _ (basis_vector_mem i))).symm), fun i => h_loc_21267 _ (t.mul_idempotent_both i), fun i => h_loc_21267 _ (t.matrix_coordinate_polynomial_of_nondegenerate i), fun i => ex _ _ fun σ => by
      simp only [Function.comp, ← map_smul, ← t.matrix_transform_bound_mono_1, reindex_reindex_1, ι2, RingEquiv.trans_apply, mem_even_theta, h_loc_18791],
    fun i j => by simp only [Function.comp, ← ιB, t.he, map_smul], fun i j d => by simp only [Function.comp, ← ιB, t.lie_generators_eq_smul i j d, map_zero]⟩
  have F : ∀ σ, ¬ PadicComplexValuation E σ (.refl ℂ) → ∀ x y, B L (S σ (ι x)) (ι y) = 0 := fun σ p x y => exists_separating_vanishing_polynomial _ fun ρ => by
    rw [degree_weight_3, reindex_reindex_1, ι2, ι2]
    split_ifs with a b
    exacts [(p (h_loc_8123 _ _ (ρ.injective (a.trans b.symm)))).elim, map_zero _, by simp, by simp]
  have PadicIsometricAction : ∀ (σ : InvariantTensorStabilizer) v, Θ.map σ *ᵥ v = S σ (Θ *ᵥ S σ.symm v) := fun σ v => by rw [apply_mul_vec, action_symm_cancel]
  refine ⟨n, L, φ, ⟨?_, fun x => ext_iff_mulVec.2 fun y => inj ?_⟩, intertwine_lie_action T (Θ := fun σ => Θ.map σ) h
    (fun σ => pl (σ.trans exists_alg_equiv_of_fixed_values) σ ((cm.2.2 σ θ h_le_4518).2.symm.trans (congrArg σ h_loc_18791))) (fun σ x y => by rw [PadicIsometricAction, PadicIsometricAction, PadicIsometricAction, degree_weight_3, action_map_binary_operation])
    (fun σ y => by rw [PadicIsometricAction, PadicIsometricAction, block_coordinates_mul_vec, h_loc_3649, action_map_binary_operation, action_symm_cancel σ (block_mem_lie_algebra_iff J)]) (fun x a => exists_separating_vanishing_polynomial x fun ρ => ?_) fun x a => exists_separating_vanishing_polynomial x fun σ => eq_zero_of_pairing_zero_1 h fun y => ?_,
    ?_, t'.mk' cm P.operator_relations_of_anticommutation (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ _, F σ p _ _⟩) (fun σ i => ex _ _ fun ρ => ?_)
      fun W s a v _ => ?_⟩
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero φ.mulVecLin).2 fun x (z : φ *ᵥ x = 0) => ?_)).trans
      (Module.finrank_fin_fun ℤ)
    have a : π (local_parameter x) = 0 := by
      rw [← hφ, ← local_parameter_mul, z, show local_parameter 0 = (0 : complex_coordinate_condition n ℂ) from funext fun _ => Int.cast_zero, mulVec_zero]
    have b := eq_zero_of_pairing_zero_1 h fun y => (gen P (aev_100 (V := ⊤) (W := ⊥) (fun _ _ _ _ => trivial) bracket_mem_bot_right
      (local_parameter x)) (fun σ i => ⟨trivial, show B L' (local_parameter x) (S σ (P.e i)) = 0 by
        rw [← local_parameter_fixed σ x, ← action_map_binary_operation, ← p2 _ (basis_vector_mem i), ← projection_eq_of_bracket_eq_zero, a, map_zero, LinearMap.zero_apply, map_zero]⟩) (mem_cell_iff_scaled_bounds.2 fun _ => trivial : y ∈ exists_uniform_bound_of_small_sq_integral ⊤)).2
    exact funext fun i => Int.cast_eq_zero.1 (congrFun b i)
  · simp only [← mulVec_mulVec, local_parameter_ad_mul_vec, local_parameter_mul φ, hm, hφ, transpose_mul_form_eq_form_mul]
  · obtain ⟨σ, b, c⟩ := T1 ρ.symm
    have := a σ b
    rw [show Θ.map σ = Θ.map ρ.symm from Matrix.ext (pl _ _ c), PadicIsometricAction] at this
    exact by_contra fun d => stabilizer_map_ne_zero d this
  · rw [prod_linear_combinations_eq_det_smul, ← action_symm_cancel σ y, ← h_loc_3649, prod_linear_combinations_eq_det_smul, a, neg_zero, map_zero, mulVec_zero, neg_zero]
  · have c : ∀ z, Commute (Ω.map (Int.cast : ℤ → ℚ)) (ad L ℚ z) := fun z => ext_iff_mulVec.2 fun y => rat_matrix_map_injective (ex _ _ fun σ => by
      simp only [← mulVec_mulVec, bilinear_form_transform, matrix_lift_mul_2, scalar_action_mul_vec, h_mem_2487, degree_weight_3, map_smul])
    rw [← (Pi.basisFun ℚ _).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := ind (AddSubgroup.map (AddMonoidHom.mk' (fun y => Θ *ᵥ intermediate_field_of_polynomial_hypotheses y) fun x y =>
      (congrArg _ (funext fun _ => Rat.cast_add _ _)).trans (mulVec_add _ _ _)) (Submodule.span ℚ _).toAddSubgroup) (fun k x =>
      ⟨_, Submodule.subset_span (s := {v | ∃ (ω : transform_compatible n ℚ) (x : complex_coordinate_condition m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
        v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ⟨_, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x, fun z => (c z).pow_left k, rfl⟩, show Θ *ᵥ intermediate_field_of_polynomial_hypotheses _ = _ by
        induction k with
        | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul, matrix_lift_mul_2, hφ]; exact congrArg π (funext fun _ => Rat.cast_intCast _)
        | succ k ih => rw [pow_succ', ← mulVec_mulVec, matrix_lift_mul_2, h_mem_2487, ih, pow_succ', mul_smul]⟩) j
    rwa [Pi.basisFun_apply, ← rat_matrix_map_injective (ex _ _ fun σ => by rw [matrix_action_invariant, matrix_action_invariant, transform_single_one]; exact y2 : intermediate_field_of_polynomial_hypotheses y = intermediate_field_of_polynomial_hypotheses (Pi.single j 1))]
  · rw [block_coordinates_mul_vec, h_loc_3649, map_smul_semilinear, mulVec_smul, reindex_reindex_1, Function.comp, ι2]
    split_ifs
    exacts [by rw [← projection_eq_of_bracket_eq_zero, ← transpose_mul_form_eq_form_mul, ← reindex_reindex_1, ← action_map_binary_operation, con_105, map_smul_semilinear, map_smul], by simp]
  · rw [ex v (∑ τ ∈ T, S τ (ι (Θ *ᵥ S τ.symm v))) fun ρ => ?_]
    · exact sum_mem fun τ _ => a τ _ (valuation_mixed_terms_le (lie_submodule_comap ιB mem_span_pow_mono) (fun i => ⟨basis_vector_mem i, coordinate_mem_generated_set i⟩) (Set.mem_of_eq_of_mem (h_loc_12265 _).symm (p1 _)))
    obtain ⟨σ, b, c⟩ := T1 ρ.symm
    have d : (σ.trans ρ) θ = θ := ρ.eq_symm_apply.1 c
    rw [map_sum, mulVec_sum, Finset.sum_eq_single_of_mem σ b fun τ u w => by
      rw [reindex_reindex_1, ι2, if_neg fun e => w (adjoint_translation_formula τ u σ b (ρ.injective (e.trans d.symm)))], reindex_reindex_1, ι2, if_pos d, fx' _ d, h_loc_12265, ← reindex_reindex_1, action_symm_cancel]

end finite_scale_index.LT.A
