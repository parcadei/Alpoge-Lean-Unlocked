import P.CoordinateEqZeroOfSingleMemSpan_M10160

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.fib_100
open Matrix Module finite_scale_index.L

theorem killing_pairing_base_change (D : IsHypersurfacePresentation) (a b : complex_coordinate_condition D.n ℚ) : killing_pairing_ne_zero D (skew_adjoint_of_hermitian_contraction a) (skew_adjoint_of_hermitian_contraction b) = algebraMap ℚ period_map_absolute_value_bound (killing_pairing_ne_zero D a b) := by
  rw [killing_pairing_ne_zero, killing_pairing_ne_zero, filtration_map_mod_principal, skew_adjoint_equivariant]; exact ((algebraMap ℚ period_map_absolute_value_bound).map_dotProduct _ _).symm
theorem map_ad_eq_ad_map (D : IsHypersurfacePresentation) (φ : period_map_absolute_value_bound →ₗ[ℚ] ℚ) (y : complex_coordinate_condition D.n period_map_absolute_value_bound) : ad D.L ℚ (φ ∘ y) = (ad D.L period_map_absolute_value_bound y).map φ := by
  ext i j
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, map_sum, smul_eq_mul, mul_comm _ (Int.cast _), ← zsmul_eq_mul,
    map_zsmul, Function.comp]
theorem exists_induced_map_of_preserves_image {m n : ℕ} {g : InvolutionPreservingRepresentation m n period_map_absolute_value_bound} (h : ∀ x, ∃ b, g *ᵥ skew_adjoint_of_hermitian_contraction x = skew_adjoint_of_hermitian_contraction b) : ∃ β, g = map_mod_principal β := by
  choose b e using fun j => h (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1))
  simp only [retract_single, mulVec_single_one] at e
  exact ⟨of fun i j => b j i, Matrix.ext fun i j => congrFun (e j) i⟩

theorem transcendence_basis_specialization_step : multivariate_polynomial_analytic_hypothesis := fun D u u' w => by
  simp only [mul_vec_skew_adjoint_eq w.c, mul_vec_skew_adjoint_eq w.symm.c, scaled_compatibility_iff_intertwines w.c w.c]
  refine ⟨fun a a' h => ⟨by rw [← h, w.symm.exists_uniform_adjoint_residual_bound], fun c => by rw [map_smul, map_smul, mulVec_smul, h], fun b b' h' =>
    ⟨by rw [map_add, map_add, mulVec_add, h, h'], by rw [← skew_adjoint_equivariant, ← skew_adjoint_equivariant, ← adjoint_reduction_eq, ← adjoint_reduction_eq, w.h.exists_integral_commutator_expansion, h, h'],
      (algebraMap ℚ period_map_absolute_value_bound).injective (by rw [← killing_pairing_base_change, ← killing_pairing_base_change, ← h, ← h', w.k]), fun e => modulus_inj (by rw [← h, ← h', e])⟩,
    fun U U' c p => mem_scalar_extension_iff.1 (h ▸ (prefix_permutation_iff w.c).1 c _ (mem_scalar_extension_iff.2 p)), by rw [← adjoint_reduction_eq, ← adjoint_reduction_eq, w.h, h], fun A e => ?_⟩,
    fun U U' h => finite_prefix_permutation_of_congruence w.c fun x p => ?_, fun a B h => ?_, fun α β Q h => ?_⟩
  · subst e
    obtain ⟨B, rfl⟩ := integral_preimage_of_representation w.c h
    exact ⟨B, rfl, (residue_transform_compatibility w.c).2 h⟩
  · obtain ⟨b, q, e⟩ := h x p
    exact e ▸ mem_scalar_extension_iff.2 q
  · obtain ⟨φ, p⟩ := definable_exists_bounded_degree
    have e : ad D.L period_map_absolute_value_bound (rational_matrix_bound_base u *ᵥ skew_adjoint_of_hermitian_contraction a) = map_mod_principal B := by rw [w.h.adjoint_matrix_eq w.i, adjoint_reduction_eq, h, mul_assoc, w.i, mul_one]
    have e' : B = ad D.L ℚ (φ ∘ (rational_matrix_bound_base u *ᵥ skew_adjoint_of_hermitian_contraction a)) := by rw [map_ad_eq_ad_map, e]; exact Matrix.ext fun i j => (p _).symm
    exact ⟨_, coefficient_property_of_finite_expansion fun ψ => ad_injective_1 D.mem (by rw [map_ad_eq_ad_map, map_ad_eq_ad_map D ψ, adjoint_reduction_eq, ← e', e]), e'⟩
  · induction Q using Polynomial.induction_on with
    | C c => simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_smul, map_rat_matrix_one, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul]
    | add p q a b => simp only [map_add, mul_add, add_mul, a, b]
    | monomial j c a =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul (Polynomial.aeval β), Polynomial.aeval_X, Polynomial.aeval_X, map_mod_principal_mul, map_mod_principal_mul,
        ← mul_assoc, a, mul_assoc, h, mul_assoc]

theorem conjugate_witt_matrix_relation : analytic_compatibility_2 := fun D D' u u' v v' α w w' => by
  simp only [mul_vec_skew_adjoint_eq w.c, mul_vec_skew_adjoint_eq w'.c, scaled_compatibility_iff_intertwines w.c w'.c, reduction_intertwines_mul_vec w.c w'.c, prefix_permutation_iff w.c, prefix_permutation_iff w.symm.c]
  have t : ∀ U U' (β : InvolutionPreservingRepresentation D'.n D.n ℚ), (∀ y ∈ variable_degree_and_coeff_le U, rational_matrix_bound_base v *ᵥ map_mod_principal α *ᵥ y = map_mod_principal β *ᵥ rational_matrix_bound_base u *ᵥ y) → (∀ y ∈ variable_degree_and_coeff_le U, rational_matrix_bound_base u *ᵥ y ∈ variable_degree_and_coeff_le U') →
      (∀ y ∈ variable_degree_and_coeff_le U', rational_matrix_bound_base u' *ᵥ y ∈ variable_degree_and_coeff_le U) → FinitePrefixPermutation v (U.map α.mulVecLin) (U'.map β.mulVecLin) ∧
        FinitePrefixPermutation v' (U'.map β.mulVecLin) (U.map α.mulVecLin) := fun U U' β h c c' => by
    refine ⟨finite_prefix_permutation_of_congruence w'.c ?_, finite_prefix_permutation_of_congruence w'.symm.c ?_⟩ <;> rintro _ ⟨x, p, rfl⟩ <;> rw [mulVecLin_apply, ← skew_adjoint_equivariant]
    · rw [h _ (mem_scalar_extension_iff.2 p)]; exact mul_vec_mem_degree_bound (fun z q => Submodule.mem_map_of_mem (f := β.mulVecLin) q) (c _ (mem_scalar_extension_iff.2 p))
    · rw [← w.exists_uniform_adjoint_residual_bound (skew_adjoint_of_hermitian_contraction x), ← h _ (c' _ (mem_scalar_extension_iff.2 p)), w'.symm.exists_uniform_adjoint_residual_bound]
      exact mul_vec_mem_degree_bound (fun z q => Submodule.mem_map_of_mem (f := α.mulVecLin) q) (c' _ (mem_scalar_extension_iff.2 p))
  refine ⟨fun β h => ⟨?_, fun l x => rational_matrix_cast_injective ?_⟩, fun U U' β h c => ⟨t U U' β h c, fun V i i' s => ?_⟩⟩
  · obtain ⟨a, b⟩ := t ⊤ ⊤ β (fun y _ => by rw [mulVec_mulVec, h, mulVec_mulVec]) (fun _ _ => mem_top_degree_bound _) fun _ _ => mem_top_degree_bound _
    rw [Submodule.map_top, Submodule.map_top] at a b
    exact le_antisymm (k D' v' v w'.symm _ _ b).1 (k D' v v' w' _ _ a).1
  · have e : map_mod_principal β = rational_matrix_bound_base v * (map_mod_principal α * rational_matrix_bound_base u') := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, w.i, Matrix.mul_one]
    have l' := bounded_ratio_multiplier_of_joint_hypotheses (L := D.L) (L' := D'.L) (g :=                 map_mod_principal α) fun a => by rw [skew_adjoint_equivariant, adjoint_reduction_eq, adjoint_reduction_eq, ← map_mod_principal_mul, ← map_mod_principal_mul, l]
    rw [map_mod_principal_mul, map_mod_principal_mul, ← adjoint_reduction_eq, ← adjoint_reduction_eq, ← skew_adjoint_equivariant,           e, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      w.symm.h, ← Matrix.mul_assoc (map_mod_principal α), l', Matrix.mul_assoc, ← Matrix.mul_assoc (rational_matrix_bound_base v), w'.h, Matrix.mul_assoc]
  · have c' := (adjoin_generator_comparison w.i c (Nat.add_right_cancel ((Submodule.finrank_add_eq_of_isCompl i').trans
      (Submodule.finrank_add_eq_of_isCompl i).symm)).le).1
    have e : ∀ a ∈ U', (rational_matrix_bound_base v * map_mod_principal α * rational_matrix_bound_base u') *ᵥ skew_adjoint_of_hermitian_contraction a = skew_adjoint_of_hermitian_contraction (β *ᵥ a) := fun a p => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, h _ (c' _ (mem_scalar_extension_iff.2 p)), w.exists_uniform_adjoint_residual_bound, skew_adjoint_equivariant]
    obtain ⟨β₁, f⟩ := exists_induced_map_of_preserves_image (g := rational_matrix_bound_base v * map_mod_principal α * rational_matrix_bound_base u') fun x => by
      obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (i'.sup_eq_top.ge (Submodule.mem_top (x := x)))
      obtain ⟨r, z, r'⟩ := s b q
      refine ⟨β *ᵥ a + z, ?_⟩
      rw [map_add, map_add, mulVec_add, e a p, ← r, ← mulVec_mulVec, w.symm.exists_uniform_adjoint_residual_bound, ← mulVec_mulVec, skew_adjoint_equivariant, r']
    exact ⟨β₁, by rw [← f, Matrix.mul_assoc, w.symm.i, Matrix.mul_one], fun a p => modulus_inj (by rw [← skew_adjoint_equivariant, ← f, e a p])⟩

end finite_scale_index.fib_100
