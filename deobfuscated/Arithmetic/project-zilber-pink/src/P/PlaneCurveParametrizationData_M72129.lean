import P.ExistsRightInverseMinorBound_M80079

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.A
open Matrix finite_scale_index.L finite_scale_index.Lie Complex
variable {n m r : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket m} {E E' : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : complex_coordinate_condition m ℝ}
theorem indicator_pairing_identity {e f : Fin r → complex_coordinate_condition n ℂ} {c : Fin r → ℂ} (t : IndicatorDecomposition L E A e f c) (cm : complex_matrix_function_condition E) (operator_relations_of_anticommutation : PairedAnticommutationRelations A ∧ 0 < r) (F : ProjectiveThetaUniformization L E e f) {J : complex_coordinate_condition n ℝ} {μ : InvariantTensorStabilizer → Fin r → ℤ}
    (h : ∀ σ i, B L (block_mem_lie_algebra_iff J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ eventually_zero_of_wronskian_eq_zero L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : ComplexVectorPairData L J E A ⊤, P.Full_1 ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  have sum_vanishes_iff_on_uniqueness_sets : ∀ x, x ∈ exists_uniform_bound_of_small_sq_integral (⊤ : RootCorootAxioms n) := fun x => mem_cell_iff_scaled_bounds.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, operator_relations_of_anticommutation, fun i => ⟨t.e0 i, fun k => ⟨t.mul_idempotent_both i k, t.matrix_coordinate_polynomial_of_nondegenerate i k⟩, t.matrix_transform_bound_mono_1 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.lie_generators_eq_smul i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => sum_vanishes_iff_on_uniqueness_sets _, fun _ _ => sum_vanishes_iff_on_uniqueness_sets _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => generated_lie_image_mem w.1 (fun i => ⟨w.2 σ i, by
      rw [t.lowering_eq_inv_smul_raising]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W tez_100 twm_100 σ i j => (F σ).elim
    (fun p => valuation_mixed_terms_le tez_100 twm_100 (bracket_mem (t.wronskian_locus_stable cm p (basis_vector_mem i)) (basis_vector_mem j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : PadicComplexValuation E σ (.refl ℂ)
  · rcases PadicComplexValuation.exists_rescaled_parameter_bounds cm p.symm with k | k
    · rw [((t.mul_idempotent_both i).exists_integral_commutator_expansion (t.matrix_coordinate_polynomial_of_nondegenerate i)).congr k]; exact t.transfer_derivation_bounds i j
    · rw [((t.mul_idempotent_both i).exists_integral_commutator_expansion (t.matrix_coordinate_polynomial_of_nondegenerate i)).conj k, show S exists_alg_equiv_of_fixed_values (S (.refl ℂ) (B L (e i) (f i))) = _ from t.valuation_of_directional_difference i, map_neg, LinearMap.neg_apply, t.transfer_derivation_bounds, neg_zero]
  · exact t.adjoint_commutator_estimate F p (bracket_mem (basis_vector_mem i) (coordinate_mem_generated_set i)) (bracket_mem (basis_vector_mem j) (coordinate_mem_generated_set j))
theorem exists_injective_basis_matrix {Λ : Submodule ℤ (complex_coordinate_condition m ℂ)} (b : Module.Basis (Fin n) ℤ Λ) (s : ∀ x ∈ Λ, ∀ y ∈ Λ, B L' x y ∈ Λ) :
    ∃ (L : IntegralLieBracket n) (Θ : Matrix (Fin m) (Fin n) ℂ), (∀ i j, Θ i j = (b j).1 i) ∧ (Function.Injective fun x => Θ *ᵥ local_parameter x) ∧
      (∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ local_parameter x = v) ∧ ∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y) := by
  let Θ : Matrix (Fin m) (Fin n) ℂ := of fun i j => (b j).1 i
  have hΘ : ∀ x, Θ *ᵥ local_parameter x = (b.equivFun.symm x).1 := fun x => funext fun i => by simp [Θ, local_parameter, mulVec, dotProduct, mul_comm]
  have inj : Function.Injective fun x => Θ *ᵥ local_parameter x := fun x y e =>
    b.equivFun.symm.injective (Subtype.ext ((hΘ x).symm.trans (e.trans (hΘ y))))
  have la : ∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ local_parameter x = v := fun v => ⟨fun a => ⟨b.equivFun ⟨v, a⟩, by
    rw [hΘ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [← e, hΘ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la _).1 (s _ (b i).2 _ (b j).2)
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin n → transform_compatible n ℤ, (∀ i k j, c i k j = w i j k) ∧ ∀ i, Θ * not_mem_of_residue_relations (c i) = ad L' ℂ (b i).1 * Θ :=
    ⟨fun i => of fun k j => w i j k, fun _ _ _ => rfl, fun i => Matrix.ext fun p j => congrFun (hw i j) p⟩
  have cont_diff_at_smul_fderiv_apply : ∀ x : complex_coordinate_condition n ℂ, Θ * ∑ i, x i • not_mem_of_residue_relations (c i) = ad L' ℂ (Θ *ᵥ x) * Θ := fun x => by
    rw [show Θ *ᵥ x = ∑ i, x i • (b i).1 from funext fun i => by simp [Θ, mulVec, dotProduct, mul_comm]]
    simp only [ad_sum_1, ad_smul_of_comm_ring, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, c2]
  have can : ∀ M N : transform_compatible n ℤ, Θ * not_mem_of_residue_relations M = Θ * not_mem_of_residue_relations N → M = N := fun M N e => Matrix.ext fun k j =>
    congrFun (inj (a₁ := fun k => M k j) (a₂ := fun k => N k j) (funext fun p => congrFun (congrFun e p) j)) k
  refine ⟨⟨c, fun i j k => ?_, fun i j => can _ _ ?_⟩, Θ, fun _ _ => rfl, inj, la, fun x y => ?_⟩
  · rw [c1, c1]
    exact congrFun (inj (show Θ *ᵥ local_parameter (w i j) = Θ *ᵥ local_parameter (-w j i) by
      rw [show local_parameter (-w j i) = -local_parameter (w j i) from funext fun _ => Int.cast_neg _, mulVec_neg, hw, hw, prod_linear_combinations_eq_det_smul])) k
  · rw [show not_mem_of_residue_relations (∑ k, c i k j • c k) = ∑ k, local_parameter (w i j) k • not_mem_of_residue_relations (c k) from Matrix.ext fun p q => by
      simp only [not_mem_of_residue_relations, local_parameter, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, ← c1 i _ j], show not_mem_of_residue_relations (c i * c j - c j * c i) = not_mem_of_residue_relations (c i) * not_mem_of_residue_relations (c j) - not_mem_of_residue_relations (c j) * not_mem_of_residue_relations (c i) from
      Matrix.ext fun p q => by simp [not_mem_of_residue_relations, mul_apply], cont_diff_at_smul_fderiv_apply, hw, bracket_eq_ad_mul_vec_1, ad_mul_vec_eq_commutator, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
  · rw [bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, mulVec_mulVec y, mulVec_mulVec y, ← cont_diff_at_smul_fderiv_apply]; rfl
def PlaneCurveParametrizationData (π : complex_coordinate_condition m ℂ →ₗ[ℂ] complex_coordinate_condition m ℂ) (θ : ℂ) (N : ℕ) : Set (complex_coordinate_condition m ℂ) := {v | ∃ k ≤ N, ∃ j, v = θ ^ k • π (Pi.single j 1)}
theorem exists_plane_curve_basis_data {π : complex_coordinate_condition m ℂ →ₗ[ℂ] complex_coordinate_condition m ℂ} (p : ∀ x y, π (B L' x y) = B L' (π x) (π y)) {θ : ℂ} (i : IsIntegral ℤ θ) {N : ℕ}
    (l : (minpoly ℤ θ).natDegree ≤ N) (β : Module.Basis (Fin n) ℤ (Submodule.span ℤ (PlaneCurveParametrizationData π θ N))) :
    ∃ (L : IntegralLieBracket n) (Θ : Matrix (Fin m) (Fin n) ℂ) (φ : Matrix (Fin n) (Fin m) ℤ) (Ω : transform_compatible n ℤ), (∀ i j, Θ i j = (β j).1 i) ∧
      (Function.Injective fun x => Θ *ᵥ local_parameter x) ∧ (∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y)) ∧ (∀ x, Θ *ᵥ not_mem_of_residue_relations φ *ᵥ x = π x) ∧
      (∀ x, Θ *ᵥ not_mem_of_residue_relations Ω *ᵥ x = θ • Θ *ᵥ x) ∧ ∀ N : AddSubgroup (complex_coordinate_condition m ℂ), (∀ (k : ℕ) x, θ ^ k • π (local_parameter x) ∈ N) →
        ∀ j, Θ *ᵥ Pi.single j 1 ∈ N := by
  have le : ∀ M : AddSubgroup (complex_coordinate_condition m ℂ), (∀ (k : ℕ) x, θ ^ k • π (local_parameter x) ∈ M) → ∀ v ∈ Submodule.span ℤ (PlaneCurveParametrizationData π θ N), v ∈ M := fun M a v u => by
    induction u using Submodule.span_induction with
    | mem x b => obtain ⟨k, -, j, rfl⟩ := b; exact local_parameter_one_1 j ▸ a _ _
    | zero => exact zero_mem _
    | add _ _ _ _ b c => exact add_mem b c
    | smul _ _ _ b => exact zsmul_mem b _
  have g : ∀ (k : ℕ) x, θ ^ k • π (local_parameter x) ∈ Submodule.span ℤ (PlaneCurveParametrizationData π θ N) := fun k x => by
    rw [pi_eq_sum_univ' (local_parameter x), map_sum, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [map_smul, smul_comm, local_parameter, Int.cast_smul_eq_zsmul, ← Polynomial.aeval_X_pow (R := ℤ), ← minpoly.aeval_modByMonic_minpoly,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le _ (minpoly.monic i)).trans l)), Finset.sum_smul]
    refine zsmul_mem (sum_mem fun t u => ?_) _
    rw [smul_assoc]
    exact zsmul_mem (Submodule.subset_span (s := PlaneCurveParametrizationData π θ N) ⟨t, Finset.mem_range_succ_iff.1 u, j, rfl⟩) _
  generalize Submodule.span ℤ (PlaneCurveParametrizationData π θ N) = Λ at β le g
  have cl : ∀ ψ : complex_coordinate_condition m ℂ →ₗ[ℂ] complex_coordinate_condition m ℂ, (∀ (k : ℕ) x, ψ (θ ^ k • π (local_parameter x)) ∈ Λ) → ∀ v ∈ Λ, ψ v ∈ Λ := fun ψ a v u =>
    AddSubgroup.mem_comap.1 (le (Λ.toAddSubgroup.comap ψ.toAddMonoidHom) (fun k x => AddSubgroup.mem_comap.2 (a k x)) v u)
  have c1 := fun (k : ℕ) x => cl (B L' (θ ^ k • π (local_parameter x))) fun l y => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← pow_add, ← p, ← local_parameter_ad_mul_vec]; exact g _ _
  have c2 := cl (θ • .id) fun k x => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_succ']; exact g _ _
  obtain ⟨L, Θ, z, a, b, c⟩ := exists_injective_basis_matrix (L' := L') β fun x u y v => by
    simpa only [LinearMap.flip_apply] using cl ((B L').flip y) (fun k x => by rw [LinearMap.flip_apply]; exact c1 k x y v) x u
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (local_parameter_one_1 j)⟩
  obtain ⟨φ, hφ⟩ := exists_invertible_matrix_of_embeddings π fun j => (b _).1 (by simpa only [pow_zero, one_smul, local_parameter_one_1] using g 0 (Pi.single j 1))
  obtain ⟨Ω, h_mem_2487⟩ := exists_invertible_matrix_of_embeddings (θ • Θ.mulVecLin) fun j => (b _).1 (by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, mulVecLin_apply] using c2 _ (d j))
  exact ⟨L, Θ, φ, Ω, z, a, c, hφ, h_mem_2487, fun N e j => le N e _ (d j)⟩
open scoped Classical in
theorem height_bound_of_homogeneous_relations (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (h : J ∈ homogeneous_system_of_integral_extension L') (P : ComplexVectorPairData L' J E' A ⊤) (cm : complex_matrix_function_condition E) (t : IndicatorDecomposition L' E A P.e P.f P.c) {π : complex_coordinate_condition m ℂ →ₗ[ℂ] complex_coordinate_condition m ℂ}
    (p1 : ∀ x, π x ∈ eventually_zero_of_wronskian_eq_zero L' P.e P.f) (p2 : ∀ w ∈ eventually_zero_of_wronskian_eq_zero L' P.e P.f, π w = w) (projection_eq_of_bracket_eq_zero : ∀ x y, B L' (π x) (π y) = B L' x (π y))
    (transpose_mul_form_eq_form_mul : ∀ x y, π (B L' x y) = B L' (π x) (π y)) (closed_pair_orbit_bound : ∀ σ, PadicComplexValuation E σ (.refl ℂ) → ∀ x, π (S σ x) = S σ (π x)) {θ : ℂ} (h_le_4518 : θ ∈ E)
    (exists_theta_ne_zero : IsIntegral ℤ θ) (h_loc_18791 : star θ = θ) (h_loc_8123 : ∀ σ ρ : InvariantTensorStabilizer, σ θ = ρ θ → PadicComplexValuation E σ ρ) {T : Finset InvariantTensorStabilizer} (T1 : ∀ ρ : InvariantTensorStabilizer, ∃ σ ∈ T, σ θ = ρ θ)
    (adjoint_translation_formula : ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ) {N : ℕ} (l : (minpoly ℤ θ).natDegree ≤ N)
    (β : Module.Basis (Fin n) ℤ (Submodule.span ℤ (PlaneCurveParametrizationData π θ N))) :
    ∃ (L : IntegralLieBracket n) (φ : Matrix (Fin n) (Fin m) ℤ) (Θ : Matrix (Fin m) (Fin n) ℂ) (ι : complex_coordinate_condition m ℂ → complex_coordinate_condition n ℂ), ((∀ i j, Θ i j = (β j).1 i) ∧
      (∀ v, (∀ σ, Θ *ᵥ S σ v = 0) → v = 0) ∧ (∀ σ x y, Θ *ᵥ S σ (B L x y) = B L' (Θ *ᵥ S σ x) (Θ *ᵥ S σ y)) ∧
      (∀ σ x, Θ *ᵥ S σ (not_mem_of_residue_relations φ *ᵥ x) = π (S σ x)) ∧ ∀ (σ : InvariantTensorStabilizer) x, Θ *ᵥ S σ (ι x) = if σ θ = θ then π (S σ x) else 0) ∧
    TaggedMatrixPreservation L L' φ ∧ graph_coordinates φ *ᵥ J ∈ homogeneous_system_of_integral_extension L ∧ (⊤ ≤ Submodule.span ℚ {v | ∃ (ω : transform_compatible n ℚ) (x : complex_coordinate_condition m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
      v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
    ∃ P' : ComplexVectorPairData L (graph_coordinates φ *ᵥ J) E A ⊤, P'.Full_1 ∧ P'.μ = P.μ ∧ P'.e = ι ∘ P.e ∧ P'.f = ι ∘ P.f := by
  obtain ⟨L, Θ, φ, Ω, hβ, inj, hm, hφ, h_mem_2487, ind⟩ := exists_plane_curve_basis_data transpose_mul_form_eq_form_mul exists_theta_ne_zero l β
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
  refine ⟨L, φ, Θ, ι, ⟨hβ, exists_separating_vanishing_polynomial, degree_weight_3, h_loc_12043, ι2⟩, ⟨?_, fun x => ext_iff_mulVec.2 fun y => inj ?_⟩, intertwine_lie_action T (Θ := fun σ => Θ.map σ) h
    (fun σ => pl (σ.trans exists_alg_equiv_of_fixed_values) σ ((cm.2.2 σ θ h_le_4518).2.symm.trans (congrArg σ h_loc_18791))) (fun σ x y => by rw [PadicIsometricAction, PadicIsometricAction, PadicIsometricAction, degree_weight_3, action_map_binary_operation])
    (fun σ y => by rw [PadicIsometricAction, PadicIsometricAction, block_coordinates_mul_vec, h_loc_3649, action_map_binary_operation, action_symm_cancel σ (block_mem_lie_algebra_iff J)]) (fun x a => exists_separating_vanishing_polynomial x fun ρ => ?_) fun x a => exists_separating_vanishing_polynomial x fun σ => eq_zero_of_pairing_zero_1 h fun y => ?_,
    ?_, indicator_pairing_identity t' cm P.operator_relations_of_anticommutation (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ _, F σ p _ _⟩) (fun σ i => ex _ _ fun ρ => ?_)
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
theorem orthogonal_projection_compatibility (h : J ∈ homogeneous_system_of_integral_extension L') {e f : Fin r → complex_coordinate_condition m ℂ} {π : complex_coordinate_condition m ℂ →ₗ[ℂ] complex_coordinate_condition m ℂ} (p1 : ∀ x, π x ∈ eventually_zero_of_wronskian_eq_zero L' e f) (p2 : ∀ w ∈ eventually_zero_of_wronskian_eq_zero L' e f, π w = w)
    (projection_eq_of_bracket_eq_zero : ∀ x y, B L' (π x) (π y) = B L' x (π y)) : (∀ x y, B L' x (π y) = B L' (π x) y) ∧
      ∀ y, (∀ i, B L' (Sum.elim e f i) y = 0) ↔ π y = 0 := by
  have a : ∀ x y, B L' x (π y) = B L' (π x) y := fun x y => by rw [← projection_eq_of_bracket_eq_zero, prod_linear_combinations_eq_det_smul, projection_eq_of_bracket_eq_zero, ← prod_linear_combinations_eq_det_smul]
  refine ⟨a, fun y => ⟨fun k => eq_zero_of_pairing_zero_1 h fun z => (a y z).symm.trans (valuation_mixed_terms_le (aev_100 (V := ⊤) (W := ⊥) (fun _ _ _ _ => trivial) bracket_mem_bot_right y) (fun i =>
    ⟨⟨trivial, (prod_linear_combinations_eq_det_smul _ _).trans (neg_eq_zero.2 (k (.inl i)))⟩, trivial, (prod_linear_combinations_eq_det_smul _ _).trans (neg_eq_zero.2 (k (.inr i)))⟩) (p1 z)).2, fun k i => ?_⟩⟩
  rw [← p2 (Sum.elim e f i) (by cases i; exacts [basis_vector_mem _, coordinate_mem_generated_set _]), ← a, k, map_zero]
end finite_scale_index.LT.A
