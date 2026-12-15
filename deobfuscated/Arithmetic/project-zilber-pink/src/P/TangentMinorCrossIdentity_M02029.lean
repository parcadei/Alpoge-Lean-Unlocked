import P.IntermediateFieldOfPolynomialHypothese_M50717
import P.ExistsAlgEquivOfFixedValues_M59355
import P.ValuationSpecialization_M30325
import P.LieNormBound_M15518

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.LT.A
open Matrix finite_scale_index.L finite_scale_index.Lie Complex
open NormedSpace (exp)
variable {n m r : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket m} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : complex_coordinate_condition n ℝ}
  {J' : complex_coordinate_condition m ℝ} {U : RootCorootAxioms n}

theorem root_coordinate_mem {y : complex_coordinate_condition n ℝ} : block_mem_lie_algebra_iff y ∈ exists_uniform_bound_of_small_sq_integral U ↔ y ∈ derivation_residue_set U :=
  ⟨fun a => mem_real_span_of_rational_duals.2 fun φ => mem_cell_iff_scaled_bounds.1 a (φ ∘ₗ reLm.restrictScalars ℚ),
    fun a => mem_cell_iff_scaled_bounds.2 fun φ => mem_real_span_of_rational_duals.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩
theorem stabilizer_maps_root_space (σ : InvariantTensorStabilizer) : ∀ v ∈ exists_uniform_bound_of_small_sq_integral U, S σ v ∈ exists_uniform_bound_of_small_sq_integral U := fun _ u => Submodule.mem_comap.1 ((Submodule.span_le (p := (exists_uniform_bound_of_small_sq_integral U).comap (S σ))).2
  (by rintro _ ⟨x, a, rfl⟩; exact Submodule.mem_comap.2 (Submodule.subset_span ⟨x, a, (matrix_action_invariant σ x).symm⟩)) u)
open scoped Matrix.Norms.Operator in
theorem intertwine_exp {φ : Matrix (Fin n) (Fin m) ℝ} {M : transform_compatible m ℝ} {N : transform_compatible n ℝ} (h : φ * M = N * φ) : φ * exp M = exp N * φ := by
  have p : ∀ s : ℕ, φ * M ^ s = N ^ s * φ := fun s => by
    induction s with
    | zero => simp
    | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h, pow_succ, Matrix.mul_assoc]
  have a := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map (Matrix.addMonoidHomMulLeft φ)
    (continuous_const.matrix_mul continuous_id)
  refine a.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) N).map (Matrix.addMonoidHomMulRight φ)
    (continuous_id.matrix_mul continuous_const) using 1
  exacts [funext fun s => by simp [p], rfl]

theorem adjoint_intertwining_criterion {Φ : Matrix (Fin n) (Fin m) ℝ} (h : J ∈ homogeneous_system_of_integral_extension L) (h' : J' ∈ homogeneous_system_of_integral_extension L') (inj : Function.Injective Φ.mulVec)
    (hr : ∀ x, Φ * ad L' ℝ x = ad L ℝ (Φ *ᵥ x) * Φ) (z : ad L ℝ (J - Φ *ᵥ J') * Φ = 0) {q : ℝ} (q0 : 0 < q)
    (k : Φᵀ * scaled_mul_mem_filtration L ℝ * Φ = q • scaled_mul_mem_filtration L' ℝ) {V : Submodule ℝ (complex_coordinate_condition n ℝ)} (exists_uniform_power_eq : ∀ x, x ∈ V ↔ ∃ y, Φ *ᵥ y = x) :
    (fun y => J + Φ *ᵥ (y - J')) '' prime_quotient_substitution_relations L' J' = {x ∈ prime_quotient_substitution_relations L J | x - J ∈ V} := by
  have hb : ∀ x y, Φ *ᵥ ad L' ℝ x *ᵥ y = ad L ℝ (Φ *ᵥ x) *ᵥ Φ *ᵥ y := fun x y => by rw [mulVec_mulVec, hr, mulVec_mulVec]
  have z' : ∀ x, ad L ℝ (Φ *ᵥ x) *ᵥ (J - Φ *ᵥ J') = 0 := fun x => by rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, z, zero_mulVec, neg_zero]
  have e : Φ * ad L' ℝ J' = ad L ℝ J * Φ := by rwa [ad_sub_1, Matrix.sub_mul, sub_eq_zero, ← hr, eq_comm] at z
  have exists_unique_adic_variable_lift : Φ * affine_map_intertwines L' J' = affine_map_intertwines L J * Φ := by
    rw [affine_map_intertwines, affine_map_intertwines, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, e, Matrix.mul_assoc,
      e, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  refine Set.Subset.antisymm ?_ fun x ⟨a, b⟩ => ?_
  · rintro _ ⟨y, a, rfl⟩
    obtain ⟨b, c, rfl⟩ := (map_mem_valuation_subring_iff h').1.le a
    obtain ⟨Y, -, d, -⟩ := exists_normalized_orbit_representative h' c
    refine ⟨?_, (exists_uniform_power_eq _).2 ⟨_, (add_sub_cancel_left _ _).symm⟩⟩
    have := exp_mul_vec_of_eigenvector ((z' Y).trans (zero_smul ℝ _).symm)
    rw [Real.exp_zero, one_smul, mulVec_sub, mulVec_mulVec, ← intertwine_exp (hr Y), ← mulVec_mulVec, ← d] at this
    convert exp_ad_mem (Φ *ᵥ Y) (mem_connectedComponentIn h : J ∈ prime_quotient_substitution_relations L J) using 1
    beta_reduce
    rw [mulVec_sub, eq_add_of_sub_eq this]; abel
  · obtain ⟨c, d, rfl⟩ := (map_mem_valuation_subring_iff h).1.le a
    obtain ⟨c, rfl⟩ := (exists_uniform_power_eq c).1 ((normalized_sub_mem_iff (D := ⟨n, L, J, h⟩) h d (fun u s v t => by
      obtain ⟨u, rfl⟩ := (exists_uniform_power_eq u).1 s
      obtain ⟨v, rfl⟩ := (exists_uniform_power_eq v).1 t
      exact (exists_uniform_power_eq _).2 ⟨_, hb u v⟩) fun u s => by
      obtain ⟨u, rfl⟩ := (exists_uniform_power_eq u).1 s
      exact (exists_uniform_power_eq _).2 ⟨ad L' ℝ J' *ᵥ u, by rw [mulVec_mulVec, e, mulVec_mulVec]⟩).1 b)
    obtain ⟨w, hw⟩ := (exists_uniform_power_eq _).1 b
    have m : c ∈ block_diagonal_adjoint L' J' := ⟨inj (by rw [mulVec_mulVec, exists_unique_adic_variable_lift, ← mulVec_mulVec, d.1, mulVec_neg]), by
      have := (d.2.conjTranspose_mul_mul_same inj).smul (inv_pos.2 q0)
      rwa [conjTranspose_eq_transpose_of_trivial, finite_scale_index.L.finite_type_of_open_fiber_point, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.sub_mul, ← hr, Matrix.one_mul,
        show Φ - Φ * ad L' ℝ c = Φ * (1 - ad L' ℝ c) by rw [Matrix.mul_sub, Matrix.mul_one], ← Matrix.mul_assoc _ Φ, Matrix.neg_mul,
        Matrix.mul_assoc _ _ Φ, ← exists_unique_adic_variable_lift, ← Matrix.mul_assoc, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k, smul_mul_assoc,
        ← smul_neg, smul_mul_assoc, inv_smul_smul₀ q0.ne'] at this⟩
    refine ⟨J' + w, (map_mem_valuation_subring_iff h').1.ge ⟨c, m, ((cayley_transform_eq_iff m).2 (inj ?_)).symm⟩, by simp [hw]⟩
    have s := (cayley_transform_eq_iff (z := J) d).1 rfl
    have t := z' c
    simp only [sub_mulVec, add_mulVec, one_mulVec, mulVec_add, mulVec_sub, hb, hw] at s t ⊢
    linear_combination (norm := module) s + (2 : ℝ) • t

theorem semilinear_pairing_eq (σ : InvariantTensorStabilizer) (x y : complex_coordinate_condition n ℂ) : S σ x ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ S σ y = σ (x ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ y) :=
  show (σ ∘ x) ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ (σ ∘ y) = _ by simp [scaled_mul_mem_filtration, mulVec, dotProduct]
theorem block_pairing_formula (x y : complex_coordinate_condition n ℝ) : ((x ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ y : ℝ) : ℂ) = block_mem_lie_algebra_iff x ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ block_mem_lie_algebra_iff y := by simp [block_mem_lie_algebra_iff, scaled_mul_mem_filtration, mulVec, dotProduct]
theorem tangent_minor_cross_identity (P : ComplexVectorPairData L' J' E A ⊤) {φ : Matrix (Fin n) (Fin m) ℤ} (inj : Function.Injective (not_mem_of_residue_relations φ).mulVec)
    (hm : ∀ x y, not_mem_of_residue_relations φ *ᵥ B L' x y = B L (not_mem_of_residue_relations φ *ᵥ x) (not_mem_of_residue_relations φ *ᵥ y)) : ∃ q : ℚ, 0 < q ∧ (graph_coordinates φ)ᵀ * scaled_mul_mem_filtration L ℝ * graph_coordinates φ = q • scaled_mul_mem_filtration L' ℝ := by
  have t := exi_200 P
  let o : Fin r := ⟨0, P.operator_relations_of_anticommutation.2⟩
  have hf : B L' (B L' (P.e o) (P.f o)) (P.f o) = -(2 : ℂ) • P.f o := by rw [t.weighted_product_bound, t.two]; simp
  obtain ⟨N', a⟩ := exists_nat_add_four_eq_quadratic_value rfl (t.adjoint_intertwining o) hf (t.e0 o)
  obtain ⟨N, b⟩ := exists_nat_add_four_eq_quadratic_value (hm (P.e o) (P.f o)).symm (by rw [← hm, t.adjoint_intertwining, mulVec_smul]) (by rw [← hm, hf, mulVec_smul])
    fun z => t.e0 o (inj (z.trans (mulVec_zero _).symm))
  obtain ⟨q, q0, hq⟩ : ∃ q : ℚ, 0 < q ∧ (q : ℂ) * (N' + 4 : ℕ) = (N + 4 : ℕ) := ⟨(N + 4 : ℕ) / (N' + 4 : ℕ), by positivity, by
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))]⟩
  obtain ⟨β, hβ⟩ : ∃ β : complex_coordinate_condition m ℂ →ₗ[ℂ] complex_coordinate_condition m ℂ →ₗ[ℂ] ℂ, ∀ x y,
      β x y = (not_mem_of_residue_relations φ *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ not_mem_of_residue_relations φ *ᵥ y - q * x ⬝ᵥ scaled_mul_mem_filtration L' ℂ *ᵥ y :=
    ⟨toBilin' ((not_mem_of_residue_relations φ)ᵀ * scaled_mul_mem_filtration L ℂ * not_mem_of_residue_relations φ - (q : ℂ) • scaled_mul_mem_filtration L' ℂ), fun x y => by
      rw [toBilin'_apply', sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec x, vecMul_transpose, smul_eq_mul]⟩
  have := proportional_of_torsion (β := β) (fun x u v => by rw [hβ, hβ, hm, hm, bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, ad_skew_adjoint, ad_skew_adjoint]; ring) P
    (fun x y => by rw [hβ, hβ, scaled_pairing_comm, scaled_pairing_comm x]) (fun σ x z => LinearMap.ext fun y => by
      rw [← action_symm_cancel σ y, hβ, ← scalar_action_mul_vec, ← scalar_action_mul_vec, semilinear_pairing_eq, semilinear_pairing_eq, ← map_ratCast σ q, ← map_mul, ← map_sub, ← hβ, z]; simp) (o := o)
    (by rw [hβ, a, b, hq, sub_self])
  refine ⟨q, q0, finite_scale_index.L.exists_endomorphism_of_transcendence_basis fun u v => ofReal_injective ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, smul_mulVec, dotProduct_smul, Rat.smul_def, ofReal_mul,
    block_pairing_formula, block_pairing_formula, block_coordinates_mul_vec, block_coordinates_mul_vec, ofReal_ratCast, ← sub_eq_zero, ← hβ, this, LinearMap.zero_apply]

theorem exists_compatible_coordinate_change (s : Lie.Sub L (exists_uniform_bound_of_small_sq_integral U)) : ∃ (m : ℕ) (L' : IntegralLieBracket m) (φ : Matrix (Fin n) (Fin m) ℤ) (ψ : complex_coordinate_condition n ℂ →ₗ[ℂ] complex_coordinate_condition m ℂ),
    (∀ x y, not_mem_of_residue_relations φ *ᵥ B L' x y = B L (not_mem_of_residue_relations φ *ᵥ x) (not_mem_of_residue_relations φ *ᵥ y)) ∧ (∀ x, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧ (∀ x, not_mem_of_residue_relations φ *ᵥ x ∈ exists_uniform_bound_of_small_sq_integral U) ∧
      (∀ x, ψ (not_mem_of_residue_relations φ *ᵥ x) = x) ∧ (∀ v ∈ exists_uniform_bound_of_small_sq_integral U, not_mem_of_residue_relations φ *ᵥ ψ v = v) ∧ (∀ σ v, S σ (ψ v) = ψ (S σ v)) ∧ ∀ v, GeneratedFunctionAlgebra E v → GeneratedFunctionAlgebra E (ψ v) := by
  let ι : complex_coordinate_condition n ℤ →ₗ[ℤ] complex_coordinate_condition n ℂ := ((Int.castAddHom ℂ).compLeft (Fin n)).toIntLinearMap
  have pairing_condition_of_abs_det_le : ∀ x : complex_coordinate_condition n ℤ, local_parameter x ∈ exists_uniform_bound_of_small_sq_integral U ↔ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x ∈ U := fun x => by
    rw [← mem_residue_set_iff, ← root_coordinate_mem, show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x)) = local_parameter x from funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, local_parameter]]
  obtain ⟨m, L', Θ, a, b, c⟩ := exists_kernel_vector_or_bounded_multiplier (L' := L) (Λ := (((exists_uniform_bound_of_small_sq_integral U).restrictScalars ℤ).comap ι).map ι)
    ((IsNoetherian.noetherian _).map _) (by
      rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
      exact ⟨_, show local_parameter (ad L ℤ x *ᵥ y) ∈ exists_uniform_bound_of_small_sq_integral U by rw [local_parameter_ad_mul_vec]; exact s _ u _ v, local_parameter_ad_mul_vec x y⟩)
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (local_parameter_one_1 j)⟩
  obtain ⟨φ, hφ⟩ := exists_invertible_matrix_of_embeddings (Θ := 1) Θ.mulVecLin fun j => (d j).imp fun x u => (one_mulVec _).trans u.2
  obtain rfl : not_mem_of_residue_relations φ = Θ := ext_iff_mulVec.2 fun v => (one_mulVec _).symm.trans (hφ v)
  have sum_imaginary_smul_eq : Function.Injective (local_parameter (n := n)) := fun _ _ e => funext fun i => Int.cast_injective (congrFun e i)
  have la : ∀ x, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x ∈ U ↔ ∃ y, x = φ *ᵥ y := fun x => ⟨fun u => ((b _).1 ⟨x, (pairing_condition_of_abs_det_le x).2 u, rfl⟩).imp fun y e =>
    sum_imaginary_smul_eq (e.symm.trans (local_parameter_mul φ y).symm), fun ⟨y, e⟩ => by
      obtain ⟨z, u, v⟩ := (b _).2 ⟨y, rfl⟩
      exact (pairing_condition_of_abs_det_le x).1 (by rw [e, local_parameter_mul, ← v]; exact u)⟩
  obtain ⟨ψ, hψ⟩ := (φ.map (Int.cast : ℤ → ℚ)).mulVecLin.exists_leftInverse_of_injective (eq_bot_iff.2 fun x (u : _ *ᵥ x = 0) => by
    obtain ⟨e, y, e0, mixed_anticommutator_eq_scaled_delta, y2⟩ := den x
    obtain rfl : y = 0 := a (show not_mem_of_residue_relations φ *ᵥ local_parameter y = not_mem_of_residue_relations φ *ᵥ local_parameter 0 by
      rw [y2, mulVec_smul, ← matrix_lift_mul_2, u, ← local_parameter_mul, mulVec_zero]; exact funext fun i => by simp [intermediate_field_of_polynomial_hypotheses, local_parameter])
    exact funext fun i => by simpa [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, e0] using congrFun mixed_anticommutator_eq_scaled_delta i)
  have k : ∀ x, (LinearMap.toMatrix' ψ).map (Rat.castHom ℂ) *ᵥ not_mem_of_residue_relations φ *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, show not_mem_of_residue_relations φ = (φ.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℂ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm,
      ← Matrix.map_mul, ← LinearMap.toMatrix'_toLin' (φ.map _), ← LinearMap.toMatrix'_comp, toLin'_apply', hψ]
    simp
  refine ⟨m, L', φ, mulVecLin _, c, la, fun x => ?_, k, fun v u => ?_, fun σ v => (apply_mul_vec σ v _).trans
    (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast σ _)), fun v u i => show ∑ j, ((_ : ℚ) : ℂ) * v j ∈ E from
      sum_mem fun j _ => mul_mem (SubfieldClass.ratCast_mem E _) (u j)⟩
  · exact mul_vec_mem_of_columns_mem (fun j => (d j).elim fun _ u => Set.mem_of_eq_of_mem u.2.symm u.1) x
  · obtain ⟨x, rfl⟩ := (Submodule.span_le (p := LinearMap.range (not_mem_of_residue_relations φ).mulVecLin)).2 (Set.image_subset_iff.2 fun x u => by
      obtain ⟨e, y, e0, mixed_anticommutator_eq_scaled_delta, y2⟩ := den x
      obtain ⟨z, rfl⟩ := (la y).1 (mixed_anticommutator_eq_scaled_delta ▸ U.smul_mem _ u)
      exact (Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 e0)).1 ⟨local_parameter z, (local_parameter_mul φ z).symm.trans y2⟩) u
    exact congrArg _ (k x)

theorem exists_coordinates_of_subspace (h : J ∈ homogeneous_system_of_integral_extension L) (P : ComplexVectorPairData L J E A U) : ∃ (m : ℕ) (L' : IntegralLieBracket m) (φ : Matrix (Fin n) (Fin m) ℤ), ∃ J' ∈ homogeneous_system_of_integral_extension L',
    (TaggedMatrixPreservation L L' φ ∧ ad L ℝ (J - graph_coordinates φ *ᵥ J') * graph_coordinates φ = 0 ∧ (∀ x, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧
      (fun y => J + graph_coordinates φ *ᵥ (y - J')) '' prime_quotient_substitution_relations L' J' = {x ∈ prime_quotient_substitution_relations L J | x - J ∈ derivation_residue_set U} ∧
      (∃ q : ℚ, 0 < q ∧ (graph_coordinates φ)ᵀ * scaled_mul_mem_filtration L ℝ * graph_coordinates φ = q • scaled_mul_mem_filtration L' ℝ) ∧ ∃ P' : ComplexVectorPairData L' J' E A ⊤, P'.μ = P.μ ∧ (P.Full_1 → P'.Full_1)) ∧
    Function.Injective (not_mem_of_residue_relations φ).mulVec ∧ (∀ x y, not_mem_of_residue_relations φ *ᵥ B L' x y = B L (not_mem_of_residue_relations φ *ᵥ x) (not_mem_of_residue_relations φ *ᵥ y)) ∧
      (∀ y, not_mem_of_residue_relations φ *ᵥ B L' (block_mem_lie_algebra_iff J') y = B L (block_mem_lie_algebra_iff J) (not_mem_of_residue_relations φ *ᵥ y)) ∧ ∀ v, v ∈ exists_uniform_bound_of_small_sq_integral U ↔ ∃ x, not_mem_of_residue_relations φ *ᵥ x = v := by
  have t := exi_200 P
  have s : Lie.Sub L (exists_uniform_bound_of_small_sq_integral U) := P.gen.1.1
  have mul_idempotent_both := fun σ i => stabilizer_maps_root_space σ _ (wronskian_index_le_integral_bound P (basis_vector_mem i))
  have matrix_coordinate_polynomial_of_nondegenerate := fun i => wronskian_index_le_integral_bound P (coordinate_mem_generated_set i)
  have off_diagonal_entry_eq_zero : ∀ w ∈ exists_uniform_bound_of_small_sq_integral U, B L (block_mem_lie_algebra_iff J) w ∈ exists_uniform_bound_of_small_sq_integral U := fun w a => (gen P (aev_100 s s (block_mem_lie_algebra_iff J)) (fun σ i => ⟨mul_idempotent_both σ i,
    Submodule.mem_comap.2 (by rw [con_105]; exact Submodule.smul_mem _ _ (mul_idempotent_both σ i))⟩) a).2
  have exists_common_valuation_denominator : ∀ w ∈ exists_uniform_bound_of_small_sq_integral U, (∀ x ∈ exists_uniform_bound_of_small_sq_integral U, B L w x = 0) → w = 0 := fun w a b => faithful_killing_representation h (stabilizer_maps_root_space exists_alg_equiv_of_fixed_values) off_diagonal_entry_eq_zero w a fun x c => by
    have k : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, ∀ y, toBilin' (scaled_mul_mem_filtration L ℂ) w (B L x y) = 0 := fun x c y => by
      rw [toBilin'_apply', bracket_eq_ad_mul_vec_1, ← neg_eq_zero, ← ad_skew_adjoint, ← bracket_eq_ad_mul_vec_1, prod_linear_combinations_eq_det_smul, b x c, neg_zero, zero_dotProduct]
    refine (toBilin'_apply' _ _ _).symm.trans (gen P (W := exists_uniform_bound_of_small_sq_integral U ⊓ LinearMap.ker (toBilin' (scaled_mul_mem_filtration L ℂ) w))
      (fun u d v e => ⟨s u d.1 v e.1, k u d.1 v⟩) (fun σ i => ⟨mul_idempotent_both σ i, ?_⟩) c).2
    have := k _ (stabilizer_maps_root_space σ _ (wronskian_index_le_integral_bound P (bracket_mem (basis_vector_mem i) (coordinate_mem_generated_set i)))) (S σ (P.e i))
    rw [← action_map_binary_operation, t.adjoint_intertwining, map_smul_semilinear, map_smul, map_ofNat] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := exists_approx_of_decomposition_invariant h (stabilizer_maps_root_space exists_alg_equiv_of_fixed_values) off_diagonal_entry_eq_zero s off_diagonal_entry_eq_zero
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at mem_subfield_of_algebraic_sequence
  obtain ⟨m, L', φ, ψ, hm, la, mU, psi_middle_block, psi_right_coordinate, valuation_append_apply, h_arg_12051⟩ := exists_compatible_coordinate_change (E := E) s
  have inj : Function.Injective (not_mem_of_residue_relations φ).mulVec := Function.LeftInverse.injective psi_middle_block
  obtain ⟨J', blo_104⟩ := logarithmic_size_estimate ((valuation_append_apply exists_alg_equiv_of_fixed_values u).trans (congrArg ψ (sub_eq_zero.1 (exists_common_valuation_denominator _ (sub_mem (stabilizer_maps_root_space exists_alg_equiv_of_fixed_values u u1) u1) fun x a => by
    rw [map_sub, LinearMap.sub_apply, ← mem_subfield_of_algebraic_sequence x a, ← subspace_image_involution x, ← action_map_binary_operation, ← mem_subfield_of_algebraic_sequence _ (stabilizer_maps_root_space exists_alg_equiv_of_fixed_values x a), action_map_binary_operation, scalar_action_fixes_real, sub_self]))))
  have hj : ∀ y, not_mem_of_residue_relations φ *ᵥ B L' (block_mem_lie_algebra_iff J') y = B L (block_mem_lie_algebra_iff J) (not_mem_of_residue_relations φ *ᵥ y) := fun y => by rw [hm, blo_104, psi_right_coordinate u u1, mem_subfield_of_algebraic_sequence _ (mU y)]
  have h' : J' ∈ homogeneous_system_of_integral_extension L' := intertwine_lie_action {()} (Θ := fun _ => not_mem_of_residue_relations φ) h (fun _ _ _ => star_intCast _) (fun _ => hm) (fun _ => hj)
    (fun x a => inj ((a _ (Finset.mem_singleton_self _)).trans (mulVec_zero _).symm)) fun x a => inj ((exists_common_valuation_denominator _ (mU x) fun v b => by
      rw [← psi_right_coordinate v b, ← hm, a, mulVec_zero]).trans (mulVec_zero _).symm)
  have be : ∀ σ i, not_mem_of_residue_relations φ *ᵥ S σ (ψ (P.e i)) = S σ (P.e i) := fun σ i => by rw [valuation_append_apply, psi_right_coordinate _ (mul_idempotent_both σ i)]
  have evr_100 : ∀ i, not_mem_of_residue_relations φ *ᵥ ψ (P.e i) = P.e i := be (.refl ℂ)
  have blm_100 := fun i => psi_right_coordinate _ (matrix_coordinate_polynomial_of_nondegenerate i)
  have i0 : ∀ x, not_mem_of_residue_relations φ *ᵥ x = 0 → x = 0 := fun x a => inj (a.trans (mulVec_zero _).symm)
  have cont_diff_at_smul_fderiv_apply : ∀ W : Submodule ℂ (complex_coordinate_condition m ℂ), Lie.Sub L' W → Lie.Sub L (W.map (not_mem_of_residue_relations φ).mulVecLin) := by
    rintro W w _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, w x a y b, hm x y⟩
  have bilinear_operation_bound : ∀ (W : Submodule ℂ (complex_coordinate_condition m ℂ)) x, not_mem_of_residue_relations φ *ᵥ x ∈ W.map (not_mem_of_residue_relations φ).mulVecLin → x ∈ W := fun W x ⟨y, a, b⟩ => inj b ▸ a
  have sum_vanishes_iff_on_uniqueness_sets : ∀ x, x ∈ exists_uniform_bound_of_small_sq_integral (⊤ : RootCorootAxioms m) := fun x => mem_cell_iff_scaled_bounds.2 fun _ => trivial
  let P' : ComplexVectorPairData L' J' E A ⊤ := ⟨ψ ∘ P.e, ψ ∘ P.f, P.c, P.μ, P.operator_relations_of_anticommutation, fun i => ⟨fun z => t.e0 i ((evr_100 i).symm.trans
      ((congrArg _ z).trans (mulVec_zero _))), fun k => ⟨h_arg_12051 _ (t.mul_idempotent_both i) k, h_arg_12051 _ (t.matrix_coordinate_polynomial_of_nondegenerate i) k⟩,
      (valuation_append_apply exists_alg_equiv_of_fixed_values _).trans ((congrArg ψ (t.matrix_transform_bound_mono_1 i)).trans (map_smul _ _ _))⟩, fun i j => ⟨(inj (show _ *ᵥ B L' (B L' (ψ _) (ψ _)) (ψ _) = _ *ᵥ _ • ψ _ by
        rw [hm, hm, mulVec_smul, evr_100, evr_100, blm_100, t.he])).trans (Int.cast_smul_eq_zsmul ℂ _ _),
      fun d => i0 (B L' (ψ _) (ψ _)) (by rw [hm, evr_100, blm_100, t.lie_generators_eq_smul i j d])⟩,
    fun σ i => inj (show _ *ᵥ B L' _ (S σ (ψ _)) = _ *ᵥ _ • S σ (ψ _) by rw [hj, mulVec_smul, be, con_105]),
    fun σ i j => i0 (B L' (S σ (B L' (ψ _) (ψ _))) (B L' (ψ _) (ψ _))) (by
      rw [hm, ← scalar_action_mul_vec, hm, hm, evr_100, evr_100, blm_100, blm_100]; exact P.tor σ i j), ⟨⟨fun _ _ _ _ => sum_vanishes_iff_on_uniqueness_sets _, fun _ _ => sum_vanishes_iff_on_uniqueness_sets _⟩,
    fun W w x _ => bilinear_operation_bound W x (gen P (cont_diff_at_smul_fderiv_apply W w.1) (fun σ i => ⟨_, w.2 σ i, be σ i⟩) (mU x))⟩,
    fun W tez_100 twm_100 σ i j => bilinear_operation_bound W (B L' (S σ (ψ _)) (ψ _)) (by
      rw [hm, be, evr_100]; exact P.eval_eq_zero_of_mapped_theta_vanishing _ (cont_diff_at_smul_fderiv_apply W tez_100) (fun i => ⟨⟨_, (twm_100 i).1, evr_100 i⟩, _, (twm_100 i).2, blm_100 i⟩) σ i j)⟩
  obtain ⟨q, q0, hq⟩ := tangent_minor_cross_identity P' inj hm
  have sum_imaginary_smul_eq : ∀ k, Function.Injective (local_parameter (n := k)) := fun _ _ _ e => funext fun i => Int.cast_injective (congrFun e i)
  have z : ad L ℝ (J - graph_coordinates φ *ᵥ J') * graph_coordinates φ = 0 := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, ad_sub_1, sub_mulVec, zero_mulVec, sub_eq_zero]
    exact block_map_injective (by simp only [coordinates_ad_mul_vec, block_coordinates_mul_vec, ← hm, hj])
  refine ⟨m, L', φ, J', h', ?_, inj, hm, hj, fun v => ⟨fun a => ⟨_, psi_right_coordinate v a⟩, fun ⟨x, a⟩ => by rw [← a]; exact mU x⟩⟩
  exact ⟨⟨(LinearMap.finrank_range_of_inj (f := φ.mulVecLin) fun x y e => sum_imaginary_smul_eq _ (inj ((local_parameter_mul φ x).symm.trans
    ((congrArg local_parameter e).trans (local_parameter_mul φ y))))).trans (Module.finrank_fin_fun ℤ), fun x => ext_iff_mulVec.2 fun y => sum_imaginary_smul_eq _ (by
      simp only [← mulVec_mulVec, local_parameter_ad_mul_vec, local_parameter_mul φ, hm])⟩, z, la, adjoint_intertwining_criterion h h' (fun x y e => block_map_injective (inj ((block_coordinates_mul_vec φ x).symm.trans
    ((congrArg block_mem_lie_algebra_iff e).trans (block_coordinates_mul_vec φ y))))) (fun x => ext_iff_mulVec.2 fun y => block_map_injective (by simp only [← mulVec_mulVec, coordinates_ad_mul_vec, block_coordinates_mul_vec, hm]))
    z (Rat.cast_pos.2 q0) (hq.trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm) fun x => ⟨fun a => (logarithmic_size_estimate ((valuation_append_apply exists_alg_equiv_of_fixed_values _).trans
      (congrArg ψ (scalar_action_fixes_real x)))).imp fun y e => block_map_injective (by rw [block_coordinates_mul_vec, e, psi_right_coordinate _ (root_coordinate_mem.2 a)]), fun ⟨y, e⟩ => root_coordinate_mem.1 (by rw [← e, block_coordinates_mul_vec]; exact mU _)⟩,
    ⟨q, q0, hq⟩, P', rfl, fun F σ => (F σ).imp_right fun a i j => ⟨i0 (B L' (S σ (ψ _)) (ψ _)) (by rw [hm, be, evr_100]; exact (a i j).1),
      i0 (B L' (S σ (ψ _)) (ψ _)) (by rw [hm, be, blm_100]; exact (a i j).2)⟩⟩
theorem exists_injective_intertwiner : intermediate_field_matrix_condition_3 := fun _ _ _ h _ _ _ _ P _ =>
  let ⟨m, L', φ, J', a, b, _⟩ := exists_coordinates_of_subspace h P
  ⟨m, L', φ, J', a, b⟩

end finite_scale_index.LT.A
