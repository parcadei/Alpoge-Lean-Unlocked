import P.ValuationEvalDegreeBound_M84566

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.S
open Matrix finite_scale_index finite_scale_index.L Set
open NormedSpace (exp)
variable {n m : ℕ} {D : ApproximateRootTranslations n} {L' : IntegralLieBracket m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ}
  {R : Type} [Field R] [CharZero R]

structure SplitLieQuotient (D : ApproximateRootTranslations n) (L' : IntegralLieBracket m) (α : Matrix (Fin m) (Fin n) ℚ) (β : Matrix (Fin n) (Fin m) ℚ) : Prop where
  inv : α * β = 1
  exi_122 : local_matrix_subgroup D ℚ * β = β
  ker : ∀ x, α *ᵥ x = 0 ↔ local_matrix_subgroup D ℚ * ad D.L ℚ x = 0
  hom : ∀ x, α * ad D.L ℚ x = ad L' ℚ (α *ᵥ x) * α
theorem exists_polynomial_circuit_coefficients {M : Matrix (Fin m) (Fin n) R} (h : ∀ x, local_matrix_subgroup D R * ad D.L R x = 0 → M *ᵥ x = 0) : M * local_matrix_subgroup D R = M := matrix_ext_of_eval_eq fun v => by
  rw [← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub]
  exact h _ (by rw [local_matrix_intertwines_ad, mulVec_sub, (zero_grade_matrix_actions (local_matrix_mul_vec_mem v)).1, sub_self, ad_zero_2, zero_mul])
theorem exists_spanning_families_of_power_bound (D : ApproximateRootTranslations n) : ∃ (m : ℕ) (L' : IntegralLieBracket m), ∃ α β, SplitLieQuotient D L' α β := by
  obtain ⟨m, L', α, β, a, b, c⟩ := valuation_eval_degree_bound (L := D.L) (LinearMap.ker (LinearMap.mulLeft ℚ (local_matrix_subgroup D ℚ) ∘ₗ matrix_to_derivation_polynomial D.L ℚ)) fun x y h => by
    change local_matrix_subgroup D ℚ * ad D.L ℚ _ = 0 at *
    rw [ad_mul_vec_eq_commutator, mul_sub, ← mul_assoc, ← mul_assoc, h, ← projector_mul_ad_mul, mul_assoc _ _ (ad _ _ y), h]; simp
  exact ⟨m, L', α, local_matrix_subgroup D ℚ * β, by rw [← Matrix.mul_assoc, exists_polynomial_circuit_coefficients fun x => (b x).2, a], by rw [← Matrix.mul_assoc, twisted_sum_commutes_on_vector], b, c⟩
namespace SplitLieQuotient
variable (A : SplitLieQuotient D L' α β) {x y : complex_coordinate_condition n R}
include A
theorem inverse_matrix_action_cancel_1 (u : complex_coordinate_condition m R) : minpoly_eq_of_monic_irreducible R α *ᵥ minpoly_eq_of_monic_irreducible R β *ᵥ u = u := by rw [mulVec_mulVec, ← map_rational_matrix_mul_1, A.inv, matrix_invariant_one, one_mulVec]
theorem image_mem_zero_grade (u : complex_coordinate_condition m R) : minpoly_eq_of_monic_irreducible R β *ᵥ u ∈ G D R 0 := by rw [← A.exi_122, map_rational_matrix_mul_1, local_matrix_base_change, ← mulVec_mulVec]; exact local_matrix_mul_vec_mem _
theorem factor_of_mul_period_eq_zero : minpoly_eq_of_monic_irreducible R α *ᵥ x = 0 ↔ local_matrix_subgroup D R * ad D.L R x = 0 :=
  ⟨fun h => eq_of_rat_linear_forms fun φ => by
    rw [← local_matrix_base_change, map_mul_rational, linear_map_ad_mul_vec, (A.ker _).1 (by rw [← map_sum_mul_of_mem_subfield, h]; exact funext fun _ => φ.map_zero), Matrix.map_zero _ φ.map_zero],
  fun h => eq_zero_of_dual_vanishes fun φ => by rw [map_sum_mul_of_mem_subfield, A.ker, ← linear_map_ad_mul_vec, ← map_mul_rational, local_matrix_base_change, h, Matrix.map_zero _ φ.map_zero]⟩
theorem weighted_homogenization (x : complex_coordinate_condition n R) : minpoly_eq_of_monic_irreducible R α * ad D.L R x = ad L' R (minpoly_eq_of_monic_irreducible R α *ᵥ x) * minpoly_eq_of_monic_irreducible R α :=
  eq_of_rat_linear_forms fun φ => by rw [map_mul_rational, map_mul_algebra_map_matrix, linear_map_ad_mul_vec, linear_map_ad_mul_vec, map_sum_mul_of_mem_subfield, A.hom]
theorem fixed_vector_theta_identity (x y : complex_coordinate_condition n R) : minpoly_eq_of_monic_irreducible R α *ᵥ ad D.L R x *ᵥ y = ad L' R (minpoly_eq_of_monic_irreducible R α *ᵥ x) *ᵥ minpoly_eq_of_monic_irreducible R α *ᵥ y := by
  rw [mulVec_mulVec, A.weighted_homogenization, ← mulVec_mulVec]
theorem mul_local_matrix_subgroup_eq_self : minpoly_eq_of_monic_irreducible R α * local_matrix_subgroup D R = minpoly_eq_of_monic_irreducible R α := exists_polynomial_circuit_coefficients fun _ => A.factor_of_mul_period_eq_zero.2
theorem localize_at_element : minpoly_eq_of_monic_irreducible R α *ᵥ derivation_valuation_bound_mono R D.w = 0 := A.factor_of_mul_period_eq_zero.2 (matrix_ext_of_eval_eq fun v => by
  rw [local_matrix_intertwines_ad, (zero_grade_matrix_actions wei_121).1, ← mulVec_mulVec, ← W, mem_weight_space_iff.1 (local_matrix_mul_vec_mem v)]; simp)
theorem exists_finite_level_transforms (hx : x ∈ G D R 0) : minpoly_eq_of_monic_irreducible R α *ᵥ x = 0 ↔ ∀ y ∈ G D R 0, ad D.L R x *ᵥ y = 0 := by
  rw [A.factor_of_mul_period_eq_zero, local_matrix_intertwines_ad, (zero_grade_matrix_actions hx).1]
  exact ⟨fun h y m => by rw [← (zero_grade_matrix_actions m).1, mulVec_mulVec, h, zero_mulVec], fun h => matrix_ext_of_eval_eq fun v => by
    rw [← mulVec_mulVec, h _ (local_matrix_mul_vec_mem v), zero_mulVec]⟩
theorem transformed_pairing_eq_trace_product (x y : complex_coordinate_condition n R) :
    (minpoly_eq_of_monic_irreducible R α *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration L' R *ᵥ minpoly_eq_of_monic_irreducible R α *ᵥ y = (local_matrix_subgroup D R * ad D.L R x * (local_matrix_subgroup D R * ad D.L R y)).trace := by
  have q : local_matrix_subgroup D R * ad D.L R y * minpoly_eq_of_monic_irreducible R β * minpoly_eq_of_monic_irreducible R α = local_matrix_subgroup D R * ad D.L R y := matrix_ext_of_eval_eq fun v => by
    have := congrArg (· *ᵥ y) (A.factor_of_mul_period_eq_zero.1 (show minpoly_eq_of_monic_irreducible R α *ᵥ (v - minpoly_eq_of_monic_irreducible R β *ᵥ minpoly_eq_of_monic_irreducible R α *ᵥ v) = 0 by rw [mulVec_sub, A.inverse_matrix_action_cancel_1, sub_self]))
    simp only [← mulVec_mulVec, zero_mulVec] at this ⊢
    rw [ad_mul_vec_eq_neg_swap, mulVec_neg, neg_eq_zero, mulVec_sub, mulVec_sub, sub_eq_zero] at this
    exact this.symm
  rw [dot_killing_mul_vec_eq_trace_2, ← q, ← Matrix.mul_assoc, trace_mul_comm _ (minpoly_eq_of_monic_irreducible R α)]
  refine congrArg _ (matrix_ext_of_eval_eq fun u => ?_)
  simp only [← Matrix.mul_assoc, A.mul_local_matrix_subgroup_eq_self]
  simp only [← mulVec_mulVec, A.fixed_vector_theta_identity]
  rw [mulVec_mulVec _ (minpoly_eq_of_monic_irreducible R α), A.mul_local_matrix_subgroup_eq_self, A.fixed_vector_theta_identity, A.inverse_matrix_action_cancel_1]
end SplitLieQuotient

theorem weight_intertwiner_invariant {L : IntegralLieBracket n} {δ : transform_compatible n R} (d : ∀ y z, δ *ᵥ ad L R y *ᵥ z = ad L R (δ *ᵥ y) *ᵥ z + ad L R y *ᵥ δ *ᵥ z) {x u : complex_coordinate_condition n R}
    (hx : (δ ^ 3) *ᵥ x = -(δ *ᵥ x)) (hu : (δ ^ 3) *ᵥ u = -(δ *ᵥ u))
    (h : (δ ^ 3) *ᵥ ad L R x *ᵥ δ *ᵥ u = -(δ *ᵥ ad L R x *ᵥ δ *ᵥ u)) :
    (1 + (2 : R) • δ ^ 2) *ᵥ ad L R ((1 + (2 : R) • δ ^ 2) *ᵥ x) *ᵥ u = ad L R x *ᵥ (1 + (2 : R) • δ ^ 2) *ᵥ u := by
  simp only [pow_three, ← mulVec_mulVec] at hx hu
  simp only [pow_three, pow_two, ← mulVec_mulVec, d, mulVec_add, add_mulVec, one_mulVec, smul_mulVec, mulVec_smul, ad_add_3, ad_smul_of_comm_ring,
    hx, hu, mulVec_neg, ad_neg_2, neg_mulVec] at h ⊢
  linear_combination (norm := module) (4 / 3 : R) • h
theorem trace_ad_mul_ad_eq_dot_product {L : IntegralLieBracket n} (y : complex_coordinate_condition n R) : (scaled_mul_mem_filtration L R * affine_map_intertwines L y)ᵀ = scaled_mul_mem_filtration L R * affine_map_intertwines L y := by
  have := transpose_ad_mul_eq_neg_mul_ad (L := L) y
  simp only [affine_map_intertwines, transpose_mul, transpose_add, transpose_one, two_smul, pow_two, scaled_mul_mem_filtration_transpose]
  linear_combination (norm := noncomm_ring) 2 * ((ad L R y)ᵀ * this - this * ad L R y)
variable {J J' J₀ d : complex_coordinate_condition n ℝ}
theorem trace_ad_product_neg (h : PrincipalPartBasis D J) {x : complex_coordinate_condition n ℝ} (hx : x ∈ G D ℝ 0) (z : local_matrix_subgroup D ℝ * ad D.L ℝ x ≠ 0) :
    (local_matrix_subgroup D ℝ * ad D.L ℝ x * (local_matrix_subgroup D ℝ * ad D.L ℝ (affine_map_intertwines D.L J *ᵥ x))).trace < 0 := by
  obtain ⟨H, e⟩ : ∃ H : transform_compatible n ℝ, ∀ v, H *ᵥ v = local_matrix_subgroup D ℝ *ᵥ v - exists_ring_maps_with_nilpotent_images D ℝ (local_matrix_subgroup D ℝ *ᵥ v) • derivation_valuation_bound_mono ℝ D.w :=
    ⟨(1 - vecMulVec (derivation_valuation_bound_mono ℝ D.w) _) * local_matrix_subgroup D ℝ, fun v => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, exists_ring_maps_with_nilpotent_images, dotProduct_comm]⟩
  have h0 : ∀ v, H *ᵥ v ∈ G D ℝ 0 := fun v => e v ▸ sub_mem (local_matrix_mul_vec_mem v) ((G D ℝ 0).smul_mem _ wei_121)
  have h1 : ∀ y ∈ G D ℝ 0, local_matrix_subgroup D ℝ * ad D.L ℝ y = ad D.L ℝ y * H ∧ H * (ad D.L ℝ y * H) = ad D.L ℝ y * H := fun y m =>
    ⟨matrix_ext_of_eval_eq fun v => by rw [local_matrix_intertwines_ad, (zero_grade_matrix_actions m).1, ← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_sub, mulVec_smul, adjoint_weight_vector m]; simp,
      matrix_ext_of_eval_eq fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, e, (zero_grade_matrix_actions (ad_mem_add_grade m (h0 v))).1, functional_vanishes_on_bracket, zero_smul, sub_zero]⟩
  have mt : affine_map_intertwines D.L J *ᵥ x ∈ G D ℝ 0 := by
    rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem hx ((G D ℝ 0).smul_mem _ (ad_mem_add_grade (j := 0) h.1 (ad_mem_add_grade (j := 0) h.1 hx)))
  have h2 : affine_map_intertwines D.L J * (ad D.L ℝ (affine_map_intertwines D.L J *ᵥ x) * H) = ad D.L ℝ x * affine_map_intertwines D.L J * H := matrix_ext_of_eval_eq fun v => by
    simp only [← mulVec_mulVec]
    exact weight_intertwiner_invariant (exists_section_derivative_matrix J) (h.2.1 _ hx).1 (h.2.1 _ (h0 v)).1 (h.2.1 _ (ad_mem_add_grade hx (ad_mem_add_grade (j := 0) h.1 (h0 v)))).1
  refine LT.A.height_bound_of_valuation_bounds (Q := -(Hᵀ * (scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L J) * H) + (1 - H)ᵀ * (1 - H)) (PosDef.of_dotProduct_mulVec_pos ?_ fun v v0 => ?_) ?_ z
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_add, transpose_neg, transpose_mul, transpose_mul Hᵀ, trace_ad_mul_ad_eq_dot_product, transpose_mul]; simp [mul_assoc]
  · rw [star_trivial, add_mulVec, neg_mulVec, dotProduct_add, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec _ (1 - H)ᵀ,
      dotProduct_mulVec v, dotProduct_mulVec v, vecMul_transpose, vecMul_transpose]
    by_cases c : H *ᵥ v = 0
    · rw [sub_mulVec, c]
      simpa using (dotProduct_self_star_pos_iff (v := v)).2 v0
    · have := (h.2.1 _ (h0 v)).2 c (e v ▸ coordinate_eq_zero_of_single_mem_span (nhds_within_eq_of_generation_bounds h) _)
      exact add_pos_of_pos_of_nonneg (neg_pos.2 this) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  · have a := congrArg transpose (h1 x hx).2
    have b := (h1 _ mt).2
    have c := transpose_ad_mul_eq_neg_mul_ad (L := D.L) x
    rw [(h1 x hx).1, (h1 _ mt).1]
    simp only [transpose_mul, transpose_sub, transpose_one] at a ⊢
    linear_combination (norm := noncomm_ring) -(a * (scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L J * H + 1 - H)) - Hᵀ * c * affine_map_intertwines D.L J * H -
      Hᵀ * scaled_mul_mem_filtration D.L ℝ * h2 - (Hᵀ * scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L J + 1 - Hᵀ) * b
theorem SplitLieQuotient.homogeneous_system_of_integral_extension (A : SplitLieQuotient D L' α β) (h : PrincipalPartBasis D J) : minpoly_eq_of_monic_irreducible ℝ α *ᵥ J ∈ finite_scale_index.homogeneous_system_of_integral_extension L' := by
  refine ⟨matrix_ext_of_eval_eq fun u => ?_, PosDef.of_dotProduct_mulVec_pos (congrArg (-·) (trace_ad_mul_ad_eq_dot_product _)) fun u u0 => ?_⟩
  · simpa only [pow_three, ← mulVec_mulVec, neg_mulVec, mulVec_neg, A.fixed_vector_theta_identity, A.inverse_matrix_action_cancel_1] using congrArg (minpoly_eq_of_monic_irreducible ℝ α *ᵥ ·) (h.2.1 _ (A.image_mem_zero_grade u)).1
  · have := trace_ad_product_neg h (A.image_mem_zero_grade u) fun z => u0 ((A.inverse_matrix_action_cancel_1 u).symm.trans (A.factor_of_mul_period_eq_zero.2 z))
    rw [← A.transformed_pairing_eq_trace_product] at this
    simpa only [star_trivial, neg_mulVec, dotProduct_neg, neg_pos, affine_map_intertwines, pow_two, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec,
      mulVec_add (minpoly_eq_of_monic_irreducible ℝ α), mulVec_smul (minpoly_eq_of_monic_irreducible ℝ α), A.fixed_vector_theta_identity, A.inverse_matrix_action_cancel_1] using this

def GeneratedDegreeBound (D : ApproximateRootTranslations n) (J χ : complex_coordinate_condition n ℝ) : Prop := ∀ v ∈ G D ℝ 1, v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ J *ᵥ v
theorem eventually_analytic_orbit_relation {a a' : transform_compatible n ℝ} (ha : SurjectiveParabolicLieEndomorphism D.L a) (e : a * a' = 1) (w : a *ᵥ derivation_valuation_bound_mono ℝ D.w = derivation_valuation_bound_mono ℝ D.w) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s)
    (h : PrincipalPartBasis D J) : PrincipalPartBasis D (a *ᵥ J) ∧ ∀ χ, GeneratedDegreeBound D J χ → GeneratedDegreeBound D (a *ᵥ J) χ := by
  have g : ∀ {b : transform_compatible n ℝ}, SurjectiveParabolicLieEndomorphism D.L b → b *ᵥ derivation_valuation_bound_mono ℝ D.w = derivation_valuation_bound_mono ℝ D.w → ∀ k, ∀ x ∈ G D ℝ k, b *ᵥ x ∈ G D ℝ k := fun hb w k x m => by
    rw [mem_weight_space_iff, ← mulVec_smul, ← mem_weight_space_iff.1 m, W, hb.exists_integral_commutator_expansion, w]
  have s : ∀ k, ∀ x ∈ G D ℝ k, ∃ y ∈ G D ℝ k, (x ≠ 0 → y ≠ 0) ∧ x = a *ᵥ y := fun k x m => by
    have : x = a *ᵥ a' *ᵥ x := by rw [mulVec_mulVec, e, one_mulVec]
    refine ⟨_, g (ha.exi_104 e) ?_ k x m, fun x0 z => x0 (by rw [this, z, mulVec_zero]), this⟩
    conv_lhs => rw [← w, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]
  have k : ∀ u v, (a *ᵥ u) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ a *ᵥ v = u ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ha.scaled_mul_mem_filtration e]
  have p : ∀ χ, GeneratedDegreeBound D J χ → GeneratedDegreeBound D (a *ᵥ J) χ := fun χ p v m v0 => by
    obtain ⟨y, my, frame_residual, rfl⟩ := s _ v m
    rw [← ha.exists_integral_commutator_expansion, ← ha.exists_integral_commutator_expansion, f _ (ad_mem_add_grade my (ad_mem_add_grade (j := 0) h.1 my))]
    exact p y my (frame_residual v0)
  obtain ⟨h0, h1, ⟨χ, h2⟩, h3⟩ := h
  refine ⟨⟨g ha w 0 J h0, fun x m => ?_, ⟨χ, fun v m => ⟨?_, p χ (fun v m => (h2 v m).2) v m⟩⟩, fun s m => ?_⟩, p⟩
  · obtain ⟨y, my, frame_residual, rfl⟩ := s _ x m
    refine ⟨?_, fun x0 q => ?_⟩
    · simpa only [pow_three, ← mulVec_mulVec, mulVec_neg, ha.exists_integral_commutator_expansion] using congrArg (a *ᵥ ·) (h1 y my).1
    · have := (h1 y my).2 (frame_residual x0) (by rw [← k, w, q])
      rw [← mulVec_mulVec, ← k] at this
      simpa only [pow_two, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, mulVec_add a, mulVec_smul a, ha.exists_integral_commutator_expansion] using this
  · obtain ⟨y, my, -, rfl⟩ := s _ v m
    simpa only [pow_two, ← mulVec_mulVec, smul_mulVec, mulVec_smul a, mulVec_neg, ha.exists_integral_commutator_expansion] using congrArg (a *ᵥ ·) (h2 y my).1
  · rw [← f s m, ← ha.exists_integral_commutator_expansion, h3 s m, mulVec_zero]
theorem exp_mul_vec_of_mul_vec_eq_zero {N : transform_compatible n ℝ} {v : complex_coordinate_condition n ℝ} (h : N *ᵥ v = 0) : exp N *ᵥ v = v := funext fun i => by
  have := LT.A.intertwine_exp (φ := of fun i (_ : Fin 1) => v i) (M := 0) (N := N)
    ((Matrix.mul_zero _).trans (Matrix.ext fun i _ => (congrFun h i).symm))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at this
  exact (congrFun (congrFun this i) 0).symm
abbrev val_166 (D : ApproximateRootTranslations n) (J₀ : complex_coordinate_condition n ℝ) := connectedComponentIn {J | PrincipalPartBasis D J} J₀
def ProjectiveBoxChart (D : ApproximateRootTranslations n) (α : Matrix (Fin m) (Fin n) ℚ) (J₀ J : complex_coordinate_condition n ℝ) : Prop := (∀ χ, GeneratedDegreeBound D J₀ χ → GeneratedDegreeBound D J χ) ∧
  ∀ z ∈ G D ℝ 0, minpoly_eq_of_monic_irreducible ℝ α *ᵥ z = 0 → z ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ (J - J₀) = 0
theorem val_166.integral_factor_of_commuting_transform (h : J ∈ val_166 D J₀) : PrincipalPartBasis D J := connectedComponentIn_subset {J | PrincipalPartBasis D J} J₀ h
namespace SplitLieQuotient
variable (A : SplitLieQuotient D L' α β)
include A
theorem exists_map_of_embedding_families (h : PrincipalPartBasis D J₀) : MapsTo (minpoly_eq_of_monic_irreducible ℝ α).mulVec (val_166 D J₀) (finite_scale_index.prime_quotient_substitution_relations L' (minpoly_eq_of_monic_irreducible ℝ α *ᵥ J₀)) := fun _ m =>
  (isPreconnected_connectedComponentIn.image (minpoly_eq_of_monic_irreducible ℝ α).mulVec
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := finite_scale_index.homogeneous_system_of_integral_extension L')
    (mem_image_of_mem _ (mem_connectedComponentIn h)) (image_subset_iff.2 fun _ q => A.homogeneous_system_of_integral_extension (val_166.integral_factor_of_commuting_transform q)) (mem_image_of_mem _ m)
theorem exists_theta_mem_mul_with_smul_identity (h : PrincipalPartBasis D J₀) {y : complex_coordinate_condition m ℝ} (hy : y ∈ finite_scale_index.prime_quotient_substitution_relations L' (minpoly_eq_of_monic_irreducible ℝ α *ᵥ J₀)) : ∃ J ∈ val_166 D J₀, minpoly_eq_of_monic_irreducible ℝ α *ᵥ J = y ∧ ProjectiveBoxChart D α J₀ J := by
  obtain ⟨Z, -, -, rfl⟩ := (lie_norm_bound m L' _ (A.homogeneous_system_of_integral_extension h)).2.2.2.2.2.1 y hy
  obtain ⟨Y, pol_105, AnalyticPolynomials_1, rfl⟩ : ∃ Y ∈ G D ℝ 0, exists_ring_maps_with_nilpotent_images D ℝ Y = 0 ∧ minpoly_eq_of_monic_irreducible ℝ α *ᵥ Y = Z := ⟨_, sub_mem (A.image_mem_zero_grade Z) ((G D ℝ 0).smul_mem _ wei_121),
    by rw [multilinear_map_list_sum, coordinate_eq_zero_of_single_mem_span (nhds_within_eq_of_generation_bounds h), mul_zero], by rw [mulVec_sub, mulVec_smul, A.localize_at_element, A.inverse_matrix_action_cancel_1, smul_zero, sub_zero]⟩
  have p := fun t : ℝ => eventually_analytic_orbit_relation (a := exp (t • ad D.L ℝ Y)) (ad_smul_of_comm_ring (L := D.L) t Y ▸ map_exp_ad_eq_conj _) (exp_mul_exp_neg _)
    (exp_mul_vec_of_mul_vec_eq_zero (by rw [smul_mulVec, adjoint_weight_vector pol_105]; simp)) (fun s m => exp_mul_vec_of_mul_vec_eq_zero (by rw [smul_mulVec, refinement_smul_identity (nhds_within_eq_of_generation_bounds h) _ m, AnalyticPolynomials_1]; simp)) h
  refine ⟨exp (ad D.L ℝ Y) *ᵥ J₀, (isPreconnected_range ((continuous_exp_smul_1 (ad D.L ℝ Y)).matrix_mulVec
    (continuous_const (y := J₀)))).subset_connectedComponentIn ⟨0, by simp⟩ (range_subset_iff.2 fun t => (p t).1) ⟨1, by simp⟩,
    by rw [mulVec_mulVec, LT.A.intertwine_exp (A.weighted_homogenization Y), mulVec_mulVec], by simpa using (p 1).2, fun z z0 q => ?_⟩
  rw [mulVec_sub, dotProduct_sub, sub_eq_zero]
  conv_lhs => rw [← exp_mul_vec_of_mul_vec_eq_zero (N := ad D.L ℝ Y) (v := z) (by rw [ad_mul_vec_eq_neg_swap, (A.exists_finite_level_transforms z0).1 q Y pol_105, neg_zero])]
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (map_exp_ad_eq_conj Y).scaled_mul_mem_filtration (exp_mul_exp_neg _)]
theorem prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (h : PrincipalPartBasis D J) (d0 : d ∈ G D ℝ 0) (q : minpoly_eq_of_monic_irreducible ℝ α *ᵥ d = 0) (a : derivation_valuation_bound_mono ℝ D.w ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ d = 0)
    (b : d ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ d = 0) : d = 0 := by_contra fun z => by
  have := (h.2.1 d d0).2 z ((scaled_pairing_comm _ _).trans a)
  rw [← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap J d, (A.exists_finite_level_transforms d0).1 q J h.1] at this
  simp [b] at this
theorem mem_of_coordinate_extension (h : PrincipalPartBasis D J) (h' : PrincipalPartBasis D J') (q : minpoly_eq_of_monic_irreducible ℝ α *ᵥ (J - J') = 0) : ad D.L ℝ (J - J') ^ 3 = -ad D.L ℝ (J - J') := by
  have z := (A.exists_finite_level_transforms (sub_mem (S := Submodule ℝ _) h.1 h'.1)).1 q
  have c := congrArg (ad D.L ℝ) (z J h.1)
  have determinant_product_equations_of_fintype : ∀ s ∈ G D ℝ 2, ad D.L ℝ (J - J') *ᵥ s = 0 := fun s m => by rw [ad_sub_1, sub_mulVec, h.2.2.2 s m, h'.2.2.2 s m, sub_zero]
  refine matrix_ext_of_eval_eq fun v => ?_
  rw [← exists_approx_of_decomposition_invariant (D := D) v]
  simp only [mulVec_add, neg_mulVec, z _ (local_matrix_mul_vec_mem v), determinant_product_equations_of_fintype _ (dot_product_singleton_words v)]
  rw [pow_succ, ← mulVec_mulVec, ← mulVec_mulVec (BinaryPolynomial_1 D ℝ *ᵥ v), z _ (local_matrix_mul_vec_mem v), determinant_product_equations_of_fintype _ (dot_product_singleton_words v), ← pow_succ]
  rw [ad_mul_vec_eq_commutator, ad_zero_2, ad_sub_1] at c
  have a1 := congrArg (ad D.L ℝ J *ᵥ ·) (h.2.2.1.choose_spec _ (supported_monomial_degree_bound v)).1
  have a2 := (h.2.2.1.choose_spec _ (ad_mem_add_grade (j := 0) h'.1 (supported_monomial_degree_bound v))).1
  have a3 := congrArg (ad D.L ℝ J *ᵥ ·) (h'.2.2.1.choose_spec _ (supported_monomial_degree_bound v)).1
  have le_one_sub_inv_mul := congrArg (ad D.L ℝ J' *ᵥ ·) (h'.2.2.1.choose_spec _ (supported_monomial_degree_bound v)).1
  rw [ad_sub_1]
  generalize ad D.L ℝ J = X, ad D.L ℝ J' = Y at *
  rw [show (X - Y) ^ (2 + 1) = X * X ^ 2 - (X ^ 2 * Y + X ^ 2 * Y + X ^ 2 * Y) + (X * Y ^ 2 + X * Y ^ 2 + X * Y ^ 2) - Y * Y ^ 2 by
    linear_combination (norm := noncomm_ring) 2 * (X * c) + c * X - 2 * (c * Y) - Y * c]
  simp only [sub_mulVec, add_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_smul, mulVec_neg, mulVec_zero] at *
  linear_combination (norm := module) (4 : ℝ)⁻¹ • (a1 - (3 : ℝ) • a2 + (3 : ℝ) • a3 - le_one_sub_inv_mul)
theorem transcendence_basis_specialization_step (h : PrincipalPartBasis D J₀) (blo_104 : J ∈ val_166 D J₀) : ProjectiveBoxChart D α J₀ J := by
  obtain ⟨Q, e⟩ : ∃ Q : transform_compatible n ℝ, ∀ v x, v ⬝ᵥ Q *ᵥ x = (local_matrix_subgroup D ℝ *ᵥ v - minpoly_eq_of_monic_irreducible ℝ β *ᵥ minpoly_eq_of_monic_irreducible ℝ α *ᵥ v) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x :=
    ⟨(local_matrix_subgroup D ℝ - minpoly_eq_of_monic_irreducible ℝ β * minpoly_eq_of_monic_irreducible ℝ α)ᵀ * scaled_mul_mem_filtration D.L ℝ, fun v x => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, sub_mulVec, mulVec_mulVec]⟩
  obtain ⟨Λ, l⟩ := ((minpoly_eq_of_monic_irreducible ℝ α).mulVecLin.prod (Q.mulVecLin.prod (1 - local_matrix_subgroup D ℝ).mulVecLin)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x q => by
      obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ : minpoly_eq_of_monic_irreducible ℝ α *ᵥ x = 0 ∧ Q *ᵥ x = 0 ∧ (1 - local_matrix_subgroup D ℝ) *ᵥ x = 0 := 
        ⟨congrArg Prod.fst q, congrArg (·.2.1) q, congrArg (·.2.2) q⟩
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at eva_104
      exact A.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero h (eva_104 ▸ local_matrix_mul_vec_mem x) bracket_quadratic_form_le (by simpa [definable_formula_exists_arrays, A.localize_at_element, zero_grade_matrix_actions wei_121, -mulVec_mulVec] using (e (derivation_valuation_bound_mono ℝ D.w) x).symm)
        (by simpa [definable_formula_exists_arrays, bracket_quadratic_form_le, ← eva_104, -mulVec_mulVec] using (e x x).symm))
  let f := fun J => (1 + ad D.L ℝ (Λ (0, Q *ᵥ (J - J₀), 0)) ^ 2).det
  have k : ∀ J ∈ val_166 D J₀, f J ≠ 0 → f J = 1 ∧ ProjectiveBoxChart D α J₀ J := fun J m z => by
    obtain ⟨J', m', q, p⟩ := A.exists_theta_mem_mul_with_smul_identity h (A.exists_map_of_embedding_families h m)
    have d0 : J - J' ∈ G D ℝ 0 := sub_mem (S := Submodule ℝ _) (val_166.integral_factor_of_commuting_transform m).1 (val_166.integral_factor_of_commuting_transform m').1
    have q' : minpoly_eq_of_monic_irreducible ℝ α *ᵥ (J - J') = 0 := by rw [mulVec_sub, q, sub_self]
    have e1 : Q *ᵥ (J' - J₀) = 0 := dotProduct_self_eq_zero.1 ((e _ _).trans (p.2 _ (sub_mem (local_matrix_mul_vec_mem _) (A.image_mem_zero_grade _))
      (by rw [mulVec_sub, A.inverse_matrix_action_cancel_1, mulVec_mulVec, A.mul_local_matrix_subgroup_eq_self, sub_self])))
    have e2 : Λ (0, Q *ᵥ (J - J₀), 0) = J - J' := (congrArg Λ (Prod.ext q'.symm (Prod.ext
      (show _ = Q *ᵥ (J - J') by rw [← sub_add_sub_cancel J J' J₀, mulVec_add, e1, add_zero])
      (show 0 = (1 - local_matrix_subgroup D ℝ) *ᵥ (J - J') by rw [sub_mulVec, (zero_grade_matrix_actions d0).1, one_mulVec, sub_self])))).trans (LinearMap.congr_fun l _)
    simp only [f, e2] at z ⊢
    have spe_100 : ad D.L ℝ (J - J') = 0 := ((isUnit_iff_isUnit_det _).2 z.isUnit).mul_left_eq_zero.1 (by
      linear_combination (norm := noncomm_ring) A.mem_of_coordinate_extension (val_166.integral_factor_of_commuting_transform m) (val_166.integral_factor_of_commuting_transform m') q')
    exact ⟨by simp [spe_100], sub_eq_zero.1 (A.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero h d0 q' (by simp [dot_killing_mul_vec_eq_trace_2, spe_100]) (by simp [dot_killing_mul_vec_eq_trace_2, spe_100])) ▸ p⟩
  have c : Continuous f := (continuous_const.add (((matrix_to_derivation_polynomial D.L ℝ ∘ₗ Λ).continuous_of_finiteDimensional.comp (continuous_const.prodMk
    ((continuous_const.matrix_mulVec (continuous_id.sub continuous_const)).prodMk continuous_const))).pow 2)).matrix_det
  refine (k J blo_104 fun z => ?_).2
  obtain ⟨J', m, q⟩ := isPreconnected_connectedComponentIn.intermediate_value blo_104 (mem_connectedComponentIn h) c.continuousOn
    (show (2⁻¹ : ℝ) ∈ _ from ⟨by rw [z]; norm_num, by simp [f, Prod.mk_zero_zero, ad_zero_2]; norm_num⟩)
  have := (k J' m (by rw [q]; norm_num)).1
  norm_num [q] at this
theorem bijective_smul_differential_pow (h : PrincipalPartBasis D J₀) : BijOn (minpoly_eq_of_monic_irreducible ℝ α).mulVec (val_166 D J₀) (finite_scale_index.prime_quotient_substitution_relations L' (minpoly_eq_of_monic_irreducible ℝ α *ᵥ J₀)) := by
  refine ⟨A.exists_map_of_embedding_families h, fun J m J' m' q => ?_, fun y hy => (A.exists_theta_mem_mul_with_smul_identity h hy).imp fun _ a => ⟨a.1, a.2.1⟩⟩
  have d0 : J - J' ∈ G D ℝ 0 := sub_mem (S := Submodule ℝ _) (val_166.integral_factor_of_commuting_transform m).1 (val_166.integral_factor_of_commuting_transform m').1
  have q' : minpoly_eq_of_monic_irreducible ℝ α *ᵥ (J - J') = 0 := by rw [mulVec_sub, q, sub_self]
  have k : ∀ z ∈ G D ℝ 0, minpoly_eq_of_monic_irreducible ℝ α *ᵥ z = 0 → z ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ (J - J') = 0 := fun z a b => by
    rw [← sub_sub_sub_cancel_right J J' J₀, mulVec_sub, dotProduct_sub, (A.transcendence_basis_specialization_step h m).2 z a b, (A.transcendence_basis_specialization_step h m').2 z a b, sub_zero]
  exact sub_eq_zero.1 (A.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero h d0 q' (k _ wei_121 A.localize_at_element) (k _ d0 q'))
theorem finrank_add_one_of_cyclic_ker : α.rank = m :=
  le_antisymm (rank_le_height α) (by simpa [A.inv] using rank_mul_le_left α β)
end SplitLieQuotient
theorem aev_100 : coordinate_ratio_analyticity_and_matrix_ode := fun _ D J₀ h =>
  let ⟨m, L', α, _, A⟩ := exists_spanning_families_of_power_bound D
  ⟨⟨m, L', _, A.homogeneous_system_of_integral_extension h⟩, α, A.finrank_add_one_of_cyclic_ker, A.hom, fun _ hx => A.exists_finite_level_transforms (R := ℚ) hx, rfl, A.bijective_smul_differential_pow h, fun _ blo_104 z z0 q =>
    (A.transcendence_basis_specialization_step h blo_104).2 _ (map_mem_generated_group (Rat.castHom ℝ) z0) ((rational_cast_mul_vec α z).trans (funext fun i => by simp [q]))⟩
end ArithmeticMatrix.S
