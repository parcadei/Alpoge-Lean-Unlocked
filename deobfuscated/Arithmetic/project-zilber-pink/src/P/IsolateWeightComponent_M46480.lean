import P.MulMemBoth_M98012
import P.AdSpanLeIff_M13170
import P.MemHomogeneousSystem_M78420

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT
open Matrix Complex finite_scale_index.L finite_scale_index.Lie Module Polynomial
open scoped ComplexOrder
variable {n : ℕ} {L : IntegralLieBracket n} {J y : complex_coordinate_condition n ℝ} {E : IntermediateField ℚ ℂ} {x z : complex_coordinate_condition n ℂ} {l : ℂ}

def rational_to_complex_linear (n : ℕ) : complex_coordinate_condition n ℚ →ₗ[ℚ] complex_coordinate_condition n ℂ := (Algebra.linearMap ℚ ℂ).compLeft _
theorem ad_complexification_1 (t : complex_coordinate_condition n ℚ) : ad L ℂ (rational_to_complex_linear n t) = (ad L ℚ t).map (algebraMap ℚ ℂ) := ad_algebra_map t
theorem complexify_ad_mul_vec_2 (t u : complex_coordinate_condition n ℚ) : rational_to_complex_linear n (ad L ℚ t *ᵥ u) = ad L ℂ (rational_to_complex_linear n t) *ᵥ rational_to_complex_linear n u :=
  ad_complexification_1 (L := L) t ▸ funext fun i => (algebraMap ℚ ℂ).map_mulVec _ u i
theorem rational_coordinate_eq_block (t : complex_coordinate_condition n ℚ) : rational_to_complex_linear n t = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field t) := funext fun _ => (ofReal_ratCast _).symm
section
variable (σ : ℂ ≃+* ℂ)
theorem comp_ad_mul_vec (x z : complex_coordinate_condition n ℂ) : σ ∘ (ad L ℂ x *ᵥ z) = ad L ℂ (σ ∘ x) *ᵥ σ ∘ z := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem combine_theta_smul (c : ℂ) (x : complex_coordinate_condition n ℂ) : σ ∘ (c • x) = σ c • σ ∘ x := funext fun _ => map_mul σ _ _
theorem automorphism_fixes_rational_coordinates (t : complex_coordinate_condition n ℚ) : σ ∘ rational_to_complex_linear n t = rational_to_complex_linear n t := funext fun _ => map_ratCast σ _
theorem equiv_comp_symm_coordinates (x : complex_coordinate_condition n ℂ) : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem theta_data_injective (h : x ≠ 0) : σ ∘ x ≠ 0 := fun e => h (funext fun i => (map_eq_zero σ).1 (congrFun e i))
theorem map_ad_eigenvector (h : ad L ℂ (σ.symm ∘ x) *ᵥ z = l • z) : ad L ℂ x *ᵥ σ ∘ z = σ l • σ ∘ z := by
  rw [← combine_theta_smul, ← h, comp_ad_mul_vec, equiv_comp_symm_coordinates]
end
theorem ad_entry_mem_1 (h : ∀ k, x k ∈ E) (i j : Fin n) : ad L ℂ x i j ∈ E := by
  rw [ad, Matrix.sum_apply]
  exact sum_mem fun k _ => mul_mem (h k) (intCast_mem E _)
theorem ad_mul_vec_mem_subfield (h : ∀ k, x k ∈ E) (h' : ∀ k, z k ∈ E) (i : Fin n) : (ad L ℂ x *ᵥ z) i ∈ E :=
  show ∑ k, ad L ℂ x i k * z k ∈ E from sum_mem fun k _ => mul_mem (ad_entry_mem_1 h i k) (h' k)
theorem exists_local_modular_solution (h : x ≠ 0) : ∃ z : complex_coordinate_condition n ℂ, z ≠ 0 ∧ (∀ k, z k ∈ E) ∧ ∀ A : transform_compatible n ℂ, (∀ i j, A i j ∈ E) → A *ᵥ x = 0 → A *ᵥ z = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  obtain ⟨φ, e⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff E _).1 hk)
  refine ⟨fun k => φ (x k), fun q => e (Subtype.ext (congrFun q k)), fun k => (φ (x k)).2, fun A a q => funext fun i => ?_⟩
  have := congrFun (linear_map_mul_vec φ (of fun i j => ⟨A i j, a i j⟩) x) i
  exact ((algebraMap E ℂ).map_mulVec _ _ i).symm.trans ((congrArg _ (this.symm.trans ((congrArg φ (congrFun q i)).trans
    φ.map_zero))).trans (map_zero _))
theorem ad_kernel_stable (h : y ∈ homogeneous_system_of_integral_extension L) {t : complex_coordinate_condition n ℝ} (c : ad L ℝ y *ᵥ t = 0) : (x ≠ 0 → ad L ℂ (block_mem_lie_algebra_iff t) *ᵥ x = l • x → star l = -l) ∧
    (ad L ℂ (block_mem_lie_algebra_iff t) *ᵥ ad L ℂ (block_mem_lie_algebra_iff t) *ᵥ x = 0 → ad L ℂ (block_mem_lie_algebra_iff t) *ᵥ x = 0) := by
  have a := parabolic_lie_automorphism_affine h.1 t
  rw [show affine_map_intertwines L y *ᵥ t = t by rw [affine_map_intertwines, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, c, mulVec_zero, smul_zero, add_zero,
    one_mulVec]] at a
  have b := congrArg ofRealHom.mapMatrix (show (ad L ℝ t)ᵀ * -(scaled_mul_mem_filtration L ℝ * affine_map_intertwines L y) = -(-(scaled_mul_mem_filtration L ℝ * affine_map_intertwines L y) * ad L ℝ t) by
    linear_combination (norm := noncomm_ring) -(transpose_ad_mul_eq_neg_mul_ad t * affine_map_intertwines L y) - scaled_mul_mem_filtration L ℝ * a)
  have q : (ofRealHom.mapMatrix (-(scaled_mul_mem_filtration L ℝ * affine_map_intertwines L y))).PosDef := constant_coeff_pos_of_quadratic h.2
  rw [map_mul, map_neg _ (_ * ad L ℝ t), map_mul _ _ (ad L ℝ t), show ofRealHom.mapMatrix (ad L ℝ t) = _ from (ad_complexification t).symm,
    show ofRealHom.mapMatrix (ad L ℝ t)ᵀ = (ad L ℂ (block_mem_lie_algebra_iff t))ᴴ from ad_complexification t ▸ Matrix.ext fun _ _ => (conj_ofReal _).symm] at b
  generalize ofRealHom.mapMatrix (-(scaled_mul_mem_filtration L ℝ * affine_map_intertwines L y)) = Q, ad L ℂ (block_mem_lie_algebra_iff t) = A at b q ⊢
  have k : ∀ v, star (A *ᵥ x) ⬝ᵥ Q *ᵥ v = -(star x ⬝ᵥ Q *ᵥ A *ᵥ v) := fun v => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, b, neg_mulVec, dotProduct_neg, mulVec_mulVec]
  refine ⟨fun d e => mul_right_cancel₀ (q.dotProduct_mulVec_pos d).ne' ?_, fun e => by_contra fun d =>
    (q.dotProduct_mulVec_pos d).ne' (by rw [k, e, mulVec_zero, dotProduct_zero, neg_zero])⟩
  simpa only [e, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, neg_mul] using k x
theorem isolate_weight_component (h : y ∈ homogeneous_system_of_integral_extension L) (d : x ≠ 0) (e : ad L ℂ (block_mem_lie_algebra_iff y) *ᵥ x = l • x) : ∃ m : ℤ, |m| ≤ 1 ∧ l = I * m := by
  have := congrArg (· *ᵥ x) (ad_cube_eq_neg h)
  simp only [pow_three, ← mulVec_mulVec, e, mulVec_smul, neg_mulVec, smul_smul, ← neg_smul] at this
  have k : l * ((l - I) * (l + I)) = 0 := by linear_combination smul_left_injective ℂ d this - l * I_mul_I
  rcases mul_eq_zero.1 k with k | k
  · exact ⟨0, by simp, by simpa using k⟩
  rcases mul_eq_zero.1 k with k | k
  exacts [⟨1, by simp, by simpa [sub_eq_zero] using k⟩, ⟨-1, by simp, by simpa [add_eq_zero_iff_eq_neg] using k⟩]
theorem exists_field_containing_roots {P : ℚ[X]} (d : P ≠ 0) (i : aeval I P = 0) (h : ∀ l : ℂ, aeval l P = 0 → star l = -l) :
    ∃ E, complex_matrix_function_condition E ∧ ∀ l : ℂ, aeval l P = 0 → l ∈ E := by
  have m := fun (l : ℂ) k => IntermediateField.subset_adjoin ℚ _ ((mem_rootSet_of_ne (a := l) d).2 k)
  refine ⟨_, ⟨IntermediateField.finiteDimensional_adjoin fun l k => IsAlgebraic.isIntegral ⟨P, d, (mem_rootSet_of_ne d).1 k⟩,
    ⟨I, m I i, by simp⟩, fun σ a k => ?_⟩, m⟩
  induction k using IntermediateField.adjoin_induction with
  | mem a k =>
    replace k := (mem_rootSet_of_ne d).1 k
    have : aeval (σ a) P = 0 := (aeval_algHom_apply σ.toRingHom.toRatAlgHom a P).trans (by rw [k, map_zero])
    exact ⟨m _ this, by rw [h _ k, h _ this, map_neg]⟩
  | algebraMap a => simp
  | add _ _ _ _ u v => exact ⟨map_add σ _ _ ▸ add_mem u.1 v.1, by simp only [star_add, map_add, u.2, v.2]⟩
  | inv _ _ u => exact ⟨map_inv₀ σ _ ▸ inv_mem u.1, by simp only [star_inv₀, map_inv₀, u.2]⟩
  | mul _ _ _ _ u v => exact ⟨map_mul σ _ _ ▸ mul_mem u.1 v.1, by simp only [star_mul', map_mul, u.2, v.2]⟩
theorem ev (t : complex_coordinate_condition n ℚ) : aeval l (ad L ℚ t).charpoly = 0 ↔ ∃ x, x ≠ 0 ∧ ad L ℂ (rational_to_complex_linear n t) *ᵥ x = l • x := by
  rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly, ← exists_mulVec_eq_zero_iff, ad_complexification_1]
  simp only [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec, eq_comm]
theorem exists_self_centralizing_rational_space (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (h : J ∈ homogeneous_system_of_integral_extension L) : ∃ y ∈ prime_quotient_substitution_relations L J, ∃ a : RootCorootAxioms n, y ∈ derivation_residue_set a ∧ ∀ z, z ∈ a ↔ ∀ x ∈ a, ad L ℚ x *ᵥ z = 0 := by
  let D : IsHypersurfacePresentation := ⟨n, L, J, h⟩
  obtain ⟨y, -, hy, cm⟩ := closure_nonempty_iff.1 ⟨J, (polynomial_continuity_condition_holds_1 D).2.2 ⊤ J
    ⟨mem_connectedComponentIn h, fun _ _ _ _ => trivial, mem_derivation_residue_set_top⟩⟩
  obtain ⟨a, ⟨a1, a2⟩, a3⟩ := (wellFounded_gt (α := RootCorootAxioms n)).has_min {a | y ∈ derivation_residue_set a ∧ ∀ x ∈ a, ∀ z ∈ a, ad L ℚ x *ᵥ z = 0}
    ⟨D.subobject_of_weighted_submodule y, (small_range_sequence_of_det hy).2.2, fun x u z v => cm.le (Submodule.subset_span ⟨x, u, z, v, rfl⟩)⟩
  refine ⟨y, hy, a, a1, fun z => ⟨fun u x v => a2 x v z u, fun k => (le_sup_left.eq_of_not_lt (a3 (a ⊔ ℚ ∙ z)
    ⟨derivation_residue_set_le_iff.2 le_sup_left a1, fun x u w v => ?_⟩)).ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))⟩⟩
  obtain ⟨x, p, _, u', rfl⟩ := Submodule.mem_sup.1 u
  obtain ⟨w, q, _, v', rfl⟩ := Submodule.mem_sup.1 v
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 u'
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 v'
  simp [ad_add_3, ad_smul_of_comm_ring, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, ad_mul_vec_self_1, ad_mul_vec_eq_neg_swap z w, k x p, k w q, a2 x p w q]
theorem exists_nondegenerate_fractional_functional (aut : SiegelGeometry.F.zilber_pink_height_bound_13) [FiniteDimensional ℚ E] (d : x ≠ 0) (h : ∀ k, x k ∈ E) {W : Submodule ℂ (complex_coordinate_condition n ℂ)}
    (w : ∀ σ : ℂ ≃+* ℂ, σ ∘ x ∈ W) : ∃ t, t ≠ 0 ∧ rational_to_complex_linear n t ∈ W := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 d
  have e := fun k => trace_eq_sum_embeddings ℂ (K := ℚ) (x := (⟨_, div_mem (h k) (h j)⟩ : E))
  have : Nonempty (E →ₐ[ℚ] ℂ) := ⟨E.val⟩
  refine ⟨fun k => Algebra.trace ℚ E ⟨_, div_mem (h k) (h j)⟩, fun q => ?_, Set.mem_of_eq_of_mem
    (funext fun k => (e k).trans (Finset.sum_apply k _ fun (τ : E →ₐ[ℚ] ℂ) k => τ ⟨_, div_mem (h k) (h j)⟩).symm)
    (sum_mem fun τ _ => ?_)⟩
  · have := (e j).symm.trans (congrArg _ (congrFun q j))
    rw [show (⟨_, div_mem (h j) (h j)⟩ : E) = 1 from Subtype.ext (div_self hj)] at this
    simp [finrank_pos.ne'] at this
  · obtain ⟨σ, s⟩ := (aut E.toSubfield (finBasis ℚ E).equivFun.injective.countable).1 τ.toRingHom
    exact Set.mem_of_eq_of_mem (funext fun k => (s ⟨_, div_mem (h k) (h j)⟩).symm.trans
      ((map_div₀ σ _ _).trans (div_eq_inv_mul _ _))) (W.smul_mem (σ (x j))⁻¹ (w σ))
theorem exists_galois_stable_cartan (h : y ∈ homogeneous_system_of_integral_extension L) {a : RootCorootAxioms n} (a1 : y ∈ derivation_residue_set a) (a2 : ∀ z, z ∈ a ↔ ∀ x ∈ a, ad L ℚ x *ᵥ z = 0) :
    ∃ (H : Submodule ℂ (complex_coordinate_condition n ℂ)) (E : IntermediateField ℚ ℂ), complex_matrix_function_condition E ∧ block_mem_lie_algebra_iff y ∈ H ∧ (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ H, σ ∘ x ∈ H) ∧
      (∀ x ∈ H, ∀ z ∈ H, ad L ℂ x *ᵥ z = 0) ∧ (∀ z, (∀ x ∈ H, ad L ℂ x *ᵥ ad L ℂ x *ᵥ z = 0) → z ∈ H) ∧
      ∀ (β : complex_coordinate_condition n ℂ →ₗ[ℂ] ℂ) z, z ≠ 0 → (∀ x ∈ H, ad L ℂ x *ᵥ z = β x • z) → ∃ w : complex_coordinate_condition n ℂ, w ≠ 0 ∧ (∀ k, w k ∈ E) ∧
        ∀ x ∈ H, ad L ℂ x *ᵥ w = β x • w ∧ ad L ℂ x *ᵥ star w = -β x • star w := by
  have hc : ∀ x, x ∈ Submodule.span ℂ (rational_to_complex_linear n '' a) ↔ ∀ t ∈ a, ad L ℂ (rational_to_complex_linear n t) *ᵥ x = 0 := fun x =>
    (mem_rat_span_iff_forall_linear (R := ℂ)).trans ⟨fun k t u => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      congrFun ((ad_complexification_1 t ▸ linear_map_mul_vec φ _ x :).trans ((a2 _).1 (k φ) t u)) i, fun k φ => (a2 _).2 fun t u => by
      rw [← linear_map_mul_vec, ← ad_complexification_1, k t u]; exact funext fun _ => φ.map_zero⟩
  have lin : ∀ (β : complex_coordinate_condition n ℂ →ₗ[ℂ] ℂ) z, (∀ t ∈ a, ad L ℂ (rational_to_complex_linear n t) *ᵥ z = β (rational_to_complex_linear n t) • z) →
      ∀ x ∈ Submodule.span ℂ (rational_to_complex_linear n '' a), ad L ℂ x *ᵥ z = β x • z := fun β z k x u => (ad_mul_vec_eq_neg_swap x z).trans
    ((Submodule.span_le (p := LinearMap.eqLocus (-(ad L ℂ z).mulVecLin) (β.smulRight z))).2
      (Set.image_subset_iff.2 fun t v => (ad_mul_vec_eq_neg_swap _ z).symm.trans (k t v)) u)
  have ty : ∀ t ∈ a, ad L ℝ (cartier_operator_of_perfect_field t) *ᵥ y = 0 := fun t u => ad_mem_of_mem_derivation_residue (W := ⊥) (fun x v => by
    rw [real_ad_rat, (a2 x).1 v t u]; exact funext fun _ => Rat.cast_zero) y a1
  have sk := fun t u x l => ad_kernel_stable (x := x) (l := l) h ((ad_mul_vec_eq_neg_swap _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← rational_coordinate_eq_block] at sk
  obtain ⟨T, rfl⟩ := IsNoetherian.noetherian a
  obtain ⟨E, cm, m⟩ := exists_field_containing_roots (P := (X ^ 2 + C 1) * ∏ t ∈ T, (ad L ℚ t).charpoly) ((monic_X_pow_add_C _ two_ne_zero).mul
    (monic_prod_of_monic _ _ fun t _ => charpoly_monic _)).ne_zero (by simp) fun l k => by
      rw [map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at k
      obtain k | ⟨t, u, k⟩ := k
      · obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (show l ^ 2 = I ^ 2 by simpa [add_eq_zero_iff_eq_neg] using k) <;> simp
      · obtain ⟨x, d, e⟩ := (ev t).1 k
        exact (sk t (Submodule.subset_span u) x l).1 d e
  refine ⟨_, E, cm, (hc _).2 fun t u => by rw [rational_coordinate_eq_block, ad_complexification, ← complexify_mul_vec_1, ty t u]; exact funext fun _ => ofReal_zero,
    fun σ x u => (hc _).2 fun t v => by rw [← automorphism_fixes_rational_coordinates σ, ← comp_ad_mul_vec, (hc x).1 u t v]; exact funext fun _ => map_zero σ,
    fun x u z v => (lin 0 z (fun t k => ((hc z).1 v t k).trans (zero_smul ℂ z).symm) x u).trans (zero_smul ℂ z),
    fun z k => (hc z).2 fun t u => (sk t u z 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩)), fun β z d k => ?_⟩
  replace k := fun t u => k _ (Submodule.subset_span ⟨t, u, rfl⟩)
  obtain ⟨w, tez_100, twm_100, analytic_tensor_entry⟩ := exists_local_modular_solution (E := E) d
  replace analytic_tensor_entry : ∀ t ∈ Submodule.span ℚ (T : Set (complex_coordinate_condition n ℚ)), ad L ℂ (rational_to_complex_linear n t) *ᵥ w = β (rational_to_complex_linear n t) • w := fun t u => by
    have : β (rational_to_complex_linear n t) ∈ E := (Submodule.span_le (p := E.toSubalgebra.toSubmodule.comap (β.restrictScalars ℚ ∘ₗ rational_to_complex_linear n))).2
      (fun t v => m _ (by
        rw [map_mul, map_prod]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero v ((ev t).2 ⟨z, d, k t (Submodule.subset_span v)⟩)))) u
    have := analytic_tensor_entry (ad L ℂ (rational_to_complex_linear n t) - diagonal fun _ => β (rational_to_complex_linear n t)) (fun i j => sub_mem (ad_entry_mem_1 (fun _ => E.algebraMap_mem _) i j)
      (by rw [diagonal_apply]; split_ifs; exacts [this, zero_mem E])) (by rw [sub_mulVec, diagonal_const_mulVec, k t u, sub_self])
    rwa [sub_mulVec, diagonal_const_mulVec, sub_eq_zero] at this
  exact ⟨w, tez_100, twm_100, fun x u => ⟨lin β w analytic_tensor_entry x u, lin (-β) _ (fun t v => (map_ad_eigenvector starRingAut ((automorphism_fixes_rational_coordinates _ t).symm ▸ analytic_tensor_entry t v)).trans
    (congrArg (· • star w) ((sk t v w _).1 tez_100 (analytic_tensor_entry t v)))) x u⟩⟩

theorem block_perturbation_estimate (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (aut : SiegelGeometry.F.zilber_pink_height_bound_13) : matrix_extension_condition_4 := fun n L J h congruent_up_to_unit_transfer => by
  obtain ⟨y, hy, a, a1, a2⟩ := exists_self_centralizing_rational_space polynomial_continuity_condition_holds_1 h
  have p : y ∈ homogeneous_system_of_integral_extension L := connectedComponentIn_subset _ _ hy
  obtain ⟨H, E, cm, h1, h2, h3, h4, h5⟩ := exists_galois_stable_cartan p a1 a2
  obtain ⟨r, A, e, f, α, S, operator_relations_of_anticommutation, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (e f : Fin r → complex_coordinate_condition n ℂ)
      (α : Fin r → complex_coordinate_condition n ℂ →ₗ[ℂ] ℂ) (s : Set (complex_coordinate_condition n ℂ)), (PairedAnticommutationRelations A ∧ 0 < r) ∧
      (∀ i, e i ≠ 0 ∧ e i ∈ s ∧ ad L ℂ (e i) *ᵥ f i ∈ H ∧ (∀ x ∈ H, ad L ℂ x *ᵥ e i = α i x • e i) ∧
        (∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = α i x • y) → ∃ c : ℂ, c • e i = y) ∧
        ∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = -α i x • y) → ∃ c : ℂ, c • f i = y) ∧
      (∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ (i ≠ j → ad L ℂ (e i) *ᵥ f j = 0)) ∧
      (∀ x, ∀ y ∈ s, ad L ℂ x *ᵥ y ∈ s) ∧ (∀ W, Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → s ⊆ W) ∧
      ∀ v, LocalPeriodChart A v → ∃ y : complex_coordinate_condition n ℂ, y ≠ 0 ∧ ∀ x ∈ H, ad L ℂ x *ᵥ y = (∑ k, v k * α k x) • y := by
    letI := mul_mem_both L ℂ; letI := la L ℂ
    have := integral_system_member_spec L ℂ h
    have := Fin.pos_iff_nonempty.1 congruent_up_to_unit_transfer.1
    exact exists_anticommuting_representation (H := ⟨H, fun u v => Set.mem_of_eq_of_mem (h3 _ u _ v) (zero_mem H)⟩) h3 h4
  choose w tez_100 twm_100 analytic_tensor_entry using fun i => h5 _ _ (g1 i).1 (g1 i).2.2.2.1
  choose s hs using fun i => (g1 i).2.2.2.2.1 _ fun x u => (analytic_tensor_entry i x u).1
  choose c hc using fun i => (g1 i).2.2.2.2.2 _ fun x u => (analytic_tensor_entry i x u).2
  have s0 : ∀ i, s i ≠ 0 := fun i => left_ne_zero_of_smul (hs i ▸ tez_100 i)
  have c0 : ∀ i, c i ≠ 0 := fun i => left_ne_zero_of_smul (hc i ▸ star_ne_zero.2 (tez_100 i))
  have evr_100 : ∀ i j, ad L ℂ (w i) *ᵥ (s j)⁻¹ • f j = (s i / s j) • ad L ℂ (e i) *ᵥ f j := fun i j => by
    rw [← hs, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, smul_smul, div_eq_mul_inv]
  have blm_100 : ∀ i, ad L ℂ (w i) *ᵥ (s i)⁻¹ • f i = ad L ℂ (e i) *ᵥ f i := fun i => by rw [evr_100, div_self (s0 i), one_smul]
  have def_100 : ∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ w i = A i j • w i := fun i j => by
    rw [← hs, mulVec_smul, (g2 i j).1, smul_comm]
  have par_102 : ∀ i, star (w i) = (c i * s i) • (s i)⁻¹ • f i := fun i => by rw [mul_smul, smul_inv_smul₀ (s0 i), hc]
  have exists_ring_maps_with_nilpotent_images := fun (σ : ℂ ≃+* ℂ) i => map_ad_eigenvector σ (analytic_tensor_entry i _ (h2 σ.symm _ h1)).1
  choose μ _ hμ using fun σ i => isolate_weight_component p (theta_data_injective σ (tez_100 i)) (exists_ring_maps_with_nilpotent_images σ i)
  have exists_subst_hom_preserving_constant : ∀ W, Sub L W → (∀ i, w i ∈ W ∧ (s i)⁻¹ • f i ∈ W) → S ⊆ W := fun W u v => level_subgroup_of_matrix_and_polynomial W u fun i =>
    ⟨(W.smul_mem_iff (s0 i)).1 (hs i ▸ (v i).1), (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (v i).2⟩
  refine ⟨y, hy, E, r, A, cm, ⟨w, fun i => (s i)⁻¹ • f i, fun i => c i * s i, μ, operator_relations_of_anticommutation, fun i => ⟨tez_100 i, fun k => ⟨twm_100 i k, ?_⟩, par_102 i⟩,
    fun i j => ⟨(congrArg (ad L ℂ · *ᵥ _) (blm_100 j)).trans (def_100 i j), fun d => (evr_100 i j).trans (smul_eq_zero_of_right _ ((g2 i j).2 d))⟩,
    fun σ i => hμ σ i ▸ exists_ring_maps_with_nilpotent_images σ i, fun σ i j => h3 _ (h2 σ _ ((blm_100 i).symm ▸ (g1 i).2.2.1 :)) _ ((blm_100 j).symm ▸ (g1 j).2.2.1 :),
    ⟨⟨fun _ _ _ _ => mem_rat_span_iff_forall_linear.2 fun _ => trivial, fun _ _ => mem_rat_span_iff_forall_linear.2 fun _ => trivial⟩, fun W u => ?_⟩,
    fun W u v σ i j => ?_⟩, fun σ v k => ?_⟩
  · have st : ∀ k, star (w i) k ∈ E := fun k => (cm.2.2 starRingAut _ (twm_100 i k)).1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (tez_100 i)
    have := div_mem (ad_mul_vec_mem_subfield (L := L) (ad_mul_vec_mem_subfield (L := L) (twm_100 i) st) (twm_100 i) j) (add_mem (twm_100 i j) (twm_100 i j))
    rw [par_102, mulVec_smul, blm_100, ad_smul_of_comm_ring, smul_mulVec, def_100, operator_relations_of_anticommutation.1.two, two_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      mul_div_cancel_right₀ _ (add_self_eq_zero.not.2 hj)] at this
    have := div_mem (st k) this
    rwa [par_102, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (mul_ne_zero (c0 i) (s0 i))] at this
  · let V := Submodule.span ℂ {z | ∃ σ : ℂ ≃+* ℂ, ∃ x ∈ S, z = σ ∘ x}
    have le : V ≤ W := Submodule.span_le.2 fun _ ⟨σ, x, m, q⟩ => q ▸ exists_subst_hom_preserving_constant ⟨⟨⟨{x | ∀ σ : ℂ ≃+* ℂ, σ ∘ x ∈ W}, fun a b σ =>
      Set.mem_of_eq_of_mem (funext fun _ => map_add σ _ _) (add_mem (a σ) (b σ))⟩, fun σ => Set.mem_of_eq_of_mem
      (funext fun _ => map_zero σ) W.zero_mem⟩, fun c x a σ => combine_theta_smul σ c x ▸ W.smul_mem _ (a σ)⟩
      (fun x a z b σ => Set.mem_of_eq_of_mem (comp_ad_mul_vec σ x z) (u.1 _ (a σ) _ (b σ))) (fun i => ⟨fun σ => u.2 σ i,
        (Submodule.smul_mem_iff _ (mul_ne_zero (c0 i) (s0 i))).1 (par_102 i ▸ fun σ => u.2 (starRingAut.trans σ) i)⟩) m σ
    have := cm.1
    obtain ⟨t, t0, t1⟩ := exists_nondegenerate_fractional_functional aut (tez_100 ⟨0, operator_relations_of_anticommutation.2⟩) (twm_100 _) (W := V) fun σ => by
      rw [← hs, combine_theta_smul]; exact V.smul_mem _ (Submodule.subset_span ⟨σ, _, (g1 _).2.1, rfl⟩)
    refine Submodule.span_le.2 (Set.image_subset_iff.2 fun x _ => le (((congruent_up_to_unit_transfer.2 ((V.restrictScalars ℚ).comap (rational_to_complex_linear n))
      fun x z m => ?_).resolve_left fun q => t0 (q.le t1)).ge (Submodule.mem_top (x := x))))
    change rational_to_complex_linear n (ad L ℚ x *ᵥ z) ∈ V
    rw [complexify_ad_mul_vec_2]
    refine (Submodule.span_le (p := V.comap (ad L ℂ (rational_to_complex_linear n x)).mulVecLin)).2 ?_ m
    rintro _ ⟨σ, v, k, rfl⟩
    exact Submodule.subset_span ⟨σ, _, lift_compatibility_of_intertwining (rational_to_complex_linear n x) v k, by rw [comp_ad_mul_vec, automorphism_fixes_rational_coordinates]; rfl⟩
  · rw [exists_integral_commutator_expansion, ← hs j, mulVec_smul]
    exact W.smul_mem _ (exists_subst_hom_preserving_constant W u v (lift_compatibility_of_intertwining _ _ (g1 j).2.1))
  · obtain ⟨z, z0, map_zeta_ratio_inv_action⟩ := polynomial_bound_of_joint_filtration v k
    obtain ⟨m, m1, dot_product_singleton_words⟩ := isolate_weight_component p (theta_data_injective σ z0) (map_ad_eigenvector σ (map_zeta_ratio_inv_action _ (h2 σ.symm _ h1)))
    simp only [map_sum, map_mul, map_intCast, hμ, mul_left_comm _ I, ← Finset.mul_sum, mul_right_inj' I_ne_zero] at dot_product_singleton_words
    exact (show v ⬝ᵥ μ σ = m by exact_mod_cast dot_product_singleton_words) ▸ m1

end finite_scale_index.LT
