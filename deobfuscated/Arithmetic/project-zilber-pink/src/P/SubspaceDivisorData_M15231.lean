import P.ContDiffAndPolynomialOfLinearGenerator_M40602
import P.HomIntertwinesAd_M13423
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.PolynomialMatrixEvaluation_1
open Matrix Filter Topology finite_scale_index.L Polynomial
variable {D : IsHypersurfacePresentation} {K : Type} [CommRing K] {g h p r r' η : transform_compatible D.n K}

theorem exists_nhds_list_prod {M : Type} [Monoid M] [TopologicalSpace M] [ContinuousMul M] (m : ℕ) : ∀ O₁ ∈ 𝓝 (1 : M), ∃ O ∈ 𝓝 (1 : M),
    ∀ w : List M, (∀ x ∈ w, x ∈ O) → w.length ≤ m → w.prod ∈ O₁ := by
  induction m with
  | zero => exact fun O h => ⟨O, h, fun w _ l => by rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 l)]; exact mem_of_mem_nhds h⟩
  | succ m ih =>
    intro O₁ h
    obtain ⟨V, v1, v2⟩ := exists_nhds_one_split h
    obtain ⟨O, def_101, ist_100⟩ := ih V v1
    refine ⟨V ∩ O, inter_mem v1 def_101, fun w a l => ?_⟩
    cases w with
    | nil => exact mem_of_mem_nhds h
    | cons x w => exact v2 _ (a x List.mem_cons_self).1 _ (ist_100 w (fun y hy => (a y (List.mem_cons_of_mem _ hy)).2) (Nat.le_of_succ_le_succ l))
theorem tendsto_coeff_sum_smul (a : transform_compatible D.n ℝ) : Tendsto (fun b => a * b) (𝓝 1) (𝓝 a) := (continuous_const.mul continuous_id).tendsto' 1 _ (mul_one _)
theorem is_unit_of_product_field_automorphism (a : N.ProductFieldAutomorphism D g) : IsUnit g := (isUnit_iff_isUnit_det _).2 a.1
theorem matrix_map_action_mul_1 (a : N.ProductFieldAutomorphism D g) (b : N.ProductFieldAutomorphism D h) : N.ProductFieldAutomorphism D (g * h) := ⟨by rw [det_mul]; exact a.1.mul b.1, SurjectiveParabolicLieEndomorphism.mul a.2 b.2⟩
theorem inv_action_action_eq_self (a : N.ProductFieldAutomorphism D g) : N.ProductFieldAutomorphism D g⁻¹ := ⟨isUnit_nonsing_inv_det _ a.1, fun x => (is_unit_of_product_field_automorphism a).mul_left_cancel (by
  rw [mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, a.2, mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec,
    mul_nonsing_inv_cancel_right _ _ a.1])⟩
theorem inv_comp_mem_coefficient_space (a : N.ProductFieldAutomorphism D g) (e : g * p = p * g) : g⁻¹ * p = p * g⁻¹ := (is_unit_of_product_field_automorphism a).mul_left_cancel (by
  rw [mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, e, mul_nonsing_inv_cancel_right _ _ a.1])
theorem product_field_automorphism_map_1 {S : Type} [CommRing S] (f : K →+* S) (a : N.ProductFieldAutomorphism D g) : N.ProductFieldAutomorphism D (f.mapMatrix g) :=
  ⟨(isUnit_iff_isUnit_det _).1 ((is_unit_of_product_field_automorphism a).map _), top (LinearMap.eqLocus (LinearMap.mulLeft S _ ∘ₗ matrix_to_derivation_polynomial D.L S)
    (LinearMap.mulRight S _ ∘ₗ matrix_to_derivation_polynomial D.L S ∘ₗ mulVecLin _)) f fun x => by
      show f.mapMatrix g * ad D.L S (f ∘ x) = ad D.L S (f.mapMatrix g *ᵥ (f ∘ x)) * f.mapMatrix g
      rw [map_matrix_mul_vec_1, ← map_matrix_ad, ← map_matrix_ad, ← map_mul, a.2, map_mul]⟩
theorem product_field_automorphism_of_rational (el : orthogonal_splitting_polynomial_estimate) {g : transform_compatible D.n ℚ} (a : rational_transform_condition_1 D g) : N.ProductFieldAutomorphism D g := ⟨Ne.isUnit fun z => ((el D).2.1 g a).2.1.1.1.ne_zero
  (((Rat.castHom ℝ).map_det g).symm.trans (by rw [z, map_zero])), a.1.2.2.1⟩
variable [Algebra ℚ K] {α : transform_compatible D.n ℚ} {x : complex_coordinate_condition D.n ℚ} {x' : complex_coordinate_condition D.n K}
theorem semiconj_scaled_aeval (h0 : η * p = p * η) (pp : p * p = p) (c : p * r = r * p) (c' : p * r' = r' * p) (h : η * (p * r) = p * r' * η) (P : ℚ[X]) :
    η * (p * aeval r P) = p * aeval r' P * η := cont_diff_and_polynomial_of_linear_generators (LinearMap.mulLeft K η) (LinearMap.mulRight K η) (fun m => by
  have k : ∀ {r : transform_compatible D.n K} d, p * r = r * p → p * (r * d) = p * r * (p * d) := fun d c => by
    rw [← mul_assoc (p * _), mul_assoc p _ p, ← c, ← mul_assoc p p, pp, mul_assoc]
  show η * _ = _ * η
  induction m with
  | zero => rw [pow_zero, pow_zero, mul_one, h0]
  | succ m ih => rw [pow_succ', pow_succ', k _ c, k _ c', ← mul_assoc, h, mul_assoc, ih, ← mul_assoc]) P
def SubspaceDivisorData (p : transform_compatible D.n K) (α : transform_compatible D.n ℚ) (x : complex_coordinate_condition D.n ℚ) (r : transform_compatible D.n K) (x' : complex_coordinate_condition D.n K) : Prop := ∀ P : ℚ[X],
  (α = aeval (ad D.L ℚ x) P → r = p * aeval (ad D.L K x') P) ∧ (ad D.L ℚ x = aeval α P → p * ad D.L K x' = p * aeval r P)
theorem SubspaceDivisorData.conj (ce : ind_102 p) (a : N.ProductFieldAutomorphism D η) (h0 : η * p = p * η) (c : p * r = r * p) (c' : p * r' = r' * p) (e : r' * η = η * r)
    (h : SubspaceDivisorData p α x r x') : SubspaceDivisorData p α x r' (η *ᵥ x') := fun P =>
  have k : η * (p * ad D.L K x') = p * ad D.L K (η *ᵥ x') * η := by rw [← mul_assoc, h0, mul_assoc, a.2, mul_assoc]
  ⟨fun q => (is_unit_of_product_field_automorphism a).mul_right_cancel (by
    rw [e, (h P).1 q, semiconj_scaled_aeval h0 ce.id (ce.adjoint_commutator_estimate (lie_submodule_of_normalizer_reduction _)) (ce.adjoint_commutator_estimate (lie_submodule_of_normalizer_reduction _)) k]), fun q => (is_unit_of_product_field_automorphism a).mul_right_cancel (by
    rw [← k, (h P).2 q, semiconj_scaled_aeval h0 ce.id c c' (by rw [← mul_assoc, h0, mul_assoc, ← e, mul_assoc])])⟩
theorem SubspaceDivisorData.self (ce : ind_102 p) (c : p * minpoly_eq_of_monic_irreducible K α = minpoly_eq_of_monic_irreducible K α * p) : SubspaceDivisorData p α x (p * minpoly_eq_of_monic_irreducible K α) (algebraMap ℚ K ∘ x) := fun P =>
  ⟨fun q => by rw [← adjoint_base_change, aeval_algHom_apply, ← q], fun q => by
    have := semiconj_scaled_aeval (η := 1) (r' := p * minpoly_eq_of_monic_irreducible K α) (by simp) ce.id c (by rw [mul_assoc, ← c]) (by
      rw [one_mul, mul_one, ← mul_assoc, ce.id]) P
    rwa [one_mul, mul_one, aeval_algHom_apply, ← q, adjoint_base_change] at this⟩

theorem exists_primitive_root_and_splitting (el : orthogonal_splitting_polynomial_estimate) (exists_ring_maps_with_nilpotent_images : fixed_point_of_field_action_compatibility) (fx : valuation_extension_hypothesis_5) {F : Type} [Field F] [Algebra ℚ F] [Algebra F K] {π : transform_compatible D.n F} {V c U}
    (t : D.ultrafilter_bounded V D.y₀) (s : D.analytic_sequence_of_auxiliary_hypotheses V D.y₀ = D.X) (ce : ind_102 π)
    (weierstrass_invariants_and_torsion_mem : ∀ x, π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (V : Set (complex_coordinate_condition D.n ℚ)))) (cm : D.complex_matrix_function_condition c) (hU : U ∈ 𝓝[D.X] c)
    (hp : p = π.map (algebraMap F K)) (gp : ∀ g, rational_transform_condition_1 D g → minpoly_eq_of_monic_irreducible K g * p = p * minpoly_eq_of_monic_irreducible K g) (ℰ : Set (transform_compatible D.n F))
    (nd : ∀ b ∈ Algebra.adjoin F (Set.range fun x => ad D.L F (π *ᵥ x)), (∀ ε ∈ ℰ, ∀ b' ∈ Algebra.adjoin F
      (Set.range fun x => ad D.L F (π *ᵥ x)), (ε * π * b' * b).trace = 0) → π * b = 0) (ρ : transform_compatible D.n ℚ → transform_compatible D.n K)
    (h : ∀ g, rational_transform_condition_1 D g → exists_positive_trace_ratio g *ᵥ c ∈ U → N.ProductFieldAutomorphism D (ρ g) ∧ ρ g * p = p * ρ g ∧
      (∀ g', rational_transform_condition_1 D g' → exists_positive_trace_ratio g' *ᵥ c ∈ U → exists_positive_trace_ratio (g * g') *ᵥ c ∈ U → ρ (g * g') * p = ρ g * ρ g' * p) ∧ ∀ q ∈ U, exists_positive_trace_ratio g *ᵥ q = q →
        (∀ ε ∈ ℰ, (ε.map (algebraMap F K) * (ρ g * p)).trace = algebraMap F K (ε * π * minpoly_eq_of_monic_irreducible F g).trace) ∧
        ∀ x, HasComplexityBound D g q x → ∃ x', SubspaceDivisorData p g x (p * ρ g) x') :
    ∃ u, N.ProductFieldAutomorphism D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧
      ∀ g, rational_transform_condition_1 D g → U ∈ 𝓝[D.X] (exists_positive_trace_ratio g *ᵥ c) → ρ g * u * p = u * minpoly_eq_of_monic_irreducible K g * p := by
  subst hp
  have T := exists_ring_maps_with_nilpotent_images D V F K π t s ce.id (fun x => ⟨ce.l x, ce.r x, weierstrass_invariants_and_torsion_mem x⟩) c cm.1
  have submodule_size_bound := ce.map (algebraMap F K)
  set p := π.map (algebraMap F K)
  have pp : p * p = p := submodule_size_bound.id
  have bounded_relation_complexity_of_section_coordinate : ∀ g, rational_transform_condition_1 D g → analytic_on_complex_ball.differential_height_family_condition D (exists_positive_trace_ratio g) := fun g a => ((el D).2.1 g a).2.1
  have exists_congruent_lift_of_small_coordinates : ∀ {g g'}, rational_transform_condition_1 D g → rational_transform_condition_1 D g' → rational_transform_condition_1 D (g * g') := fun a b => ((el D).2.1 _ a).2.2.1 _ b
  have g1 : rational_transform_condition_1 D 1 := by
    have := (el D).2.2.1 1 (one_mem _)
    rwa [show inv_height_bound_iff_mul_mem (1 : matrix_transformation_group D.n) = 1 from matrix_lift_one] at this
  have nb : ∀ a : transform_compatible D.n ℝ, U ∈ 𝓝[D.X] (a *ᵥ c) → ∀ᶠ b in 𝓝 a, b *ᵥ c ∈ D.X → b *ᵥ c ∈ U := fun a m =>
    ((continuous_id.matrix_mulVec continuous_const).tendsto a).eventually (eventually_nhdsWithin_iff.1 m)
  obtain ⟨_, -, f⟩ := fx D c cm.1 1 fun e => by
    have := congrArg Complex.im e
    rw [Complex.exp_ofReal_mul_I_im] at this
    exact (_root_.Real.sin_pos_of_pos_of_le_one one_pos le_rfl).ne' this
  obtain ⟨_, d1, δ, ⟨x₀, m₀, d2, d3, analytic_complexity_bound⟩, rfl⟩ := mem_closure_iff_nhds.1 (((el D).1 c cm).2.2 1) _ (f U hU).eventually_nhds
  obtain ⟨O, def_101, ist_100⟩ := exists_nhds_list_prod (3 * D.n ^ 2 + 1) _ (((tendsto_coeff_sum_smul (exists_positive_trace_ratio δ)).eventually
    (d1.and (nb _ (d3.symm ▸ hU)))).and (nb 1 ((one_mulVec c).symm ▸ hU)))
  have h_loc_11205 : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  have W : ∀ w : List (transform_compatible D.n ℚ), (∀ α ∈ w, (∃ y ∈ U, ∃ x, HasComplexityBound D α y x) ∧ exists_positive_trace_ratio α ∈ O) → w.length ≤ 3 * D.n ^ 2 + 1 → rational_transform_condition_1 D w.prod ∧
      exists_positive_trace_ratio w.prod *ᵥ c ∈ U ∧ exists_positive_trace_ratio (δ * w.prod) *ᵥ c ∈ U ∧ ∃ q ∈ U, exists_positive_trace_ratio (δ * w.prod) *ᵥ q = q := fun w a l => by
    have b : rational_transform_condition_1 D w.prod := List.prod_induction (rational_transform_condition_1 D) (fun _ _ => exists_congruent_lift_of_small_coordinates) g1 fun α m => (a α m).1.elim fun _ k => k.2.elim fun _ k => k.1
    have := ist_100 (w.map exists_positive_trace_ratio) (List.forall_mem_map.2 fun α m => (a α m).2) (by rwa [List.length_map])
    rw [show (w.map exists_positive_trace_ratio).prod = exists_positive_trace_ratio w.prod from (map_list_prod (Rat.castHom ℝ).mapMatrix w).symm, Set.mem_setOf_eq, ← matrix_transform_mul_1] at this
    exact ⟨b, this.2 ((bounded_relation_complexity_of_section_coordinate _ b).2 c cm.1), this.1.2 ((bounded_relation_complexity_of_section_coordinate _ (exists_congruent_lift_of_small_coordinates d2 b)).2 c cm.1),
      (this.1.1 (bounded_relation_complexity_of_section_coordinate _ (exists_congruent_lift_of_small_coordinates d2 b)).1).imp fun _ k => ⟨k.1, k.2.1⟩⟩
  have singleton_height_bound_iff : ∀ α, (∃ y ∈ U, ∃ x, HasComplexityBound D α y x) ∧ exists_positive_trace_ratio α ∈ O → rational_transform_condition_1 D α ∧ exists_positive_trace_ratio α *ᵥ c ∈ U := fun α a => by
    have := W [α] (by simpa using a) (Nat.le_add_left _ _)
    rw [List.prod_singleton] at this
    exact ⟨this.1, this.2.1⟩
  have polynomial_differentiation_condition_1 : ∀ w : List (transform_compatible D.n ℚ), (∀ α ∈ w, (∃ y ∈ U, ∃ x, HasComplexityBound D α y x) ∧ exists_positive_trace_ratio α ∈ O) → w.length ≤ 3 * D.n ^ 2 + 1 →
      p * (w.map fun α => p * ρ α).prod = ρ w.prod * p := fun w => by
    induction w with
    | nil =>
      intro a l
      have k := (W [] a l).2.1
      have := (h 1 g1 k).2.2.1 1 g1 k ((mul_one (1 : transform_compatible D.n ℚ)).symm ▸ k)
      rw [mul_one, mul_assoc] at this
      exact (mul_one p).trans ((is_unit_of_product_field_automorphism (h 1 g1 k).1).mul_left_cancel this)
    | cons α w ih =>
      intro a l
      have a' := fun y hy => a y (List.mem_cons_of_mem _ hy)
      have l' := Nat.le_of_succ_le l
      obtain ⟨b, b'⟩ := singleton_height_bound_iff α (a α List.mem_cons_self)
      rw [List.map_cons, List.prod_cons, List.prod_cons, (h α b b').2.2.1 _ (W w a' l').1 (W w a' l').2.1 (W _ a l).2.1,
        ← mul_assoc, ← mul_assoc, pp, ← (h α b b').2.1, mul_assoc, ih a' l', mul_assoc]
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := (T U hU O def_101).2 ℰ δ (ρ δ) (fun α => p * ρ α) (is_unit_of_product_field_automorphism (product_field_automorphism_of_rational el d2))
    (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (((el D).2.2.2.2 V t s c cm.1).1 m₀))) analytic_complexity_bound) nd
    (fun α a y hy x e => ((h α (singleton_height_bound_iff α a).1 (singleton_height_bound_iff α a).2).2.2.2 y hy e.2.2.1).2 x e) fun ε m w a l => by
      obtain ⟨evr_100, blm_100, def_100, q, par_102, auxiliary_height_bound⟩ := W w a (l.trans (Nat.le_succ _))
      rw [mul_assoc, polynomial_differentiation_condition_1 w a (l.trans (Nat.le_succ _)), mul_assoc, ← mul_assoc (ρ δ), ← (h δ d2 (d3.symm ▸ h_loc_11205)).2.2.1 _ evr_100 blm_100 def_100]
      exact ((h _ (exists_congruent_lift_of_small_coordinates d2 evr_100) def_100).2.2.2 q par_102 auxiliary_height_bound).1 ε m
  refine ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, fun g a m => ?_⟩
  have h_loc_10033 := mem_of_mem_nhdsWithin ((bounded_relation_complexity_of_section_coordinate g a).2 c cm.1) m
  obtain ⟨r1, r2, add_le_mul_add_div, -⟩ := h g a h_loc_10033
  have integral_projection_criterion := product_field_automorphism_of_rational el a
  have v := matrix_map_action_mul_1 u1 (product_field_automorphism_map_1 (algebraMap ℚ K) integral_projection_criterion)
  change N.ProductFieldAutomorphism D (u * minpoly_eq_of_monic_irreducible K g) at v
  have vp : u * minpoly_eq_of_monic_irreducible K g * p = p * (u * minpoly_eq_of_monic_irreducible K g) := by rw [mul_assoc, gp g a, ← mul_assoc, mem_subfield_of_algebraic_sequence, mul_assoc]
  have := (T (U ∩ (exists_positive_trace_ratio g).mulVec ⁻¹' U) (inter_mem hU (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin
      (bounded_relation_complexity_of_section_coordinate g a).2) m)) _ (inter_mem def_101 ((((tendsto_coeff_sum_smul (exists_positive_trace_ratio g)).mul_const (exists_positive_trace_ratio g⁻¹)).eventually (p := (· ∈ O)) (by
        rwa [← matrix_transform_mul_1, mul_nonsing_inv _ integral_projection_criterion.1, trace_ratio_one])).and ((tendsto_coeff_sum_smul (exists_positive_trace_ratio g)).eventually (nb _ m))))).1 ((u * minpoly_eq_of_monic_irreducible K g)⁻¹ * (ρ g * u))
    (matrix_map_action_mul_1 (inv_action_action_eq_self v) (matrix_map_action_mul_1 r1 u1)) (fun α ⟨⟨y, ⟨mixed_anticommutator_eq_scaled_delta, y2⟩, x, e⟩, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ => (is_unit_of_product_field_automorphism v).mul_left_cancel (by
      have m1 : (∃ y ∈ U, ∃ x, HasComplexityBound D α y x) ∧ exists_positive_trace_ratio α ∈ O := ⟨⟨y, mixed_anticommutator_eq_scaled_delta, x, e⟩, shifted_commutator_sandwich_eq_zero⟩
      have dot_product_singleton_words : (∃ y ∈ U, ∃ x, HasComplexityBound D (g * α * g⁻¹) y x) ∧ exists_positive_trace_ratio (g * α * g⁻¹) ∈ O :=
        ⟨⟨_, y2, _, ((el D).2.1 g a).2.2.2 α y x e⟩, by rwa [matrix_transform_mul_1, matrix_transform_mul_1]⟩
      have e0 := nonsing_inv_mul_cancel_right g (g * α) integral_projection_criterion.1
      rw [← matrix_transform_mul_1] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
      replace ad_mul_vec_eq_inclusion_mul_ad_mul_projection := ad_mul_vec_eq_inclusion_mul_ad_mul_projection ((bounded_relation_complexity_of_section_coordinate _ (exists_congruent_lift_of_small_coordinates a e.1)).2 c cm.1)
      have e1 : p * ρ α * u = u * p * minpoly_eq_of_monic_irreducible K α := u4 α m1
      have e2 : p * ρ (g * α * g⁻¹) * u = u * p * minpoly_eq_of_monic_irreducible K (g * α * g⁻¹) := u4 _ dot_product_singleton_words
      obtain ⟨-, s2, mul_vec_eq_zero_of_det_ne_zero, -⟩ := h _ (singleton_height_bound_iff _ dot_product_singleton_words).1 (singleton_height_bound_iff _ dot_product_singleton_words).2
      have spe_100 := mul_vec_eq_zero_of_det_ne_zero g a h_loc_10033 (e0.symm ▸ ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
      rw [e0, add_le_mul_add_div α e.1 (singleton_height_bound_iff α m1).2 ad_mul_vec_eq_inclusion_mul_ad_mul_projection] at spe_100
      have finite_prime_condition_of_max_valuation_diff : u * minpoly_eq_of_monic_irreducible K g * (p * minpoly_eq_of_monic_irreducible K α) = p * ρ (g * α * g⁻¹) * (u * minpoly_eq_of_monic_irreducible K g) := by
        rw [← mul_assoc _ u, e2, mul_assoc (u * p), ← map_mul, e0, map_mul, ← mul_assoc, mul_assoc u, gp g a, ← mul_assoc, mul_assoc]
      show _ * (_ * (p * minpoly_eq_of_monic_irreducible K α)) = _ * (p * minpoly_eq_of_monic_irreducible K α * _)
      rw [mul_assoc (_⁻¹), mul_nonsing_inv_cancel_left _ _ v.1, ← mul_assoc (u * minpoly_eq_of_monic_irreducible K g), finite_prime_condition_of_max_valuation_diff, mul_assoc (p * _),
        mul_nonsing_inv_cancel_left _ _ v.1, mul_assoc, ← mul_assoc u, ← e1, ← s2, ← (h α e.1 (singleton_height_bound_iff α m1).2).2.1, ← mul_assoc,
        ← mul_assoc, spe_100, mul_assoc _ (ρ g) p, r2]
      simp only [mul_assoc])) (by
      rw [mul_assoc, mul_assoc, mem_subfield_of_algebraic_sequence, ← mul_assoc (ρ g), r2, mul_assoc, ← mul_assoc, inv_comp_mem_coefficient_space v vp, mul_assoc])
  rw [← this, ← mul_assoc (u * minpoly_eq_of_monic_irreducible K g), mul_nonsing_inv_cancel_left _ _ v.1, this]

end finite_scale_index.analytic_matrix_data.PolynomialMatrixEvaluation_1
