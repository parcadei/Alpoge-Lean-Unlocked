import P.ExistsBoundedAnnihilatorOfAeval_M06748
import P.AffineRelationSystem_M77000

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix finite_scale_index.L finite_scale_index.indexed_polynomial_row finite_scale_index.E finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.Top.U Module NumberField
open finite_scale_index.fib_100 (InvolutionPreservingRepresentation integer_matrix_map_injective int_mul_vec_cast_rat)
open scoped finite_scale_index.E.comm_ring_condition
open W (bounded_presentation_embedding aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
variable {F : Type} [Field F] [NumberField F] {D₀ D : IsHypersurfacePresentation} {α β : ThetaOrbitSeparation D₀ D} {y : complex_coordinate_condition D₀.n ℝ} {U : RootCorootAxioms D.n}
theorem app_eq_of_eq_on_unit (a : rectangular_matrix_condition D₀.L D.L α) (b : rectangular_matrix_condition D₀.L D.L β) (e : aeval_eq_zero_iff_of_prime_relation α y = aeval_eq_zero_iff_of_prime_relation β y) : ∀ x ∈ D₀.subobject_of_weighted_submodule y, α *ᵥ x = β *ᵥ x :=
  sInf_le (s := {U | D₀.Sub U ∧ y ∈ derivation_residue_set U}) (a := LinearMap.eqLocus α.mulVecLin β.mulVecLin) ⟨fun x u z v =>
    show α *ᵥ _ = β *ᵥ _ by rw [a.exists_integral_commutator_expansion, b.exists_integral_commutator_expansion, show α *ᵥ x = β *ᵥ x from u, show α *ᵥ z = β *ᵥ z from v],
    mem_real_span_of_rational_duals.2 fun φ => (linear_map_comp_rat_mul_vec φ α y).symm.trans ((congrArg _ e).trans (linear_map_comp_rat_mul_vec φ β y))⟩
theorem frame_fraction_regularity_iff (f : Top.CommonFormallyEtaleHypersurfaceChart D U) {V : RootCorootAxioms D.n} (h : ∀ ω ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ, ∀ x ∈ U, ω *ᵥ x ∈ V) (v : complex_coordinate_condition D.n ℚ) : v ∈ V :=
  (f.2.trans (Submodule.span_le.2 fun _ ⟨ω, w, x, u, e⟩ => e ▸ h ω (chain_matrix_conditions_iff_descends.2 w) x u)) trivial
theorem sum_assignment_terms {U₀ : RootCorootAxioms D₀.n} (f : Top.CommonFormallyEtaleHypersurfaceChart D₀ U₀) (e : ∀ x ∈ U₀, α *ᵥ x = β *ᵥ x)
    (c : ∀ ω ∈ W.matrix_sequence_congruence D₀, ∃ ω' : transform_compatible D.n ℚ, α * ω = ω' * α ∧ β * ω = ω' * β) : α = β :=
  ext_iff_mulVec.2 (frame_fraction_regularity_iff f (V := LinearMap.eqLocus α.mulVecLin β.mulVecLin) fun ω w x u => show α *ᵥ _ = β *ᵥ _ by
    obtain ⟨ω', p, q⟩ := c ω (chain_matrix_conditions_iff_descends.1 w)
    rw [mulVec_mulVec, mulVec_mulVec, p, q, ← mulVec_mulVec, e x u, mulVec_mulVec])
theorem congruent_at_prime_intertwine (f : Top.CommonFormallyEtaleHypersurfaceChart D U) (K : Type) [Field K] [CharZero K] : ∃ (A : transform_compatible D.n ℚ) (G : transform_compatible D.n K →ₗ[K] transform_compatible D.n K),
    (∀ a, A *ᵥ a ∈ U) ∧ ∀ g ∈ homogeneous_gluing_base_change D.L K, G (g * minpoly_eq_of_monic_irreducible K A) = g := by
  obtain ⟨A, A1, A2⟩ := mem_adjoin_iff_exists_preimage U
  choose φ h using fun j => complex_coordinates_belong_to_neighborhood (V := pow_100 D.L (minpoly_eq_of_monic_irreducible K A)) (fun v => substitution_mem_of_mem_span (by
    rintro _ ⟨ω, w, a, u, rfl⟩
    rw [← A2 a u, ← rat_matrix_mul_vec_scalar_extension, ← rat_matrix_mul_vec_scalar_extension]
    exact mul_vec_mem_different_bound (special_dimension_map_mem (chain_matrix_conditions_iff_descends.2 w)) _) v (f.2 trivial)) (Pi.single j 1)
  exact ⟨A, (transposeLinearEquiv _ _ K _).toLinearMap ∘ₗ (ofLinearEquiv K).toLinearMap ∘ₗ LinearMap.pi φ, A1, fun g q =>
    Matrix.ext fun p j => (congrFun (h j g (exists_coeff_norm_iff_branched_fiber.1 q)) p).trans (by simp)⟩
theorem option_equiv_marked_label (exists_valuation_comparison_family : Top.CommonFormallyEtaleHypersurfaceChart D U) (f : complex_coordinate_condition D.n ℚ → complex_coordinate_condition D.n ℚ) (h1 : ∀ x ∈ U, ∀ z ∈ U, ad D.L ℚ (f x) *ᵥ z = ad D.L ℚ x *ᵥ f z)
    (h2 : ∀ x ∈ U, ∀ z ∈ U, f (ad D.L ℚ x *ᵥ z) = ad D.L ℚ x *ᵥ f z) : ∃ c ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ, ∀ x ∈ U, c *ᵥ x = f x := by
  choose g hg using frame_fraction_regularity_iff exists_valuation_comparison_family (V := ⟨⟨⟨{v | ∃ w, ∀ z ∈ U, ad D.L ℚ w *ᵥ z = ad D.L ℚ v *ᵥ f z}, fun ⟨w, p⟩ ⟨w', q⟩ =>
    ⟨w + w', fun z u => by rw [ad_add_3, ad_add_3, add_mulVec, add_mulVec, p z u, q z u]⟩⟩, 0, fun z _ => by simp [ad_zero_2]⟩,
    fun c _ ⟨w, p⟩ => ⟨c • w, fun z u => by rw [ad_smul_of_comm_ring, ad_smul_of_comm_ring, smul_mulVec, smul_mulVec, p z u]⟩⟩) fun ω w x u =>
      ⟨ω *ᵥ f x, fun z v => by rw [ad_rat_cast w, ad_rat_cast w, ← mulVec_mulVec, ← mulVec_mulVec, h1 x u z v]⟩
  have u : ∀ v w, (∀ z ∈ U, ad D.L ℚ w *ᵥ z = ad D.L ℚ v *ᵥ f z) → g v = w := fun v w p => ad_injective_1 D.mem (ext_iff_mulVec.2
    (frame_fraction_regularity_iff exists_valuation_comparison_family (V := LinearMap.eqLocus (ad D.L ℚ (g v)).mulVecLin (ad D.L ℚ w).mulVecLin) fun ω c z q =>
      (ad_mul_vec_coordinates c _ _).symm.trans ((congrArg _ ((hg v z q).trans (p z q).symm)).trans (ad_mul_vec_coordinates c _ _))))
  have l : IsLinearMap ℚ g := ⟨fun a b => u _ _ fun z q => by rw [ad_add_3, ad_add_3, add_mulVec, add_mulVec, hg a z q, hg b z q],
    fun c a => u _ _ fun z q => by rw [ad_smul_of_comm_ring, ad_smul_of_comm_ring, smul_mulVec, smul_mulVec, hg a z q]⟩
  have e : ∀ z, LinearMap.toMatrix' (l.mk' g) *ᵥ z = g z := LinearMap.toMatrix'_mulVec _
  generalize LinearMap.toMatrix' (l.mk' g) = c at e
  refine ⟨c, chain_matrix_conditions_iff_descends.2 (frame_fraction_regularity_iff exists_valuation_comparison_family (V := LinearMap.eqLocus (LinearMap.mulLeft ℚ c ∘ₗ matrix_to_derivation_polynomial D.L ℚ) (LinearMap.mulRight ℚ c ∘ₗ matrix_to_derivation_polynomial D.L ℚ))
    fun ω w x q => show c * ad D.L ℚ _ = ad D.L ℚ _ * c from ext_iff_mulVec.2 fun v => ?_), fun x q => (e x).trans (u _ _ (h1 x q))⟩
  rw [ad_rat_cast w]
  simp only [← mulVec_mulVec, e]
  refine u _ _ fun z r => ?_
  simp only [ad_rat_cast w, ad_mul_vec_eq_commutator, ← mulVec_mulVec, sub_mulVec]
  rw [hg v z r, hg v _ (exists_valuation_comparison_family.1 x q z r), h2 x q z r]
variable {l : ℕ} [Fact l.Prime] {ι : ThetaOrbitSeparation D₀ D} {ω : F →+* transform_compatible D.n ℚ} {e : transform_compatible D₀.n F} {P : InvolutionPreservingRepresentation D₀.n D.n F} {j : F →+* weighted_integrality_condition l}
  {ε : transform_compatible D.n ℚ_[l]}
theorem IntegralFieldRealization.valuation_matrix_product_bound_1 (h : IntegralFieldRealization ι ω e P) (exists_valuation_comparison_family : Top.CommonFormallyEtaleHypersurfaceChart D U) {z} (n : D.lie_subspace_compatible U z) (t : U ≠ ⊤) : ∃ F₄ : Subfield F, F₄ ≠ ⊤ ∧
    ∀ i j : F →+* weighted_integrality_condition l, (∀ a ∈ F₄, i a = j a) → ∃ Θ : transform_compatible D₀.n (weighted_integrality_condition l), ∀ u ∈ U, exists_integral_regular_representation P j (coordinate_lift_mul_vec u) = Θ *ᵥ exists_integral_regular_representation P i (coordinate_lift_mul_vec u) := by
  let A : Subalgebra ℚ F :=
    { carrier := {b | ∀ u ∈ U, ω b *ᵥ u ∈ U}
      mul_mem' := fun p q u v => by rw [map_mul, ← mulVec_mulVec]; exact p _ (q u v)
      add_mem' := fun p q u v => by rw [map_add, add_mulVec]; exact add_mem (p u v) (q u v)
      algebraMap_mem' := fun q u v => by
        rw [ω.map_rat_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact U.smul_mem q v }
  let E := A.toIntermediateField fun x u => A.inv_mem_of_algebraic (x := ⟨x, u⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  let ρ := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin D.n)
  have transformed_chart_value : ∀ b x, ρ (ω b *ᵥ x) = b • ρ x := fun b x => show P *ᵥ exists_homogeneous_polynomial_over_algebra F _ = b • P *ᵥ exists_homogeneous_polynomial_over_algebra F x by
    rw [← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec, h.om, smul_mulVec]
  have pr : ∀ b, ∃ c : E, ∀ u ∈ U, ∀ x ∈ U, (ω c *ᵥ u) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = (ω b *ᵥ u) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x := fun b => by
    choose p p1 p2 using exists_orthogonal_projection_1 U fun w u => local_approximation_bound.eq_zero_of_residue_pairings n u
    simp only [sub_dotProduct, sub_eq_zero] at p2
    have q : ∀ x ∈ U, ∀ z, p (ω b *ᵥ ad D.L ℚ x *ᵥ z) = ad D.L ℚ x *ᵥ p (ω b *ᵥ z) := fun x u z => sub_eq_zero.1 (local_approximation_bound.eq_zero_of_residue_pairings n
      (sub_mem (p1 _) (exists_valuation_comparison_family.1 x u _ (p1 _))) fun a v => by
        rw [sub_dotProduct, ← p2 _ a v, ad_mul_vec_coordinates (h.option_equiv_left_rename_some b), ad_skew_adjoint, ad_skew_adjoint, ← p2 _ _ (exists_valuation_comparison_family.1 x u a v), sub_self])
    obtain ⟨c, m, r⟩ := option_equiv_marked_label exists_valuation_comparison_family (fun x => p (ω b *ᵥ x)) (fun x u z v => by
      rw [ad_mul_vec_eq_neg_swap, ← q z v, ← q x u]
      exact sub_eq_zero.1 (local_approximation_bound.eq_zero_of_residue_pairings n (sub_mem (neg_mem (p1 _)) (p1 _)) fun a w => by
        rw [sub_dotProduct, neg_dotProduct, ← p2 _ a w, ← p2 _ a w, ad_mul_vec_eq_neg_swap x, mulVec_neg, neg_dotProduct, sub_self])) fun x u z _ => q x u z
    obtain ⟨c, rfl⟩ := h.exists_common_valuation_denominator.ge (chain_matrix_conditions_iff_descends.1 m)
    exact ⟨⟨c, fun u v => (r u v).symm ▸ p1 _⟩, fun u v x w => by rw [r u v, ← p2 _ x w]⟩
  choose c hc using pr
  let M : Submodule E (complex_coordinate_condition D₀.n F) := ⟨(U.map ρ).toAddSubmonoid, fun b _ ⟨u, v, q⟩ => ⟨_, b.2 u v, q ▸ transformed_chart_value b u⟩⟩
  let B := finBasis E M
  choose u u1 mem_subfield_of_algebraic_sequence using fun k => (B k).2
  let N : InvolutionPreservingRepresentation D₀.n _ F := (Matrix.of fun k => (B k).1)ᵀ
  have integral_field_realization_norm_of_coords : ∀ b, N *ᵥ b = ∑ k, b k • (B k).1 := fun b => funext fun a => by simp [N, mulVec, dotProduct, mul_comm]
  obtain ⟨Q, q⟩ := N.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun b z => funext fun k => by_contra fun exi_122 => by
    have map_zeta_ratio_inv_action : ∑ m, ω ((b k)⁻¹ * b m) *ᵥ u m = 0 := h.lt.inj _ (show ρ _ = 0 by
      simp only [map_sum, transformed_chart_value, mem_subfield_of_algebraic_sequence, mul_smul, ← Finset.smul_sum, ← integral_field_realization_norm_of_coords]
      exact (congrArg _ z).trans (smul_zero _))
    have determinant_product_equations_of_fintype : ∑ m, ω (c ((b k)⁻¹ * b m)) *ᵥ u m = 0 := local_approximation_bound.eq_zero_of_residue_pairings n (sum_mem fun m _ => (c _).2 _ (u1 m)) fun a w => by
      rw [sum_dotProduct, Finset.sum_congr rfl fun m _ => hc _ _ (u1 m) a w, ← sum_dotProduct, map_zeta_ratio_inv_action, zero_dotProduct]
    have unit_equation_ratio_height_le := Fintype.linearIndependent_iff.1 B.linearIndependent (fun m => c ((b k)⁻¹ * b m)) (Subtype.ext (by
      have := congrArg ρ determinant_product_equations_of_fintype
      simp only [map_sum, transformed_chart_value, mem_subfield_of_algebraic_sequence, map_zero] at this
      rw [Submodule.coe_sum]
      exact this)) k
    rw [inv_mul_cancel₀ exi_122] at unit_equation_ratio_height_le
    refine B.ne_zero k (Subtype.ext ((mem_subfield_of_algebraic_sequence k).symm.trans ((congrArg ρ (local_approximation_bound.eq_zero_of_residue_pairings n (u1 k) fun a w => ?_)).trans (map_zero ρ))))
    rw [← one_mulVec (u k), ← map_one ω, ← hc 1 _ (u1 k) a w, unit_equation_ratio_height_le, ZeroMemClass.coe_zero, map_zero, zero_mulVec, zero_dotProduct])
  refine ⟨E.toSubfield, fun z => t (Submodule.eq_top_iff'.2 (frame_fraction_regularity_iff exists_valuation_comparison_family fun X w x v => ?_)), fun i j s =>
    ⟨N.map j * (LinearMap.toMatrix' Q).map i, fun x v => ?_⟩⟩
  · obtain ⟨b, rfl⟩ := h.exists_common_valuation_denominator.ge (chain_matrix_conditions_iff_descends.1 w)
    exact z.ge (Subfield.mem_top b) x v
  · have r : ρ x = N *ᵥ fun k => (B.repr ⟨ρ x, x, v, rfl⟩ k).1 := by
      rw [integral_field_realization_norm_of_coords]
      exact (congrArg Subtype.val (B.sum_repr ⟨ρ x, x, v, rfl⟩)).symm.trans (Submodule.coe_sum _ _ _)
    have p : ∀ i : F →+* weighted_integrality_condition l, exists_integral_regular_representation P i (coordinate_lift_mul_vec x) = i ∘ ρ x := fun i =>
      (congrArg _ ((homogeneous_substitution_comp (ack_lower_bounds l) x).trans (homogeneous_substitution_comp i x).symm)).trans (map_matrix_mul_vec_1 i P _).symm
    rw [p, p, ← mulVec_mulVec, ← map_matrix_mul_vec_1, LinearMap.toMatrix'_mulVec, r, show Q (N *ᵥ _) = _ from LinearMap.congr_fun q _, map_matrix_mul_vec_1]
    exact congrArg _ (funext fun k => (s _ (B.repr _ k).2).symm)
theorem exists_algebraic_scalar_factorization (s : valuative_differential_condition D) (t : IntegralMatrixLift ι) (exists_valuation_comparison_family : Top.CommonFormallyEtaleHypersurfaceChart D₀ (D₀.subobject_of_weighted_submodule y)) (n : D.lie_subspace_compatible U (aeval_eq_zero_iff_of_prime_relation ι y)) (z : U ≠ ⊥) : Top.CommonFormallyEtaleHypersurfaceChart D U := by
  have k : D₀.subobject_of_weighted_submodule y ≤ (exists_spanning_field_generators D.L U).comap ι.mulVecLin := sInf_le ⟨fun a u b v => show ι *ᵥ _ ∈ _ by
    rw [t.lie_hom_of_commutator.exists_integral_commutator_expansion]; exact spanning_generators_lie_subalgebra _ u _ v, mem_real_span_of_rational_duals.2 fun φ => lie_compatible_iff_le_normalizer.2 fun b v => by
      rw [mulVecLin_apply, ← linear_map_comp_rat_mul_vec, ← linear_map_ad_mul_vec]; exact mem_real_span_of_rational_duals.1 (n.2.2 b v) φ⟩
  have o : ∀ X ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ, ∀ a ∈ exists_spanning_field_generators D.L U, X *ᵥ a ∈ exists_spanning_field_generators D.L (map_aeval_eq_zero_of_ker_le D U) := fun X c a u => lie_compatible_iff_le_normalizer.2 ((Submodule.span_le
    (p := (map_aeval_eq_zero_of_ker_le D U).comap (ad D.L ℚ (X *ᵥ a)).mulVecLin)).2 fun _ ⟨Y, c', b, v, q⟩ => Submodule.subset_span ⟨_, chain_matrix_conditions_iff_descends.1 (mul_mem c
      (chain_matrix_conditions_iff_descends.2 c')), _, lie_compatible_iff_le_normalizer.1 u b v, by rw [q, mulVecLin_apply, ad_rat_cast c, ← mulVec_mulVec, ← ad_mul_vec_coordinates (chain_matrix_conditions_iff_descends.2 c'), mulVec_mulVec]⟩)
  refine ⟨n.2.1, ((s.2 (map_aeval_eq_zero_of_ker_le D U) fun x => lie_compatible_iff_le_normalizer.1 (t.top (K := ℚ) (fun X c => frame_fraction_regularity_iff exists_valuation_comparison_family (V := (exists_spanning_field_generators D.L (map_aeval_eq_zero_of_ker_le D U)).comap
    (X.mulVecLin ∘ₗ ι.mulVecLin)) fun Y c' a u => show X *ᵥ ι *ᵥ Y *ᵥ a ∈ exists_spanning_field_generators D.L (map_aeval_eq_zero_of_ker_le D U) from ?_) x)).resolve_left fun q => z (le_bot_iff.1 fun x u =>
      q.le (Submodule.subset_span ⟨1, chain_matrix_conditions_iff_descends.1 (one_mem _), x, u, (one_mulVec x).symm⟩))).ge⟩
  obtain ⟨Y', c'', q⟩ := t.exists_common_valuation_denominator (chain_matrix_conditions_iff_descends.1 c')
  rw [mulVec_mulVec _ ι, q, ← mulVec_mulVec, mulVec_mulVec _ X]
  exact o _ (mul_mem c (chain_matrix_conditions_iff_descends.2 c'')) _ (k u)
theorem IntegralFieldRealization.gen (ul : period_isogeny_commutes_with_congruence) (h : IntegralFieldRealization ι ω e P) (t : EtaleSolution P j ε) (pl : PadicComplexValuation D ε)
    (exists_bounded_conjugate_fields : ∀ F₄ : Subfield F, F₄ ≠ ⊤ → ∃ i : F →+* weighted_integrality_condition l, (∃ a, ‖j a‖ ≠ ‖i a‖) ∧ ∀ a ∈ F₄, i a = j a) (hy : y ∈ D₀.X)
    (exists_valuation_comparison_family : Top.CommonFormallyEtaleHypersurfaceChart D₀ (D₀.subobject_of_weighted_submodule y)) {M : ℕ} (m : 3 ≤ M) (c : M.Coprime l) : GeneralPosition_1 D M ε (aeval_eq_zero_iff_of_prime_relation ι y) := by
  obtain ⟨X, eval_eq_zero_of_aeval_eq_zero_of_indep⟩ := h.eval_eq_zero_of_aeval_eq_zero_of_indep
  obtain ⟨x⟩ := nonempty_integral_matrix_lift eval_eq_zero_of_aeval_eq_zero_of_indep h.frobenius_semilinear_generation
  have analytic_of_height_hypotheses_1 : ∀ α ∈ PeriodIsogenyData D l M, α ∈ homogeneous_gluing_base_change D.L ℚ := fun α u => base_change_iff_commutes.2 (ul D l M Fact.out m c α u)
  refine ⟨eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.1 y hy, ⟨0, fun α u => ?_⟩, fun U n z sum_vanishes_iff_on_uniqueness_sets => ?_⟩
  · rw [x.lift_unique_of_jacobian (K := ℚ) (analytic_of_height_hypotheses_1 α u.1.1) (one_mem _) ((sum_assignment_terms exists_valuation_comparison_family (app_eq_of_eq_on_unit (x.lie_hom_of_commutator.mul u.1.1.1.1) x.lie_hom_of_commutator ((rational_action_mul _ _ _).trans u.2)) fun ω w =>
      (x.exists_common_valuation_denominator w).imp fun ω' q => ⟨by rw [Matrix.mul_assoc, q.2, ← Matrix.mul_assoc, base_change_iff_commutes.1 (analytic_of_height_hypotheses_1 α u.1.1) _ q.1, Matrix.mul_assoc],
        q.2⟩).trans (Matrix.one_mul ι).symm)]
    exact ⟨one_pos, by simp, 1, 1, by simp [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le], by simp [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le]⟩
  · have transform_polynomial_pair := exists_algebraic_scalar_factorization h.cont_diff_at_smul_fderiv_apply x exists_valuation_comparison_family n.1 z
    obtain ⟨F₄, f, q⟩ := h.valuation_matrix_product_bound_1 (l := l) transform_polynomial_pair n.1 sum_vanishes_iff_on_uniqueness_sets
    obtain ⟨i, d, s⟩ := exists_bounded_conjugate_fields F₄ f
    obtain ⟨Θ, q⟩ := q i j s
    obtain ⟨G, r⟩ := ((1 - ε).mulVecLin ∘ₗ (Submodule.span ℚ_[l] (coordinate_lift_mul_vec '' (U : Set _))).subtype).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun b (z : (1 - ε) *ᵥ b.1 = 0) => Subtype.ext (by
        rw [sub_mulVec, one_mulVec, sub_eq_zero] at z
        refine z.trans ((t.ker _).1 (Eq.trans ((Submodule.span_le (p := LinearMap.eqLocus (exists_integral_regular_representation P j) (Θ.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
          exists_integral_regular_representation P i))).2 (Set.image_subset_iff.2 q) b.2) (show Θ *ᵥ exists_integral_regular_representation P i b.1 = 0 from ?_)))
        rw [z, h.ske_100 t d, mulVec_zero]))
    obtain ⟨A, Ψ, a1, a2⟩ := congruent_at_prime_intertwine transform_polynomial_pair ℚ_[l]
    obtain ⟨R, local_pair_relation, hR⟩ := SemilinearMapClass.bound_of_continuous (Ψ ∘ₗ LinearMap.mulLeftRight ℚ_[l]
      (LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ G), minpoly_eq_of_monic_irreducible _ A)) (LinearMap.continuous_of_finiteDimensional _)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt R (PrimePeriodMatrices.exists_quartic_decomposition (l := l))
    have norm_sq_mul_pow_le_sum_of_squares : ∀ g ∈ PeriodIsogenyData D l M, (∀ u ∈ U, g *ᵥ u ∈ U) → ‖(1 - ε) * comm_ring_condition.intermediate_field_of_polynomial_hypotheses ℚ_[l] g‖ ≤ 1 → ‖comm_ring_condition.intermediate_field_of_polynomial_hypotheses ℚ_[l] g‖ ≤ l ^ k := fun g u v w => by
      refine le_trans (le_of_eq (congrArg _ ((a2 _ (base_change_mem_homogeneous_gluing (analytic_of_height_hypotheses_1 g u))).symm.trans (congrArg Ψ (ext_of_mulVec_single fun a => ?_)))))
        ((hR _).trans ((mul_le_of_le_one_right local_pair_relation.le w).trans hk.le))
      rw [LinearMap.mulLeftRight_apply, ← substitution_single_one]
      simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, rat_matrix_mul_vec_scalar_extension]
      rw [show comm_ring_condition.intermediate_field_of_polynomial_hypotheses ℚ_[l] g *ᵥ _ = _ from rat_matrix_mul_vec_scalar_extension g _]
      exact (congrArg Subtype.val (LinearMap.congr_fun r ⟨_, Submodule.subset_span ⟨_, v _ (a1 _), rfl⟩⟩)).symm
    refine ⟨k, fun α u => ?_⟩
    obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := (PrimePeriodMatrices.padic_transform_and_inverse_bounds pl).1 u.1
    refine (PrimePeriodMatrices.ideal_point_iff_norm_bounds u1).2 ⟨norm_sq_mul_pow_le_sum_of_squares α u1 (fun a v => u.2.le ⟨a, v, rfl⟩) mem_subfield_of_algebraic_sequence, norm_sq_mul_pow_le_sum_of_squares _ (PrimePeriodMatrices.doubled_coordinates_bound u1) (fun a v => ?_) triple_sub_one_mul_eq_zero⟩
    obtain ⟨b, w, rfl⟩ := u.2.ge v
    rwa [mulVecLin_apply, mulVec_mulVec, nonsing_inv_mul _ u1.2.1.choose_spec.2.1.isUnit, one_mulVec]
end finite_scale_index.E7
