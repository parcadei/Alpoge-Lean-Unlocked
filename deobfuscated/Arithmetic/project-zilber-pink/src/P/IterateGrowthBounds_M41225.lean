import P.SubspaceDivisorData_M15231
import P.NormSqMulPowLeSumOfSquares_M17573
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.MatrixIdeal_1
open Matrix Complex Filter Topology finite_scale_index.L PolynomialMatrixEvaluation_1
variable {D : IsHypersurfacePresentation} {e : transform_compatible D.n ℝ}

theorem conjugate_commutation_criterion (f670928 : analytic_continuity_condition_6) (h : admissible_transform D e) : ind_102 e := ⟨(f670928 D e h).1, fun v => Matrix.map_injective ofReal_injective (by
    have := ((f670928 D e h).2.1 (block_mem_lie_algebra_iff v)).1
    rw [← complexify_mul_vec_1, ad_complexification, ad_complexification] at this
    exact (Matrix.map_mul (f := ofRealHom)).trans this), MatrixNorms_1.ad_mul_intertwiner f670928 h⟩
theorem exists_bounded_galois_extension (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (D : IsHypersurfacePresentation) : ∃ V, D.ultrafilter_bounded V D.y₀ ∧ D.analytic_sequence_of_auxiliary_hypotheses V D.y₀ = D.X := by
  obtain ⟨V, -, t, s⟩ := (lie_normalizer_reduction_1 D ⊤ D.y₀).1 ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩
  exact ⟨V, t, s.trans (Set.ext fun _ => ⟨And.left, fun m => ⟨m, mem_derivation_residue_set_top⟩⟩)⟩
theorem weierstrass_invariants_and_torsion_mem (el : orthogonal_splitting_polynomial_estimate) (h : admissible_transform D e) {V} (t : D.ultrafilter_bounded V D.y₀) (s : D.analytic_sequence_of_auxiliary_hypotheses V D.y₀ = D.X) (x) : e *ᵥ x ∈ derivation_residue_set V :=
  Submodule.span_le.2 (fun y hy => derivation_residue_set_le_iff.2 ((el D).2.2.2.2 V t s y hy).1 (small_range_sequence_of_det hy).2.2) (h.2 x).1
theorem exists_spanning_families_of_power_bound (h : admissible_transform D e) : Algebra.adjoin ℝ (Set.range fun x => ad D.L ℝ (e *ᵥ x)) = Algebra.adjoin ℝ (ad D.L ℝ '' D.X) :=
  le_antisymm (Algebra.adjoin_le (by
    rintro _ ⟨x, rfl⟩
    exact Submodule.span_le (p := (Subalgebra.toSubmodule (Algebra.adjoin ℝ (ad D.L ℝ '' D.X))).comap (matrix_to_derivation_polynomial D.L ℝ)) |>.2
      (fun y hy => Algebra.subset_adjoin (R := ℝ) ⟨y, hy, rfl⟩) (h.2 x).1))
    (Algebra.adjoin_mono (by rintro _ ⟨y, hy, rfl⟩; exact ⟨y, congrArg _ (h.1 y hy)⟩))
theorem exists_generic_point_of_prime (f670928 : idempotent_component_hom) (real_matrix_estimate_1 : analytic_continuity_condition_6) (el : orthogonal_splitting_polynomial_estimate) (h : admissible_transform D e) (K : Type) [CommRing K] [Algebra ℝ K] [Algebra ℚ K] {g} (a : rational_transform_condition_1 D g) :
    minpoly_eq_of_monic_irreducible K g * e.map (algebraMap ℝ K) = e.map (algebraMap ℝ K) * minpoly_eq_of_monic_irreducible K g := by
  obtain ⟨e', i, -, b, -⟩ := f670928 D
  have := congrArg (algebraMap ℝ K).mapMatrix (b _ ((el D).2.1 g a).2.1)
  rwa [map_mul, map_mul, ← MatrixNorms_1.admissible_transform_unique real_matrix_estimate_1 h i, show exists_positive_trace_ratio g = minpoly_eq_of_monic_irreducible ℝ g from rfl, map_rational_matrix_scalar_extension] at this

theorem analytic_matrix_neighborhood (f670928 : idempotent_component_hom) (real_matrix_estimate_1 : analytic_continuity_condition_6) (el : orthogonal_splitting_polynomial_estimate) (fx : valuation_extension_hypothesis_5) (exists_ring_maps_with_nilpotent_images : fixed_point_of_field_action_compatibility) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (he : admissible_transform D e) {K : Type} [CommRing K] [Algebra ℝ K]
    [Algebra ℚ K] {c U} (cm : D.complex_matrix_function_condition c) (hU : U ∈ 𝓝[D.X] c) {p} (hp : p = e.map (algebraMap ℝ K)) (η : complex_coordinate_condition D.n ℝ → transform_compatible D.n K)
    (h1 : ∀ q ∈ U, N.ProductFieldAutomorphism D (η q) ∧ η q * p = p * η q) (h2 : ∀ g, rational_transform_condition_1 D g → ∀ q ∈ U, exists_positive_trace_ratio g *ᵥ q ∈ U → exists_positive_trace_ratio g *ᵥ c ∈ U →
      η (exists_positive_trace_ratio g *ᵥ q) * minpoly_eq_of_monic_irreducible K g * (η q)⁻¹ * p = η (exists_positive_trace_ratio g *ᵥ c) * minpoly_eq_of_monic_irreducible K g * (η c)⁻¹ * p) :
    ∃ u, N.ProductFieldAutomorphism D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧
      ∀ g, rational_transform_condition_1 D g → U ∈ 𝓝[D.X] (exists_positive_trace_ratio g *ᵥ c) → η (exists_positive_trace_ratio g *ᵥ c) * minpoly_eq_of_monic_irreducible K g * (η c)⁻¹ * u * p = u * minpoly_eq_of_monic_irreducible K g * p := by
  obtain ⟨V, t, s⟩ := exists_bounded_galois_extension lie_normalizer_reduction_1 D
  have h_loc_11205 : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  have nat_matrix_to_real := conjugate_commutation_criterion real_matrix_estimate_1 he
  have submodule_size_bound : ind_102 p := hp ▸ nat_matrix_to_real.map (algebraMap ℝ K)
  have G : ∀ g, rational_transform_condition_1 D g → minpoly_eq_of_monic_irreducible K g * p = p * minpoly_eq_of_monic_irreducible K g := fun g a => hp ▸ exists_generic_point_of_prime f670928 real_matrix_estimate_1 el he K a
  have C : ∀ g, rational_transform_condition_1 D g → ∀ q ∈ U, ∀ q' ∈ U, η q' * minpoly_eq_of_monic_irreducible K g * (η q)⁻¹ * p = p * (η q' * minpoly_eq_of_monic_irreducible K g * (η q)⁻¹) := fun g a q m q' m' => by
    rw [mul_assoc, inv_comp_mem_coefficient_space (h1 q m).1 (h1 q m).2, ← mul_assoc, mul_assoc (η q'), G g a, ← mul_assoc, (h1 q' m').2]
    simp only [mul_assoc]
  refine exists_primitive_root_and_splitting el exists_ring_maps_with_nilpotent_images fx t s nat_matrix_to_real (weierstrass_invariants_and_torsion_mem el he t s) cm hU hp G {1} (fun b hb k => ?_) (fun g => η (exists_positive_trace_ratio g *ᵥ c) * minpoly_eq_of_monic_irreducible K g * (η c)⁻¹) fun g a m =>
    ⟨matrix_map_action_mul_1 (matrix_map_action_mul_1 (h1 _ m).1 (product_field_automorphism_map_1 (algebraMap ℚ K) (product_field_automorphism_of_rational el a))) (inv_action_action_eq_self (h1 c h_loc_11205).1), C g a c h_loc_11205 _ m, fun g' a' m' m'' => ?_,
      fun q hq f => ?_⟩
  · obtain ⟨e', i, -, -, n⟩ := f670928 D
    rw [← MatrixNorms_1.admissible_transform_unique real_matrix_estimate_1 he i, ← exists_spanning_families_of_power_bound he] at n
    refine (n V t s).2 b hb fun b' hb' => ?_
    have := k 1 rfl b' hb'
    rwa [one_mul, nat_matrix_to_real.adjoint_commutator_estimate (Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) hb'), mul_assoc, trace_mul_comm] at this
  · rw [matrix_transform_mul_1, ← mulVec_mulVec] at m'' ⊢
    rw [mul_assoc _ _ p, mul_assoc (_ * _ * _) _ p, C g' a' c h_loc_11205 _ m', ← mul_assoc _ p, ← h2 g a _ m' m'' m, mul_assoc _ p,
      ← C g' a' c h_loc_11205 _ m', map_mul]
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ (h1 _ m').1.1]
  · have k := h2 g a q hq (f.symm ▸ hq) m
    rw [f] at k
    refine ⟨fun ε i => ?_, fun x _ => ⟨_, SubspaceDivisorData.conj submodule_size_bound (h1 q hq).1 (h1 q hq).2 (by rw [mul_assoc, G g a]) (by
      rw [mul_assoc _ _ p, C g a c h_loc_11205 _ m]) ?_ (SubspaceDivisorData.self submodule_size_bound (G g a).symm)⟩⟩
    · rw [i, Matrix.map_one _ (map_zero _) (map_one _), one_mul, one_mul, ← k, C g a q hq q hq, ← mul_assoc, ← mul_assoc,
        ← (h1 q hq).2, trace_mul_comm, mul_assoc (η q), nonsing_inv_mul_cancel_left _ _ (h1 q hq).1.1, hp, ← map_rational_matrix_scalar_extension (F := ℝ),
        AddMonoidHom.map_trace (algebraMap ℝ K)]
      exact congrArg trace (map_mul (algebraMap ℝ K).mapMatrix _ _).symm
    · rw [← C g a c h_loc_11205 _ m, ← k, C g a q hq q hq, mul_assoc, nonsing_inv_mul_cancel_right _ _ (h1 q hq).1.1, ← mul_assoc,
        ← (h1 q hq).2, mul_assoc]

variable {ι : Type} (𝓕 : Filter ι)
def IterateGrowthBounds : Subalgebra ℝ (ι → ℂ) where
  carrier := {f | ∃ a, Tendsto f 𝓕 (𝓝 a)}
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩
  algebraMap_mem' := fun r => ⟨r, tendsto_const_nhds⟩
def growth_ideal : Ideal (IterateGrowthBounds 𝓕) where
  carrier := {f | ∀ᶠ i in 𝓕, f.1 i = 0}
  add_mem' := fun a b => (a.and b).mono fun i k => (congrArg₂ (· + ·) k.1 k.2).trans (add_zero 0)
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' := fun c _ a => a.mono fun i k => (congrArg (c.1 i * ·) k).trans (mul_zero _)
def coordinate_evaluation (i : ι) : IterateGrowthBounds 𝓕 →+* ℂ := (Pi.evalRingHom _ i).comp (IterateGrowthBounds 𝓕).val.toRingHom
abbrev mk := Ideal.Quotient.mk (growth_ideal 𝓕)
variable {𝓕} {n : ℕ}
theorem map_sub_sum_zsmul (A B : transform_compatible n (IterateGrowthBounds 𝓕)) : (mk 𝓕).mapMatrix A = (mk 𝓕).mapMatrix B ↔
    ∀ᶠ i in 𝓕, (coordinate_evaluation 𝓕 i).mapMatrix A = (coordinate_evaluation 𝓕 i).mapMatrix B := by
  simp only [← Matrix.ext_iff, eventually_all]
  exact forall₂_congr fun a b => Ideal.Quotient.eq.trans (eventually_congr (.of_forall fun i => sub_eq_zero))
theorem lift {M : ι → transform_compatible n ℂ} {a} (h : Tendsto M 𝓕 (𝓝 a)) : ∃ A : transform_compatible n (IterateGrowthBounds 𝓕), ∀ i, (coordinate_evaluation 𝓕 i).mapMatrix A = M i :=
  ⟨of fun j k => ⟨(M · j k), _, tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h j) k⟩, fun _ => rfl⟩
theorem uniform_bound_of_projective_generators (A : transform_compatible n (IterateGrowthBounds 𝓕)) : ∃ a, Tendsto (fun i => (coordinate_evaluation 𝓕 i).mapMatrix A) 𝓕 (𝓝 a) :=
  ⟨of fun j k => (A j k).2.choose, tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => (A j k).2.choose_spec⟩
theorem lie_bracket_intertwining (a : transform_compatible n (IterateGrowthBounds 𝓕 ⧸ growth_ideal 𝓕)) : ∃ A, (mk 𝓕).mapMatrix A = a :=
  ⟨a.map (Function.surjInv Ideal.Quotient.mk_surjective), Matrix.ext fun _ _ => Function.surjInv_eq _ _⟩
theorem map_lie_automorphism_iff {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : transform_compatible D.n R) : SurjectiveParabolicLieEndomorphism D.L (f.mapMatrix A) ↔ ∀ j,
    f.mapMatrix (A * ad D.L R (Pi.single j 1)) = f.mapMatrix (ad D.L R (A *ᵥ Pi.single j 1) * A) := by
  simp only [map_mul, map_matrix_ad, ← map_matrix_mul_vec_1, map_combined_theta_data]
  refine ⟨fun h j => h _, fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, ad_sum_1, ad_smul_of_comm_ring, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h]
theorem eval_weighted_degree_sum (A : transform_compatible D.n (IterateGrowthBounds 𝓕)) : SurjectiveParabolicLieEndomorphism D.L ((mk 𝓕).mapMatrix A) ↔ ∀ᶠ i in 𝓕, SurjectiveParabolicLieEndomorphism D.L ((coordinate_evaluation 𝓕 i).mapMatrix A) := by
  simp only [map_lie_automorphism_iff, map_sub_sum_zsmul, eventually_all]
theorem map_rational_transform {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S) (g : transform_compatible n ℚ) :
    f.mapMatrix (minpoly_eq_of_monic_irreducible R g) = minpoly_eq_of_monic_irreducible S g := Matrix.ext fun _ _ =>
  DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)) _
theorem tendsto_inv_one {M : ι → transform_compatible n ℂ} (h : Tendsto M 𝓕 (𝓝 1)) : Tendsto (fun i => (M i)⁻¹) 𝓕 (𝓝 1) := by
  have := (continuousAt_matrix_inv (1 : transform_compatible n ℂ) (by rw [det_one]; exact NormedRing.inverse_continuousAt (1 : ℂˣ))).tendsto.comp h
  rwa [inv_one] at this

theorem arg (f670928 : idempotent_component_hom) (real_matrix_estimate_1 : analytic_continuity_condition_6) (el : orthogonal_splitting_polynomial_estimate) (fx : valuation_extension_hypothesis_5) (exists_ring_maps_with_nilpotent_images : fixed_point_of_field_action_compatibility) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) : eventual_transformed_matrix_identity := by
  intro D e ι 𝓕 h c he cm U hU UX h1 h2
  rcases eq_or_neBot 𝓕 with rfl | nb
  · exact ⟨fun _ => 1, tendsto_bot, eventually_bot, fun _ _ _ => eventually_bot⟩
  have h_loc_11205 : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  choose! H hH using fun q m => lift (h1 q m).1
  choose! H' h_le_7456 using fun q m => lift (tendsto_inv_one (h1 q m).1)
  obtain ⟨E, e1, e2⟩ : ∃ E : transform_compatible D.n (IterateGrowthBounds 𝓕), (∀ i, (coordinate_evaluation 𝓕 i).mapMatrix E = e.map ofReal) ∧
    (mk 𝓕).mapMatrix E = e.map (algebraMap ℝ _) := ⟨e.map (algebraMap ℝ _), fun _ => rfl, rfl⟩
  have bracket_quadratic_form_le : ∀ g, minpoly_eq_of_monic_irreducible ℂ g = intermediate_field_of_polynomial_hypotheses D g := fun g => Matrix.ext fun _ _ => (ofReal_ratCast _).symm
  have ist_101 : ∀ q ∈ U, (mk 𝓕).mapMatrix (H q) * (mk 𝓕).mapMatrix (H' q) = 1 := fun q m => by
    rw [← map_mul, ← map_one (mk 𝓕).mapMatrix, map_sub_sum_zsmul]
    exact (h1 q m).2.mono fun i k => by rw [map_mul, map_one, hH q m, h_le_7456 q m, mul_nonsing_inv _ k.1.1]
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := analytic_matrix_neighborhood f670928 real_matrix_estimate_1 el fx exists_ring_maps_with_nilpotent_images lie_normalizer_reduction_1 he cm hU e2 (fun q => (mk 𝓕).mapMatrix (H q))
    (fun q m => ⟨⟨isUnit_det_of_right_inverse (ist_101 q m), (eval_weighted_degree_sum _).2 ((h1 q m).2.mono fun i k => (hH q m i).symm ▸ k.1.2)⟩, by
      rw [← map_mul, ← map_mul, map_sub_sum_zsmul]
      exact (h1 q m).2.mono fun i k => by rw [map_mul, map_mul, hH q m, e1, k.2]⟩) fun g a q m m' m'' => by
      rw [inv_eq_right_inv (ist_101 q m), inv_eq_right_inv (ist_101 c h_loc_11205), ← map_rational_transform (mk 𝓕)]
      simp only [← map_mul, map_sub_sum_zsmul]
      exact (h2 g a q m m' m'').mono fun i k => by simp only [map_mul, hH _ m', hH _ m'', h_le_7456 q m, h_le_7456 c h_loc_11205, e1, map_rational_transform, bracket_quadratic_form_le, k]
  obtain ⟨v, wed_100⟩ := lie_bracket_intertwining u⁻¹
  obtain ⟨u, rfl⟩ := lie_bracket_intertwining u
  obtain ⟨a, ha⟩ := uniform_bound_of_projective_generators u
  obtain ⟨b, hb⟩ := uniform_bound_of_projective_generators v
  have v0 := mul_nonsing_inv _ u1.1
  rw [← wed_100, ← map_mul, ← map_one (mk 𝓕).mapMatrix, map_sub_sum_zsmul] at v0
  rw [← map_mul, ← map_mul, map_sub_sum_zsmul] at mem_subfield_of_algebraic_sequence
  rw [← map_one (mk 𝓕).mapMatrix, ← map_sub, ← map_mul, map_sub_sum_zsmul] at triple_sub_one_mul_eq_zero
  have v1 := (eval_weighted_degree_sum _).1 u1.2
  simp only [map_mul, map_sub, map_one, e1] at v0 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero
  have le_mul_pow_succ_of_div_le : ∀ g, rational_transform_condition_1 D g → U ∈ 𝓝[D.X] (exists_positive_trace_ratio g *ᵥ c) → ∀ᶠ i in 𝓕, h (exists_positive_trace_ratio g *ᵥ c) i * intermediate_field_of_polynomial_hypotheses D g * (h c i)⁻¹ * (coordinate_evaluation 𝓕 i).mapMatrix u *
      e.map ofReal = (coordinate_evaluation 𝓕 i).mapMatrix u * intermediate_field_of_polynomial_hypotheses D g * e.map ofReal := fun g k m => by
    have := u4 g k m
    rw [inv_eq_right_inv (ist_101 c h_loc_11205), ← map_rational_transform (mk 𝓕)] at this
    simp only [← map_mul, map_sub_sum_zsmul] at this
    simpa only [map_mul, hH _ (mem_of_mem_nhdsWithin (((el D).2.1 g k).2.1.2 c cm.1) m), h_le_7456 c h_loc_11205, e1, map_rational_transform, bracket_quadratic_form_le] using this
  refine ⟨_, ?_, (v0.and (v1.and mem_subfield_of_algebraic_sequence)).mono fun i k => ⟨⟨isUnit_det_of_right_inverse k.1, k.2.1⟩, k.2.2⟩, le_mul_pow_succ_of_div_le⟩
  have a2 := tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) (ha.const_mul _) mem_subfield_of_algebraic_sequence
  have a3 := tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) tendsto_const_nhds triple_sub_one_mul_eq_zero
  obtain ⟨V, t, s⟩ := exists_bounded_galois_extension lie_normalizer_reduction_1 D
  have nat_matrix_to_real := conjugate_commutation_criterion real_matrix_estimate_1 he
  have le_one_sub_inv_mul : a * e.map ofReal = e.map ofReal := (exists_ring_maps_with_nilpotent_images D V ℝ ℂ e t s nat_matrix_to_real.id (fun x => ⟨nat_matrix_to_real.l x, nat_matrix_to_real.r x, weierstrass_invariants_and_torsion_mem el he t s x⟩) c cm.1 _
    self_mem_nhdsWithin _ (((continuous_id.matrix_mulVec continuous_const).tendsto' 1 c (one_mulVec c)).eventually
      (eventually_nhdsWithin_iff.1 (eventually_mem_nhdsWithin_iff.2 hU)))).1 a
    ⟨isUnit_det_of_right_inverse (tendsto_nhds_unique_of_eventuallyEq (ha.mul hb) tendsto_const_nhds v0), fun x =>
      tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) (((((matrix_to_derivation_polynomial D.L ℂ).continuous_of_finiteDimensional.comp
        (continuous_id.matrix_mulVec continuous_const)).tendsto a).comp ha).mul ha) (v1.mono fun i k => k x)⟩
    (fun α ⟨⟨y, _, x, k⟩, o⟩ => by
      have x1 := ((el D).2.1 α k.1).2.1.2 c cm.1
      have := tendsto_nhds_unique_of_eventuallyEq (((((h1 _ (mem_of_mem_nhdsWithin x1 (o x1))).1.mul_const _).mul
        (tendsto_inv_one (h1 c h_loc_11205).1)).mul ha).mul_const _) ((ha.mul_const _).mul_const _) (le_mul_pow_succ_of_div_le α k.1 (o x1))
      have g : minpoly_eq_of_monic_irreducible ℂ α * e.map ofReal = e.map ofReal * minpoly_eq_of_monic_irreducible ℂ α := exists_generic_point_of_prime f670928 real_matrix_estimate_1 el he ℂ k.1
      show a * (e.map ofReal * minpoly_eq_of_monic_irreducible ℂ α) = e.map ofReal * minpoly_eq_of_monic_irreducible ℂ α * a
      rw [← g, mul_assoc, ← a2, bracket_quadratic_form_le, ← mul_assoc, ← this, one_mul, mul_one, mul_assoc]) a2
  rwa [show a = 1 by rw [mul_sub, mul_one, le_one_sub_inv_mul] at a3; exact sub_left_injective a3] at ha

end finite_scale_index.analytic_matrix_data.MatrixIdeal_1
