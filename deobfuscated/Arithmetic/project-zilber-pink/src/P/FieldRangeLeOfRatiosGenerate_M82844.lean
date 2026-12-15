import P.RootCorootSpan_M64872
import P.EquivariantDomainMap_M96860
import P.ExistsGeometricBoundOfGenerators_M57893
import P.CompareCompatibleMatrixImages_M35072
import P.FinrankAdjoinLeCardOfGaloisLabels_M76011

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.joint_observable_filtration
open Matrix finite_scale_index.L finite_scale_index.RankedValueSpace
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)

variable {n l : ℕ} {L : IntegralLieBracket n} {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} {x : complex_coordinate_condition D.n ℝ}
theorem linear_independent_algebraic_base_change (h : (scaled_mul_mem_filtration L ℚ).det ≠ 0) : LieStructureConstants L.c := ⟨fun _ _ => ad_mul_vec_eq_neg_swap, fun _ _ => ad_mul_vec_eq_commutator, fun K _ _ y e => eq_zero_of_mulVec_eq_zero (M := scaled_mul_mem_filtration L K) (by
  rw [show scaled_mul_mem_filtration L K = (algebraMap ℚ K).mapMatrix (scaled_mul_mem_filtration L ℚ) by ext; simp [scaled_mul_mem_filtration], ← RingHom.map_det]
  exact (map_ne_zero _).2 h) (funext fun i => by simpa using (dot_killing_mul_vec_eq_trace_2 _ y).trans (e (Pi.single i 1)))⟩
theorem field_range_le_of_ratios_generate (h : x ∈ D.X) : x ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ h
theorem lie_structure_constants_of_mem (h : x ∈ D.X) : LieStructureConstants D.L.c := linear_independent_algebraic_base_change (killing_det_ne_zero (field_range_le_of_ratios_generate h))
theorem map_ad_intertwining {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g : transform_compatible n R} (h : SurjectiveParabolicLieEndomorphism L g) : SurjectiveParabolicLieEndomorphism L (g.map φ) := fun y => by
  rw [pi_eq_sum_univ' y]
  simp only [mulVec_sum, mulVec_smul, ad_sum_1, ad_smul_of_comm_ring, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have := congrArg (Matrix.map · φ) (h (Pi.single i 1))
  simp only [Matrix.map_mul] at this
  rw [show Pi.single i 1 = φ ∘ Pi.single i 1 from funext fun a => by simp [Pi.single_apply, apply_ite φ], ← map_mul_vec]
  exact (congrArg _ (map_matrix_ad (c := L.c) φ _).symm).trans (this.trans (congrArg (· * _) (map_matrix_ad (c := L.c) φ _)))
theorem norm_bound_operator_action (h : root_coordinate_condition_2 D 𝔱 x) : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, complex_structure_intertwine_1 D.L.c ℚ a *ᵥ b = 0 := fun a p b q => (h.2 b).1 q a p
theorem exists_spanning_field_generators (h : root_coordinate_condition_2 D 𝔱 x) (z) (e : ∀ a ∈ 𝔱, complex_structure_intertwine_1 D.L.c ℚ a *ᵥ z ∈ 𝔱) : z ∈ 𝔱 := (h.2 z).2 fun a p => by_contra fun q => by
  have m : ad D.L ℚ a *ᵥ z ∈ 𝔱 := e a p
  have com_109 : (ad D.L ℚ a *ᵥ z) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ ad D.L ℚ a *ᵥ z = 0 := by
    rw [ad_skew_adjoint, (h.2 _).1 m a p, mulVec_zero, dotProduct_zero, neg_zero]
  generalize ad D.L ℚ a *ᵥ z = w at q m com_109
  have shifted_commutator_sandwich_eq_zero : ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field w = 0 := by
    rw [ad_mul_vec_eq_neg_swap, neg_eq_zero]
    exact ad_mem_of_mem_derivation_residue (W := ⊥) (fun b r => by rw [real_ad_rat, (h.2 b).1 r w m]; exact funext fun _ => Rat.cast_zero) x h.1.2.2
  have := (field_range_le_of_ratios_generate h.1.1).2.dotProduct_mulVec_pos (x := cartier_operator_of_perfect_field w) fun t => q (funext fun i => Rat.cast_eq_zero.1 (congrFun t i))
  rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, shifted_commutator_sandwich_eq_zero, mulVec_zero, smul_zero, add_zero,
    one_mulVec, star_trivial, dotProduct_neg, show cartier_operator_of_perfect_field w ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ cartier_operator_of_perfect_field w = (w ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ w : ℚ) by
      simp [cartier_operator_of_perfect_field, scaled_mul_mem_filtration, mulVec, dotProduct], com_109] at this
  simp at this
theorem split_frame_polynomial_bound {F : Type} [Field F] [CharZero F] {g : transform_compatible n F} (h : LieStructureConstants L.c) (a : rational_transform_condition L g) :
    g.map (algebraMap F (AlgebraicClosure F)) ∈ LocalSiegelChart _ L.c :=
  Submonoid.closure_le.2 (by rintro _ ⟨x, b, rfl⟩; exact h.continuous_symplectic_family_aux b) a
theorem transform_compatible_subspace (h : root_coordinate_condition_2 D 𝔱 x) {δ} (hm : SurjectiveParabolicLieEndomorphism D.L δ) (u : δ.det ≠ 0) (fx : ∀ a ∈ 𝔱, δ *ᵥ a = a)
    (weierstrass_invariants_and_torsion_mem : ∀ m : ℕ, 0 < m → ∀ a, δ ^ m *ᵥ a = a → a ∈ 𝔱) (F : Type) [Field F] [CharZero F] (g : transform_compatible D.n F) (i : rational_transform_condition D.L g)
    (r : g * δ.map (algebraMap ℚ F) = δ.map (algebraMap ℚ F) * g) (a) (m : a ∈ 𝔱) : g *ᵥ (algebraMap ℚ F ∘ a) = algebraMap ℚ F ∘ a := by
  have q := lie_structure_constants_of_mem h.1.1
  obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ := q.coefficient_property_of_finite_expansion 𝔱 (norm_bound_operator_action h) (exists_spanning_field_generators h)
  replace i := split_frame_polynomial_bound q i
  obtain ⟨k, _, _, _, ψ, i⟩ : ∃ (k : Type) (_ : Field k) (_ : CharZero k) (_ : IsAlgClosed k) (ψ : F →+* k), g.map ψ ∈ LocalSiegelChart k D.L.c :=
    ⟨_, _, inferInstance, inferInstance, _, i⟩
  have e : ψ.comp (algebraMap ℚ F) = algebraMap ℚ k := Subsingleton.elim _ _
  have := q.germ_bound_of_invertible_intertwiner (t := algebraMap ℚ k ∘ t) (δ := δ.map (algebraMap ℚ k)) (v := algebraMap ℚ k ∘ a) (by rw [← map_matrix_ad]; exact matrix_submodule_bound_combined.map _)
    (fun u v a b => q.annihilation_scalar_extension (norm_bound_operator_action h) u (kernel_mem_scalar_extension t2 (by rwa [map_matrix_ad])) v (kernel_mem_scalar_extension t2 (by rwa [map_matrix_ad]))) (map_ad_intertwining _ hm)
    ((algebraMap ℚ k).map_det δ ▸ (map_ne_zero _).2 u :)
    (fun v a => by rw [← theta_level_iff_smul, ← map_matrix_sub_one]; exact eval_eq_zero_of_aeval_eq_zero_of_indep (fun v b => theta_level_iff_smul.2 (fx v (t2 v b))) v (by rwa [map_matrix_ad]))
    (fun j eventually_eq_of_equal_invariants v a => by
      rw [← map_matrix_ad]
      exact eval_eq_zero_of_aeval_eq_zero_of_indep (fun v b => norm_bound_operator_action h t t1 v (weierstrass_invariants_and_torsion_mem j eventually_eq_of_equal_invariants v (theta_level_iff_smul.1 b))) v (by rwa [map_matrix_sub_one, Matrix.map_pow])) i
    (by rw [← e]; exact Matrix.map_mul.symm.trans ((congrArg (Matrix.map · ψ) r.symm).trans Matrix.map_mul))
    (by rw [← map_matrix_ad, exi_145, norm_bound_operator_action h t t1 a m])
  rw [← e, ← theta_level_iff_smul, ← map_matrix_sub_one] at this
  exact theta_level_iff_smul.1 ((exi_145 ψ).1 this)
theorem germ_bound_of_invertible_intertwiner : intermediate_field_property_1 := fun D 𝔱 x h => ⟨fun δ a b => transform_compatible_subspace h a.1.1 a.2.1 a.2.2 b, by
  have q := lie_structure_constants_of_mem h.1.1
  obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ := q.coefficient_property_of_finite_expansion 𝔱 (norm_bound_operator_action h) (exists_spanning_field_generators h)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose z hz using hb
  have exi_122 : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)
  have e : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z = ((b : ℤ) : ℚ) • t := funext fun i => (hz i).trans (zsmul_eq_mul _ _)
  refine ⟨z, e ▸ 𝔱.smul_mem _ t1, ?_⟩
  rw [e, ad_smul_of_comm_ring]
  refine (Fintype.card_fin _).ge.trans ((matrix_submodule_bound_combined.smul exi_122).finrank_adjoin_le_card_of_galois_labels (fun v p => t2 v ?_) ((eq_or_ne t 0).imp (fun p => ?_) fun p => ⟨t, p, ?_⟩))
  · rwa [smul_mulVec, smul_eq_zero_iff_right exi_122] at p
  · rw [p, complex_structure_intertwine_apply, map_zero, smul_zero]
  · rw [smul_mulVec, q.fderiv_chart_comp_symm, smul_zero]⟩
theorem torsion_estimate_of_differential : exists_period_pairing_of_finite_orbit := fun D 𝔱 x h => by
  obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ := (lie_structure_constants_of_mem h.1.1).coefficient_property_of_finite_expansion 𝔱 (norm_bound_operator_action h) (exists_spanning_field_generators h)
  refine ⟨t, t1, fun F _ _ g a b => GermExpressionBound.cont_diff_and_polynomial_of_linear_generators (A := complex_structure_intertwine_1 D.L.c F (algebraMap ℚ F ∘ t)) (by rw [← map_matrix_ad]; exact matrix_submodule_bound_combined.map _) ?_ fun v p =>
    theta_level_iff_smul.1 (mul_vec_zero_on_extension (fun y r => theta_level_iff_smul.2 (b y r)) (kernel_mem_scalar_extension t2 (by rwa [map_matrix_ad])))⟩
  have := a.2 (le_iterate_succ_of_le_cube F t)
  rw [b t t1] at this
  exact this.symm
theorem exists_uniform_power_kernel_bound (weighted_projectors_mul_inverse : has_prescribed_valuation_exponents.field_extension_polynomial_condition) : fixed_space_and_image_decomposition := fun D y hy d δ F _ _ hk tr i c => by
  obtain ⟨-, ⟨hm, -⟩, β, -, -, e, -⟩ := hk
  have u : δ.det ≠ 0 := left_ne_zero_of_mul ((det_mul δ β).symm.trans_ne (by rw [e, det_one]; exact one_ne_zero))
  obtain ⟨s, M, M0, f, z⟩ := (lie_structure_constants_of_mem hy).exists_uniform_power_kernel_bound hm u (weighted_projectors_mul_inverse D y hy δ hm u tr).2.1
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {R : Type} [CommRing R] {g : transform_compatible D.n R} {a} (m : ℕ), g *ᵥ a = a → g ^ m *ᵥ a = a := fun m p => by
    induction m with
    | zero => rw [pow_zero, one_mulVec]
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, p, ih]
  have hp : ∀ m : ℕ, SurjectiveParabolicLieEndomorphism D.L (δ ^ m) := fun m => by
    induction m with
    | zero => exact fun x => by simp
    | succ m ih => rw [pow_succ]; exact ih.mul hm
  have c' : ∀ a ∈ LinearMap.ker (δ ^ M - 1).mulVecLin, ∀ b ∈ LinearMap.ker (δ ^ M - 1).mulVecLin, ad D.L ℚ a *ᵥ b = 0 :=
    fun a p b q => c M M0 a b (theta_level_iff_smul.1 p) (theta_level_iff_smul.1 q)
  have h : root_coordinate_condition_2 D (LinearMap.ker (δ ^ M - 1).mulVecLin) y := ⟨⟨hy, fun a p b q => c' a p b q ▸ zero_mem _,
    mem_real_span_of_rational_duals.2 fun φ => theta_level_iff_smul.2 (exists_uniform_valuation_bound_of_is_algebraic M ((linear_map_comp_rat_mul_vec φ δ y).symm.trans (congrArg _ tr)))⟩, fun b => ⟨fun q a p => c' a p b q, z b⟩⟩
  have k := fun a p => transform_compatible_subspace h (hp M) (by rw [det_pow]; exact pow_ne_zero _ u) (fun a => theta_level_iff_smul.1)
    (fun m m0 a p => f (M * m) (mul_pos M0 m0) a (theta_level_iff_smul.2 (by rwa [pow_mul]))) F (δ.map (algebraMap ℚ F)) i
    (by rw [← Matrix.map_mul, ← Matrix.map_mul, ← pow_succ, ← pow_succ']) a p
  refine ⟨_, h, fun m m0 => ⟨fun a => ⟨fun p => f m m0 a (theta_level_iff_smul.2 p), fun p => exists_uniform_valuation_bound_of_is_algebraic m ?_⟩, fun x => ?_⟩⟩
  · exact theta_level_iff_smul.1 ((exi_145 (algebraMap ℚ F)).1 (by rw [map_matrix_sub_one, theta_level_iff_smul]; exact k a p))
  · obtain ⟨a, w, p, q⟩ := weighted_monomial_mem (s m) x
    exact ⟨a, f m m0 a p, w, q⟩

open growth_subalgebra
variable {H : WeightedLieBasis n l} {F : Type} [Field F] [CharZero F] {g : transform_compatible n F}
theorem exists_factorial_unit_threshold_of_std (σ : Std H) (R : Type) [CommRing R] [Algebra ℚ R] : SeparatedWeightHypotheses H R ∧ binary_lie_comparison_property.SeparatedWeightBounds H R ∧ ConvexEquivariantParametrization H R :=
  have u : ∀ c : ℕ, IsUnit (c.factorial : R) := fun c =>
    map_natCast (algebraMap ℚ R) _ ▸ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit.map (algebraMap ℚ R)
  let ⟨c, _, a⟩ := σ.exists_factorial_unit_threshold_of_std; let ⟨d, b⟩ := exists_parametrization_ker_eq_prime (H := H)
  ⟨(a c le_rfl R (u c)).1, (a c le_rfl R (u c)).2, b d le_rfl R (u d)⟩
theorem growth_group_le_local_siegel_chart (σ : Std H) : G H ⊤ (⊤ : Subring F) ≤ LocalSiegelChart F H.L.c := by
  have γ := (exists_factorial_unit_threshold_of_std σ (has_prescribed_valuation_weights_1 F)).1
  have p : ∀ {η g}, η ∈ G H ⊤ (⊤ : Subring (has_prescribed_valuation_weights_1 F)) → (paired_compatibility_data F).toRingHom.mapMatrix η = 1 → (map_bilinear_expression F).toRingHom.mapMatrix η = g →
    g ∈ LocalSiegelChart F H.L.c := fun a b c => ⟨_, (γ.product_automorphism_of_fixed_vectors a).1, (γ.product_automorphism_of_fixed_vectors a).2, b, c⟩
  obtain ⟨s, h0, h1⟩ : ∃ s, paired_compatibility_data F s = 0 ∧ map_bilinear_expression F s = 1 := ⟨_, (algebra_map_eval_zero .X).trans Polynomial.eval_X, (algebra_map_eval_one .X).trans Polynomial.eval_X⟩
  refine sup_le (cubic_splitting_bound fun ν u _ _ => ?_) (root_submonoid_le fun i a b z _ => p (root_element_mem_1 a b (a := s * algebraMap F _ z) trivial) ?_ ?_)
  · obtain ⟨v, wed_100⟩ := is_unit_of_nonzero_pair (1 + s * (algebraMap F _ u - 1)) (by simp [h0]) (by simp [h1])
    exact p (mem_group_of_mem_torus (unit_image_mem ν (u := v) trivial trivial))
      (by rw [map_end_pow_apply, ← endomorphism_product_single (H := H) ν]; exact congrArg _ (Units.ext (by simp [wed_100, h0])))
      (by rw [map_end_pow_apply]; exact congrArg _ (Units.ext (by simp [wed_100, h1])))
  · rw [map_matrix_generator _ γ.two, ← root_element_zero (H := H) i]; exact congrArg _ (by simp [h0])
  · rw [map_matrix_generator _ γ.two]; exact congrArg _ (by simp [h1])
theorem mem_torus_of_weight_compatibility (σ : Std H) {A : Type} [AddCommGroup A] (χ : (Fin l → ℤ) →+ A) (mul_le_small_rpow : ∀ i, H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → m • χ (H.wt i) ≠ 0)
    (h : g ∈ G H ⊤ (⊤ : Subring F)) (e : ∀ a b, g a b ≠ 0 → χ (H.wt a) = χ (H.wt b)) : g ∈ T H ⊤ := by
  obtain ⟨γ, δ, -⟩ := exists_factorial_unit_threshold_of_std σ F
  obtain ⟨g', -, u, -⟩ := γ.exists_right_inverse_mem h
  have o : ∀ i, (1 : transform_compatible n F)ᵀ i = Pi.single i 1 := fun i => funext fun a => (Pi.single_apply i 1 a).symm
  have := matrix_intertwining_of_nontorsion (linear_independent_algebraic_base_change σ.scaled_mul_mem_filtration).inj (P := 1) (P' := 1) (mul_one _) (fun i => χ (H.wt i))
    (fun i p => mul_le_small_rpow i fun q => p (by rw [q, map_zero])) (fun i a b p => by
      rw [one_mul, mul_one, o] at p
      have q : H.L.c i a b ≠ 0 := fun q => p ((congrFun₂ (coeff_derivative_recurrence (H := H) i) a b).trans (by simp [q]))
      exact ⟨by rw [H.transfer_invariant_valuation_predicate i b a q, map_add], fun z => (binary_lie_comparison_property.eq_and_weight_ne_zero_of_structure_ne_zero (by_contra fun w => mul_le_small_rpow i w 1 one_pos (by rwa [one_smul])) q).1⟩)
    (growth_group_le_local_siegel_chart σ h) fun a b p => by rw [one_mul, mul_one]; exact by_contra fun q => p (e a b q)
  refine δ.tor (γ.product_automorphism_of_fixed_vectors h).2 u (δ.exists_base_coordinates_of_galois_stable_line (γ.product_automorphism_of_fixed_vectors h).2 (Matrix.ext fun a b => ?_)) fun _ => trivial
  rw [binary_lie_comparison_property.IsScaledOrthogonalProjection, mul_diagonal]
  split_ifs with p
  · have := congrFun (this b (by rw [p, map_zero])) a
    rw [o, mulVec_single_one] at this
    rw [mul_one, diagonal_apply]
    refine this.trans ((Pi.single_apply _ _ _).trans ?_)
    split_ifs with q r
    exacts [rfl, (r (q ▸ p)).elim, rfl]
  · rw [mul_zero, diagonal_apply]
    split_ifs with q r
    exacts [(p (q ▸ r)).elim, rfl, rfl]
theorem commutant_of_repeated_blocks : prime_matrix_level_condition := fun n l H σ F _ _ t ht mul_le_small_rpow g hg e => by
  obtain ⟨u, -, rfl⟩ := binary_lie_comparison_property.mem_coordinate_space_iff.1 ht
  refine mem_torus_of_weight_compatibility σ (AddMonoidHom.mk' (fun v => Additive.ofMul (binary_lie_comparison_property.exi_103 u v)) (binary_lie_comparison_property.evaluation_add u)) (fun i p m m0 q => mul_le_small_rpow i p m m0 ?_) hg
    fun a b p => Units.ext (mul_left_cancel₀ p ?_)
  · rw [binary_lie_comparison_property.exists_uniform_fixed_space_bounds, diagonal_apply_eq]; exact congrArg Units.val q
  · have := congrFun₂ e a b
    rw [binary_lie_comparison_property.exists_uniform_fixed_space_bounds, mul_diagonal, diagonal_mul] at this
    exact (mul_comm _ _).trans this.symm

end finite_scale_index.joint_observable_filtration
