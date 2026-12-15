import P.ExistsBoundedIntegralRealization_M83157

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.G.I
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.U Filter Topology
open W (BoundedCentralizerWitness isi_100 valuative_differential_condition)
open NormedSpace (exp)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix summand_witt_lift)
open scoped N.monodromy_comparison_condition
open Complex hiding exp
theorem base_point_inner_product_eq_one (cn : smooth_continuity_condition_2) {D : IsHypersurfacePresentation} : sum_100 D D.y₀ = 1 := by rw [sum_100, A.automorphy_factor_base_eq_one cn P.exists_bounded_polynomial_coefficients, norm_one]
theorem inner_product_bound_invariant (cn : smooth_continuity_condition_2) {D : IsHypersurfacePresentation} {g u} (a : differential_height_family_condition D g) (m : u ∈ D.X) : polynomial_differentiation_condition_1.lie_representation_of_adjoint_generation D (g *ᵥ u) (g *ᵥ D.y₀) = sum_100 D u := by
  have k := congrArg norm (A.automorphy_factor_transform_1 a m P.exists_bounded_polynomial_coefficients)
  have shifted_commutator_sandwich_eq_zero := A.parabolic_automorphism_fixed_vector a m
  have mul_106 := A.parabolic_automorphism_fixed_vector a P.exists_bounded_polynomial_coefficients
  rw [A.automorphy_factor_base_eq_one cn m, norm_mul, norm_mul, norm_star, norm_one] at k
  rw [base_point_inner_product_eq_one cn] at mul_106
  rw [polynomial_differentiation_condition_1.lie_representation_of_adjoint_generation, div_eq_iff (pow_ne_zero _ fun z => by simp [z] at k), ← shifted_commutator_sandwich_eq_zero]
  generalize ‖D.automorphy_factor_pow_ne_zero_and_continuous _ (g *ᵥ u)‖ = j, ‖ad_intertwine_mul_vec D g u‖ = a, ‖ad_intertwine_mul_vec D g D.y₀‖ = b, sum_100 D (g *ᵥ u) = p, sum_100 D (g *ᵥ D.y₀) = q at k mul_106 ⊢
  linear_combination (-p * q * (j * a * b + 1)) * k + p * j ^ 2 * a ^ 2 * mul_106

theorem addition_formula_derivatives (hc : Lie.bounded_convex_lie_chart_laws) (coe : Lie.matrix_extension_property) (aut : N.zilber_pink_height_bound_13) (cone : smooth_continuity_condition_2) (D : IsHypersurfacePresentation) (b : D.CompactDomainData) (x h : complex_coordinate_condition D.n ℝ)
    (hP : AdjointSpectrumConditions b x h) : ∃ (g : transform_compatible D.n ℂ) (N : ℕ), N ≤ D.n ∧ (∀ z, D.exi_101 D.y₀ * g * D.e2 (b.complex_linear_combination_1 z) = D.exi_101 D.y₀ * g) ∧
      ‖D.automorphy_factor_pow_ne_zero_and_continuous g x‖ ^ 2 = sum_100 D x ∧ ∀ (d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ),
      (∀ e : Fin b.m × complex_coordinate_condition D.n ℤ, W * bilinear_indexed_matrix D.L (Fin N) ℤ (b.N e.1) e.2 = 0) → Function.Injective (W.map (Int.castRingHom ℂ)).vecMul →
      (∀ w, (∀ e : Fin b.m × complex_coordinate_condition D.n ℤ, w ᵥ* (bilinear_indexed_matrix D.L (Fin N) ℤ (b.N e.1) e.2).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ)) → d ≠ 0 ∧ W.map (Int.castRingHom ℝ) ∈ matrix_constraint_submodule h (Fin d) (Fin N) ∧
      (∀ m m' (s : ℂ), W.map (Int.castRingHom ℂ) * lie_representation_of_adjoint_generation (Fin N) m = s • (W.map (Int.castRingHom ℂ) * lie_representation_of_adjoint_generation (Fin N) m') →
        ∀ y, D.automorphy_factor_pow_ne_zero_and_continuous (g * m) y = s * D.automorphy_factor_pow_ne_zero_and_continuous (g * m') y) ∧
      ∀ y ∈ D.X, ∀ γ, real_matrix_condition D.L D.y₀ γ → ∃ (σ : ℝ) (p k : transform_compatible D.n ℝ) (R : Matrix (Fin d) (Fin d) ℂ), 0 < σ ∧ differential_height_family_condition D p ∧
        differential_height_family_condition D k ∧ k *ᵥ y = x ∧ R.det ^ 2 = 1 ∧
        (W * lie_representation_of_adjoint_generation (Fin N) γ.1).map (Int.castRingHom ℝ) = σ • (W.map (Int.castRingHom ℝ) * lie_representation_of_adjoint_generation (Fin N) p) ∧
        (W * lie_representation_of_adjoint_generation (Fin N) γ.1).map (Int.castRingHom ℂ) = (σ : ℂ) • (R * (W.map (Int.castRingHom ℝ) * lie_representation_of_adjoint_generation (Fin N) k).map ofRealHom) ∧
        ‖D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ) y‖ ^ 2 * polynomial_differentiation_condition_1.lie_representation_of_adjoint_generation D (p *ᵥ y) x = σ ^ 2 * sum_100 D y := by
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hx : x ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hP.mem.1
  have t : IndicatorDecomposition D.L x h := ⟨hx, by
    obtain ⟨v, rfl⟩ := hP.mem.2
    rw [mulVecLin_apply, mulVec_mulVec, affine_map_mul_ad hx.1, neg_mulVec], hP.exi_200, hP.differential_bound_of_chart_power⟩
  have hX := (coe D x hP.mem.1).1
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ x ∈ homogeneous_system_of_integral_extension D.L, ∀ y ∈ prime_quotient_substitution_relations D.L x, ∃ Y, affine_map_intertwines D.L x *ᵥ Y = -Y ∧ y = exp (ad D.L ℝ Y) *ᵥ x := fun x hx y hy => by
    obtain ⟨Y, h1, -, h2⟩ := (hc _ D.L x hx).2.2.2.2.2.1 y hy
    have h3 : (1 + ad D.L ℝ x ^ 2) *ᵥ Y = 0 := h1
    rw [add_mulVec, one_mulVec] at h3
    refine ⟨Y, ?_, h2⟩
    rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec]
    linear_combination (norm := module) (2 : ℝ) • h3
  obtain ⟨g₀, g₁, tendsto_inv_pow_at_top_zero, r1, h_loc_17818, e0⟩ : ∃ g₀ g₁, differential_height_family_condition D g₀ ∧ differential_height_family_condition D g₁ ∧ g₀ * g₁ = 1 ∧ g₀ *ᵥ x = D.y₀ := by
    obtain ⟨Y, -, h1⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad x hx _ (hX ▸ ho)
    exact ⟨_, _, exp_ad_preserves_locus D Y, exp_ad_preserves_locus D (-Y), by rw [ad_neg_2, exp_mul_exp_neg], h1.symm⟩
  have frame_sub_ne_zero := mul_eq_one_comm.1 h_loc_17818
  have e1 : g₁ *ᵥ D.y₀ = x := by rw [← e0, mulVec_mulVec, frame_sub_ne_zero, one_mulVec]
  obtain ⟨η, polynomial_bound_by_sixth_power, n1, h_loc_24927, coordinate_not_mem⟩ := exists_nilpotent_stabilizer aut D t
  have eval_product_coeff_relation := e_neg_mul_of_eigenvector D polynomial_bound_by_sixth_power
  have ee' := mul_eq_one_comm.1 eval_product_coeff_relation
  have hp : SurjectiveParabolicLieEndomorphism D.L (D.e2 η) := ((aut D).1 η polynomial_bound_by_sixth_power).2
  obtain ⟨T, hT⟩ : ∃ T, T = D.e2 η *ᵥ block_mem_lie_algebra_iff x := ⟨_, rfl⟩
  rw [← hT] at coordinate_not_mem
  have eq_zero_of_forall_lie_eq_zero : ad D.L ℂ T ^ 3 = -ad D.L ℂ T := by
    rw [hT, hp.adjoint_matrix_eq eval_product_coeff_relation, ← neg_mul, ← mul_neg, ← ad_cube_eq_neg hx]
    simp only [pow_three, mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), ee', one_mul]
  have hE : D.exi_101 D.y₀ * D.exi_101 D.y₀ = D.exi_101 D.y₀ := spectral_projector_mul_vec I_sq (weighted_sequence_eigenvector (ad_cube_eq_neg D.mem) I_sq).2
  obtain ⟨N, A, B, hBA, hAB, dif_105⟩ := exists_idempotent_compression_det _ hE
  obtain ⟨G, hG⟩ : ∃ G : transform_compatible D.n ℂ, G = g₀.map ofRealHom * D.e2 (-η) := ⟨_, rfl⟩
  have h_loc_16674 : D.e2 η * g₁.map ofRealHom * G = 1 := by rw [hG, mul_assoc, ← mul_assoc _ _ (D.e2 _), continuous_at_period_matrix frame_sub_ne_zero, one_mul, eval_product_coeff_relation]
  have h_loc_7162 : G * weighted_derivative_sequence I (ad D.L ℂ T) = D.exi_101 D.y₀ * G := by
    rw [hG, intertwine_weighted_ad ((parabolic_lie_automorphism_transform tendsto_inv_pow_at_top_zero.1.2).mul (hp.exi_104 eval_product_coeff_relation)), ← mulVec_mulVec, hT, mulVec_mulVec (block_mem_lie_algebra_iff x), ee', one_mulVec,
      show g₀.map ofRealHom *ᵥ block_mem_lie_algebra_iff x = _ from (complexify_mul_vec_1 _ _).symm, e0]
    rfl
  have a1 : D.e2 η * g₁.map ofRealHom * B * (A * G) = weighted_derivative_sequence I (ad D.L ℂ T) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hBA, ← h_loc_7162, ← mul_assoc, h_loc_16674, one_mul]
  have a2 : A * G * weighted_derivative_sequence I (ad D.L ℂ T) = A * G := by
    rw [Matrix.mul_assoc, h_loc_7162, ← hBA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
  have h_loc_19388 : ∀ m y, D.automorphy_factor_pow_ne_zero_and_continuous (G * m) y = (exists_nonzero_single_mem_span (A * G) ᵥ* lie_representation_of_adjoint_generation (Fin N) m ᵥ* lie_representation_of_adjoint_generation (Fin N) (D.e2 (D.co D.y₀ y) * B)) id := fun m y => by
    rw [row_action_eq_matrix_mul, row_action_eq_matrix_mul, IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, mul_assoc (D.exi_101 _), dif_105]
    simp only [exists_nonzero_single_mem_span, submatrix_id_id, Matrix.mul_assoc]
  have hN : ∀ j, Int.castRingHom ℝ ∘ b.N j = cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b.N j)) ∧
      Int.castRingHom ℂ ∘ b.N j = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b.N j))) ∧ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b.N j)) ∈ DifferentialHeightData D.L h 1 := fun j =>
    ⟨funext fun i => by simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero], funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero],
      fixed_or_fixed_iff_ad_eigenvalue.2 (((hP.top _).2 (Submodule.subset_span ⟨j, rfl⟩)).trans (one_smul _ _).symm)⟩
  have hU : ∀ u, ad D.L ℂ T *ᵥ u = -I • u → ad D.L ℂ T * ad D.L ℂ u - ad D.L ℂ u * ad D.L ℂ T = -I • ad D.L ℂ u :=
    fun u hu => by rw [← ad_mul_vec_eq_commutator, hu, ad_smul_of_comm_ring]
  have hj : ∀ e k : transform_compatible D.n ℝ, e.map ofRealHom * D.e2 (-η) = D.e2 (-η) * e.map ofRealHom → differential_height_family_condition D k → k *ᵥ D.y₀ = D.y₀ →
      D.automorphy_factor_pow_ne_zero_and_continuous (G * (e * (g₁ * k)).map ofRealHom) D.y₀ = D.automorphy_factor_pow_ne_zero_and_continuous ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀ := fun e k c2 rk hk => by
    have h4 : D.e2 (D.co D.y₀ D.y₀) = 1 := by
      simp only [IsHypersurfacePresentation.co, IsHypersurfacePresentation.pm, IsHypersurfacePresentation.complex_structure_intertwine, smul_mulVec, sub_mulVec, sq, ← mulVec_mulVec, ad_mul_vec_self_1, mulVec_zero, smul_zero,
        sub_zero, IsHypersurfacePresentation.e2, ad_zero_2, mul_zero, add_zero]
    have h5 : (g₁ * k).map ofRealHom * D.exi_101 D.y₀ = D.exi_101 x * (g₁ * k).map ofRealHom := by
      have := intertwine_weighted_ad (parabolic_lie_automorphism_transform (differential_height_family_condition.mul r1 rk).1.2) I (block_mem_lie_algebra_iff D.y₀)
      rwa [show (g₁ * k).map ofRealHom *ᵥ block_mem_lie_algebra_iff D.y₀ = _ from (complexify_mul_vec_1 _ _).symm, ← mulVec_mulVec, hk, e1] at this
    unfold IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous
    rw [h4, hG, Matrix.map_mul (L := g₀), Matrix.map_mul (L := e)]
    simp only [mul_one, mul_assoc, h5]
    rw [← mul_assoc (D.e2 _), ← c2, mul_assoc, ← mul_assoc (D.e2 _), n1]
  refine ⟨G, N, by simpa [hAB] using (rank_mul_le_left A B).trans A.rank_le_width, fun z => ?_, ?_, fun d W h_ne_zero_699 h_integrable_60 hWs => ?_⟩
  · have h1 := (weighted_derivative_products_eq_zero eq_zero_of_forall_lie_eq_zero (by rw [neg_sq, I_sq]) (hU (b.complex_linear_combination_1 z) (by
      rw [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1, mulVec_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [mulVec_smul, show (fun i => (b.N j i : ℂ)) = _ from (hN j).2.1, coordinate_not_mem _ (hN j).2.2, smul_comm]))).2
    rw [neg_neg] at h1
    rw [← h_loc_7162, mul_assoc, IsHypersurfacePresentation.e2, mul_add (weighted_derivative_sequence _ _), mul_add (weighted_derivative_sequence _ _), mul_one, sq, mul_smul_comm, ← mul_assoc (weighted_derivative_sequence _ _), h1]
    simp
  · have bounded_relation_complexity_of_section_coordinate : differential_height_family_condition D 1 := h_loc_17818 ▸ differential_height_family_condition.mul tendsto_inv_pow_at_top_zero r1
    have h1 := hj 1 1 (by simp) bounded_relation_complexity_of_section_coordinate (one_mulVec _)
    obtain ⟨h2, h3⟩ := differential_height_family_condition.isi_100 cone r1
    have h4 := (differential_height_family_condition.isi_100 cone bounded_relation_complexity_of_section_coordinate).1
    rw [one_mul, mul_one, h_loc_17818, h3] at h1
    rw [← h1, one_mulVec, base_point_inner_product_eq_one cone, norm_mul, e1] at h4
    rw [e1, base_point_inner_product_eq_one cone] at h2
    linear_combination sum_100 D x * h4 - ‖D.automorphy_factor_pow_ne_zero_and_continuous G x‖ ^ 2 * h2
  have analytic_compatibility_1 : ∀ (R : Type) [CommRing R] j z, W.map (Int.castRingHom R) * bilinear_indexed_matrix D.L (Fin N) R (Int.castRingHom R ∘ b.N j) z = 0 :=
    fun R _ j => mul_bilinear_matrix_eq_zero fun i => by
      have := congrArg (·.map (Int.castRingHom R)) (h_ne_zero_699 (j, Pi.single i 1))
      simp only [Matrix.map_mul, map_bilinear_indexed_matrix, Matrix.map_zero _ (map_zero _)] at this
      rwa [show Int.castRingHom R ∘ Pi.single i 1 = Pi.single i 1 from funext fun k => by simp [Pi.single_apply]] at this
  obtain ⟨τ, hτ⟩ := hWs (exists_nonzero_single_mem_span (A * G)) fun e => by
    have h1 := coordinate_not_mem _ (hN e.1).2.2
    rw [map_bilinear_indexed_matrix, (hN e.1).2.1]
    generalize Int.castRingHom ℂ ∘ e.2 = z
    generalize block_mem_lie_algebra_iff _ = u at h1 ⊢
    have h2 := projected_commutator eq_zero_of_forall_lie_eq_zero (hU u h1) (coeff_eq_zero_of_independent_powers eq_zero_of_forall_lie_eq_zero z) (adjoint_square_mul_eq_neg eq_zero_of_forall_lie_eq_zero z)
    rw [← ad_mul_vec_eq_commutator] at h2
    have h3 := tensor_action_trace_eigenvector (A := A * G) (x := ad D.L ℂ (ad D.L ℂ u *ᵥ z))
      (C := A * G * ad D.L ℂ (ad D.L ℂ u *ᵥ z) * (D.e2 η * g₁.map ofRealHom * B)) (by
        rw [Matrix.mul_assoc _ _ (A * G), a1, ← a2, Matrix.mul_assoc (A * G), Matrix.mul_assoc (A * G), ← h2])
    rw [trace_mul_comm, ← Matrix.mul_assoc, a1] at h3
    rw [bilinear_indexed_matrix, LinearMap.mk₂_apply, vecMul_add, vecMul_smul, vecMul_smul, h3, vecMul_one, smul_smul, ← add_smul,
      trace_add_pairing_eq_zero hx h1, zero_smul]
  set complex_parameter_condition_1 := W.map (Int.castRingHom ℂ) with h_cont_42
  set directional_polynomial_function_condition := W.map (Int.castRingHom ℝ) with hWr
  have h_loc_16502 : ∀ {p q : Type} (M : Matrix p q ℤ), (M.map (Int.castRingHom ℝ)).map ofRealHom = M.map (Int.castRingHom ℂ) :=
    fun M => Matrix.ext fun _ _ => ofReal_intCast _
  have rep : ∀ p p' : transform_compatible D.n ℂ, SurjectiveParabolicLieEndomorphism D.L p → p * p' = 1 → (∀ u ∈ DifferentialHeightData D.L h 1, ∃ s : ℂ, p *ᵥ block_mem_lie_algebra_iff u = s • block_mem_lie_algebra_iff u) →
      ∃ R : Matrix (Fin d) (Fin d) ℂ, complex_parameter_condition_1 * lie_representation_of_adjoint_generation (Fin N) p = R * complex_parameter_condition_1 := fun p p' h1 h2 h3 => by
    choose R hR using fun k => hWs ((complex_parameter_condition_1 * lie_representation_of_adjoint_generation (Fin N) p) k) fun e => by
      obtain ⟨s, hs⟩ := h3 _ (hN e.1).2.2
      refine congrFun (?_ : complex_parameter_condition_1 * lie_representation_of_adjoint_generation (Fin N) p * (bilinear_indexed_matrix D.L (Fin N) ℤ (b.N e.1) e.2).map (Int.castRingHom ℂ) = 0) k
      rw [map_bilinear_indexed_matrix, Matrix.mul_assoc, bilinear_matrix_equivariant h1 h2, (hN _).2.1, hs, map_smul, LinearMap.smul_apply, ← (hN _).2.1,
        ← Matrix.mul_assoc, Matrix.mul_smul, analytic_compatibility_1, smul_zero, Matrix.zero_mul]
    exact ⟨of R, funext hR⟩
  have integral_lie_matrix_bound : ∀ (p : transform_compatible D.n ℂ) (R : Matrix (Fin d) (Fin d) ℂ), p * p = 1 → complex_parameter_condition_1 * lie_representation_of_adjoint_generation (Fin N) p = R * complex_parameter_condition_1 → R.det ^ 2 = 1 :=
    fun p R h1 h2 => by
      have h3 : R * R * complex_parameter_condition_1 = (1 : Matrix (Fin d) (Fin d) ℂ) * complex_parameter_condition_1 := by
        rw [Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, ← matrix_map_mul_2, h1, point_representation_one, Matrix.mul_one,
          Matrix.one_mul]
      rw [sq, ← det_mul, show R * R = 1 from funext fun k => h_integrable_60 (congrFun h3 k), det_one]
  have hK : directional_polynomial_function_condition ∈ matrix_constraint_submodule h (Fin d) (Fin N) := fun u hu z => by
    obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((hP.top u).1 ((fixed_or_fixed_iff_ad_eigenvalue.1 hu).trans (one_smul _ _)))
    rw [map_sum, LinearMap.sum_apply, Matrix.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, LinearMap.smul_apply, Matrix.mul_smul, ← (hN j).1, analytic_compatibility_1, smul_zero]
  have induced_action_eq_arithmetic_action : ∀ v ∈ adjoint_conjugate_bracket_coordinates D.L h, ∃ σ : ℝ, 0 < σ ∧ directional_polynomial_function_condition * lie_representation_of_adjoint_generation (Fin N) (exp (ad D.L ℝ v)) = σ • directional_polynomial_function_condition := fun v wed_100 =>
    (exists_common_tensor_eigenvalue wed_100).elim fun c h1 => ⟨_, Real.exp_pos c, funext fun k => vec_mul_exp_of_eigenvector (congrFun (h1 _ hK) k)⟩
  have derivation_coordinate_eq_sum : ∀ m m' (s : ℂ), complex_parameter_condition_1 * lie_representation_of_adjoint_generation (Fin N) m = s • (complex_parameter_condition_1 * lie_representation_of_adjoint_generation (Fin N) m') → ∀ y, D.automorphy_factor_pow_ne_zero_and_continuous (G * m) y = s * D.automorphy_factor_pow_ne_zero_and_continuous (G * m') y :=
    fun m m' s e y => by rw [h_loc_19388, h_loc_19388, hτ, vecMul_vecMul τ, vecMul_vecMul τ complex_parameter_condition_1, e, vecMul_smul, smul_vecMul]; rfl
  obtain ⟨h_loc_11803, h_loc_16600⟩ := rep _ _ (parabolic_lie_automorphism_affine eq_zero_of_forall_lie_eq_zero) (intertwiner_mul_self eq_zero_of_forall_lie_eq_zero) fun u hu => ⟨-1, by
    rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, coordinate_not_mem u hu, mulVec_smul, coordinate_not_mem u hu]
    linear_combination (norm := module) (2 * I_sq) • block_mem_lie_algebra_iff u⟩
  refine ⟨?_, hK, derivation_coordinate_eq_sum, fun y hy γ hγ => ?_⟩
  · rintro rfl
    have := congrFun (row_action_eq_matrix_mul (A * G) (D.e2 η * g₁.map ofRealHom * B)) id
    rw [hτ, Matrix.mul_assoc A, ← Matrix.mul_assoc G, mul_eq_one_comm.1 h_loc_16674, Matrix.one_mul, hAB] at this
    simp [exists_nonzero_single_mem_span, vecMul, dotProduct] at this
  obtain ⟨q, aeval_eq_zero_iff_of_prime_relation, hq⟩ : ∃ q, differential_height_family_condition D q ∧ q *ᵥ D.y₀ = y := (parabolic_lie_automorphism_exp_of_nilpotent_ad _ D.mem y hy).elim fun Y h1 => ⟨_, exp_ad_preserves_locus D Y, h1.2.symm⟩
  have h_loc_271 : differential_height_family_condition D (γ.1.map (Int.castRingHom ℝ)) := (cone D).2.2.1 γ hγ
  obtain ⟨v1, m1, v2, dot_product_singleton_words, v3, ad_cube_apply_eq_ad_apply, Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2, h_loc_9460⟩ := t.exists_adjoint_orbit_coordinates (parabolic_lie_automorphism_exp_of_nilpotent_ad x hx) (hX ▸ h_loc_271.2 y hy)
  obtain ⟨z, σ, sum_mul_vec_smul, hσ, hz, h_loc_9460⟩ : ∃ z, ∃ σ : ℝ, differential_height_family_condition D z ∧ 0 < σ ∧ directional_polynomial_function_condition * lie_representation_of_adjoint_generation (Fin N) z = σ • directional_polynomial_function_condition ∧
      γ.1.map (Int.castRingHom ℝ) *ᵥ y = (z * exp (ad D.L ℝ Y)) *ᵥ x := by
    obtain ⟨⟨s1, p1, h1⟩, ⟨s2, p2, h2⟩, mul_vec_eq_zero_of_det_ne_zero, projection_eq_of_bracket_eq_zero, h3⟩ := And.intro (induced_action_eq_arithmetic_action _ m1) (And.intro (induced_action_eq_arithmetic_action _ dot_product_singleton_words) (induced_action_eq_arithmetic_action _ ad_cube_apply_eq_ad_apply))
    exact ⟨_, s1 * s2 * mul_vec_eq_zero_of_det_ne_zero, differential_height_family_condition.mul (differential_height_family_condition.mul (exp_ad_preserves_locus D v1) (exp_ad_preserves_locus D v2)) (exp_ad_preserves_locus D v3), by positivity, by
      simp only [matrix_map_mul_2, ← Matrix.mul_assoc, h1, h2, h3, Matrix.smul_mul, smul_smul], h_loc_9460⟩
  have re : differential_height_family_condition D (exp (ad D.L ℝ Y)) := exp_ad_preserves_locus D Y
  have fx : ∀ u, ad D.L ℝ Y *ᵥ u = 0 → (exp (ad D.L ℝ Y)).map ofRealHom *ᵥ block_mem_lie_algebra_iff u = block_mem_lie_algebra_iff u := fun u hu =>
    (complexify_mul_vec_1 _ _).symm.trans (by rw [family_count_of_projector_bound (by rw [hu, mulVec_zero]), hu, add_zero])
  have h_loc_10717 := exp_neg_ad_mul_intertwiner hx mixed_anticommutator_eq_scaled_delta
  have embed_doubled_index := exp_mul_exp_neg (ad D.L ℝ Y)
  generalize exp (-ad D.L ℝ Y) = e' at h_loc_10717 embed_doubled_index
  generalize exp (ad D.L ℝ Y) = e at *
  have cm : ∀ s : ℂ, e.map ofRealHom * D.e2 (s • η) = D.e2 (s • η) * e.map ofRealHom := fun s => by
    have h1 : Commute (e.map ofRealHom) (ad D.L ℂ (s • η)) := by
      have := parabolic_lie_automorphism_transform re.1.2 (s • η)
      rwa [mulVec_smul, show e.map ofRealHom *ᵥ η = η by rw [h_loc_24927, mulVec_add, mulVec_smul, fx _ h_le_4472, fx _ distinguished_value_2]] at this
    exact ((Commute.one_right _).add_right h1).add_right ((h1.pow_right 2).smul_right _)
  have c1 := cm 1
  have c2 := cm (-1)
  rw [one_smul] at c1
  rw [neg_one_smul] at c2
  obtain ⟨R, hR⟩ := rep _ _ (parabolic_lie_automorphism_transform re.1.2) (continuous_at_period_matrix embed_doubled_index) fun u hu => ⟨1, by rw [fx u (y2 u hu), one_smul]⟩
  have h_le_389 : R.det ^ 2 = 1 := by
    have h1 := integral_lie_matrix_bound (affine_map_intertwines D.L T * e.map ofRealHom) (h_loc_11803 * R) (by
      have h2 : affine_map_intertwines D.L (block_mem_lie_algebra_iff x) = (affine_map_intertwines D.L x).map ofRealHom := by
        rw [affine_map_intertwines, affine_map_intertwines, ad_complexification, two_smul, two_smul, ← RingHom.mapMatrix_apply, map_add, map_add, map_one, map_pow]
        rfl
      have h3 : affine_map_intertwines D.L x * e * (affine_map_intertwines D.L x * e) = 1 := by
        nth_rw 1 [← h_loc_10717]
        simp only [← mul_assoc, intertwiner_mul_self hx.1, one_mul]
        rw [mul_assoc e', intertwiner_mul_self hx.1, mul_one, mul_eq_one_comm.1 embed_doubled_index]
      rw [hT, hp.affine_map_intertwines eval_product_coeff_relation, h2, mul_assoc _ (D.e2 (-η)), ← c2, ← mul_assoc _ (e.map _), mul_assoc (D.e2 η) _ (e.map _), ← Matrix.map_mul]
      simp only [mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), ee', one_mul]
      rw [← mul_assoc _ _ (D.e2 (-η)), continuous_at_period_matrix h3, one_mul, eval_product_coeff_relation])
      (by rw [matrix_map_mul_2, ← Matrix.mul_assoc, h_loc_16600, Matrix.mul_assoc, hR, Matrix.mul_assoc])
    rwa [det_mul, mul_pow, integral_lie_matrix_bound _ _ (intertwiner_mul_self eq_zero_of_forall_lie_eq_zero) h_loc_16600, one_mul] at h1
  have h_loc_10228 := differential_height_family_condition.mul sum_mul_vec_smul re
  obtain ⟨k, rk, hk, eγ⟩ : ∃ k, differential_height_family_condition D k ∧ k *ᵥ D.y₀ = D.y₀ ∧ γ.1.map (Int.castRingHom ℝ) * q = z * (e * (g₁ * k)) :=
    ⟨_, differential_height_family_condition.mul tendsto_inv_pow_at_top_zero (differential_height_family_condition.mul ((cone D).2.1 _ h_loc_10228).1 (differential_height_family_condition.mul h_loc_271 aeval_eq_zero_iff_of_prime_relation)), by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hq, h_loc_9460, mulVec_mulVec x, nonsing_inv_mul _ h_loc_10228.1.1,
        one_mulVec, e0], by rw [← mul_assoc g₁, frame_sub_ne_zero, one_mul, ← mul_assoc z, mul_nonsing_inv_cancel_left _ _ h_loc_10228.1.1]⟩
  have exists_finite_level_representatives := differential_height_family_condition.mul tendsto_inv_pow_at_top_zero (differential_height_family_condition.mul re (differential_height_family_condition.mul r1 rk))
  have h1 : (W * lie_representation_of_adjoint_generation (Fin N) γ.1).map (Int.castRingHom ℝ) = σ • (directional_polynomial_function_condition * lie_representation_of_adjoint_generation (Fin N) e * lie_representation_of_adjoint_generation (Fin N) (g₁ * k * q⁻¹)) := by
    rw [Matrix.map_mul, map_binary_specialization, ← mul_nonsing_inv_cancel_right q (γ.1.map _) aeval_eq_zero_iff_of_prime_relation.1.1, eγ, mul_assoc, mul_assoc e, matrix_map_mul_2,
      matrix_map_mul_2, ← Matrix.mul_assoc, ← hWr, hz, Matrix.smul_mul, Matrix.mul_assoc directional_polynomial_function_condition]
  have cont_diff_at_smul_fderiv_apply : ∀ {p q : Type} (M : Matrix p q ℝ), (σ • M).map ofRealHom = (σ : ℂ) • M.map ofRealHom :=
    fun M => Matrix.ext fun _ _ => ofReal_mul _ _
  have real_coordinate := ((cone D).2.1 _ aeval_eq_zero_iff_of_prime_relation).1
  have h_loc_2896 : q⁻¹ *ᵥ y = D.y₀ := by rw [← hq, mulVec_mulVec, nonsing_inv_mul _ aeval_eq_zero_iff_of_prime_relation.1.1, one_mulVec]
  refine ⟨σ, _, _, R, hσ, differential_height_family_condition.mul (differential_height_family_condition.mul r1 exists_finite_level_representatives) real_coordinate, differential_height_family_condition.mul (differential_height_family_condition.mul r1 rk) real_coordinate, by
    rw [← mulVec_mulVec, ← mulVec_mulVec, h_loc_2896, hk, e1], h_le_389, ?_, ?_, ?_⟩
  · rw [h1, ← mul_assoc g₁, frame_sub_ne_zero, one_mul, mul_assoc e, matrix_map_mul_2 e, Matrix.mul_assoc]
  · rw [← h_loc_16502, h1, cont_diff_at_smul_fderiv_apply, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, h_loc_16502, map_binary_specialization _ e, hR, Matrix.mul_assoc R]
  rw [← mulVec_mulVec, ← mulVec_mulVec, h_loc_2896, show polynomial_differentiation_condition_1.lie_representation_of_adjoint_generation D _ x = _ from e1 ▸ inner_product_bound_invariant cone r1 (exists_finite_level_representatives.2 _ ho)]
  have h2 : D.automorphy_factor_pow_ne_zero_and_continuous (G * (z.map ofRealHom * (e * (g₁ * k)).map ofRealHom)) D.y₀ =
      σ * D.automorphy_factor_pow_ne_zero_and_continuous ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀ := by
    have h3 := congrArg (·.map ofRealHom) hz
    simp only [Matrix.map_mul, map_binary_specialization, cont_diff_at_smul_fderiv_apply, hWr, h_loc_16502] at h3
    rw [derivation_coordinate_eq_sum _ ((e * (g₁ * k)).map ofRealHom) σ (by rw [matrix_map_mul_2, ← Matrix.mul_assoc, h3, Matrix.smul_mul]), hj e k c2 rk hk]
  obtain ⟨h3, h4⟩ := differential_height_family_condition.isi_100 cone aeval_eq_zero_iff_of_prime_relation
  have h5 := (differential_height_family_condition.isi_100 cone exists_finite_level_representatives).1
  have abv_100 := congrArg norm (h4 (G * local_parameter D γ))
  rw [hq] at h3 abv_100
  rw [mul_assoc, show local_parameter D γ = _ from (h_loc_16502 γ.1).symm, ← Matrix.map_mul, eγ, Matrix.map_mul, h2, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hσ.le, h_loc_16502] at abv_100
  obtain ⟨C, c, h7, -⟩ := (cone D).2.2.2.2
  refine mul_right_cancel₀ (h7 _ ho).1.ne' ?_
  change _ = ‖D.automorphy_factor_pow_ne_zero_and_continuous (G * local_parameter D γ) y‖ * _ at abv_100
  generalize ‖D.automorphy_factor_pow_ne_zero_and_continuous (G * local_parameter D γ) y‖ = j at *
  generalize ‖D.automorphy_factor_pow_ne_zero_and_continuous (q.map ofRealHom) D.y₀‖ = automorphy_factor_ne_zero_of_iso at *
  generalize ‖D.automorphy_factor_pow_ne_zero_and_continuous ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀‖ = jp at *
  generalize sum_100 D ((g₀ * (e * (g₁ * k))) *ᵥ D.y₀) = gp at *
  linear_combination (-j ^ 2 * gp) * h3 + σ ^ 2 * sum_100 D y * h5 - gp * sum_100 D y * (σ * jp + j * automorphy_factor_ne_zero_of_iso) * abv_100

end finite_scale_index.analytic_on_complex_ball.G.I
