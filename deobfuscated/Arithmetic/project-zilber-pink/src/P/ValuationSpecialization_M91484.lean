import P.ExistsResidueSpecialization_M86465
import P.MatrixCompatibility_M31950

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PolynomialMatrixIntegrals
open Matrix Finset finite_scale_index.L
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence valuative_differential_condition BoundedCentralizerWitness Pair rational_matrix_bound_2 bounded_presentation_embedding determinant_product_equations)
open polynomial_differentiation_condition_1 (pairing_condition_of_abs_det_le LieEndomorphismCompatibility ModularDivisibilityData RationalLieEmbedding com_124 eval_comp_const com_120 EquivariantThetaMap)
open polynomial_differentiation_condition_1.A is_adjoint_weight_basis is_adjoint_weight_basis.Int_101
open is_adjoint_weight_basis.int_102 hiding M

theorem valuation_specialization {D H : IsHypersurfacePresentation} {m : ℕ} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a : transform_compatible m ℚ} {z : transform_compatible m ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {e : Fin 2 → transform_compatible m ℚ}
    {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {c : complex_coordinate_condition D.n ℝ} (p : Pair D m ρ ψ a z t e) (u : NaturalMatrixEmbedding H D φ c) (inj : Function.Injective (real_linear_combination ρ))
    {q N : ℕ} (is_compatible_lie_extension : 0 < N) (minpoly_eq_of_monic_irreducible : 2 * m < q) (dq : ∀ k, q • up ℝ (ρ k) ∈ Λ m) (scaled_product_le : (scaled_mul_mem_filtration D.L ℤ).det ∣ q) (derivative_transformed_section : ∀ x ∈ Λ m, q • coefficient_bound_of_algebraic_independence ψ x ∈ Λ m)
    {L : transform_compatible D.n ℝ} (hL : SurjectiveParabolicLieEndomorphism D.L L) (opposite_eigenvalues_mul_eq_one : L * L = 1) {E F g w G v : transform_compatible m ℝ} (cr : ∀ v, L *ᵥ v = v ↔ Commute E (real_linear_combination ρ v)) (adjoint_intertwining_eq : Commute E (bifiltration_and_deriv_compatibility_of_over a))
    (e1 : E * E = E) (e2 : coefficient_bound_of_algebraic_independence ψ E = E) (spe_100 : q • E ∈ Λ m) (estimate_le_of_index_le : E * F = F) (fa : ∀ v, real_linear_combination ρ (exists_positive_trace_ratio φ *ᵥ v) * F = 0 → v = 0) {x x' : complex_coordinate_condition H.n ℝ}
    (hx : x ∈ H.X ∧ exists_positive_trace_ratio φ *ᵥ x + c ∈ W.ThetaLevelHypotheses D L) (hx' : x' ∈ H.X ∧ exists_positive_trace_ratio φ *ᵥ x' + c ∈ W.ThetaLevelHypotheses D L) (zero_free_polydisc_iff_ring_bifiltration : ZeroFreePolydisc ψ (real_coordinate_matrix_1 ρ z (exists_positive_trace_ratio φ *ᵥ x + c)))
    (period_pairing_condition_1 : Commute (real_coordinate_matrix_1 ρ z (exists_positive_trace_ratio φ *ᵥ x + c)) F) (eg : g = 1 + (q ^ 13 * N) • w) (hw : w ∈ Λ m) (g1 : coefficient_bound_of_algebraic_independence ψ g * g = 1) (g2 : g * (1 - E) = 1 - E)
    (lift_compatibility_of_intertwining : g * (real_coordinate_matrix_1 ρ z (exists_positive_trace_ratio φ *ᵥ x + c) * E) = real_coordinate_matrix_1 ρ z (exists_positive_trace_ratio φ *ᵥ x' + c) * E * g) (pol_113 : Commute F g) (h_loc_16674 : G = 1 + (q ^ 4 * N) • v)
    (wed_100 : v ∈ Λ m) (extend_with_witnesses : coefficient_bound_of_algebraic_independence ψ G * G = 1) (aG : Commute (bifiltration_and_deriv_compatibility_of_over a) G) (G2 : G * F = g * F) (root_coordinate_subspace : Commute F G) (extend_local_section_2 : Commute E G)
    (Gc : Commute G (real_linear_combination ρ c)) (assemble_complex_blocks : ∀ x, G * real_linear_combination ρ x * coefficient_bound_of_algebraic_independence ψ G ∈ LinearMap.range (real_linear_combination ρ))
    (level_subgroup : ∀ x, G * real_linear_combination ρ (exists_positive_trace_ratio φ *ᵥ x) * coefficient_bound_of_algebraic_independence ψ G ∈ LinearMap.range (real_linear_combination ρ ∘ₗ (exists_positive_trace_ratio φ).mulVecLin)) :
    ∃ γ ∈ D.norm_kronecker_eq_mul N, exists_congruent_lift_of_small_coordinates ℝ γ * L = L * exists_congruent_lift_of_small_coordinates ℝ γ ∧ arithmeticAction_1 γ '' ((exists_positive_trace_ratio φ *ᵥ · + c) '' H.X) = (exists_positive_trace_ratio φ *ᵥ · + c) '' H.X ∧
      arithmeticAction_1 γ (exists_positive_trace_ratio φ *ᵥ x + c) = exists_positive_trace_ratio φ *ᵥ x' + c ∧ ∀ y, L *ᵥ y = y → g * (real_coordinate_matrix_1 ρ z y * E) = real_coordinate_matrix_1 ρ z (arithmeticAction_1 γ y) * E * g := by
  have sk := exists_local_automorphic_expansion p
  have q0 : 0 < q := by omega
  obtain ⟨γ, cg, hm, hγ⟩ := congruence_normalizer_estimate p inj q0 dq scaled_product_le derivative_transformed_section is_compatible_lie_extension wed_100 h_loc_16674 extend_with_witnesses assemble_complex_blocks
  have i := mul_eq_one_comm.1 extend_with_witnesses
  have euler_derivation_extension := coordinate_matrix_intertwines p (g := exists_congruent_lift_of_small_coordinates ℝ γ) ⟨sk.exists_universal_support_polynomial.2 extend_with_witnesses, aG.symm, fun x => by rw [coordinate_map_eq_sum, coordinate_map_eq_sum, ← hγ, mul_assoc, extend_with_witnesses, mul_one]⟩
  have gc : exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ c = c := inj (by rw [← hγ, Gc.eq, mul_assoc, i, mul_one])
  have k : ∀ v, ∃ w, exists_positive_trace_ratio φ *ᵥ w = exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ exists_positive_trace_ratio φ *ᵥ v := fun v => (level_subgroup v).imp fun _ r => inj (r.trans (hγ _))
  have h_loc_12287 : ∀ {y}, L *ᵥ y = y → Commute E (real_coordinate_matrix_1 ρ z y) := fun r => commute_real_coordinate_matrix p adjoint_intertwining_eq ((cr _).1 r)
  have s := pow_mul_pow_mem sk g1 g2 e2
  have ex : exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ (exists_positive_trace_ratio φ *ᵥ x + c) = exists_positive_trace_ratio φ *ᵥ x' + c := by
    obtain ⟨y, r⟩ := k x
    have j := euler_derivation_extension (exists_positive_trace_ratio φ *ᵥ x + c)
    rw [mulVec_add, gc, ← r] at j ⊢
    have : (real_coordinate_matrix_1 ρ z (exists_positive_trace_ratio φ *ᵥ y + c) - real_coordinate_matrix_1 ρ z (exists_positive_trace_ratio φ *ᵥ x' + c)) * F * G = 0 := by
      generalize real_coordinate_matrix_1 ρ z (exists_positive_trace_ratio φ *ᵥ y + c) = J₁, real_coordinate_matrix_1 ρ z (exists_positive_trace_ratio φ *ᵥ x' + c) = J', real_coordinate_matrix_1 ρ z (exists_positive_trace_ratio φ *ᵥ x + c) = J at *
      linear_combination (norm := noncomm_ring) (J₁ - J') * root_coordinate_subspace.eq - j * F + G * period_pairing_condition_1.eq + G2 * J - g * period_pairing_condition_1.eq - g * J * estimate_le_of_index_le + lift_compatibility_of_intertwining * F -
        J' * E * pol_113.eq + J' * estimate_le_of_index_le * g + J' * pol_113.eq - J' * G2
    rw [(IsUnit.of_mul_eq_one _ i).mul_left_eq_zero, real_coordinate_matrix_1, real_coordinate_matrix_1, add_sub_add_right_eq_sub, ← smul_sub, smul_mul_assoc, coordinate_map_eq_sum, coordinate_map_eq_sum, ← map_sub,
      add_sub_add_right_eq_sub, ← mulVec_sub, smul_eq_zero_iff_right two_ne_zero] at this
    rw [sub_eq_zero.1 (fa _ this)]
  have odd_box_size_mul_square : G * E = g * E := by
    have j := euler_derivation_extension (exists_positive_trace_ratio φ *ᵥ x + c)
    have b := h_loc_12287 hx.2.2
    rw [ex] at j
    have l := trace_comparison_after_multiplication sk zero_free_polydisc_iff_ring_bifiltration e1 e2 (.one_right _) b.symm (.one_left _)
    have := commuting_period_relation sk zero_free_polydisc_iff_ring_bifiltration b.symm (k' := coefficient_bound_of_algebraic_independence ψ G * g * E) ((IsUnit.of_mul_eq_one _ i).mul_left_cancel (by
      generalize real_coordinate_matrix_1 ρ z (exists_positive_trace_ratio φ *ᵥ x' + c) = J', real_coordinate_matrix_1 ρ z (exists_positive_trace_ratio φ *ᵥ x + c) = J at *
      linear_combination (norm := noncomm_ring) j * coefficient_bound_of_algebraic_independence ψ G * g * E + J' * i * g * E + J' * s - lift_compatibility_of_intertwining - g * b.eq - i * g * E * J))
      (N := q * N) (by simp only [sk.mul, sk.exists_continuous_polynomial_divided_difference, mul_assoc]; rw [← mul_assoc G, i, one_mul, ← mul_assoc _ g, g1, one_mul])
      (?_ : _ = _ • -(q • E * (q • coefficient_bound_of_algebraic_independence ψ v * g + q ^ 10 • w) * q • E)) (neg_mem (mul_mem (mul_mem spe_100 (add_mem (mul_mem (derivative_transformed_section _ wed_100)
        (eg ▸ add_mem (one_mem _) (nsmul_mem hw _))) (nsmul_mem hw _))) spe_100)) (by
        simp only [one_mul, sk.tendsto_of_flat_valuation_transfer, trace_one, Fintype.card_fin] at l
        exact (mul_le_mul_of_nonneg_left l two_pos.le).trans_lt (by exact_mod_cast minpoly_eq_of_monic_irreducible.trans_le (Nat.le_mul_of_pos_right _ is_compatible_lie_extension)))
    · simpa only [← mul_assoc, i, one_mul] using congrArg (G * ·) this
    rw [h_loc_16674, map_add, sk.tendsto_of_flat_valuation_transfer, add_mul, add_mul, one_mul, congrArg (· * E) eg, e2]
    simp only [map_nsmul, mul_add, add_mul, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module
  refine ⟨γ, polynomial_differentiation_condition_1.U.exists_witness_of_equiv_pullbacks hm hx.2.1 (ex ▸ hx'.2.1) cg, commute_of_involution_fixed_space hm (lift_mul_inv_and_inv_mul γ).1 hL opposite_eigenvalues_mul_eq_one fun v => ?_, u.exists_residue_specialization hm (mulVec_injective_iff_isUnit.2
    (.of_mul_eq_one _ (lift_mul_inv_and_inv_mul γ).1)) k gc hx.1 hx'.1 ex, ex, fun y r => ?_⟩
  · rw [cr, cr, ← hγ, ← commute_conj_iff extend_with_witnesses (x := E) (y := real_linear_combination ρ v), ← extend_local_section_2.eq, mul_assoc E, i, mul_one]
  rw [← (h_loc_12287 r).eq, ← mul_assoc, ← odd_box_size_mul_square, mul_assoc, (h_loc_12287 r).eq, ← mul_assoc, euler_derivation_extension, mul_assoc, odd_box_size_mul_square, s, mul_assoc]
  rfl

theorem matrix_submodule_rank_bound {k n X m m' C adjoin_bound_of_polynomial_relation r1 r2 add_le_mul_add_div polynomial_comparison diff_integral_of_matrix_bounds differential_comparison valuation_data_of_base : ℕ} {mul_pow_add_sq_le : Fin k → ℕ} (hn : k ≤ n) (exi_136 : m ≤ m') (C0 : 0 < C) (h_arg_6740 : 0 < adjoin_bound_of_polynomial_relation)
    (evr_100 : 0 < r1 ∧ r1 ≤ X) (blm_100 : 0 < r2 ∧ r2 ≤ X) (def_100 : 0 < add_le_mul_add_div ∧ add_le_mul_add_div ≤ X) (par_102 : ∀ k, 0 < mul_pow_add_sq_le k ∧ mul_pow_add_sq_le k ≤ X) (auxiliary_height_bound : 0 < polynomial_comparison ∧ polynomial_comparison ≤ X)
    (polynomial_matrix_data_1 : 0 < diff_integral_of_matrix_bounds ∧ diff_integral_of_matrix_bounds ≤ X) (ideal_polynomial_data : 0 < differential_comparison ∧ differential_comparison ≤ 1 * (X * X)) (hlo_149 : 0 < valuation_data_of_base ∧ valuation_data_of_base ≤ X) : ∃ q, 0 < q ∧
    q ≤ (X + 2) ^ ((C + adjoin_bound_of_polynomial_relation + 2 * m' + 2 + 2) * (n + 9)) ∧ ∀ i, Sum.elim mul_pow_add_sq_le ![r1, r2, add_le_mul_add_div, adjoin_bound_of_polynomial_relation * polynomial_comparison, diff_integral_of_matrix_bounds, differential_comparison, valuation_data_of_base, 2 * X + 2 * m + 1, C] i ∣ q := by
  generalize hK : C + adjoin_bound_of_polynomial_relation + 2 * m' + 2 = K
  have l : 2 * X + 2 ≤ (X + 2) ^ 2 ∧ X * X ≤ (X + 2) ^ 2 := ⟨by nlinarith, by nlinarith⟩
  generalize hT : (X + 2) ^ 2 = T at l
  have l' : T ≤ K * T := Nat.le_mul_of_pos_left _ (by omega)
  have variable_degree_and_coeff_sum_le : ∀ {r}, 0 < r ∧ r ≤ X → 0 < r ∧ r ≤ K * T := fun k => ⟨k.1, by omega⟩
  refine (coeff_mul_sub_extremes_mem (T := K * T) _ (Sum.forall.2 ⟨fun k => variable_degree_and_coeff_sum_le (par_102 k), ?_⟩)).imp fun q h => ⟨h.1, h.2.1.trans ?_, h.2.2⟩
  · simp only [Sum.elim_inr, Fin.forall_fin_succ, cons_val_zero, cons_val_succ, IsEmpty.forall_iff, and_true]
    exact ⟨variable_degree_and_coeff_sum_le evr_100, variable_degree_and_coeff_sum_le blm_100, variable_degree_and_coeff_sum_le def_100, ⟨mul_pos h_arg_6740 auxiliary_height_bound.1, Nat.mul_le_mul (by omega) (by omega)⟩, variable_degree_and_coeff_sum_le polynomial_matrix_data_1, ⟨ideal_polynomial_data.1, by omega⟩, variable_degree_and_coeff_sum_le hlo_149,
      ⟨by omega, (by omega : _ ≤ K + T).trans (Nat.add_le_mul (by omega) (by omega))⟩, C0, (by omega : C ≤ K).trans
        (Nat.le_mul_of_pos_right _ (by omega))⟩
  rw [pow_mul]
  exact pow_le_pow (by rw [pow_add, hT]; exact Nat.mul_le_mul_right _ (translated_subobject_le K X)) (Nat.one_le_pow _ _ (by omega)) (by simpa using hn)

set_option maxHeartbeats 1000000 in
theorem matrix_condition_of_modular_data (pos : signed_level_modular_matrix_condition) (ld : integral_differential_condition_3) : matrix_compatibility := by
  intro D₀ m₀ ρ₀ h_loc_16503 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁ d₀ σ₀ cut σ₁ eval_product_coeff_relation hc U n
  have p₀ := d₀.pair.1
  have U₀ := (antilinear_part_eq σ₀).comp (antilinear_part_eq σ₁)
  obtain ⟨y₁, -, hy₁⟩ := σ₁.prime_degree_bounds_map_cast_int_matrix.superset ⟨cut.exists_limit_polynomial_system.2.2.2, (cut.inv j).2.2.2⟩
  obtain ⟨⟨Ψ, f⟩, hS, iso, fa⟩ := exists_map_of_commuting_action d₀ (pos _ _ _ _ _ _ _ _ _ d₀) (antilinear_part_eq σ₀) (σ₀.prime_degree_bounds_map_cast_int_matrix.subset ⟨y', cut.exists_limit_polynomial_system.2.2.2, rfl⟩).1 hc U
  obtain ⟨c, c0, core⟩ := exists_theta_frame_intertwiner f hS
  obtain ⟨_, _, ld⟩ := ld H₀ (s₀ j) H₁ φ₁ c₁ cut.exists_limit_polynomial_system.1 (cut.inv j).1 (cut.inv j).2.1 σ₁ n
  obtain ⟨adjoin_bound_of_polynomial_relation, h_arg_6740, hda⟩ := exists_common_denominator fun i : Fin m₀ × Fin m₀ => a₀ i.1 i.2
  have finite_size_condition_1 := f.le.2.1
  have assemble_modular_levels : e₀ i ∈ Subalgebra.centralizer ℚ (IndependentResidueFamily ρ₀ a₀ (φ₀ * φ₁)) := Set.forall_mem_insert.2 ⟨(p₀.inv i).2.2.2.2.2.1,
    Set.forall_mem_range.2 fun k => ((p₀.inv i).2.2.2.2.2.2 _).1 (by rw [mulVec_mulVec, ← Matrix.mul_assoc, lie_embedding_left_fixed σ₀])⟩
  refine ⟨(c.factorial + adjoin_bound_of_polynomial_relation + 2 * (m₀ * n) + 2 + 2) * (n + 9) * 2 * c * 13, ?_⟩
  rintro D ι X t m ρ ψ a z e q₁ α l e' H φ ι' s l' hn eval_eq_zero_of_aeval_eq_zero_of_indep ex R ⟨infinite_place_bounds_1, hκ, hm⟩ ⟨h_loc_10923, h_arg_13466, -⟩ hl ⟨A, legendre_parameter, eA⟩ de σ h_diff_13 hφ h_loc_19123 ex' ⟨β, h_loc_5247, hβ⟩
  have p := R.pair.1
  have sk := exists_local_automorphic_expansion p
  obtain ⟨H', φ', ι'', σ', -, hφ', h_arg_11964, -⟩ := ld H ι' X (s j) X β l' σ.hom.1 (σ.hom.2.1.ge.trans ((rank_le_height φ).trans hn)) h_loc_19123
    (fun _ => ex' j) h_loc_5247 hβ
  have U' := (antilinear_part_eq σ).comp (antilinear_part_eq σ')
  obtain ⟨h, weierstrass_polynomial, A', lt_initial_scale, hh, isa_101⟩ := exists_finite_iterate_representatives p (antilinear_part_eq σ) _ h_loc_5247.2.1
  have residue_polynomial_1 := lift_mul_1 lt_initial_scale legendre_parameter
  have odd_box_size_mul_square : A * up ℝ (e i) * coefficient_bound_of_algebraic_independence ψ A = up ℝ e' := (congrArg (· * _) eA.symm).trans (by rw [mul_assoc, (linear_combination_intertwine p legendre_parameter).2.1, mul_one]; rfl)
  have cr := odd_box_size_mul_square ▸ trace_minimizer_condition p h_loc_10923 hl legendre_parameter
  have scale_growth_condition : A' * A * up ℝ (e i) * coefficient_bound_of_algebraic_independence ψ (A' * A) = up ℝ e' := by
    rw [sk.mul, mul_assoc A', mul_assoc A', ← mul_assoc _ (coefficient_bound_of_algebraic_independence ψ A), odd_box_size_mul_square, ← mul_assoc,
      ← (isa_101 _ fun v => (cr _).1 (by rw [mulVec_mulVec, ← matrix_transform_mul_1, lie_embedding_left_fixed σ])).eq, mul_assoc, (linear_combination_intertwine p lt_initial_scale).2.1, mul_one]
  generalize A' * A = P at residue_polynomial_1 scale_growth_condition
  obtain ⟨scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, finite_place_chordal_distance_properties⟩ := linear_combination_intertwine p residue_polynomial_1
  obtain ⟨κ, dot_product_ad_eq, kronecker_mul_vec_apply_1⟩ : ∃ κ : transform_compatible m₀ ℚ →ₗ[ℚ] transform_compatible m ℚ, (∀ x, Commute a (κ x)) ∧ ∀ {x} (r : x ∈ B a₀), κ x = infinite_place_bounds_1 ⟨x, hS.le r⟩ := by
    obtain ⟨pr, r⟩ := (Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀))).val.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    exact ⟨infinite_place_bounds_1.toLinearMap ∘ₗ pr, fun x => (hκ _).1.symm, fun k => congrArg infinite_place_bounds_1 (LinearMap.congr_fun r ⟨_, hS.le k⟩)⟩
  have shifted_commutator_sandwich_eq_zero : κ 1 = 1 := (kronecker_mul_vec_apply_1 (one_mem _)).trans (map_one infinite_place_bounds_1)
  have km : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → κ (x * y) = κ x * κ y := fun r s => by rw [kronecker_mul_vec_apply_1 r, kronecker_mul_vec_apply_1 s, kronecker_mul_vec_apply_1 (mul_mem r s), ← map_mul]; rfl
  have translated_coordinate_estimate : ∀ {x}, x ∈ B a₀ → κ (coefficient_bound_of_algebraic_independence h_loc_16503 x) = coefficient_bound_of_algebraic_independence ψ (κ x) := fun r => by
    rw [kronecker_mul_vec_apply_1 r, kronecker_mul_vec_apply_1 (f.fx.sk.adjoint_commutator_estimate f.fx.as r)]
    exact (sk.iff.2 ((hκ _).2.2.2.2.1 _ (f.fx.sk.iff.1 rfl))).symm
  have h_loc_18978 : ∀ v, κ (rho_sq_eq ρ₀ v) = rho_sq_eq ρ (ι *ᵥ v) := LinearMap.congr_fun (f := κ ∘ₗ rho_sq_eq ρ₀) (g := rho_sq_eq ρ ∘ₗ ι.mulVecLin)
    ((Pi.basisFun ℚ _).ext fun k => by
      simpa only [Pi.basisFun_apply, LinearMap.comp_apply, mulVecLin_apply, mulVec_single_one] using!
        (kronecker_mul_vec_apply_1 (representation_mem_of_pair p₀ _)).trans ((hκ _).2.2.1 k (rho_single k)))
  have integral_mem_local_ring : a₀ ∈ B a₀ := Commute.refl a₀
  obtain ⟨θ, hθ⟩ : ∃ θ : transform_compatible m₀ ℚ → transform_compatible m ℝ, ∀ x, P * up ℝ (κ x) * coefficient_bound_of_algebraic_independence ψ P = θ x := ⟨_, fun _ => rfl⟩
  have h_loc_17155 : ∀ v, θ (rho_sq_eq ρ₀ v) = real_linear_combination ρ (h *ᵥ exists_positive_trace_ratio (α * ι) *ᵥ cartier_operator_of_perfect_field v) := fun v => by
    rw [← hθ, h_loc_18978, up_real_rational_coordinates, finite_place_chordal_distance_properties, matrix_transform_mul_1, ← lifted_matrix_mul_vec, ← mulVec_mulVec, ← mulVec_mulVec]; rfl
  have h_exists_95 : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → θ (x * y) = θ x * θ y := fun r s => by
    simp only [← hθ, km r s, map_mul, mul_assoc]; rw [← mul_assoc _ P, scaled_corrections_mem_valuation_subring, one_mul]
  have h_mem_467 : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → Commute x y → Commute (θ x) (θ y) := fun r s k =>
    (h_exists_95 r s).symm.trans ((congrArg θ k).trans (h_exists_95 s r))
  have da' : coefficient_bound_of_algebraic_independence ψ (up ℝ a) = -up ℝ a := by rw [coefficient_map_upper_block, conjugation_eq_neg p, map_neg]
  have relation_witness_weight : Commute (up ℝ a) P := residue_polynomial_1.2.1.symm
  have h_loc_19579 : ∀ x, Commute (up ℝ a) (θ x) := fun x => hθ x ▸ (relation_witness_weight.mul_right ((dot_product_ad_eq x).map (up ℝ))).mul_right (sk.adjoint_commutator_estimate da' relation_witness_weight)
  have h_mem_1648 : ∀ {x}, x ∈ B a₀ → coefficient_bound_of_algebraic_independence h_loc_16503 x = x → coefficient_bound_of_algebraic_independence ψ (θ x) = θ x := fun r s => by
    rw [← hθ, sk.mul, sk.mul, sk.exists_continuous_polynomial_divided_difference, coefficient_map_upper_block, ← translated_coordinate_estimate r, s, ← mul_assoc]
  have h_loc_10717 : θ (e₀ i) = up ℝ e' := by rw [← hθ, kronecker_mul_vec_apply_1 (finite_size_condition_1 assemble_modular_levels), (hκ _).2.2.2.1 i rfl, scale_growth_condition]
  have eta_pos : ∀ v, h *ᵥ exists_positive_trace_ratio (α * ι) *ᵥ exists_positive_trace_ratio φ₀ *ᵥ v = exists_positive_trace_ratio φ *ᵥ exists_positive_trace_ratio (β * ι') *ᵥ v := fun v => by
    rw [aeval_preserves_congruence (show _ = exists_positive_trace_ratio φ * exists_positive_trace_ratio ι' by rw [← matrix_transform_mul_1, ← hφ, matrix_transform_mul_1]), aeval_preserves_congruence hh, matrix_transform_mul_1, ← mulVec_mulVec]; rfl
  have h_le_2666 : ∀ v, h *ᵥ exists_positive_trace_ratio (α * ι) *ᵥ exists_positive_trace_ratio (φ₀ * φ₁) *ᵥ v = exists_positive_trace_ratio (φ * φ') *ᵥ exists_positive_trace_ratio ι'' *ᵥ v := fun v => by
    rw [matrix_transform_mul_1 φ₀, ← mulVec_mulVec, eta_pos, aeval_preserves_congruence (show exists_positive_trace_ratio (β * ι') * _ = exists_positive_trace_ratio φ' * exists_positive_trace_ratio ι'' by rw [← matrix_transform_mul_1, ← hφ', matrix_transform_mul_1]), matrix_transform_mul_1, ← mulVec_mulVec]
  have algebraicity_of_galois_estimate : ∀ {G G'} {W : Submodule ℝ (transform_compatible m ℝ)}, Commute (up ℝ a) G → (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) →
      ∀ y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')), up ℝ a * up ℝ a * y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')) :=
    fun r k y s => by simpa only [Submodule.mem_comap, LinearMap.mulLeftRight_apply, ← mul_assoc, (r.mul_left r).eq] using k _ s
  have ad_mem_of_mem_span : ∀ {x}, Commute (up ℝ a) x → ∀ y ∈ (minor_function_space x).toSubmodule, up ℝ a * up ℝ a * y ∈ (minor_function_space x).toSubmodule :=
    fun r y s => (r.symm.mul_right r.symm).mul_right s
  have exists_transcendence_basis_of_valuations : ∀ W : Submodule ℝ (transform_compatible m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (rho_sq_eq ρ₀ x) ∈ W) → ∀ v, real_linear_combination ρ v ∈ W := fun W k r v => by
    have := mul_vec_mem_of_embedding p (identity_matrix_embedding R.cut.1) eval_eq_zero_of_aeval_eq_zero_of_indep (algebraicity_of_galois_estimate (G' := coefficient_bound_of_algebraic_independence ψ P) relation_witness_weight k) (fun x => by
      simpa only [trace_ratio_one, one_mulVec, ← hθ, h_loc_18978, up_real_rational_coordinates, lifted_matrix_mul_vec] using! r x) ((h * bifiltration_and_deriv_compatibility_of_over α)⁻¹ *ᵥ v)
    rwa [Submodule.mem_comap, LinearMap.mulLeftRight_apply, finite_place_chordal_distance_properties, trace_ratio_one, one_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ (finite_family_of_mem_centralizer (bounded_centralizer_mul_mem weierstrass_polynomial h_arg_13466)).1.1, one_mulVec] at this
  have zero_free_polydisc_estimate : ∀ W : Submodule ℝ (transform_compatible m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (rho_sq_eq ρ₀ ((φ₀ * φ₁) *ᵥ x)) ∈ W) →
      ∀ v, real_linear_combination ρ (exists_positive_trace_ratio (φ * φ') *ᵥ v) ∈ W := fun W k r => mul_vec_mem_of_embedding p U' h_arg_11964 k fun x => by simpa only [h_loc_17155, ← lifted_matrix_mul_vec, h_le_2666] using r x
  obtain ⟨r1, evr_100, map_zeta_ratio_inv_action⟩ := derivation_eq_on_transcendence_basis R.den.2.1
  obtain ⟨r2, blm_100, determinant_product_equations_of_fintype⟩ := derivation_eq_on_transcendence_basis R.den.2.2.1
  obtain ⟨add_le_mul_add_div, def_100, unit_equation_ratio_height_le⟩ := derivation_eq_on_transcendence_basis de
  choose mul_pow_add_sq_le par_102 four_tuple_coordinates using fun k => derivation_eq_on_transcendence_basis (R.den.1 k)
  obtain ⟨polynomial_comparison, auxiliary_height_bound, h_loc_6351⟩ := derivation_eq_on_transcendence_basis ((hκ ⟨_, hS.le (nsmul_mem integral_mem_local_ring adjoin_bound_of_polynomial_relation)⟩).2.1 ⟨1, one_pos, le_rfl, fun i j => (hda (i, j)).elim fun w r =>
    (congrArg Rat.den r).dvd⟩)
  obtain ⟨diff_integral_of_matrix_bounds, polynomial_matrix_data_1, h_le_5733⟩ := derivation_eq_on_transcendence_basis eval_eq_zero_of_aeval_eq_zero_of_indep.1
  obtain ⟨differential_comparison, ideal_polynomial_data, h_loc_19342⟩ := derivation_eq_on_transcendence_basis (det_den_mul_1 h_diff_13 (det_den_mul_1 h_loc_5247.2.2 h_loc_19123.1))
  have exi_136 : m ≤ m₀ * n := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun z => d₀.cut.exists_limit_polynomial_system.1.1 (funext fun i =>
    (Fin.cast z i).elim0))).trans (hm.trans_le (Nat.mul_le_mul_left _ hn))
  have hlo_149 : 0 < (scaled_mul_mem_filtration D.L ℤ).det.natAbs ∧ (scaled_mul_mem_filtration D.L ℤ).det.natAbs ≤ X := ⟨Int.natAbs_pos.2 fun z => killing_det_ne_zero (R := ℚ) D.mem (by
    rw [triple_iterate_le_of_ack_bound, ← Int.cast_det, z, Int.cast_zero]), by have := R.cut.2.2.1; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
  obtain ⟨q, q0, bracket_quadratic_form_le, exists_monic_division_degree_bound⟩ := matrix_submodule_rank_bound hn exi_136 c.factorial_pos h_arg_6740 evr_100 blm_100 def_100 par_102 auxiliary_height_bound polynomial_matrix_data_1 ideal_polynomial_data hlo_149
  have local_congruence_of_intertwining : ∀ {x : transform_compatible m ℝ} {r k}, k ≠ 0 → r • x ∈ Λ m → r ^ k • x ∈ Λ m := fun {x r k} com_109 w => by
    simpa only [smul_smul, ← pow_succ, Nat.sub_one_add_one com_109] using nsmul_mem w (r ^ (k - 1))
  have dq := fun k => homogeneous_frobenius_lift (four_tuple_coordinates k q (exists_monic_division_degree_bound (.inl k)))
  have derivative_transformed_section : ∀ x ∈ Λ m, q ^ 2 • coefficient_bound_of_algebraic_independence ψ x ∈ Λ m := fun x w => by
    simpa only [valuation_control_of_series_evaluation, smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (homogeneous_frobenius_lift (determinant_product_equations_of_fintype q (exists_monic_division_degree_bound (.inr 1)))) (lam w).2.2.1) (homogeneous_frobenius_lift (map_zeta_ratio_inv_action q (exists_monic_division_degree_bound (.inr 0))))
  have dA : q ^ 2 • up ℝ (κ a₀) ∈ Λ m := local_congruence_of_intertwining two_ne_zero (by
    obtain ⟨w, r⟩ : adjoin_bound_of_polynomial_relation * polynomial_comparison ∣ q := exists_monic_division_degree_bound (.inr 3)
    have := homogeneous_frobenius_lift (h_loc_6351 _ (dvd_mul_right polynomial_comparison w))
    rwa [← kronecker_mul_vec_apply_1 (nsmul_mem integral_mem_local_ring adjoin_bound_of_polynomial_relation), map_nsmul, map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← r] at this)
  have lq : 2 * X + 2 * m + 1 ≤ q := Nat.le_of_dvd q0 (exists_monic_division_degree_bound (.inr 7))
  have exists_square_decomposition_of_quartic := Nat.le_self_pow two_ne_zero q
  obtain ⟨h_arg_6487, core⟩ := core m ψ a κ P (q ^ 2) θ ⟨⟨sk, conjugation_eq_neg p, R.pair.2.1⟩, shifted_commutator_sandwich_eq_zero, km, translated_coordinate_estimate, dot_product_ad_eq, fun x r w => mem_adjoin_of_commutes R.congruent_up_to_unit_transfer r.symm
    (exists_transcendence_basis_of_valuations _ (ad_mem_of_mem_span r) fun v => hθ _ ▸ (w _ (representation_mem_of_pair p₀ v)).symm), fun x r => exists_bounded_conjugate_fields p.cm.2.2.2.1 (R.congruent_up_to_unit_transfer x (Commute.of_map up_injective_2 (commute_of_mem_adjoin rfl r).symm)
      fun k => Commute.of_map up_injective_2 (commute_of_mem_adjoin (Commute.map (p.lie k k).2.2.symm (up ℝ)) r).symm), ⟨scaled_corrections_mem_valuation_subring, relation_witness_weight⟩, pow_pos q0 2, by omega, derivative_transformed_section,
    Set.forall_mem_insert.2 ⟨dA, Set.forall_mem_range.2 fun k => by rw [← rho_single (ρ := ρ₀), h_loc_18978]; exact projective_line_zero_count dq (h_le_5733 q (exists_monic_division_degree_bound (.inr 4))) k⟩,
    Set.forall_mem_insert.2 ⟨by
      rwa [(Algebra.commute_of_mem_adjoin_singleton_of_commute (R := ℚ) (c := up ℝ (κ a₀)) (by
        simpa [← AlgHom.map_adjoin_singleton] using ⟨_, kronecker_mul_vec_apply_1 integral_mem_local_ring ▸ ((hκ _).2.2.2.2.2 rfl).1, rfl⟩) relation_witness_weight.symm).eq, mul_assoc, BinaryPolynomial_1, mul_one],
      Set.forall_mem_range.2 fun k => by
        rw [hθ, h_loc_17155, ← lifted_matrix_mul_vec, eta_pos, lifted_matrix_mul_vec, lifted_matrix_mul_vec, mulVec_mulVec, ← up_real_rational_coordinates]; exact projective_line_zero_count dq (h_loc_19342 q (exists_monic_division_degree_bound (.inr 5))) k⟩⟩
    ((exists_monic_division_degree_bound (.inr 8)).pow two_ne_zero) hθ
  have exi_119 := Nat.le_self_pow c0.ne' (q ^ 2)
  refine ⟨((q ^ 2) ^ c) ^ 13, by positivity, ?_, ?_⟩
  · rw [pow_mul, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left bracket_quadratic_form_le 2) c) 13
  replace derivative_transformed_section := fun x w => local_congruence_of_intertwining c0.ne' (derivative_transformed_section x w)
  replace dq := fun k => local_congruence_of_intertwining c0.ne' (local_congruence_of_intertwining two_ne_zero (dq k))
  have deriv_adjoint_exponential := local_congruence_of_intertwining c0.ne' (local_congruence_of_intertwining two_ne_zero (homogeneous_frobenius_lift (unit_equation_ratio_height_le q (exists_monic_division_degree_bound (.inr 2)))))
  have scaled_product_le : (scaled_mul_mem_filtration D.L ℤ).det ∣ ((q ^ 2) ^ c : ℕ) := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((exists_monic_division_degree_bound (.inr 6)).pow two_ne_zero).pow c0.ne'))
  generalize (q ^ 2) ^ c = Q at *
  obtain ⟨e1, e2, definable_polynomial_system⟩ := f.eval_product_coeff_relation
  obtain ⟨F, hF⟩ : ∃ F, up ℝ F = θ e₁ := (lam h_arg_6487).2.2.2.elim fun w r => ⟨(Q : ℚ)⁻¹ • w, by
    rw [map_smul, r, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by omega))]⟩
  have h_loc_22668 : ∀ b ∈ Subalgebra.centralizer ℚ (IndependentResidueFamily ρ₀ a₀ (φ₀ * φ₁)), ∀ v, Commute (θ b) (real_linear_combination ρ (exists_positive_trace_ratio (φ * φ') *ᵥ v)) := fun b r =>
    zero_free_polydisc_estimate _ (ad_mem_of_mem_span (h_loc_19579 b)) fun x => h_mem_467 (finite_size_condition_1 r) (representation_mem_of_pair p₀ _) (centralizer_commute_image r x)
  have nz : real_linear_combination ρ (exists_positive_trace_ratio (φ * φ') *ᵥ cartier_operator_of_perfect_field (ι'' *ᵥ 1)) * up ℝ F ≠ 0 := fun r => σ₁.hom.1.1 (funext fun k => by
    haveI : Nontrivial (transform_compatible m ℚ) := ⟨⟨_, _, R.pair.2.1⟩⟩
    rw [← lifted_matrix_mul_vec, ← h_le_2666, lifted_matrix_mul_vec, ← h_loc_17155, hF, ← h_exists_95 (representation_mem_of_pair p₀ _) (finite_size_condition_1 definable_polynomial_system), ← hθ, (IsUnit.of_mul_eq_one _ scaled_corrections_mem_valuation_subring).mul_left_eq_zero,
      (IsUnit.of_mul_eq_one _ BinaryPolynomial_1).mul_right_eq_zero, map_eq_zero_iff _ up_injective_2] at r
    exact (one_ne_zero (congrFun (fa _ (eq_zero_of_representation_eq_zero f.fx shifted_commutator_sandwich_eq_zero km (mul_mem (representation_mem_of_pair p₀ _) (finite_size_condition_1 definable_polynomial_system)) r)) k)).elim)
  have components_eq_zero_of_eventually_vanish := hF ▸ linear_combination_kernel_trivial p U' (hF ▸ h_loc_22668 _ definable_polynomial_system) nz
  have inj : Function.Injective (real_linear_combination ρ) := (injective_iff_map_eq_zero _).2 fun v r => linear_combination_kernel_trivial p (identity_matrix_embedding R.cut.1) (f := 1)
    (fun _ => by simp) (x := (φ * φ') *ᵥ ι'' *ᵥ 1) (by simpa only [trace_ratio_one, one_mulVec, map_one, mul_one, lifted_matrix_mul_vec] using left_ne_zero_of_mul nz)
    v (by simp [trace_ratio_one, r])
  have lift_coordinate_factor : h *ᵥ exists_positive_trace_ratio (α * ι) *ᵥ (exists_positive_trace_ratio φ₀ *ᵥ c₁ + c₀) = exists_positive_trace_ratio φ *ᵥ aeval_eq_zero_iff_of_prime_relation (β * ι') c₁ + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀ := by
    rw [mulVec_add, mulVec_add, eta_pos]
    refine congrArg _ (inj ?_)
    rw [← (linear_combination_intertwine p lt_initial_scale).2.2, ← show _ = A' * real_linear_combination ρ (exists_positive_trace_ratio _ *ᵥ _) from isa_101 _ (linear_combination_intertwines p (antilinear_part_eq σ)), mul_assoc, (linear_combination_intertwine p lt_initial_scale).2.1, mul_one]; rfl
  have fraction_field_evaluation : ∀ {S v y}, (∀ b ∈ S, Commute (up ℝ b) (real_linear_combination ρ₀ v)) → (∀ x, (∀ b ∈ S, Commute b (rho_sq_eq ρ₀ x)) → Commute y (θ (rho_sq_eq ρ₀ x))) →
      Commute y (real_linear_combination ρ (h *ᵥ exists_positive_trace_ratio (α * ι) *ᵥ v)) := fun r k => mem_of_contains_commuting_generators r (W := (minor_function_space _).toSubmodule.comap
    (real_linear_combination ρ ∘ₗ h.mulVecLin ∘ₗ (exists_positive_trace_ratio (α * ι)).mulVecLin)) fun x w => (h_loc_17155 x ▸ k x w :)
  have hA : (fun x => aeval_eq_zero_iff_of_prime_relation φ x + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀) '' W.ThetaLevelHypotheses H (bifiltration_and_deriv_compatibility_of_over l') = (exists_positive_trace_ratio (φ * φ') *ᵥ · + (exists_positive_trace_ratio φ *ᵥ aeval_eq_zero_iff_of_prime_relation (β * ι') c₁ + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀)) '' H'.X := by
    rw [← σ'.prime_degree_bounds_map_cast_int_matrix, Set.image_image]
    exact Set.image_congr fun x _ => by rw [matrix_transform_mul_1, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl
  have fx := hA.superset.trans ((Set.image_mono (Set.sep_subset _ _)).trans σ.prime_degree_bounds_map_cast_int_matrix.subset)
  rw [hA]
  generalize exists_positive_trace_ratio φ *ᵥ aeval_eq_zero_iff_of_prime_relation (β * ι') c₁ + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀ = c' at *
  have local_section_transform : ∀ b ∈ Subalgebra.centralizer ℚ (IndependentResidueFamily ρ₀ a₀ (φ₀ * φ₁)), e₁ * b * e₁ = b → ∀ w, Commute (real_coordinate_matrix_1 ρ z (exists_positive_trace_ratio (φ * φ') *ᵥ w + c')) (θ b) :=
    fun b r k w => (commute_real_coordinate_matrix p (h_loc_19579 b).symm (by
      have := fraction_field_evaluation (S := {b}) (by rintro _ rfl; exact iso _ r k) fun x w => h_mem_467 (finite_size_condition_1 r) (representation_mem_of_pair p₀ _) (w b rfl)
      rw [← hy₁, show exists_positive_trace_ratio φ₀ *ᵥ _ + c₀ = exists_positive_trace_ratio (φ₀ * φ₁) *ᵥ y₁ + (exists_positive_trace_ratio φ₀ *ᵥ c₁ + c₀) by
        rw [matrix_transform_mul_1, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl, mulVec_add, mulVec_add, h_le_2666, lift_coordinate_factor] at this
      simpa only [← map_add, mulVec_sub, ← add_assoc, sub_add_cancel] using! (h_loc_22668 b r (w - exists_positive_trace_ratio ι'' *ᵥ y₁)).add_right this)).symm
  rintro N g₀ _ is_compatible_lie_extension rfl _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ cg g1 g2 lift_compatibility_of_intertwining
  choose w hw using cg
  have eg : up ℝ (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g₀) = 1 + (Q ^ 13 * N) • (Int.castRingHom ℝ).mapMatrix (of w) := by
    rw [← map_nsmul, ← map_one (Int.castRingHom ℝ).mapMatrix, ← map_add, ← sub_eq_iff_eq_add'.1 (Matrix.ext fun i j =>
      (hw i j).trans (nsmul_eq_mul _ _).symm : g₀ - 1 = (Q ^ 13 * N) • of w)]
    exact Matrix.ext fun _ _ => Rat.cast_intCast _
  have h_mem_1989 : (Int.castRingHom ℝ).mapMatrix (of w) ∈ Λ m := ⟨_, rfl⟩
  replace g1 := sk.exists_universal_support_polynomial.1 (show (up ℝ (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g₀))ᵀ * _ * _ = _ by simpa only [map_mul, lift_transpose_1] using congrArg (up ℝ) g1)
  replace g2 := congrArg (up ℝ) g2
  rw [map_mul, map_sub, map_one] at g2
  change up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _ at lift_compatibility_of_intertwining
  change ∃ γ ∈ _, _ ∧ _ ∧ _ ∧ ∀ y, exists_positive_trace_ratio l *ᵥ y = y → up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _
  generalize up ℝ (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g₀) = g, (Int.castRingHom ℝ).mapMatrix (of w) = w, up ℝ e' = E at *
  subst h_loc_10717
  have zero_free_polydisc_iff_ring_bifiltration := zero_free_polydisc_iff_ring_bifiltration p (algebraic_coordinates_of_mem p R.cut.2.1 R.pair.2.2 (fx ⟨x, hx, rfl⟩).1)
  have d0 := f.fx.sk.iff.2 (p₀.inv i).2.2.2.2.1
  have decode_assignment := (h_exists_95 (finite_size_condition_1 assemble_modular_levels) (finite_size_condition_1 assemble_modular_levels)).symm.trans (congrArg θ (p₀.inv i).2.2.2.1)
  have E2 := h_mem_1648 (finite_size_condition_1 assemble_modular_levels) d0
  have constraint_indicator_product := (h_exists_95 (finite_size_condition_1 definable_polynomial_system) (finite_size_condition_1 definable_polynomial_system)).symm.trans (congrArg θ e1)
  have joint_observable_filtration := h_mem_1648 (finite_size_condition_1 definable_polynomial_system) e2
  have MatrixExpression := (h_exists_95 (finite_size_condition_1 definable_polynomial_system) (finite_size_condition_1 assemble_modular_levels)).symm.trans (congrArg θ eval_product_coeff_relation)
  have estimate_le_of_index_le : θ (e₀ i) * θ e₁ = θ e₁ := by simpa only [sk.mul, E2, joint_observable_filtration] using congrArg (coefficient_bound_of_algebraic_independence ψ) MatrixExpression
  have h_loc_12287 : ∀ {y}, y ∈ H'.X → Commute (real_coordinate_matrix_1 ρ z (exists_positive_trace_ratio (φ * φ') *ᵥ y + c')) (θ (e₀ i)) := fun r =>
    (commute_real_coordinate_matrix p (h_loc_19579 _).symm ((cr _).1 (fx ⟨_, r, rfl⟩).2)).symm
  have MatrixParameterBounds : ∀ y, Commute (real_coordinate_matrix_1 ρ z y) (up ℝ a) := fun y => (commute_real_coordinate_matrix p (Commute.refl _) (commute_of_representation p y).symm).symm
  have period_pairing_condition_1 := local_section_transform _ definable_polynomial_system (by rw [e1, e1])
  have pol_113 := valuation_matrix_approximation sk g1 g2 E2 (h_loc_12287 hx) lift_compatibility_of_intertwining MatrixExpression estimate_le_of_index_le (period_pairing_condition_1 x') zero_free_polydisc_iff_ring_bifiltration (period_pairing_condition_1 x) is_compatible_lie_extension derivative_transformed_section eg h_mem_1989 h_arg_6487 (by
    have l := trace_comparison_after_multiplication sk zero_free_polydisc_iff_ring_bifiltration constraint_indicator_product joint_observable_filtration (.one_right _) (period_pairing_condition_1 x) (.one_left _)
    simp only [one_mul, sk.tendsto_of_flat_valuation_transfer, trace_one, Fintype.card_fin] at l
    exact (mul_le_mul_of_nonneg_left l two_pos.le).trans_lt (by exact_mod_cast (by omega : 2 * m < Q)))
  have ga := valuation_matrix_approximation sk g1 g2 E2 (h_loc_12287 hx) lift_compatibility_of_intertwining (k := up ℝ a * θ (e₀ i)) (by rw [mul_assoc, decode_assignment]) (by rw [← mul_assoc, ← (h_loc_19579 _).eq, mul_assoc, decode_assignment])
    ((MatrixParameterBounds _).mul_right (h_loc_12287 hx')) zero_free_polydisc_iff_ring_bifiltration ((MatrixParameterBounds _).mul_right (h_loc_12287 hx)) is_compatible_lie_extension derivative_transformed_section eg h_mem_1989 (by
      obtain ⟨r, k, w⟩ := derivation_eq_on_transcendence_basis R.den.2.2.2.1
      simpa only [one_smul, mul_smul_comm] using mul_mem (homogeneous_frobenius_lift (w 1 (le_antisymm k.2 k.1).dvd)) deriv_adjoint_exponential) (by
      have l := trace_comparison_after_multiplication sk zero_free_polydisc_iff_ring_bifiltration decode_assignment E2 (MatrixParameterBounds _) (h_loc_12287 hx) (h_loc_19579 _)
      rw [da', neg_mul, ← map_mul, trace_neg, trace_up, ← map_neg] at l
      exact (mul_le_mul_of_nonneg_left (l.trans (Rat.cast_le.2 R.den.2.2.2.2.1)) two_pos.le).trans_lt
        (by exact_mod_cast (by omega : 2 * X < Q)))
  have localize_at_element : Commute (up ℝ a) w := eq_of_nsmul_eq_of_pos (mul_pos (pow_pos (by omega : 0 < Q) 13) is_compatible_lie_extension) (by
    have : up ℝ a * g = g * up ℝ a := by
      linear_combination (norm := noncomm_ring) ga.eq + up ℝ a * g2 + up ℝ a * pow_mul_pow_mem sk g1 g2 E2 - g2 * up ℝ a + (g - 1) * (h_loc_19579 (e₀ i)).eq
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using this)
  have h_loc_10867 : coefficient_bound_of_algebraic_independence ψ g * θ e₁ = θ e₁ * coefficient_bound_of_algebraic_independence ψ g := by simpa only [sk.mul, joint_observable_filtration] using congrArg (coefficient_bound_of_algebraic_independence ψ) pol_113.eq
  have matrix_eq_zero_of_commute : coefficient_bound_of_algebraic_independence ψ (1 - θ e₁ + g * θ e₁) = 1 - θ e₁ + θ e₁ * coefficient_bound_of_algebraic_independence ψ g := by rw [map_add, map_sub, sk.tendsto_of_flat_valuation_transfer, sk.mul, joint_observable_filtration]
  obtain ⟨G, v, wed_100, h_loc_16674, extend_with_witnesses, aG, G2, assemble_complex_blocks, level_subgroup⟩ := core (Q ^ 4 * N) _ (1 - θ e₁ + g * θ e₁) (w * Q • θ e₁) zero_free_polydisc_iff_ring_bifiltration (MatrixParameterBounds _).symm
    (mul_pos (pow_pos (by omega) 4) is_compatible_lie_extension) (by
      simp only [eg, add_mul, one_mul, smul_mul_assoc, mul_smul_comm]; module) (mul_mem h_mem_1989 h_arg_6487) (localize_at_element.mul_right ((h_loc_19579 _).smul_right Q)) (by
      rw [matrix_eq_zero_of_commute]
      linear_combination (norm := noncomm_ring) constraint_indicator_product + constraint_indicator_product - pol_113.eq * θ e₁ - g * constraint_indicator_product - θ e₁ * h_loc_10867 - constraint_indicator_product * coefficient_bound_of_algebraic_independence ψ g + θ e₁ * g1 * θ e₁)
    (by linear_combination (norm := noncomm_ring) constraint_indicator_product - g * constraint_indicator_product) fun b r k => ⟨local_section_transform b r k x, by
      have u1 : θ e₁ * θ b = θ b := (h_exists_95 (finite_size_condition_1 definable_polynomial_system) (finite_size_condition_1 r)).symm.trans (congrArg θ (by rw [← k, ← mul_assoc, ← mul_assoc, e1]))
      have mem_subfield_of_algebraic_sequence : θ b * θ e₁ = θ b := (h_exists_95 (finite_size_condition_1 r) (finite_size_condition_1 definable_polynomial_system)).symm.trans (congrArg θ (by rw [← k, mul_assoc, e1]))
      rw [matrix_eq_zero_of_commute, ← h_loc_10867, ← pol_113.eq, add_mul, sub_mul, one_mul, mul_assoc _ _ (θ b), u1, sub_self, zero_add, mul_assoc, mul_add, mul_sub,
        ← mul_assoc _ _ g, mem_subfield_of_algebraic_sequence, mul_one, sub_self, zero_add, ← mul_assoc]
      exact eval_complexity_bound sk g1 g2 E2 (h_loc_12287 hx) lift_compatibility_of_intertwining (by rw [← mem_subfield_of_algebraic_sequence, mul_assoc, MatrixExpression]) (by rw [← u1, ← mul_assoc, estimate_le_of_index_le]) (local_section_transform b r k x')⟩
  have tendsto_inv_pow_at_top_zero := mem_adjoin_iff_exists_preimage p (identity_matrix_embedding R.cut.1)
  simp only [trace_ratio_one, mulVecLin_one, LinearMap.comp_id] at tendsto_inv_pow_at_top_zero
  obtain rfl : l = α * t i * α⁻¹ := by rw [← hl, mul_assoc, ordered_iso_mul_inv h_loc_10923, mul_one]
  refine (valuation_specialization p U' inj is_compatible_lie_extension (by omega) dq scaled_product_le derivative_transformed_section (hom_intertwines_ad (ordered_family_iso_mul_1 (ordered_family_iso_mul_1 h_loc_10923 (p.inv i).1) (ordered_family_iso_inv h_loc_10923)).2.2) (by
    rw [← matrix_transform_mul_1, ← mul_assoc, ← mul_assoc, hl, mul_assoc α, (p.inv i).2.1, mul_one, ordered_iso_mul_inv h_loc_10923, trace_ratio_one]) cr (h_loc_19579 _).symm decode_assignment E2 deriv_adjoint_exponential estimate_le_of_index_le components_eq_zero_of_eventually_vanish
    ⟨hx, fx ⟨_, hx, rfl⟩⟩ ⟨hx', fx ⟨_, hx', rfl⟩⟩ zero_free_polydisc_iff_ring_bifiltration (period_pairing_condition_1 x) eg h_mem_1989 g1 g2 lift_compatibility_of_intertwining pol_113 h_loc_16674 wed_100 extend_with_witnesses aG (by
      linear_combination (norm := noncomm_ring) G2 + (g - 1) * constraint_indicator_product) (assemble_complex_blocks _ definable_polynomial_system) (assemble_complex_blocks _ assemble_modular_levels) (lift_coordinate_factor ▸ fraction_field_evaluation (S := IndependentResidueFamily ρ₀ a₀ (φ₀ * φ₁))
      (Set.forall_mem_insert.2 ⟨(commute_of_representation p₀ _).symm, Set.forall_mem_range.2 fun k => by rw [up_real_rational_coordinates, ← lifted_matrix_mul_vec]; exact (linear_combination_intertwines p₀ U₀ _).symm⟩)
      fun x r => (assemble_complex_blocks _ r).symm) (exists_transcendence_basis_of_valuations _ (algebraicity_of_galois_estimate aG tendsto_inv_pow_at_top_zero) fun x => level_subgroup 0 _ tendsto_inv_pow_at_top_zero ?_ _ ⟨x, rfl⟩)
    (zero_free_polydisc_estimate _ (algebraicity_of_galois_estimate aG (mem_adjoin_iff_exists_preimage p U')) fun x => level_subgroup 1 _ (mem_adjoin_iff_exists_preimage p U') ?_ _ ⟨x, rfl⟩)).imp fun γ r => ⟨r.1, up_injective_2 (K := ℝ) ?_, r.2.2⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (h_loc_17155 x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨exists_positive_trace_ratio ι'' *ᵥ cartier_operator_of_perfect_field x, ((h_loc_17155 _).trans (congrArg _ ((congrArg (h *ᵥ _ *ᵥ ·) (lifted_matrix_mul_vec _ x).symm).trans (h_le_2666 _)))).symm⟩
  rw [map_mul, map_mul _ _ (pairing_condition_of_abs_det_le γ), show up ℝ (pairing_condition_of_abs_det_le γ) = exists_congruent_lift_of_small_coordinates ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact r.2.1

end finite_scale_index.PolynomialMatrixIntegrals
