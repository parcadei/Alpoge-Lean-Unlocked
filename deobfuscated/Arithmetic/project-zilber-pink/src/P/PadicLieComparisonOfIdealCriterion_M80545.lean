import P.MulLeSmallRpow_M06950
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.DeterminantBoundsOfStandardForm_M68712
import P.IntermediateFieldDescent_M98796
import P.WeightedBoundsFactorialUnit_M46221
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
open IsLocalRing Polynomial
variable {Λ : IntegralLieBracketBasis l} {p : ℕ}
variable {k : Type} [Field k] (γ : SeparatedWeightHypotheses H k) (δ : SeparatedWeightBounds H k) (μ : ConvexEquivariantParametrization H k) {g g' t t' u : transform_compatible n k}
include γ δ μ
omit γ δ μ
theorem padic_lie_comparison_of_ideal_criterion (exists_bounded_degree_coefficients : RankedValueSpace.automorphic_norm_condition_1) (reg : twisted_matrix_intertwining_condition) : PadicLieComparison.level_factorization_of_power_stability := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.weighted_bounds_factorial_unit
  obtain ⟨c', -, hr⟩ := determinant_bounds_of_standard_form reg s.hH.1
  refine ⟨c + s.s.N + 1, by omega, ?_⟩
  rintro p e rfl hp Λ _ j ϱ m m0 ⟨k, shifted_commutator_sandwich_eq_zero, rfl⟩ ⟨t1, -, matrix_submodule_bound_combined⟩ ⟨-, blm_100⟩ ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ tensor_valuation_bound coordinate_ratio_bound h_loc_22924
  have w := regular_prime_endomorphism exists_bounded_degree_coefficients e
  obtain ⟨h_loc_4674, h_arg_14656, -⟩ := hc e.W (w.exists_adjoin_coeffs_of_valuation_cover (w.hp.coprime_factorial_of_lt (by omega)))
  obtain ⟨γ, δ, μ, -⟩ := hc ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨h_loc_11591, r1, r2, add_le_mul_add_div⟩ := γ.exists_right_inverse_mem t1
  obtain rfl := inv_eq_right_inv r2
  have exists_alg_equiv_of_fixed_values : ∀ g, ϱ * (ϱ⁻¹ * g * ϱ) = g * ϱ := fun g => by rw [← mul_assoc, ← mul_assoc, r2, one_mul]
  have h_mem_1865 : e.C j ∈ G e.H ⊤ ⊤ := by
    rw [← mul_one (e.C j), ← r2, ← mul_assoc, ← exists_alg_equiv_of_fixed_values]; exact mul_mem (mul_mem t1 (mem_group_of_mem_torus deriv_eq_sub_base_value)) r1
  have nu : ∀ {a : ℂ}, e.v.ν a < 1 → a ∈ e.w.V.nonunits := fun {a} h => e.w.V.mem_nonunits_iff_or.2 ((eq_or_ne a 0).imp_right fun z f =>
    ((e.valuation_le_pow_of_mem_pow _).1 f).not_gt (by rw [map_inv₀]; exact (one_lt_inv₀ (e.v.ν.pos z)).2 h))
  obtain ⟨J', complex_sequence_estimate, mutual_dependence_and_separation_1, continuous_derivative_bound_3⟩ := γ.exists_right_inverse_mem (pow_mem h_mem_1865 m)
  have p1 : J' ∈ preserves_product_and_polynomial e.H ℂ Λ := fun y a i f => by_contra fun z => f (h_loc_22924 _ (by
    rw [mulVec_mulVec, mutual_dependence_and_separation_1, one_mulVec]; exact fun i z => by_contra fun f => z (a i f)) i z)
  have p2 : e.C j ^ m ∈ preserves_product_and_polynomial e.H ℂ Λ := fun y a => by
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (J'.mulVecLin.restrict p1) from fun a b f =>
      Subtype.ext (mulVec_injective_of_isUnit (γ.product_automorphism_of_fixed_vectors complex_sequence_estimate).1 (congrArg Subtype.val f))) ⟨y, a⟩
    rwa [← show J' *ᵥ v = y from congrArg Subtype.val v2, mulVec_mulVec, mutual_dependence_and_separation_1, one_mulVec]
  obtain ⟨r, tendsto_inv_pow_at_top_zero, hG⟩ := γ.exists_positive_pow_mem_stabilizer δ μ (γ.generated_le_weight_submonoid (pow_mem h_mem_1865 m)).1 mutual_dependence_and_separation_1 p1 (γ.coordinate_eq_zero_of_single_mem_span (γ.generated_le_weight_submonoid complex_sequence_estimate).1 continuous_derivative_bound_3 (by simp) p2)
  rw [← pow_mul] at hG
  let Ω := algebraicClosure ↥(e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) ℂ
  have : IsAlgClosed Ω := (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed
  obtain ⟨h_arg_13269, h_arg_4730, weierstrass_invariants_and_torsion_mem⟩ := hr c' le_rfl Ω (Nat.cast_ne_zero.2 c'.factorial_ne_zero).isUnit
  obtain ⟨f, f1⟩ : ∃ f : transform_compatible _ Ω, (algebraMap Ω ℂ).mapMatrix f = e.C j := ⟨of fun a b => ⟨_, Ω.algebraMap_mem ⟨(j a b).1, (j a b).2,
    (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ derivation_coordinate_eq_sum a b))⟩⟩, rfl⟩
  obtain ⟨h, h1, t, h2, u, h3, h4, h5⟩ := h_arg_13269.exists_torus_unipotent_conjugate h_arg_4730 (weierstrass_invariants_and_torsion_mem Λ) (ValuedPolynomialModules.height_bound_of_embedding_conjugacy ⟨h_arg_13269, h_arg_4730⟩ (algebraMap Ω ℂ) (g := f ^ (m * r))
    (show (algebraMap Ω ℂ).mapMatrix _ ∈ _ by rwa [map_pow, f1]))
  obtain ⟨h', abv_100, h7, -⟩ := h_arg_13269.exists_right_inverse_mem h1
  have a1 := map_matrix_mem_top (algebraMap Ω ℂ) h_arg_13269.two h1
  have a2 := map_matrix_mem_top (algebraMap Ω ℂ) h_arg_13269.two abv_100
  have a3 := congrArg (algebraMap Ω ℂ).mapMatrix h7
  have le_one_sub_inv_mul : ∀ a b, IsAlgebraic _ ((algebraMap Ω ℂ).mapMatrix h' a b) := fun a b => mem_algebraicClosure_iff.1 (h' a b).2
  have x1 := mul_mem (filtration_antitone le_top a1) t1
  obtain ⟨ω, deformed_anticommutator⟩ := γ.exists_rational_adjoint_span δ μ (pow_mem deriv_eq_sub_base_value (m * r)) (fun i hi z => tensor_valuation_bound i hi (by
      obtain ⟨d, hd⟩ := exists_diagonal_of_mem deriv_eq_sub_base_value
      obtain ⟨a, ha⟩ := binary_lie_comparison_property.exists_ne_zero_in_column r2 i
      have v0 : ϱ *ᵥ Pi.single i 1 ≠ 0 := fun o => ha (by simpa using congrFun o a)
      have wed_100 : e.K.subtype.mapMatrix j *ᵥ ϱ *ᵥ Pi.single i 1 = d i • ϱ *ᵥ Pi.single i 1 := by
        rw [mulVec_mulVec, ← mulVec_smul, ← binary_lie_comparison_property.diagonal_mul_vec_single, mulVec_mulVec, ← hd, exists_alg_equiv_of_fixed_values]; rfl
      rw [hd, diagonal_pow, diagonal_apply_eq] at z
      obtain ⟨q, hq⟩ := eigenvalue_bound_of_nonunit_entries e.w.V w.hp (nu (e.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast w.hp.one_lt)))) (fun a b => by
        rw [← map_one e.K.subtype.mapMatrix, ← map_sub, ← map_pow]; exact nu (coordinate_ratio_bound a b)) v0 wed_100 (Nat.mul_pos m0 tendsto_inv_pow_at_top_zero).ne' z
      rw [hd, diagonal_apply_eq, eigenvalue_power_valuation w e.K.subtype (by omega) v0 wed_100 q hq])) (map_matrix_mem_transform (algebraMap Ω ℂ) h2) (binary_lie_comparison_property.unipotent_induction (P := (· ∈ bounded_lattice_pairs_of_mem e.H ⊤ ⊤ 1)) (one_mem _) (fun _ _ a _ _ => binary_lie_comparison_property.coordinate_mem_padic_subfield trivial a.2 trivial)
      (fun _ _ => mul_mem) (map_matrix_mem_unipotent (algebraMap Ω ℂ) h_arg_13269.two h3))
    (by rw [← map_mul, h5, map_mul]) x1 (by
      rw [mul_assoc, (SemiconjBy.pow_right (exists_alg_equiv_of_fixed_values _) _).eq, ← f1, ← map_pow, ← mul_assoc, ← map_mul, h4, map_mul, map_mul, mul_assoc])
  rw [map_mul, map_one] at a3
  generalize (algebraMap Ω ℂ).mapMatrix h = h, (algebraMap Ω ℂ).mapMatrix h' = h' at a1 a2 a3 le_one_sub_inv_mul x1 deformed_anticommutator
  have cubic_parameter_bound := binary_lie_comparison_property.mul_reverse_mul_eq_one a3 r2
  have it : ∀ g, ϱ⁻¹ * g * ϱ ∈ T e.H ⊤ → h * g * h' ∈ T e.H ⊤ := fun g a => by
    have := mul_mem_group_of_weight_map (Λ := ⊥) (Λ' := ⊥) δ (γ.generated_le_weight_submonoid x1).1 cubic_parameter_bound deformed_anticommutator (exists_transformed_weight deformed_anticommutator cubic_parameter_bound) (by simp) (mem_group_of_mem_torus a)
    rw [mul_assoc h, exists_alg_equiv_of_fixed_values, mul_assoc h, mul_assoc g, ← mul_assoc ϱ, r2, one_mul, ← mul_assoc] at this
    exact sup_le le_rfl (root_submonoid_le fun i p q => (p q).elim) this
  refine ⟨⟨k, binary_lie_comparison_property.SeparatedWeightBounds.int (O := e.W) h_arg_14656 ?_ (matrix_entry_mem_1 (A := e.W.toSubring) h_arg_14656.two shifted_commutator_sandwich_eq_zero), rfl⟩, h', ⟨a2, le_one_sub_inv_mul, fun τ o => ?_⟩,
    fun g a => ⟨a.1, (inv_eq_left_inv a3).symm ▸ it _ a.2⟩⟩
  · rw [← mul_one k, ← binary_lie_comparison_property.rpow_two_div_eq (H := e.H) e.μ e.ϖ, ← mul_assoc]
    refine mul_mem (ValuedPolynomialModules.height_bound_of_embedding_conjugacy ⟨h_loc_4674.map e.W.subtype, h_arg_14656.map e.W.subtype⟩ e.K.subtype ?_) (mem_group_of_mem_torus (binary_lie_comparison_property.unit_parameter_mem_top _ _))
    have := mul_mem (mul_mem a2 (mem_group_of_mem_torus (it _ blm_100))) a1
    rwa [mul_assoc, mul_assoc, mul_eq_one_comm.1 a3, mul_one, ← mul_assoc, mul_eq_one_comm.1 a3, one_mul] at this
  obtain ⟨-, v, v1, -⟩ := δ.mem_twisted_derivation_of_mem (matrix_submodule_bound_combined τ o)
  have mixed_anticommutator_eq_scaled_delta := mul_mem a1 (map_matrix_mem_top τ.toRingHom γ.two a2)
  have y2 := (deformed_anticommutator.mul v1).mul (rational_adjoint_span_map τ.toRingHom (deformed_anticommutator.exi_104 cubic_parameter_bound))
  rw [mul_assoc h, ← mul_assoc ϱ, r2, one_mul, mul_assoc, show ϱ.map τ = τ.toRingHom.mapMatrix ϱ from rfl, ← map_mul, ← mul_assoc ϱ, r2, one_mul] at y2
  rw [inv_eq_left_inv a3]
  exact ⟨mixed_anticommutator_eq_scaled_delta, fun a b => let ⟨i, q, _⟩ := y2.ex γ.toPairedRepresentationBounds mixed_anticommutator_eq_scaled_delta a; ⟨i, y2.homogeneous_gradient_estimate b q⟩⟩
end finite_scale_index.growth_subalgebra
