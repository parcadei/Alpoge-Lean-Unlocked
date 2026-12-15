import P.ResidueCongrMul_M04133

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.C.HomogeneousCoordinates
open MvPolynomial hiding funext
open Matrix hiding map
open finite_scale_index finite_scale_index.valuation_matrix_subring finite_scale_index.valuation_matrix_subring.P Fintype
open valuation_polynomial_data_1 (CompatibleLevelOperators Alg_100)
open M (GermExpressionBound integer_exponent_data entrywise_finite_place_sum)
open AckermannBounds_1 (closed_projective_embedding_mono)
open scoped Classical
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {R b N n : ℕ} {F : ℕ → ℕ} {x : T.X}

theorem exists_ring_model_of_galois_rat_func (s : integer_exponent_data m b) (k : RingHom.ker (aeval m.z : MvPolynomial m.κ Alg_100 →ₐ[Alg_100] T.R) = .span {P | ZeroFreePolydisc R P ∧ aeval m.z P = 0}) (l : R ≤ b)
    {u v : Fin n → T.R} (exists_injective_matrix_extension : ∀ j, GermExpressionBound m b (u j)) (sum_mul_map_sub_sum : ∀ j, v j ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) {c} (h : c ∈ m.χ) {e : ℕ} (w : m.compare_compatible_matrix_images c ^ e = ∑ j, v j * u j) :
    ∃ (e : ℕ) (v : Fin n → T.R), (∀ j, GermExpressionBound m (A 15 b) (v j)) ∧ m.compare_compatible_matrix_images c ^ e = ∑ j, v j * u j := by
  choose U dedekind_valuation_condition_1 matrix_inv_and_det_derivative_formulas using exists_injective_matrix_extension
  choose V half_support_integral using fun j => (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval Alg_100 m.z).le ((m.full _).1 (sum_mul_map_sub_sum j)))
  obtain ⟨r, y, g, p⟩ := Submodule.mem_span_set'.1 (k.le (show monomial c 1 ^ e - ∑ j, V j * U j ∈ _ by
    simp only [RingHom.mem_ker, map_sub, map_pow, map_sum, map_mul, ← monomial_formula_reindex, half_support_integral, ← matrix_inv_and_det_derivative_formulas, w, sub_self]))
  obtain ⟨e, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_bounded_radical_certificate (f := Sum.elim U fun i => (g i).1) (c := Sum.elim V y) (e := e) s.1 s.2.1 (by simp)
    (Sum.rec dedekind_valuation_condition_1 fun i => closed_projective_embedding_mono (g i).2.1 l) (zero_free_polydisc_monomial s h) (by
      rw [Fintype.sum_sum_type]; exact (congrArg _ p).trans (add_sub_cancel _ _))
  refine ⟨e, fun j => aeval m.z (z (.inl j)), fun j => ⟨_, map_zeta_ratio_inv_action _, rfl⟩, ?_⟩
  simpa only [Fintype.sum_sum_type, map_add, map_pow, map_sum, map_mul, ← monomial_formula_reindex, Sum.elim_inl, Sum.elim_inr, ← matrix_inv_and_det_derivative_formulas, fun i => (g i).2.2,
    mul_zero, Finset.sum_const_zero, add_zero] using congrArg (aeval m.z) determinant_product_equations_of_fintype
theorem local_automorphism_of_germ_bound {a : ConvexCoordinateChart m n} {f} (h : LocalAutomorphismCompatibility R m a (GermExpressionBound m R) f) (l : R ≤ b) : LocalAutomorphismCompatibility b m a (GermExpressionBound m b) f :=
  let ⟨e, p, Φ, q, r, t⟩ := h; ⟨e, p.trans l, Φ, q, germ_expression_bound_mono r l, t⟩
theorem exists_bounded_germ_expression_1 (s : entrywise_finite_place_sum m b) (exists_symplectic_action_with_shift : N ≤ b) (a : ConvexCoordinateChart m n) (h : a.GeneratedFunctionAlgebra x) {f : transform_compatible N T.F} (o : ∀ i j, LocalAutomorphismCompatibility b m a (GermExpressionBound m b) (f i j)) : ∃ u,
    T.ideal_tuple_condition (b * N * (T.k * (T.n + 1) + 2)) u ∧ GermExpressionBound m (A 6 b) u ∧ T.φ f.det * T.ι (m.z (a.I 0) * m.J a.I) ^ (b * N) = T.ι u := by
  have r := bounded_filtration_of_integer_exponents s.1
  have : ∀ i j, ∃ Φ, T.ideal_tuple_condition (b * (T.k * (T.n + 1) + 2)) Φ ∧ GermExpressionBound m (A 3 b) Φ ∧ T.ι Φ = T.ι (m.z (a.I 0) * m.J a.I) ^ b * T.φ (f i j) := fun i j => by
    obtain ⟨e, p, Φ, -, q, d, t⟩ := o i j
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le p
    refine ⟨Φ * (m.z (a.I 0) * m.J a.I) ^ k, ?_, r.mul (r.le (i := 0) q) (r.pow (r.mul (j := 0) (generator_mem_map_filtration (c := algebraMap Alg_100 T.R) s.1.1 (a.I 0))
      (s.2 a.I)) (NumberFieldPolynomials_5.polynomial_sum_range_bound (Nat.le_add_left _ _))), by rw [map_mul, map_pow, ← t]; ring⟩
    convert homogeneous_mul d (ideal_tuple_condition_pow_1 (homogeneous_mul (m.map_zeta_ratio_inv_action _) (ideal_tuple_condition_of_chart a h)) k) using 1
    ring
  choose Φ d q t using this
  refine ⟨(of Φ).det, fun z y => ?_, r.det ((card_fin N).trans_le exists_symplectic_action_with_shift) q, ?_⟩
  · simp only [AlgHom.map_det]
    rw [show (T.ev (z • y)).mapMatrix (of Φ) = z.1 ^ (b * (T.k * (T.n + 1) + 2)) • (T.ev y).mapMatrix (of Φ) from
      Matrix.ext fun i j => d i j z y, det_smul, card_fin, ← pow_mul, mul_right_comm]
  · rw [T.ι.map_det, T.φ.map_det, show T.ι.mapMatrix (of Φ) = T.ι (m.z (a.I 0) * m.J a.I) ^ b • T.φ.mapMatrix f from Matrix.ext t,
      det_smul, card_fin, ← pow_mul, mul_comm]

theorem polynomial_growth_of_real_bounds (c2 : analytic_matrix_data.monic_division_continuity_condition) (el : fib_100.number_field_elimination_condition) (mul_le_small_rpow : intermediate_field_valuation_bound_6) (fs : finite_matrix_bound) (va : prime_field_principle) (pt : etale_solution_specialization_lift) (mul_idempotent_both : auxiliary_polynomial_data_condition) (ln : multivariate_polynomial_valuation_condition) (fr : weighted_irreducibility_automorphism_condition) (ta : continuous_analytic_bound_1) (hk : differential_lie_comparison_factorization)
    (gb : exists_full_rank_short_word_system) (kl : trace_determinant_and_coordinate_identities) (g : GradedFractionGenerators F) (exists_injective_aeval_in_adjoin : M.subst_hom_valuation_extension F) (exists_uniform_residue_bound : M.local_field_valuation_condition_2 F) (polynomial_bound_of_analytic_bound : bounded_degree_rational_representation F) (derivation_coordinate_eq_sum : germ_expression_extension_with_witnesses F) (deriv_eq_sub_base_value : weierstrass_series_ideal_condition_1 F) : weighted_basis_coordinate_comparison (mem_succ_of_bounded_iteration F) := by
  intro T D o C m is R s l H ν 𝒬 E₀ R' q cont_diff_at_smul_fderiv_apply sh finite_closure_of_mul_sub_mul lR sq commuting_span_involution_bound
  obtain ⟨K⟩ := c2 D
  obtain ⟨μ⟩ := mul_idempotent_both D K
  obtain ⟨ψ, transcendence_basis_specialization_step⟩ := ln T D o C m is K μ
  have B := cont_diff_at_smul_fderiv_apply.2.1.1.1
  have n0 := cont_diff_at_smul_fderiv_apply.2.1.1.2.1
  have is_compatible_lie_extension : s.N ≤ R := sh.sz.1.1
  have du := fun a x h => exists_bounded_germ_expression (n := s.m) (x := x) g exists_injective_aeval_in_adjoin polynomial_bound_of_analytic_bound exists_uniform_residue_bound cont_diff_at_smul_fderiv_apply.2.1 a h
  have l1 : F R ≤ F^[8] R := J.iterate_le_succ_level g (a := 1) (by decide) R
  have exists_square_decomposition_of_quartic : A 30 (F^[8] R) ≤ mem_succ_of_bounded_iteration F R := multivariate_polynomial_condition_29.iterate_mono_3 (k := 99) g R
  have exi_119 : A 4 R' ≤ mem_succ_of_bounded_iteration F R' := multivariate_polynomial_condition_29.iterate_mono_3 (i := 0) (k := 99) g R'
  have exists_affine_fourth_power_repr : 3 * R ≤ F R := (NumberFieldPolynomials_5.up (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (j := 0) (le_trans (by decide) B) le_rfl)).trans (g.le R)
  generalize F^[8] R = b at du l1 exists_square_decomposition_of_quartic
  have block_matrix_data : 3 ≤ R := le_trans (by decide) B
  have local_sub_lt : entrywise_finite_place_sum m b := ⟨integer_exponent_data_mono cont_diff_at_smul_fderiv_apply.2.1.1 (by omega), fun I => germ_expression_bound_mono (cont_diff_at_smul_fderiv_apply.2.1.2 I) (by omega)⟩
  have count_le_succ_height_mul_pi : b ≤ R' := ((NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl).trans exists_square_decomposition_of_quartic).trans lR
  suffices ∀ x, ∃ c 𝓔, ∃ a : FermionicVacuumRelations o m H 𝒬 E₀, ModularDivisibilityData o ψ a.toArithmeticConvexChart a.P c 𝓔 ∧ (a.E = fun y => 𝓔.map (μ.val y)) ∧ T.ev x a.u ≠ 0 ∧
      GermExpressionBound m (A 7 b) a.u ∧ ↑a.cs = Set.range q ∧ ∃ ρ : Fin 2 ⊕ Option m.κ → a.A, bounded_polynomial_comparison (mem_succ_of_bounded_iteration F R') ρ a.P 𝒬 ∧
      (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap Alg_100 T.R (q i))) ∧ ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0)) by
    choose c 𝓔 a a2 a3 a1 le_one_sub_inv_mul iterate_two_pow_le_ack using this
    obtain ⟨r, x, h⟩ := (pt T m s.m).2 (fun x => (a x).u) fun x => ⟨chart_element_mem_group _, a1 x⟩
    refine ⟨r, fun i => a (x i), transcendence_basis_specialization_step.cm, fun i j g π p => by
      simpa only [a3] using matrix_comparison_of_local_data mul_le_small_rpow va pt hk transcendence_basis_specialization_step (a2 (x i)) (a2 (x j)) g π p, fun c k => ?_, fun j => iterate_two_pow_le_ack _⟩
    obtain ⟨e, v, v1, v2⟩ := h c k
    obtain ⟨e, v, v1, v2⟩ := exists_ring_model_of_galois_rat_func (integer_exponent_data_mono local_sub_lt.1 (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)) (exists_injective_aeval_in_adjoin T m R cont_diff_at_smul_fderiv_apply.2.1.1).1 (NumberFieldPolynomials_5.polynomial_sum_range_bound l1) (fun j => le_one_sub_inv_mul (x j)) v1 k v2
    exact ⟨e, v, fun j => germ_expression_bound_mono (v1 j) ((NumberFieldPolynomials_5.up NumberFieldPolynomials_5.iterate_bound_add.le).trans exists_square_decomposition_of_quartic), v2⟩
  intro x
  obtain ⟨a₀, affine_relation_system_and⟩ := ((va T).2.2 m s.m).1 (finite_closure_of_mul_sub_mul.1.trans o.can.2.symm) x
  obtain ⟨c, hc, weierstrass_invariants_and_torsion_mem⟩ := transcendence_basis_specialization_step.co _ a₀
  obtain ⟨L, h_arg_874, hL, -⟩ := (va T).1 m.Γ x
  replace hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (hL _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, h⟩ => ((hL _ _).1 h).1⟩
  obtain ⟨P₀, w, β, h_arg_8289, hs, h_loc_18530, -, hw⟩ := gb T D o m K μ ψ _ a₀ c x L transcendence_basis_specialization_step hc weierstrass_invariants_and_torsion_mem affine_relation_system_and hL s E₀ finite_closure_of_mul_sub_mul
  obtain ⟨τ, h_le_4636⟩ := ta D s l H ν 𝒬 E₀ sh.toHomogeneousMonomialCircuit finite_closure_of_mul_sub_mul T o m K μ ψ a₀ c x L P₀ _ transcendence_basis_specialization_step weierstrass_invariants_and_torsion_mem affine_relation_system_and hL h_arg_8289 h_loc_18530
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := kl D K μ _ c _ L P₀ _ _ h_loc_18530
  choose G extend_with_witnesses G2 using fun u a (h : u.length ≤ 3) j => derivation_coordinate_eq_sum T D o C m is R s E₀ K μ ψ a₀ c cont_diff_at_smul_fderiv_apply finite_closure_of_mul_sub_mul transcendence_basis_specialization_step ⟨x, affine_relation_system_and⟩ hc weierstrass_invariants_and_torsion_mem u a (w j) (β j) h
    ((hw j).1.trans (by decide))
  have level_subgroup := deriv_eq_sub_base_value T D o C m is R s E₀ K μ ψ a₀ c cont_diff_at_smul_fderiv_apply finite_closure_of_mul_sub_mul transcendence_basis_specialization_step ⟨x, affine_relation_system_and⟩ hc weierstrass_invariants_and_torsion_mem l H ν 𝒬 sh w β fun i => (hw i).1
  replace extend_with_witnesses : ∀ u a h, ψ ∘ G u a h = c.row u a ᵥ* ((scaled_mul_mem_filtration D.L μ.M)⁻¹ * (of fun i => c.row (w i) (β i))ᵀ) := fun u a h =>
    funext fun j => (extend_with_witnesses u a h j).trans (by rw [sum_100, dotProduct_mulVec, ← vecMul_vecMul]; rfl)
  generalize (of fun i => c.row (w i) (β i)) = 𝓔 at h_loc_18530 h_le_4636 shifted_commutator_sandwich_eq_zero extend_with_witnesses level_subgroup
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ : ∃ Z : transform_compatible s.N T.F, Z.det ∈ L ∧ 𝓔 * ((scaled_mul_mem_filtration D.L μ.M)⁻¹ * 𝓔ᵀ * Z.map ψ) = 1 :=
    ⟨_, (congrArg (· ∈ L) (L.subtype.map_det (of fun i j => (P₀.c i * P₀.c j).trace))).mp (Subtype.prop _),
      by simp only [← Matrix.mul_assoc]; exact shifted_commutator_sandwich_eq_zero⟩
  have tendsto_diagonal_of_uniform : ∀ u a h k, (P₀.exists_glued_residue_data u a k : T.F) = (G u a h ᵥ* Z) k := fun u a h k => ψ.injective (by
    rw [ψ.map_vecMul, extend_with_witnesses, ← residue_vector_mul_eq_row h_loc_18530, vecMul_vecMul, vecMul_vecMul, determinant_product_equations_of_fintype, vecMul_one]; rfl)
  let f : transform_compatible s.N T.F := of fun i => G (w i) (β i) ((hw i).1.trans (by decide))
  have finite_of_separating_valuations : f * Z = 1 := Matrix.ext fun i k => (tendsto_diagonal_of_uniform _ _ _ k).symm.trans (by
    rw [(hw i).2.1, Pi.single_apply, one_apply, apply_ite Subtype.val]; exact if_congr eq_comm rfl rfl)
  have definable_of_prime_presentations : ∀ i j, LocalAutomorphismCompatibility b m a₀ (GermExpressionBound m b) (f i j) := fun i j => local_automorphism_of_germ_bound (G2 _ _ _ j) l1
  clear_value f
  have fd : Z.det * f.det = 1 := by rw [mul_comm, ← det_mul, finite_of_separating_valuations, det_one]
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := exists_bounded_germ_expression_1 local_sub_lt (by omega) a₀ affine_relation_system_and definable_of_prime_presentations
  replace triple_sub_one_mul_eq_zero : T.φ Z.det * T.ι u = T.ι (m.z (a₀.I 0) * m.J a₀.I) ^ (b * s.N) := by rw [← triple_sub_one_mul_eq_zero, ← mul_assoc, ← map_mul, fd, map_one, one_mul]
  obtain ⟨k, h_arg_1223, admissible_of_bounded_matrix_tests⟩ := ((m.homogeneous_system_of_integral_extension _).1 ⟨x, rfl⟩).1
  obtain ⟨a, ρ, υ, rfl, nilpotent_ad_exp, exists_injective_matrix_extension, cs, dependent_pair_germ_bound, r1, r2, h⟩ := ring pt local_sub_lt a₀ affine_relation_system_and h_arg_1223 (by
      rw [CompatibleLevelOperators.PadicComplexRealization.compare_compatible_matrix_images, Finsupp.prod, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i p => (map_pow _ _ _).trans_ne (pow_ne_zero _ (admissible_of_bounded_matrix_tests i p)))
    (((hL _).1 map_zeta_ratio_inv_action).elim fun _ v => right_ne_zero_of_mul ((residue_congr_mul v (triple_sub_one_mul_eq_zero.trans (map_pow _ _ _).symm)).trans_ne
      ((map_pow _ _ _).trans_ne (pow_ne_zero _ affine_relation_system_and)))) u1 (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter local_sub_lt.1.1 (j := 0) le_rfl (is_compatible_lie_extension.trans (by omega : R ≤ b))) mem_subfield_of_algebraic_sequence (exists_square_decomposition_of_quartic.trans lR)
    (by simp; omega) sq (fun z p => commuting_span_involution_bound z (AckermannBounds_1.is_dependent_over_set_mono_1 p exists_square_decomposition_of_quartic)) (du a₀ x affine_relation_system_and)
  obtain ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := h _ rfl
  have exists_symplectic_action_with_shift : card (Fin s.N) ≤ b := by simp; omega
  have S := bounded_filtration_of_card_le (c := algebraic_numbers_hom T) (ρ := υ) local_sub_lt.1.1 (by simp; omega)
  have sZ : ∀ i j, MapComplexityBound b (algebraic_numbers_hom T) υ 13 (Z i j) := fun i j => by
    rw [show Z = Z.det • f.adjugate by
      rw [← mul_one f.adjugate, ← finite_of_separating_valuations, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, smul_smul, fd, one_smul]]
    exact S.mul (S.le (finite_prime_condition_of_max_valuation_diff _ triple_sub_one_mul_eq_zero)) (S.exists_spanning_families_of_power_bound exists_symplectic_action_with_shift (fun i j => spe_100 _ (definable_of_prime_presentations i j)) i j)
  have h_loc_13420 : ∀ u a, u.length ≤ 3 → ∀ k, MapComplexityBound b (algebraic_numbers_hom T) υ 15 (P₀.exists_glued_residue_data u a k) := fun u a h k =>
    (tendsto_diagonal_of_uniform u a h k).symm ▸ S.dot_singleton_coordinate exists_symplectic_action_with_shift (fun j => S.le (spe_100 _ (local_automorphism_of_germ_bound (G2 u a h j) l1))) fun j => sZ j k
  obtain ⟨h_loc_20228, sc⟩ := iterated_derivative_growth (S.exi_108 L.subtype) (by omega) (a.hn.trans_le local_sub_lt.1.2.2.2.1) h_arg_8289 (fun i j y p t =>
    (congrArg (MapComplexityBound b _ υ _) ((hs i).2 y)).mpr ((e2 i).2.2 j _ (by omega) t)) h_loc_13420
    (fun b p q => Subtype.ext (ψ.injective (mul_106 b p q))) fun i => ⟨_, _, (hw i).1, (hw i).2.1⟩
  have sτ : ∀ Q ∈ 𝒬, (τ Q).totalDegree ≤ R ∧ ∀ e, MapComplexityBound b (algebraic_numbers_hom T) υ 24 ((τ Q).coeff e) := fun Q p => by
    obtain ⟨W, v⟩ := (mem_range_map_iff_coeffs_subset (f := ψ)).2 fun y t =>
      let ⟨e, _, t⟩ := mem_coeffs_iff.1 t; let ⟨y, _, z⟩ := level_subgroup Q p e; ⟨y, z.trans t.symm⟩
    have d : W.totalDegree ≤ R := ((Finset.sup_mono ((support_map_of_injective W ψ.injective).ge.trans_eq (congrArg _ v))).trans
      (total_degree_linear_subst_le _ _ Q)).trans (sh.sz.2.2.2.2 Q p).1
    have t : map L.subtype (τ Q) = exists_subst_hom_preserving_constant (.id _) Z W := map_injective ψ ψ.injective (by
      rw [MvPolynomial.map_map, substitution_comp_1, RingHom.comp_id, ← subst_map ψ, v, ← subst_mul_3, Matrix.mul_assoc (E₀.map _), Matrix.mul_assoc (E₀.map _), subst_mul_3,
        ← h_le_4636 Q p, ← subst_mul_3, determinant_product_equations_of_fintype, subst_one_eq_map])
    refine ⟨((Finset.sup_mono ((support_map_of_injective _ L.subtype_injective).ge.trans_eq (congrArg _ t))).trans (total_degree_linear_subst_le _ _ W)).trans d,
      fun e => (congrArg (MapComplexityBound b _ υ _) ((coeff_map L.subtype _ e).symm.trans (congrArg (·.coeff e) t))).mpr (map_complexity_eval_coeff local_sub_lt.1.1 (by simp; omega)
        (d.trans (by omega)) (fun e => ?_) sZ e)⟩
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := level_subgroup Q p e
    rw [ψ.injective ((coeff_map ψ W e).symm.trans ((congrArg (·.coeff e) v).trans y2.symm))]
    exact S.le (spe_100 _ (local_automorphism_of_germ_bound mixed_anticommutator_eq_scaled_delta l1))
  have st : ∀ i, MapComplexityBound b (algebraic_numbers_hom T) υ 30 (P₀.t i) := fun i => (hs i).1.symm ▸ S.le (e2 i).1
  have h_loc_730 : ∀ i, MapComplexityBound b (algebraic_numbers_hom T) υ 30 (P₀.h i) := fun i => (S.exi_108 L.subtype).nonpos_of_binary_coordinates ((hw i).2.2.imp_right .inr)
  obtain ⟨exists_common_period_mod_ideal, ex, al⟩ := (pt T m s.m).1 a
  have le : a.A ≤ L := fun f p => (hL f).2 ⟨_, (ex x nilpotent_ad_exp).choose_spec.2 ⟨f, p⟩⟩
  have mem : ∀ {y : L}, MapComplexityBound b (algebraic_numbers_hom T) υ 30 y → y ∈ (Subring.inclusion le).range := fun p => ⟨⟨_, (e1 _ p).1⟩, rfl⟩
  obtain ⟨P, ok, up⟩ := coefficients_mem_range (P := { P₀ with τ := τ }) ⟨h_arg_8289.1, h_arg_8289.2, h_arg_8289.3, h_arg_8289.4, h_arg_8289.5, h_arg_8289.6, h_arg_8289.7⟩ 𝒬 (Subring.inclusion_injective le)
    (fun i => ⟨mem (st i), fun j => ⟨mem (S.le (h_loc_13420 [] i (by simp) j)), fun k => mem (S.le (h_loc_20228 i j k))⟩⟩)
    (fun i => ⟨mem (h_loc_730 i), fun j k => mem (S.le (sc i j k))⟩) (fun Q p e => mem (S.le ((sτ Q p).2 e)))
    (fun i f => ⟨⟨_, a.st i _ f.2⟩, Subtype.ext ((hs i).2 (Subring.inclusion le f)).symm⟩) fun i => ⟨_, _, (hw i).2.1⟩
  have dt : ModularDivisibilityData o ψ a P c 𝓔 := ⟨ok, fun b => ⟨(congrArg Subtype.val (up.2.2.2.2 b).1).symm.trans (hs b).1,
    fun f => (congrArg Subtype.val ((up.2.2.2.2 b).2.2 f)).symm.trans ((hs b).2 _)⟩, hc, weierstrass_invariants_and_torsion_mem,
    (real_comp_embedding (φ := ψ.comp L.subtype) up ⟨h_loc_18530.1, h_loc_18530.2⟩ :)⟩
  have eval_annihilator_eq_zero_iff : polynomial_matrix_compatibility P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀ := fun Q q => by
    rw [← h_le_4636 Q q, show τ Q = _ from up.2.2.2.1 Q q, ← subst_map (ψ.comp L.subtype), MvPolynomial.map_map, subst_map]; rfl
  have integral_polynomial_hypothesis_of_aux_conditions : ∀ {y : a.A} {y' : T.F}, MapComplexityBound b (algebraic_numbers_hom T) υ 30 y' → y' = y → HasComplexityBound (mem_succ_of_bounded_iteration F R') ρ y := fun p t =>
    (e1 _ (t ▸ p)).2.imp fun _ v => ⟨⟨v.1.1.trans exi_119, fun e => (v.1.2 e).trans (Nat.cast_le.2 exi_119)⟩, v.2⟩
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := up
  exact ⟨c, 𝓔, homogeneous_circuit_bound el mul_le_small_rpow fs va pt fr hk transcendence_basis_specialization_step sh.toHomogeneousMonomialCircuit finite_closure_of_mul_sub_mul dt eval_annihilator_eq_zero_iff nilpotent_ad_exp (fun a P => T.ev x a.u ≠ 0 ∧ GermExpressionBound m (A 7 b) a.u ∧ ↑a.cs = Set.range q ∧
    ∃ ρ : Fin 2 ⊕ Option m.κ → a.A, bounded_polynomial_comparison (mem_succ_of_bounded_iteration F R') ρ P 𝒬 ∧ (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap Alg_100 T.R (q i))) ∧
      ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0))) ⟨nilpotent_ad_exp, exists_injective_matrix_extension, cs, ρ, ⟨⟨dependent_pair_germ_bound.1.trans exi_119, dependent_pair_germ_bound.2.1, fun w y w' y' t =>
      dependent_pair_germ_bound.2.2 w y w' y' fun P Q p r => t P Q (closed_projective_embedding_mono p exi_119) (closed_projective_embedding_mono r exi_119)⟩, fun i => ⟨integral_polynomial_hypothesis_of_aux_conditions (st i) (congrArg Subtype.val (closed_pair_orbit_bound i).1),
      fun t => integral_polynomial_hypothesis_of_aux_conditions (S.le ((e2 i).2.1 t)) ((dt.is_unit_of_invertible_change i).2 _).symm, fun j => ⟨integral_polynomial_hypothesis_of_aux_conditions (S.le (h_loc_13420 [] i (by simp) j)) (congrArg (fun M => (M i j).1) p2),
      fun k => integral_polynomial_hypothesis_of_aux_conditions (S.le (h_loc_20228 i j k)) (congrArg (fun M => (M j k).1) (closed_pair_orbit_bound i).2.1)⟩⟩, fun i => ⟨integral_polynomial_hypothesis_of_aux_conditions (h_loc_730 i) (congrArg (fun M => (M i).1) p1),
      fun j k => integral_polynomial_hypothesis_of_aux_conditions (S.le (sc i j k)) (congrArg (fun M => (M j k).1) (projection_eq_of_bracket_eq_zero i))⟩, fun Q p => ⟨((Finset.sup_mono ((support_map_of_injective _
        (Subring.inclusion_injective le)).ge.trans_eq (congrArg _ (transpose_mul_form_eq_form_mul Q p).symm))).trans (sτ Q p).1).trans ((NumberFieldPolynomials_5.polynomial_sum_range_bound (by omega)).trans exi_119),
      fun e => integral_polynomial_hypothesis_of_aux_conditions (S.le ((sτ Q p).2 e)) (congrArg Subtype.val ((congrArg (·.coeff e) (transpose_mul_form_eq_form_mul Q p)).trans (coeff_map _ _ e)))⟩⟩, r1, r2⟩⟩

end PolynomialMethods.C.HomogeneousCoordinates
