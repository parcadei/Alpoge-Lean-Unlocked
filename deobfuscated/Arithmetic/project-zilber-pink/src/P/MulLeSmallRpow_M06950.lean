import P.NormKroneckerEqMul_M64944
import P.FormalPointLift_M42851
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
open IsLocalRing Polynomial
variable {Λ : IntegralLieBracketBasis l} {p : ℕ}

theorem eigenvalue_power_valuation {K F : Type} [Field K] [Field F] {W : ValuationSubring K} {σ : W →+* W} (w : RegularPrimeEndomorphism p σ) (f : K →+* F) (h : n + 1 < p)
    {M : transform_compatible n K} {z : F} {v} (v0 : v ≠ 0) (wed_100 : f.mapMatrix M *ᵥ v = z • v) (r : ℕ) (e : z ^ p ^ r = 1) : z = 1 := by
  have := Fact.mk w.hp
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ i : ℕ, f.mapMatrix (M ^ i) *ᵥ v = z ^ i • v := fun i => i.rec (by simp) fun i ih => by
    rw [pow_succ', map_mul, ← mulVec_mulVec, ih, mulVec_smul, wed_100, smul_smul, pow_succ]
  induction r with
  | zero => simpa using e
  | succ r ih =>
    refine ih (by_contra fun t => ?_)
    rw [pow_succ, pow_mul] at e
    replace exists_uniform_valuation_bound_of_is_algebraic := exists_uniform_valuation_bound_of_is_algebraic (p ^ r)
    generalize z ^ p ^ r = z, M ^ p ^ r = M at exists_uniform_valuation_bound_of_is_algebraic e t
    let _ := f.toAlgebra
    have E := cyclotomic_comp_X_add_one_isEisensteinAt p
    have m : ((cyclotomic p ℤ).comp (X + 1)).Monic := (cyclotomic.monic p ℤ).comp_X_add_C 1
    have d : ((cyclotomic p ℤ).comp (X + 1)).natDegree = p - 1 := by
      rw [natDegree_comp, natDegree_cyclotomic, Nat.totient_prime w.hp, ← C_1, natDegree_X_add_C, mul_one]
    have c0 : ((cyclotomic p ℤ).comp (X + 1)).coeff 0 = p := by simp [coeff_zero_eq_eval_zero, eval_comp]
    have z0 : aeval (z - 1) ((cyclotomic p ℤ).comp (X + 1)) = 0 := by
      have := (geom_sum_mul z p).trans (sub_eq_zero.2 e)
      simpa [aeval_comp, cyclotomic_prime, sub_eq_zero, t] using this
    generalize (cyclotomic p ℤ).comp (X + 1) = P at E m d c0 z0
    have m' := m.map (Int.castRingHom W)
    have i := m'.irreducible_iff_irreducible_map_fraction_map (K := K) |>.1 ((m'.isEisensteinAt_of_mem_of_notMem (maximalIdeal.isMaximal W).ne_top
      (fun {a} b => by
        rw [coeff_map, w.max, Ideal.mem_span_singleton]
        simpa using map_dvd (Int.castRingHom W) (Ideal.mem_span_singleton.1 (E.mem (m.natDegree_map (Int.castRingHom W) ▸ b)))) (by
        rw [coeff_map, c0, map_natCast, w.max, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        rintro ⟨b, hb⟩
        exact one_ne_zero ((map_one (residue W)).symm.trans (w.exists_residue_specialization.2 ⟨b, w.reg.left (by simpa [pow_two, mul_assoc] using hb)⟩)))).irreducible
      inferInstance m'.isPrimitive (by rw [m.natDegree_map]; omega))
    rw [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ K)] at i
    have := natDegree_le_of_dvd (minpoly.dvd K (z - 1) (p := (M - 1).charpoly) (by
      rw [aeval_def, ← eval_map, ← charpoly_map, eval_charpoly]
      refine exists_mulVec_eq_zero_iff.1 ⟨v, v0, ?_⟩
      rw [show (M - 1).map (algebraMap K F) = f.mapMatrix (M - 1) from rfl, map_sub f.mapMatrix, map_one, sub_mulVec, sub_mulVec, exists_uniform_valuation_bound_of_is_algebraic, one_mulVec]
      ext; simp [mulVec_diagonal, sub_mul])) (charpoly_monic _).ne_zero
    rw [← minpoly.eq_of_irreducible_of_monic i (by rwa [aeval_map_algebraMap]) (m.map _), m.natDegree_map, charpoly_natDegree_eq_dim, Fintype.card_fin] at this
    omega
theorem eigenvalue_bound_of_nonunit_entries {F : Type} [Field F] (V : ValuationSubring F) (hp : p.Prime) (complex_coordinate_components : (p : F) ∈ V.nonunits) {M : transform_compatible n F} (h : ∀ a b, ((M - 1) ^ n) a b ∈ V.nonunits)
    {z : F} {v} (v0 : v ≠ 0) (wed_100 : M *ᵥ v = z • v) {m : ℕ} (m0 : m ≠ 0) (e : z ^ m = 1) : ∃ r, z ^ p ^ r = 1 := by
  obtain ⟨z, rfl⟩ : ∃ y : V, y = z := ⟨⟨z, V.mem_of_valuation_le_one z ((pow_eq_one_iff_of_nonneg zero_le' m0).1
    ((map_pow V.valuation z m).symm.trans (by rw [e, map_one]))).le⟩, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : transform_compatible n V, V.subtype.mapMatrix A = (M - 1) ^ n := ⟨of fun a b => ⟨_, V.nonunits_subset (h a b)⟩, rfl⟩
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ i : ℕ, (M - 1) ^ i *ᵥ v = (z.1 - 1) ^ i • v := fun i => i.rec (by simp) fun i ih => by
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, sub_mulVec, wed_100, one_mulVec, pow_succ, mul_smul, sub_smul, one_smul]
  have d := congrArg (residue V) (V.subtype_injective (a₁ := (diagonal (fun _ => (z - 1) ^ n) - A).det) (a₂ := 0) (by
    rw [RingHom.map_det, map_zero, map_sub, hA]
    exact exists_mulVec_eq_zero_iff.1 ⟨v, v0, by rw [sub_mulVec, exists_uniform_valuation_bound_of_is_algebraic]; ext; simp [mulVec_diagonal]⟩))
  rw [RingHom.map_det, map_sub, show (residue V).mapMatrix A = 0 from Matrix.ext fun a b => (residue_eq_zero_iff _).2
    (V.coe_mem_nonunits_iff.1 (Set.mem_of_eq_of_mem (congrFun₂ hA a b) (h a b)))] at d
  have map_zeta_ratio_inv_action : residue V z = 1 := sub_eq_zero.1 (by_contra fun t => by simp [t] at d)
  obtain ⟨r, b, evr_100, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0 p hp.ne_one
  obtain ⟨s, t, f⟩ := Nat.Coprime.cast (R := ResidueField V) (hp.coprime_iff_not_dvd.2 evr_100)
  rw [← map_natCast (residue V) p, (residue_eq_zero_iff _).2 (V.coe_mem_nonunits_iff.1 complex_coordinate_components), mul_zero, zero_add] at f
  refine ⟨r, congrArg Subtype.val (sub_eq_zero.1 ((mul_eq_zero.1 ((geom_sum_mul (z ^ p ^ r) b).trans
    (sub_eq_zero.2 ((pow_mul z _ b).symm.trans (Subtype.ext e))))).resolve_left fun o => right_ne_zero_of_mul_eq_one f ?_))⟩
  simpa [map_zeta_ratio_inv_action] using congrArg (residue V) o
variable {k : Type} [Field k] (γ : SeparatedWeightHypotheses H k) (δ : SeparatedWeightBounds H k) (μ : ConvexEquivariantParametrization H k) {g g' t t' u : transform_compatible n k}
include γ δ μ
theorem SeparatedWeightHypotheses.exists_positive_pow_mem_stabilizer (hm : SurjectiveParabolicLieEndomorphism H.L g) (e : g * g' = 1) (p : g' ∈ preserves_product_and_polynomial H k Λ) (p' : g' ∈ preserves_product_and_polynomial H k (Λ : Set _)ᶜ) : ∃ r, 0 < r ∧ g ^ r ∈ G H Λ ⊤ := by
  have embed_doubled_index : ∀ r : ℕ, g ^ r * g' ^ r = 1 := fun r => by rw [← Commute.mul_pow (e.trans (mul_eq_one_comm.1 e).symm), e, one_pow]
  choose w a a' s h using fun r : ℕ => γ.norm_kronecker_eq_mul δ μ (.id k) (fun _ s s' h => ⟨s, s', h⟩) ((weight_submonoid H k ⊤).pow_mem (x := g) ⟨hm, fun _ _ z => (z trivial).elim⟩ r).1
    (embed_doubled_index r) (pow_mem p r) (pow_mem p' r)
  obtain ⟨i, j, lt, f⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun r b => w r (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt})
    (fun r b => exists_transformed_weight (s r).mon (s r).inv b) (Set.Finite.pi' fun _ => Set.finite_range _)
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, -, y2⟩ := γ.exists_right_inverse_mem (h i)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have := mul_mem mixed_anticommutator_eq_scaled_delta (h (i + r + 1))
  rw [← (Com_101.lift_unique_of_jacobian δ (exists_transformed_weight (s i).mon (s i).inv) (s i) (show Com_101 H (w i) (a (i + r + 1)) (a' (i + r + 1)) by
    rw [γ.exists_uniformization_lattice.ext_on_weights (congrFun f)]; exact s _)).2, add_assoc, pow_add, ← mul_assoc _ (g ^ i), ← mul_assoc, y2,
    one_mul] at this
  exact ⟨_, r.succ_pos, this⟩
theorem SeparatedWeightHypotheses.exists_rational_adjoint_span (ht : t ∈ T H ⊤) (r : ∀ i, H.wt i ≠ 0 → t i i ≠ 1) (ht' : t' ∈ T H ⊤) (hu : u ∈ bounded_lattice_pairs_of_mem H ⊤ ⊤ 1) (c : t' * u = u * t')
    (hg : g ∈ G H ⊤ ⊤) (e : g * t = t' * u * g) : ∃ w, Mat_100 H w g := by
  have valuation_specialization_of_integral_generator : ∀ {s s' a : transform_compatible n k}, s ∈ T H ⊤ → s' ∈ T H ⊤ → (∀ i, H.wt i ≠ 0 → s' i i ≠ 1) → a * s = s' * a → a ∈ preserves_product_and_polynomial H k {0} := fun {s s' a} p q r e =>
    off_diagonal_corner_vanishing.2 fun i j f o => by
      obtain ⟨y, -, rfl⟩ := binary_lie_comparison_property.mem_coordinate_space_iff.1 p
      obtain ⟨d, rfl⟩ := exists_diagonal_of_mem q
      have := congrFun₂ e i j
      rw [binary_lie_comparison_property.exists_uniform_fixed_space_bounds, mul_diagonal, diagonal_mul, show H.wt j = 0 from o, binary_lie_comparison_property.unit_product_zero, Units.val_one, mul_one] at this
      exact by_contra fun z => r i f ((diagonal_apply_eq d i).trans ((mul_eq_right₀ z).1 this.symm))
  have r' : ∀ i, H.wt i ≠ 0 → t' i i ≠ 1 := by
    obtain ⟨a, a1, s, s1, v, v1, rfl⟩ := γ.exists_double_coset_factorization (binary_lie_comparison_property.bounded_product_of_standard γ.exists_uniformization_lattice) (binary_lie_comparison_property.bounded_product_of_standard γ.exists_uniformization_lattice) hg
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := binary_lie_comparison_property.torus_normalizes_unipotent ht' (mul_mem hu a1)
    obtain ⟨a', a2, -, a3⟩ := γ.exists_right_inverse a1
    obtain ⟨v', v2, v3, -⟩ := γ.exists_right_inverse v1
    obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := exists_right_inverse_mem_1 ht
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := binary_lie_comparison_property.torus_normalizes_unipotent bracket_quadratic_form_le v1
    obtain ⟨b, w, evr_100, -⟩ := mul_mem (top_subgroup_le_compatible_submonoid ht') s1
    obtain ⟨b', w', blm_100, -⟩ := mul_mem s1 (top_subgroup_le_compatible_submonoid ht)
    have f := δ.sta_101 (γ.generated_le_weight_submonoid b).1 (by simpa only [map_zero] using evr_100.operator_relations_of_anticommutation 0) b' blm_100 (mul_mem a2 mixed_anticommutator_eq_scaled_delta) (mul_mem map_zeta_ratio_inv_action v2) (by
      rw [mul_assoc a', ← mul_assoc y, ← y2, ← mul_one (t' * (u * a) * s), ← v3, ← mul_assoc _ v, ← mul_assoc t', mul_assoc (t' * u), mul_assoc (t' * u), ← e,
        ← mul_one z, ← eva_104, ← mul_assoc z, ← determinant_product_equations_of_fintype]
      simp only [mul_assoc, ← mul_assoc a', ← mul_assoc t q, a3, definable_formula_exists_arrays, one_mul])
    obtain ⟨s2, w, mul_vec_eq_zero_of_det_ne_zero, -⟩ := s1
    obtain ⟨d, rfl⟩ := exists_diagonal_of_mem ht
    obtain ⟨d', rfl⟩ := exists_diagonal_of_mem ht'
    intro i hi
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Matrix.mul_apply.symm.trans (congrFun₂ (γ.exists_right_inverse_mem s2).choose_spec.2.1 i i)).trans_ne (by simp))
    have := congrFun₂ f i j
    rw [mul_diagonal, diagonal_mul, mul_comm] at this
    rw [diagonal_apply_eq, mul_left_cancel₀ (left_ne_zero_of_mul hj) this, ← diagonal_apply_eq d]
    exact r j fun o => left_ne_zero_of_mul hj (mul_vec_eq_zero_of_det_ne_zero i j (by rwa [o, map_zero]))
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.derivation_frame_base_change
  have q := (γ.padic_subfield_iff_matrix_identities.1 hu).1 h
  rw [show u *ᵥ h = h from funext fun a => (em (H.wt a = 0)).elim (γ.mul_vec_apply_of_weight_zero hu h0) fun f => by rw [valuation_specialization_of_integral_generator ht' ht' r' c.symm h h0 a f, h0 a f], hd] at q
  obtain rfl := γ.opposite_weight_eq_one hu fun a b f => (d2 a b fun z => f (by rw [z, sub_self]; exact zero_mem (PeriodGrowthBounds _))).mul_right_eq_zero.1 (by
    have := congrFun₂ q a b
    rw [mul_diagonal, diagonal_mul] at this
    linear_combination -this)
  obtain ⟨g', -, g1, g2⟩ := γ.exists_right_inverse_mem hg
  rw [mul_one] at e
  exact γ.compare_compatible_matrix_images μ (γ.generated_le_weight_submonoid hg).1 g1 (valuation_specialization_of_integral_generator ht ht' r' e) (valuation_specialization_of_integral_generator ht' ht r (by
    rw [← mul_one (g' * t'), ← g1, ← mul_assoc, mul_assoc g', ← e, ← mul_assoc, g2, one_mul]))
omit γ δ μ
theorem mul_le_small_rpow (exists_bounded_degree_coefficients : RankedValueSpace.automorphic_norm_condition_1) (reg : independent_multiples_small_span_bound) : PadicLieComparison.number_field_prime_condition := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.exists_factorial_unit_bound
  obtain ⟨c', -, hr⟩ := exists_separated_weight_bounds reg s.hH.1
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
