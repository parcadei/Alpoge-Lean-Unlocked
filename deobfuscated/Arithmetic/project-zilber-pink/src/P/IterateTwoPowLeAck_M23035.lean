import P.IsRelativeDerivation_M95016
import P.LocalModelCompatibility_M34731
import P.ContDiffClmApplyOfContDiff_M49032

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.differential_independence_3
open Set Function finite_scale_index.valuation_matrix_subring.P finite_scale_index.exists_large_orbit_image_subset NumberField Filter Topology Matrix
open MvPolynomial (aeval X eval₂)
open valuation_polynomial_data_1 (Alg_100 CompatibleLevelOperators ProjectiveRealization Is)
open extended_lie_algebra (LocalEvaluationField)

theorem iterate_two_pow_le_ack (vb : fiber_reduction_term) (pt : etale_solution_specialization_lift) : extended_lie_algebra.differential_independence_3 := fun T D o C₀ m h_arg_3322 C ε is li N K₁ is_compatible_lie_extension fd => by
  classical
  have va := prime_field_principle_holds_1
  obtain ⟨s, l, H, ν, 𝒬, E₀, r, a, sh, u0, hk, local_orbit_comparison⟩ : ∃ (s : integral_matrix_polynomial_bound.ValuativeRankOneBounds) (l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l), ∃ ν 𝒬 E₀, ∃ (r : ℕ)
      (a : Fin r → FermionicVacuumRelations o m H 𝒬 E₀), HomogeneousMonomialCircuit s H ν 𝒬 ∧ (∀ j, (a j).u ≠ 0) ∧ (∀ i j, WeightedPullbackData (a i) (a j)) ∧ ∀ c ∈ m.χ,
        ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) ∧ m.compare_compatible_matrix_images c ^ k = ∑ j, b j * (a j).u := by
    obtain ⟨s, l, H, ν, 𝒬, E₀, r, a, sh, -, hk, local_orbit_comparison⟩ := vb T D o C₀ m h_arg_3322
    let e := (Fintype.equivFin {j // (a j).u ≠ 0}).symm
    refine ⟨s, l, H, ν, 𝒬, E₀, _, fun j => a (e j), sh, fun j => (e j).2, fun i j => hk _ _, fun c p => ?_⟩
    obtain ⟨k, b, evr_100, blm_100⟩ := local_orbit_comparison c p
    exact ⟨k, fun j => b (e j), fun j => evr_100 _, blm_100.trans (Fintype.sum_of_injective (fun j => (e j).1)
      (Subtype.val_injective.comp e.injective) _ _ (fun j q => mul_eq_zero_of_right _ (not_not.1 fun z => q ⟨e.symm ⟨j, z⟩, by simp⟩))
        fun _ => rfl).symm⟩
  choose δ hδ using fun i => is_homogeneous_det_1 (m.map_zeta_ratio_inv_action i)
  obtain ⟨c1, c2⟩ := exists_bounded_eliminant_of_invariant_family is li
  have lattice_span_locus_mono := fun j => (m.full _).1 (chart_element_mem_group (a j).toArithmeticConvexChart)
  have U : ∀ j, ∃ A ∈ C.𝒯 3, ∃ (k d : ℕ) (Q : MvPolynomial (Fin (C.r 3)) Alg_100), Q.IsHomogeneous d ∧
      aeval (m.z ∘ ε.symm) ((X (ε ((a j).I 0)) * ∏ l ∈ A, X l) * Q) = (a j).u ^ (k + 1) := fun j => by
    obtain ⟨c, p, d1, d2, -⟩ := (mem_adjoin_and_derivation (a j).toArithmeticConvexChart).2
    obtain ⟨A, q, h⟩ := c1 c p
    obtain ⟨k, u, u1, mem_subfield_of_algebraic_sequence⟩ := d1
    obtain ⟨k', u', triple_sub_one_mul_eq_zero, u4⟩ := Isr_100.witt_filtration_finset_prod fun l p => (h l p).trans d2
    obtain ⟨k, d, Q, p, e⟩ := exists_homogeneous_integral_polynomial ε (f := m.z ((a j).I 0) * ∏ l ∈ A, m.z (ε.symm l)) (j := 1 + A.card) (CompatibleLevelOperators.total_degree_mul_le_of_add_le (m.map_zeta_ratio_inv_action _)
      fun t x => by simp [fun i => homogeneous_iff_eval_smul.1 (m.map_zeta_ratio_inv_action i) t x, Finset.prod_mul_distrib]) (a j).hu.1 (lattice_span_locus_mono j)
      ⟨k + k', _, mul_mem u1 triple_sub_one_mul_eq_zero, by rw [pow_add, mem_subfield_of_algebraic_sequence, u4, mul_mul_mul_comm]⟩
    exact ⟨A, q, k, d, Q, p, by simpa using e⟩
  choose A hA k d Q hQ complex_auxiliary_function_1 using U
  have V : ∀ q : Finset (Fin (C.r 3)) × Fin (C.r 3), ∃ (M : ℕ) (b : Fin r → MvPolynomial (Fin (C.r 3)) Alg_100), q.1 ∈ C.𝒯 3 →
      (∏ l ∈ insert q.2 q.1, m.z (ε.symm l)) ^ M = ∑ j, aeval (m.z ∘ ε.symm) (b j) * (a j).u ^ (k j + 1) := fun q => by
    by_cases h : q.1 ∈ C.𝒯 3
    · obtain ⟨c, p, v⟩ := c2 _ h q.2
      obtain ⟨_, b, evr_100, blm_100⟩ := local_orbit_comparison c p
      exact (relative_derivation_multiindex_bound ε lattice_span_locus_mono evr_100 blm_100 (prod_mem fun _ _ => finite_type_countable_fibre_relations _) v fun j => k j + 1).imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨0, 0, (absurd · h)⟩
  choose M b hb using V
  obtain ⟨K, le, complex_function_space, j, d₀, d0, hj, hE⟩ := exists_extension_matrix_data K₁ (E := insert ⟨_, mem_algebraicClosure_iff.2 (C.base 3 three_pos dvd_rfl).2⟩
    (⋃ i, (a i).cs ∪ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs))) (Set.toFinite _)
  have : NumberField K := ⟨⟩
  obtain ⟨g, γ, hγ⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 K)
  let κ := j.comp (algebraMap (𝓞 K) K)
  have weierstrass_invariants_and_torsion_mem := fun i N is_compatible_lie_extension (v : d₀ ∣ N) => ring1 (a i).toArithmeticConvexChart (hδ _) κ hγ is_compatible_lie_extension
    (fun q p => (hE q (.inr (mem_iUnion.2 ⟨i, .inl p⟩))).2 N v) rfl
  have ch := fun i => (((va T).2.2 m _).2 (a i).toConvexCoordinateChart).1
  have is_unit_of_invertible_change := fun i => (a i).ok.2.1
  have hx := fun i e => And.intro ((weierstrass_invariants_and_torsion_mem i d₀ d0 dvd_rfl).2.1 ((is_unit_of_invertible_change i e).1 ▸ ((a i).P.t e).2)) ((weierstrass_invariants_and_torsion_mem i d₀ d0 dvd_rfl).2.2.2.1 e)
  have kl : ∀ i (d : Derivation ℤ T.F T.F) f, (∀ b, d ((a i).t b) = 0) → d f = 0 := fun i d f h => by simp [ch i d f, h]
  choose d₁ d1 e1 using fun i => derivation_denominator_bound (Int.castRingHom ℚ) Int.cast_injective (fun q => ⟨q.den, q.num, q.den_ne_zero, by simp⟩)
    _ _ _ (hx i) (fun e c => by rw [eq_ratCast, ← map_ratCast (algebraMap Alg_100 T.F), derivation_algebraic_eq_zero]) (fun b c => ((a i).ht c).2 b) (kl i)
  let := ((algebraMap Alg_100 T.F).comp j).toAlgebra
  choose d₂ d2 e2 using fun i => derivation_denominator_bound (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective (exists_nonzero_nat_smul_eq_algebra_map_integer K)
    _ _ _ (hx i) (fun e c => derivation_algebraic_eq_zero (algebraMap Alg_100 T.F) ((a i).d e) (j c)) (fun b c => ((a i).ht c).2 b) (kl i)
  choose d₃ d3 spe_100 using fun i => (a i).ok.2.2
  obtain ⟨h_le_4040, analytic_complexity_bound, finite_prime_condition_of_max_valuation_diff⟩ := derivation_of_leibniz_1 K
  have mul_ad_eq_zero_of_weights : ∀ (S : Type) [CommRing S], (scaled_mul_mem_filtration s.L S).det = ((scaled_mul_mem_filtration s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (scaled_mul_mem_filtration s.L ℤ)).symm
  obtain ⟨N₀, n0, v0, v1, v2, v3, le_mul_pow_succ_of_div_le, integer_height_one_prime⟩ : ∃ N₀, 0 < N₀ ∧ N ∣ N₀ ∧ d₀ ∣ N₀ ∧ 2 ∣ N₀ ∧ (scaled_mul_mem_filtration s.L ℤ).det.natAbs ∣ N₀ ∧ h_le_4040 ∣ N₀ ∧
      ∀ i, d₁ i ∣ N₀ ∧ d₂ i ∣ N₀ ∧ d₃ i ∣ N₀ := by
    have := Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((mul_ad_eq_zero_of_weights ℚ).symm.trans_ne (sh.exists_uniformization_lattice.1 ▸ sh.exists_uniformization_lattice.2.1.scaled_mul_mem_filtration)))
    refine ⟨_, (N + d₀ + 2 + (scaled_mul_mem_filtration s.L ℤ).det.natAbs + h_le_4040 + ∑ i, (d₁ i + d₂ i + d₃ i)).factorial_pos, Nat.dvd_factorial is_compatible_lie_extension (by omega),
      Nat.dvd_factorial d0 (by omega), Nat.dvd_factorial two_pos (by omega), Nat.dvd_factorial this (by omega),
      Nat.dvd_factorial analytic_complexity_bound (by omega), fun i => ?_⟩
    have : d₁ i + d₂ i + d₃ i ≤ _ := Finset.single_le_sum (f := fun i => d₁ i + d₂ i + d₃ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    exact ⟨Nat.dvd_factorial (d1 i) (by omega), Nat.dvd_factorial (d2 i) (by omega), Nat.dvd_factorial (d3 i) (by omega)⟩
  have affine_lie_morphism_of_torsion_fixed : ∀ (P : MvPolynomial (Fin (C.r 3)) Alg_100) i, ↑P.coeffs ⊆ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs : Set Alg_100) →
      ∃ P', MvPolynomial.map κ P' = .C (N₀ : Alg_100) * P := fun P i h => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => by
    obtain ⟨e, q, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at q
    rw [MvPolynomial.coeff_C_mul]
    exact (hE _ (.inr (mem_iUnion.2 ⟨i, .inr (h (MvPolynomial.coeff_mem_coeffs e (right_ne_zero_of_mul q)))⟩))).2 _ v1
  choose Q' hQ' using fun i => affine_lie_morphism_of_torsion_fixed (Q i) i subset_union_left
  choose b' hb' using fun q i => affine_lie_morphism_of_torsion_fixed (b q i) i ((subset_iUnion (fun q => ((b q i).coeffs : Set Alg_100)) q).trans subset_union_right)
  choose L ev hL exists_uniform_adjoint_residual_bound using (va T).1 ⊥
  choose π hπ _ using (va T).2.1
  choose ζ hζ using fun g l => (T.mem_range_iff_exists_quotient _).2 ⟨1, _, _, CompatibleLevelOperators.ideal_tuple_condition_action (g := g⁻¹) (m.map_zeta_ratio_inv_action (ε.symm l)), T.denominator_ne_zero_and_spec.2, rfl⟩
  choose c hc1 nor_101 using fun i i' g => hk i i' g (π g) (hπ g)
  have R := fun i => weierstrass_invariants_and_torsion_mem i N₀ n0 v1
  let h_loc_7544 : T.G → T.F ≃ₐ[Alg_100] T.F := fun g => .ofBijective ⟨π g, fun q => T.φ.injective ((hπ g _).trans (by
    rw [show T.φ (algebraMap Alg_100 T.F q) = _ from map_algebraic_numbers q, ext_apply_inclusion]; exact congrArg _ ((T.ρ g⁻¹).commutes q)))⟩
    ⟨(π g).injective, surjective_of_integral_lie_realization va (hπ g)⟩
  let W : LocalEvaluationField D C s K := ⟨T.F, fun y => L (o.sec y), fun y => ev (o.sec y), fun α => h_loc_7544 (invFun o.mat α), T.k,
    fun α => ζ (invFun o.mat α), (algebraMap Alg_100 T.F).comp κ, r, fun i => ε ((a i).I 0),
    fun i => (X (ε ((a i).I 0)) * ∏ l ∈ A i, X l) * Q' i, fun i => Adj_101 (exists_simultaneous_valuation_decomposition (a i).toArithmeticConvexChart (δ _) (κ ∘ γ)) N₀,
    fun i => up (a i).P (Subring.inclusion (R i).2.1) fun e => exists_residue_specialization _ ((a i).d e) ((R i).2.2.2.1 e), fun i => (a i).d, 𝒬, E₀,
    fun i => (a i).E, fun i i' α => c i i' (invFun o.mat α)⟩
  have compatible_lift_of_unit_eval := leftInverse_invFun o.inj.1
  have stable_under_fiber_extension : ∀ x f z, W.IntegralMatrixHypotheses (o.pr x) f z ↔ Val ⊥ x f z := fun x f z => by
    obtain ⟨t, e⟩ := (o.im.2 _ _).1 (o.sc _ (projection_mem o x)).1.symm
    exact (and_iff_right (projection_mem o x)).trans ((hL _ f z).symm.trans (e.symm ▸ ⟨fun h => inv_smul_smul t x ▸ exists_integral_fraction_of_valuation_le_one t⁻¹ h, exists_integral_fraction_of_valuation_le_one t⟩))
  have map_zeta_ratio_inv_action : ∀ l, T.φ (W.ζ 1 l) = T.ι (m.z (ε.symm l)) / T.ι T.ν := fun l => by
    have := hζ (invFun o.mat (o.mat 1)) l
    rw [map_one] at this
    exact this.trans (by rw [← map_one o.mat, compatible_lift_of_unit_eval]; simp)
  have wf : ∀ i, W.f i = δ (ε.symm i) ∘ m.z ∘ ε.symm := fun i => funext fun l => T.φ.injective ((map_div₀ _ _ _).trans (by
    rw [map_zeta_ratio_inv_action, map_zeta_ratio_inv_action, div_div_div_cancel_right₀ (inclusion_ne_zero T.denominator_ne_zero_and_spec.1), Function.comp_apply, Function.comp_apply, hδ _ _ _ (m.map_zeta_ratio_inv_action _), pow_one]))
  have theta_valuation_criterion : ∀ i P, eval₂ W.κ (W.f i) P = δ (ε.symm i) (aeval (m.z ∘ ε.symm) (MvPolynomial.map κ P)) := fun i P => by
    rw [wf, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
  have mem_weight_of_fixed_of_mem_weight : ∀ i, aeval (m.z ∘ ε.symm) (MvPolynomial.map κ (W.U i)) = N₀ * (a i).u ^ (k i + 1) := fun i => by
    rw [← complex_auxiliary_function_1]; simp [W, hQ', mul_left_comm]
  have exists_compatible_valuation_family : ∀ i, W.h (W.i i) i 1 = N₀ * δ ((a i).I 0) (a i).u ^ (k i + 1) := fun i => (theta_valuation_criterion _ _).trans (by
    rw [mem_weight_of_fixed_of_mem_weight, show W.i i = ε _ from rfl, ε.symm_apply_apply, map_mul, map_natCast, map_pow])
  have sl : ∀ i x, W.S i ≤ W.L (o.pr x) ↔ T.ev x (a i).u ≠ 0 := fun i x => ⟨fun h => generated_algebra_of_prime_scaling _ (hδ _) (u0 i) fun f p =>
    ⟨_, (stable_under_fiber_extension x f _).1 ⟨projection_mem o x, h ((R i).2.1 p), rfl⟩⟩, fun h => (R i).2.2.1 _ (fun f p => ((stable_under_fiber_extension x f _).2 (val_bot_of_val
      ((((pt T m _).1 _).2.1 x h).choose_spec.2 ⟨f, p⟩))).2.1) fun q _ => ((stable_under_fiber_extension x _ _).2 (eval_weighted_constraint ⊥ x q)).2.1⟩
  have is_term_eval_section : ∀ i x (e : W.S i →+* ℂ), W.WittCoordinateLift (o.pr x) e → (a i).EtaleSolution x (e.comp (Subring.inclusion (R i).2.1)) := fun i x e h => by
    obtain ⟨e', p⟩ := ((pt T m _).1 _).2.1 x ((sl i x).1 fun f p => (h ⟨f, p⟩).2.1)
    exact ⟨p.1, fun f => val_unique_2 (val_bot_of_val (p.2 f)) ((stable_under_fiber_extension x _ _).1 (h (Subring.inclusion (R i).2.1 f))) ▸ p.2 f⟩
  have un := fun i => is_unit_nat_cast (exists_simultaneous_valuation_decomposition (a i).toArithmeticConvexChart (δ ((a i).I 0)) (κ ∘ γ)) n0
  have bracket_quadratic_form_le : ∀ i, (W.P i).AffineRelationSystem := fun i => affine_relation_system_up (a i).ok.1 (fun e f => Subtype.ext ((is_unit_of_invertible_change i e).2 f).symm) fun e e' f =>
    Subtype.ext (sub_eq_zero.1 (kl i ⁅(a i).d e, (a i).d e'⁆ f fun t => by
      rw [Derivation.commutator_apply, ((a i).ht t).2, ((a i).ht t).2]; split_ifs <;> simp))
  have definable_formula_exists_arrays : ∀ i, PeriodIsogenyData s (W.S i) := fun i => ⟨isUnit_of_dvd_unit ((Nat.cast_two (R := W.S i)).symm.dvd.trans (Nat.cast_dvd_cast v2))
    (un i), isUnit_of_dvd_unit ((mul_ad_eq_zero_of_weights _).dvd.trans ((Int.cast_dvd_cast _ _ (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 v3))).trans
      (Int.cast_natCast N₀).dvd)) (un i)⟩
  have eva_104 : ∀ i, extended_lie_algebra.BoundedThetaHom (W.P i).t := fun i => e1 i N₀ n0 (integer_height_one_prime i).1 _ _
    (fun z => (map_intCast (W.S i).subtype z).trans (map_intCast (algebraMap ℚ T.F) z).symm) fun e => (is_unit_of_invertible_change i e).1
  have definable_exists_finite_coefficient_data : extended_lie_algebra.LocalModelCompatibility o m ε W (.refl _) := ⟨⟨is, li, rfl⟩, map_algebraic_numbers, stable_under_fiber_extension,
    fun g f => (congrArg (fun g => T.φ (π g f)) (compatible_lift_of_unit_eval g)).trans (hπ g f), fun g l =>
      (congrArg (fun g => T.φ (ζ g l) * T.ι T.ν) (compatible_lift_of_unit_eval g)).trans (by rw [hζ, div_mul_cancel₀ _ (inclusion_ne_zero T.denominator_ne_zero_and_spec.1)])⟩
  have normal_level_polynomial_bound : ∀ i, ∃ e, (W.U i).IsHomogeneous e := fun i => ⟨_, ((MvPolynomial.isHomogeneous_X _ _).mul
    (.prod _ _ (fun _ => 1) fun _ _ => MvPolynomial.isHomogeneous_X _ _)).mul (.of_map (f := κ) (j.injective.comp
      RingOfIntegers.coe_injective) ((congrArg (MvPolynomial.IsHomogeneous · _) (hQ' i)).mpr ((hQ i).C_mul _)))⟩
  have definable_determinant_product_equations : scaled_measure_family.weighted_lie_basis_condition s H (-ν) :=
    ⟨sh.exists_uniformization_lattice.1, sh.exists_uniformization_lattice.2.1, fun i => by rw [sh.exists_uniformization_lattice.2.2, dotProduct_neg]; ring⟩
  refine ⟨s, l, H, -ν, N₀, K, W, .refl _, definable_determinant_product_equations, v0, le, definable_exists_finite_coefficient_data, fun p hp q => finite_prime_condition_of_max_valuation_diff p hp fun z => q (z.trans le_mul_pow_succ_of_div_le), fun _ =>
    ⟨⟨complex_function_space, (hE _ (.inl rfl)).1, n0, fun f q e => congrArg (algebraMap Alg_100 T.F) (Subtype.ext ((hj _).trans e.symm))⟩,
      fun i => ⟨?_, ?_, normal_level_polynomial_bound i, A i, hA i, dvd_mul_right _ _⟩, fun B p i z => ⟨2, M (B, i), b' (B, i), ?_⟩,
      fun i => ⟨eva_104 i, bracket_quadratic_form_le i, definable_formula_exists_arrays i, fun _ _ => rfl, fun κ' h => e2 i N₀ n0 (integer_height_one_prime i).2.1 κ' _ h fun e => (is_unit_of_invertible_change i e).1⟩,
      fun i p e hp e0 F _ _ _ x h => ?_, fun i y e h => ?_, fun i y e₀ w h localize_at_element wei_121 => ?_, fun i i' d α h => ?_⟩⟩
  · rw [exists_compatible_valuation_family, wf, show W.i i = ε _ from rfl, ε.symm_apply_apply, ← Function.comp_assoc, ε.symm.surjective.range_comp]
    exact (R i).2.2.2.2 _ (u0 i)
  · rw [exists_compatible_valuation_family]
    exact mul_ne_zero (Nat.cast_ne_zero.2 n0.ne') (pow_ne_zero _ ((map_ne_zero T.φ).1 (hδ _ _ _ (a i).hu.1 ▸ div_ne_zero
      (inclusion_ne_zero (u0 i)) (pow_ne_zero _ (inclusion_ne_zero ((mem_adjoin_and_derivation (a i).toArithmeticConvexChart).2.choose_spec.2.2.2 (u0 i)))))))
  · have := congrArg (δ (ε.symm i)) (hb (B, i) p)
    rw [map_pow, map_prod, Finset.prod_insert_of_eq_one_if_notMem (f := fun l => δ (ε.symm i) (m.z (ε.symm l)))
      fun _ => (congrFun (wf i) i).symm.trans (div_self z)] at this
    simp only [theta_valuation_criterion, map_mul, mem_weight_of_fixed_of_mem_weight, hb', MvPolynomial.aeval_C, map_natCast]
    rw [wf]
    refine (congrArg _ this).trans ?_
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
  · have := Fact.mk hp
    obtain ⟨R₁, _, ι, g, y, h1, h2, h3, h4⟩ := spe_100 i p e hp (fun z => ((un i).map x).ne_zero ((map_natCast x _).trans
      ((CharP.cast_eq_zero_iff F p _).2 (z.trans (integer_height_one_prime i).2.2)))) e0 F (x.comp (Subring.inclusion (R i).2.1)) fun f => h _
    obtain ⟨R₂, _, ι', ψ, y', p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := push _ ι h1 x y h3 (iterateFrobenius F p e) h h4
    exact ⟨R₂, _, ι', g.map ψ, y', p1, ordered_iso_up_iff.2 (p2 ▸ ordered_family_iso_map h2 ψ), projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, -⟩ := (a i).fr x _ (is_term_eval_section i x e h)
    refine ⟨f1.imp fun _ => ordered_iso_up_iff.2, fun g q => (f2 g (ordered_iso_up_iff.1 q).1).imp_right (· (ordered_iso_up_iff.1 q)), fun β q => ?_⟩
    have t : ∀ (β : matrix_transformation_group D.n) y, integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (D := D) (D' := D) (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le β.1) y = arithmeticAction_1 β y := fun β y =>
      congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
    have hm : ∀ β ∈ D.norm_kronecker_eq_mul 3, D.Hom D (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le β.1) := fun β q => ⟨finite_scale_index.L.mul_ad_eq_ad_mul (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level q), fun y p =>
      (congrArg (· ∈ D.X) (t β y)).mpr (analytic_on_complex_ball.P.matrix_action_mem_of_maps_le (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level q) p)⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, one_pos, hm β q, _, hm _ (inv_mem q), (finite_scale_index.L.lift_mul_inv_and_inv_mul β).2, (finite_scale_index.L.lift_mul_inv_and_inv_mul β).1, by simp⟩
    have := map_ring_bifiltration_exp_mul_exp g ((h_arg_3322.norm_kronecker_eq_mul g).2 ⟨β, q, by simp [e]⟩)
    rw [o.eqv, e, t] at this
    exact (congrArg ((a i).E _ * ·) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)).trans this
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨e₁, h1⟩ := (a i).analytic_at_orbit_coordinates x w (is_term_eval_section i x _ h).1 localize_at_element wei_121
    have : ∀ z, ∃ e : W.S i →+* ℂ, T.ev (o.sec (w z)) (a i).u ≠ 0 → W.WittCoordinateLift (o.pr (o.sec (w z))) e := fun z => by
      by_cases q : T.ev (o.sec (w z)) (a i).u ≠ 0
      exacts [⟨(W.ev _).comp (Subring.inclusion ((sl i _).2 q)), fun _ f => ⟨projection_mem o _, _, rfl⟩⟩, ⟨e₀, (absurd · q)⟩]
    choose e he using this
    refine ⟨e, (h1.eventually_nhds.and (Metric.ball_mem_nhds 0 one_pos)).mono fun z ⟨p, q⟩ => ?_⟩
    obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := p.self_of_nhds
    have t : ∀ f, (e · (Subring.inclusion (R i).2.1 f)) =ᶠ[𝓝 z] (e₁ · f) := fun f => p.mono fun z p =>
      val_unique_2 ((is_term_eval_section i _ _ (he z p.1.1)).2 f) (p.1.2 f)
    refine ⟨(o.sc _ (localize_at_element.2.1 z q)).1 ▸ he z p1.1, fun f => ?_, fun u v => (projection_eq_of_bracket_eq_zero u v).congr_deriv
      (congrArg (fun M : transform_compatible s.N ℂ => (M * (a i).E (w z)) u v)
      (Finset.sum_congr rfl fun u _ => congrArg₂ _ (t _).deriv_eq.symm (Matrix.ext fun _ _ => (t _).self_of_nhds.symm)))⟩
    obtain ⟨f', t', e'⟩ := (R i).2.2.1 (Subring.map (W.S i).subtype
      { carrier := {f | DifferentiableAt ℂ (e · f) z}
        mul_mem' := fun p q => by simpa only [mem_setOf_eq, map_mul] using DifferentiableAt.fun_mul p q
        one_mem' := by simp
        add_mem' := fun p q => by simpa only [mem_setOf_eq, map_add] using DifferentiableAt.fun_add p q
        zero_mem' := by simp
        neg_mem' := fun p => by simpa only [mem_setOf_eq, map_neg] using DifferentiableAt.fun_neg p })
      (fun f u => ⟨_, (p2 ⟨f, u⟩).differentiableAt.congr_of_eventuallyEq (t _), rfl⟩) (fun c u => ⟨⟨_, u⟩,
        (differentiableAt_const (c : ℂ)).congr_of_eventuallyEq (p.mono fun z p =>
          val_unique_2 ((stable_under_fiber_extension _ _ _).1 (he z p.1.1 ⟨_, u⟩)) (eval_weighted_constraint ⊥ _ c)), rfl⟩) f.2
    exact (congrArg (fun f => DifferentiableAt ℂ (e · f) z) (Subtype.ext e' : f' = f)).mp t'
  · obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, h⟩
    rw [show W.π (o.mat g) = h_loc_7544 g from congrArg h_loc_7544 (compatible_lift_of_unit_eval g), show W.c i i' (o.mat g) = c i i' g from congrArg _ (compatible_lift_of_unit_eval g)]
    refine ⟨⟨fun e => ⟨fun _ => rfl, fun f => (h_loc_7544 g).symm.injective ?_⟩, (hc1 i i' g).lie, (hc1 i i' g).adjoint_sub_eq_smul_imaginary_unit, (hc1 i i' g).flat,
      (hc1 i i' g).jac⟩, fun y p q q' => ?_⟩
    · refine (ch i' (.mk' (AddMonoidHom.mk' (fun f => (h_loc_7544 g).symm ((a i).d e (h_loc_7544 g f))) (by simp)).toIntLinearMap
        fun f f' => by simp) f).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ => ((map_mul _ _ _).trans (congrArg₂ _
        (congrArg (fun z => (h_loc_7544 g).symm ((a i).d e (h_loc_7544 g z))) (is_unit_of_invertible_change i' t).1) ((h_loc_7544 g).symm_apply_apply _))).symm
    · obtain ⟨x, rfl⟩ := o.im.1.ge p
      rw [← o.eqv] at q' ⊢
      exact (nor_101 i i' g x ((sl i x).1 q) ((sl i' _).1 q')).imp fun _ h => ⟨fun u v => (stable_under_fiber_extension _ _ _).2 (h.1 u v), h.2⟩

end finite_scale_index.valuation_matrix_subring.differential_independence_3
