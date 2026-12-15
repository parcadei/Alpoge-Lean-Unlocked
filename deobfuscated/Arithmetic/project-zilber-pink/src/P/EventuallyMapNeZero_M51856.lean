import P.ExistsMapOfProjectiveRelations_M75138
import P.ThetaLevelConditions_M27714

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.fib_100.PolynomialDifferential_1
open Matrix Complex Set Filter Topology MvPolynomial Metric finite_scale_index.RationalBoxApproximation
open finite_scale_index.analytic_on_complex_ball (local_parameter)
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data)
variable {D : IsHypersurfacePresentation} {Λ : Subgroup (matrix_transformation_group D.n)}

theorem aeval_homogeneous_component_eq_zero_2 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {x : σ → ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = 0)
    (k : ℕ) : eval x (homogeneousComponent k P) = 0 := by
  classical
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent j P)) * Polynomial.X ^ j
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s u => ?_)
    have a := h s u
    rw [← sum_homogeneousComponent P, map_sum] at a
    simp only [mem_ofPred_eq, Polynomial.IsRoot, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact (Finset.sum_congr rfl fun j _ => by rw [ev_algebra_map_mul (homogeneousComponent_isHomogeneous j P), mul_comm]).trans a
  by_cases hk : k ∈ Finset.range (P.totalDegree + 1)
  · simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hk] using
      congrArg (fun p : Polynomial ℂ => p.coeff k) hQ
  · rw [homogeneousComponent_eq_zero k P (by simpa [Nat.lt_succ_iff] using hk), map_zero]
theorem ev_aeval {ι κ : Type} (q : ι → MvPolynomial κ ℂ) (z : κ → ℂ) (R : MvPolynomial ι ℂ) :
    eval z (aeval q R) = eval (fun i => eval z (q i)) R :=
  show aeval z (aeval q R) = aeval (fun i => aeval z (q i)) R by rw [comp_aeval_apply]
theorem normalizer_eq_top_iff_1 {y} (h : y ∈ D.X) : D.lie_subspace_compatible ⊤ y := ⟨h, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩
theorem mem_top_neighborhood (y) : D.analytic_sequence_of_auxiliary_hypotheses ⊤ y = D.X := sep_eq_self_iff_mem_true.2 fun _ _ => L.mem_derivation_residue_set_top
theorem eventually_map_ne_zero {M k : ℕ} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} (B : ThetaLevelConditions D M Λ k θ) {y} (h : y ∈ D.X) :
    θ y ≠ 0 := fun z => by
  obtain ⟨j, P, eventually_eq_of_equal_invariants, p, a, -⟩ := B.homogeneous_dehomogenization_bound y h
  exact a (by rw [z, ← zero_smul ℂ (0 : κ → ℂ), ev_algebra_map_mul p, zero_pow eventually_eq_of_equal_invariants.ne', zero_mul])

theorem regular_extension_of_prime_vanishing_ideal {κ κ' : Type} {S : Set (κ ⊕ κ' → ℂ)} {n : ℕ} (p : (vanishingIdeal ℂ S).IsPrime) (h : ∀ i,
    ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧ ∀ x ∈ S, (P.map (eval (x ∘ Sum.inl))).eval (x (.inr i)) = 0)
    (r : FinitelyGeneratedRelAlgClosedBase ((· ∘ Sum.inl) '' S) n) : FinitelyGeneratedRelAlgClosedBase S n := quotient_coordinate_adjoin p Sum.inl (by
  rintro (i | i)
  · exact integral_over_adjoin_range _ i
  obtain ⟨P, m, h⟩ := h i
  refine integral_of_prime_tests _ _ P m ?_
  have e : (aeval (R := ℂ) fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (Sum.inl i))).toRingHom =
      (Ideal.Quotient.mk _).comp (rename Sum.inl).toRingHom := ringHom_ext
    (fun c => (aeval_C _ c).trans (congrArg (Ideal.Quotient.mk _) (rename_C _ c)).symm)
    fun i => (aeval_X _ i).trans (congrArg (Ideal.Quotient.mk _) (rename_X _ i)).symm
  rw [e, Ideal.Quotient.mkₐ_eq_mk, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
  refine fun x u => (Polynomial.hom_eval₂ P _ (eval x) _).trans ?_
  rw [← h x u, Polynomial.eval_map, eval_X]
  congr 1
  exact ringHom_ext (fun c => by simp) fun i => by simp) fun j => (r fun i => X (j i)).imp fun R a => ⟨a.1, fun x u => by
    have := a.2 _ ⟨x, u, rfl⟩
    rw [comp_aeval_apply] at this
    simpa using this⟩
theorem algebraic_subalgebra_bound (bounded_aeval_int : absolute_value_hypothesis) (tendsto_inv_pow_at_top_zero : analytic_derivation_condition_2) (it : intermediate_field_valuation_bound_6) (ir : D.root_algebra_compatibility D.X) {M k : ℕ} (m0 : 0 < M) (ad_cube_apply_eq_ad_apply : 3 ∣ M) (f : coordinate_expansion_condition D M Λ)
    (com_109 : 0 < k) {κ : Type} {b : κ → ℕ} {u : complex_coordinate_condition D.n ℝ → κ → ℂ}
    (h : ∀ i, (fun y => u y i) ∈ D.affine_pullback_mem ∧ AdicLiftingConditions D Λ (k * b i) fun y => u y i) : FinitelyGeneratedRelAlgClosedBase (common_zero_iff_of_span_eq b u D.X) (D.dyadic_quadratic_valuation_bound ⊤ D.y₀ + 1) := by
  obtain ⟨r, Θ, 𝒯, B⟩ := bounded_aeval_int D M m0 ad_cube_apply_eq_ad_apply
  obtain ⟨w, wei_121, transform_polynomial_pair⟩ := B.full
  have p := pol_102 b (fun i => (h i).1.1) ir ⟨_, exists_valuation_adapted_coordinates D⟩
  have lattice_span_locus_mono := fun i => (dyadic_quadratic_valuation_bound D).pow_mem (h i).1 w
  have a := tendsto_inv_pow_at_top_zero D M _ Θ 𝒯 m0 ad_cube_apply_eq_ad_apply B ⊤ _ (normalizer_eq_top_iff_1 (exists_valuation_adapted_coordinates D))
  rw [mem_top_neighborhood] at a
  generalize D.dyadic_quadratic_valuation_bound ⊤ D.y₀ + 1 = m at a ⊢
  replace a : FinitelyGeneratedRelAlgClosedBase (common_zero_iff_of_span_eq (Sum.elim (fun _ => 1) fun i => k * b i) (fun y => Sum.elim (Θ y) fun i => u y i ^ w) D.X) m :=
    regular_extension_of_prime_vanishing_ideal (pol_102 _ (Sum.rec (fun i => (B.integral_of_derivation_valuation_bounds i).1) fun i => (lattice_span_locus_mono i).1) ir ⟨_, exists_valuation_adapted_coordinates D⟩) (fun i =>
      (it D M _ Θ 𝒯 m0 ad_cube_apply_eq_ad_apply B w (k * b i) Λ _ (lattice_span_locus_mono i) ⟨wei_121, transform_polynomial_pair⟩ f (adic_lifting_conditions_pow (h i).2 w)).imp fun P c => ⟨c.1,
        fun z ⟨s, _, q, v, e⟩ => by
          rw [show z ∘ Sum.inl = s • Θ q from _root_.funext fun i => by simpa using e (.inl i), e]
          exact c.2 s q v⟩) fun q => (a q).imp fun R c => ⟨c.1, fun _ ⟨z, ⟨s, s0, q, v, e⟩, t⟩ =>
      c.2 _ ⟨s, s0, q, v, fun i => t ▸ e (.inl i)⟩⟩
  refine quotient_coordinate_adjoin p (fun i => i) (fun i => integral_over_adjoin_range (fun i => Ideal.Quotient.mkₐ ℂ _ (X i)) i) fun j => ?_
  obtain ⟨R, r1, r2⟩ := a fun i => X (.inr (j i))
  refine ⟨aeval (fun i => X i ^ w) R, fun z => r1 (MvPolynomial.funext fun x => ?_), fun x ⟨s, s0, y, v, e⟩ => ?_⟩
  · choose t ht using fun i => IsAlgClosed.exists_pow_nat_eq (x i) wei_121
    have := ev_aeval (fun i => X i ^ w) t R
    simp only [z, map_pow, eval_X, ht, map_zero] at this ⊢
    exact this.symm
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w) com_109
    refine (ev_aeval _ _ R).trans (Eq.trans (congrArg (eval · R) (_root_.funext fun i => ?_)) ((ev_aeval _ _ R).symm.trans
      (r2 _ ⟨t, fun z => pow_ne_zero w s0 (by rw [← ht, z, zero_pow com_109.ne']), y, v, fun _ => rfl⟩)))
    rw [map_pow, eval_X, eval_X, e, Sum.elim_inr, pow_mul, ht, mul_pow, pow_right_comm]
    rfl

theorem filtration_polynomial_data (fl : SiegelGeometry.zilber_pink_height_bound_1) (hc : Lie.bounded_convex_lie_chart_laws) (co : Lie.matrix_extension_property) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (fr : weighted_irreducibility_automorphism_condition) (ch : RationalBoxApproximation.differential_continuity_condition_36) (ho : analytic_differential_condition_7)
    (bounded_aeval_int : absolute_value_hypothesis) (tendsto_inv_pow_at_top_zero : analytic_derivation_condition_2) (it : intermediate_field_valuation_bound_6) {M k b j : ℕ} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} (B : ThetaLevelConditions D M Λ k θ) {u}
    (lattice_span_locus_mono : u ∈ D.affine_pullback_mem ∧ AdicLiftingConditions D Λ (k * b) u) {h : MvPolynomial κ ℂ} (eventually_eq_of_equal_invariants : 0 < j) (h1 : h.IsHomogeneous j) (h2 : ∀ ε : ℝ, 0 < ε →
      ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ mem_of_iterate_smul_relation Λ K)
    {A} (hA : A = common_zero_iff_of_span_eq (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) D.X) :
    ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), eval (x ∘ Sum.inl) h ≠ 0 → x ∈ A := by
  subst hA
  obtain ⟨com_109, m0, ad_cube_apply_eq_ad_apply, mm, exists_valuation_comparison_family⟩ := B.exists_valuation_comparison_family
  have hU : ∀ i : κ ⊕ Unit, (fun x => Sum.elim (θ x) (fun _ => u x) i) ∈ D.affine_pullback_mem ∧
      AdicLiftingConditions D Λ (k * Sum.elim (fun _ => 1) (fun _ => b) i) fun x => Sum.elim (θ x) (fun _ => u x) i :=
    Sum.rec (fun i => (mul_one k).symm ▸ exists_valuation_comparison_family i :) fun _ => lattice_span_locus_mono
  have ir : D.root_algebra_compatibility D.X := mem_top_neighborhood D.y₀ ▸ (count_le_succ_height_mul_pi D ⊤ _ (normalizer_eq_top_iff_1 (exists_valuation_adapted_coordinates D))).2.2.2.2.2.2.2.1
  have p := pol_102 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun i => (hU i).1.1) ir ⟨_, exists_valuation_adapted_coordinates D⟩
  have a1 : ∀ {z : κ ⊕ Unit → ℂ} {s : ℂ} {q}, (∀ i, z i = s ^ Sum.elim (fun _ => 1) (fun _ => b) i *
      Sum.elim (θ q) (fun _ => u q) i) → z ∘ Sum.inl = s • θ q := fun e => _root_.funext fun i => by simpa using e (.inl i)
  refine fun x hx n => fl _ _ (rename Sum.inl h) _ _ p rfl (algebraic_subalgebra_bound bounded_aeval_int tendsto_inv_pow_at_top_zero it ir m0 ad_cube_apply_eq_ad_apply mm com_109 hU) (fun x hx e => ?_) ?_ x hx
    ((eval_rename _ _ h).trans_ne n)
  · rw [eval_rename] at e
    obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt (norm_pos_iff.2 e) (‖x ∘ Sum.inl‖ ^ j)
    obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := h2 ε ε0
    have matrix_reduction_of_auxiliary_bounds := fun i => ((ho D).2.1 _ (hU i).1.1).1.mono shifted_commutator_sandwich_eq_zero
    obtain ⟨δ, δ0, hδ⟩ := mul_106.exists_forall_le' (f := fun q => ‖θ q‖) (continuousOn_pi.2 fun i => matrix_reduction_of_auxiliary_bounds (.inl i)).norm
      fun q v => norm_pos_iff.2 (eventually_map_ne_zero B (shifted_commutator_sandwich_eq_zero v))
    obtain ⟨⟨s, q⟩, ⟨-, v⟩, rfl⟩ := (((isCompact_closedBall (0 : ℂ) ((‖x ∘ Sum.inl‖ + 1) / δ)).prod mul_106).image_of_continuousOn
      (f := fun a i => a.1 ^ Sum.elim (fun _ => 1) (fun _ : Unit => b) i * Sum.elim (θ a.2) (fun _ => u a.2) i)
      (continuousOn_pi.2 fun i => (continuous_fst.pow _).continuousOn.mul
        ((matrix_reduction_of_auxiliary_bounds i).comp continuousOn_snd fun _ v => v.2))).isClosed.closure_subset (closure_mono (by
        rintro z ⟨⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, s, s0, q, v, t⟩
        replace map_zeta_ratio_inv_action : ‖z ∘ Sum.inl‖ ^ j * ε < ‖eval (z ∘ Sum.inl) h‖ := map_zeta_ratio_inv_action
        rw [a1 t, ev_algebra_map_mul h1, norm_smul, norm_mul, norm_pow, mul_pow, mul_assoc] at map_zeta_ratio_inv_action
        obtain ⟨γ, g, q', v', rfl⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection q v ((mul_comm _ _).trans_le (lt_of_mul_lt_mul_left map_zeta_ratio_inv_action (by positivity)).le) (eventually_map_ne_zero B v)
        simp only [fun i => (hU i).2 γ g q' (shifted_commutator_sandwich_eq_zero v'), pow_mul, ← mul_assoc, ← mul_pow] at t
        refine ⟨(_, q'), ⟨mem_closedBall_zero_iff.2 ((le_div_iff₀ δ0).2 ?_), v'⟩, (_root_.funext t).symm⟩
        exact (mul_le_mul_of_nonneg_left (hδ _ v') (norm_nonneg _)).trans
          (((norm_smul _ _).symm.trans (congrArg _ (a1 t).symm)).trans_le (le_of_lt determinant_product_equations_of_fintype)))
      (((isOpen_lt (f := fun z : κ ⊕ Unit → ℂ => ‖z ∘ Sum.inl‖ ^ j * ε) (g := fun z => ‖eval (z ∘ Sum.inl) h‖)
        (by fun_prop) (h.continuous_eval.comp (by fun_prop)).norm).inter (isOpen_lt (f := fun z : κ ⊕ Unit → ℂ =>
          ‖z ∘ Sum.inl‖) (g := fun _ => ‖x ∘ Sum.inl‖ + 1) (by fun_prop) (by fun_prop))).inter_closure
            ⟨⟨hε, lt_add_one ‖x ∘ Sum.inl‖⟩, hx⟩))
    exact ⟨s, fun z => e (by rw [a1 fun _ => rfl, ev_algebra_map_mul h1, show (s, q).1 = 0 from z, zero_pow eventually_eq_of_equal_invariants.ne', zero_mul]), q, shifted_commutator_sandwich_eq_zero v,
      fun _ => rfl⟩
  rintro x ⟨s, s0, q, v, e⟩ -
  rw [← ((polynomial_continuity_2 D ⊤ _ (normalizer_eq_top_iff_1 (exists_valuation_adapted_coordinates D))).1 q ((mem_top_neighborhood _).ge v)).2]
  obtain ⟨r, Φ, tendsto_inv_pow_at_top_zero, pair_eq_code_of_equality, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := analytic_coordinate_tangent_constraint hc co count_le_succ_height_mul_pi fr ch (fun i => (exists_valuation_comparison_family i).1.1) B.scalar_eq_zero_of_tangent_relation (fun _ => eventually_map_ne_zero B) ⊤ q (normalizer_eq_top_iff_1 v)
  generalize D.dyadic_quadratic_valuation_bound ⊤ q = m at Φ pair_eq_code_of_equality f1 f2 map_ring_bifiltration_exp_mul_exp ⊢
  have r1 := lt_min tendsto_inv_pow_at_top_zero (norm_pos_iff.2 s0)
  have tendsto_coeff_sum_smul : ∀ z ∈ ball (0 : Fin (m + 1) → ℂ) (min r ‖s‖), Fin.tail z ∈ ball (0 : Fin m → ℂ) r :=
    fun z t => mem_ball_zero_iff.2 (((pi_norm_le_iff_of_nonneg (x := Fin.tail z) (norm_nonneg z)).2 fun i =>
      norm_le_pi_norm z (Fin.succ i)).trans_lt ((mem_ball_zero_iff.1 t).trans_le (min_le_left _ _)))
  have d : DifferentiableOn ℂ (fun (z : Fin (m + 1) → ℂ) i => (s + z 0) ^ Sum.elim (fun _ => 1) (fun _ : Unit => b) i *
      Sum.elim (θ (Φ (Fin.tail z))) (fun _ => u (Φ (Fin.tail z))) i) (ball 0 (min r ‖s‖)) :=
    differentiableOn_pi.2 fun i => (((differentiable_apply 0).const_add s).pow _).differentiableOn.mul
      ((f2 _ (hU i).1.1).comp (differentiable_pi.2 fun j => differentiable_apply j.succ).differentiableOn tendsto_coeff_sum_smul)
  refine ⟨_, _, r1, _root_.funext fun i => ?_, d, ?_, fun z t => ⟨_, fun c => ?_, _, (f1 _ (tendsto_coeff_sum_smul z t)).1, fun _ => rfl⟩⟩
  · rw [e, ← pair_eq_code_of_equality, Pi.zero_apply, add_zero]
    rfl
  · let π : (κ ⊕ Unit → ℂ) →L[ℂ] (κ → ℂ) := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)
    have h := map_ring_bifiltration_exp_mul_exp s s0
    rw [((π.hasFDerivAt.comp 0 (d.differentiableAt (ball_mem_nhds 0 r1)).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (a1 fun _ => rfl).symm)).fderiv, ContinuousLinearMap.coe_comp'] at h
    exact h.of_comp
  · exact ((norm_le_pi_norm z 0).trans_lt ((mem_ball_zero_iff.1 t).trans_le (min_le_right _ _))).ne
      (by rw [eq_neg_of_add_eq_zero_right c, norm_neg])

theorem siegel_geometry_of_local_estimates (fl : SiegelGeometry.zilber_pink_height_bound_1) (hc : Lie.bounded_convex_lie_chart_laws) (co : Lie.matrix_extension_property) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (fr : weighted_irreducibility_automorphism_condition) (ch : RationalBoxApproximation.differential_continuity_condition_36)
    (ho : analytic_differential_condition_7) (zero_free_polydisc_iff_ring_bifiltration : analytic_differential_condition_15) (bounded_aeval_int : absolute_value_hypothesis) (tendsto_inv_pow_at_top_zero : analytic_derivation_condition_2) (it : intermediate_field_valuation_bound_6) : symplectic_action_integral_basis_condition := fun D M Λ k κ _ θ B W w => by
  obtain ⟨s, c, -⟩ := zero_free_polydisc_iff_ring_bifiltration D (D.norm_kronecker_eq_mul M) fun _ u => mem_unit_bound_of_transformation lv (algebraic_adjoin_of_dimension_gap lv u)
  have tez_100 := (saturation_of_divisor_data.1 w.1).1
  refine saturation_of_divisor_data.2 ⟨tez_100, fun q hq n => ?_⟩
  obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := (saturation_of_divisor_data.1 ((c W).2 w)).2 q hq n
  obtain ⟨b, -, l, -⟩ := id g1
  obtain ⟨j, h, eventually_eq_of_equal_invariants, h1, h2, h3⟩ := B.homogeneous_dehomogenization_bound q hq
  have com_109 := B.exists_valuation_comparison_family.1.ne'
  have a := filtration_polynomial_data fl hc co count_le_succ_height_mul_pi polynomial_continuity_2 fr ch ho bounded_aeval_int tendsto_inv_pow_at_top_zero it B (u := g ^ k) ⟨(dyadic_quadratic_valuation_bound D).pow_mem (s g1) k, fun γ u =>
    adic_lifting_conditions_pow l k γ (B.exists_valuation_comparison_family.2.2.2.1.1 u)⟩ eventually_eq_of_equal_invariants h1 h3 rfl (Sum.elim (θ q) fun _ => 0)
  by_contra z
  obtain ⟨t, t0, x, hx, e⟩ := a (fun R hR => by
    have e : ∀ x : κ → ℂ, eval x (aeval (Sum.elim X fun _ => 0) R) = aeval (Sum.elim x fun _ => 0) R := fun x =>
      (ev_aeval _ x R).trans (congrArg (eval · R) (_root_.funext (Sum.rec (fun _ => eval_X _) fun _ => map_zero _)))
    rw [← e, ← sum_homogeneousComponent (aeval _ R), map_sum]
    exact Finset.sum_eq_zero fun i _ => by_contra fun v => z ⟨_, ⟨i, _, homogeneousComponent_isHomogeneous i _,
      fun _ => trivial, rfl⟩, v, fun y u => aeval_homogeneous_component_eq_zero_2 (fun s s0 => (e _).trans (hR _ ⟨s, s0, y, tez_100 u,
        Sum.rec (fun _ => by simp) fun _ => by simp [lift_compatibility_of_intertwining y u, com_109]⟩)) i⟩) h2
  obtain ⟨γ, u, _, rfl, rfl⟩ := B.sep x hx q hq ⟨t, t0, _root_.funext fun i => by simpa using e (.inl i)⟩
  exact g2 ((l γ u _ hx).trans (mul_eq_zero_of_right _ (by simpa [t0, com_109] using e (.inr ()))))

end finite_scale_index.fib_100.PolynomialDifferential_1
