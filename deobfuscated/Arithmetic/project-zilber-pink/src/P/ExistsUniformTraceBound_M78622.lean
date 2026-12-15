import P.IntegralFieldRealization_M64320
import P.ExistsExponentialCountingParameters_M67857
import P.PrimeQuotientEstimate_M01167
import P.ExistsAnalyticInverseAdd_M15253
import P.CountableFieldGrowthEstimate_M04983
import P.LeExpandedBoundOfLevelLe_M87340
import P.LocalCongruenceOfIntertwining_M77392
import P.ExistsRightInverseMinorBound_M53158
import P.OneMatrixAction_M12715

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PolynomialMethods.PolynomialSpan_4.AnalyticPolynomial_2
section
open finite_scale_index MvPolynomial IntegralExtensionTheory U.Pol_101
variable {n r M R R' : ℕ} {L : IntegralLieBracket n} {J J' : Fin n → ℝ} {θ : Fin r → DifferentialGeneratingSystem L J → ℂ} {Λ : Subgroup (GL (Fin n) ℤ)} {ζ : ℂ}
theorem bounded_form_system_iff : BoundedFormSystem L J θ Λ R ζ ↔ level_set_condition L (prime_quotient_substitution_relations L J) (mollify_support_and_fderiv L J) (fun _ => Λ) θ 0 R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (prime_quotient_estimate L).1 (c i), fun j f hf => e j f ((prime_quotient_estimate L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
    ⟨a, ⟨k, b, c, fun i => (prime_quotient_estimate L).2 (e i), fun j f hf => g j f ((prime_quotient_estimate L).1 hf)⟩, p, q, s, t⟩⟩
theorem bounded_form_system_iff_projective_criterion : BoundedFormSystem L J θ (norm_kronecker_eq_mul L J M) R ζ ↔ ProjectiveImageCriterion L J θ M R ζ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩
theorem bounded_form_system_mono (h : BoundedFormSystem L J θ Λ R ζ) (l : R ≤ R') : BoundedFormSystem L J θ Λ R' ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, PolynomialExpressionBound R P → PolynomialExpressionBound R' P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem exists_bounded_form_system_same_cone (m : J ∈ prime_quotient_substitution_relations L J') (h : BoundedFormSystem L J θ Λ R ζ) : ∃ θ', BoundedFormSystem L J' θ' Λ R ζ ∧ con_100 L J' θ' = con_100 L J θ := by
  obtain ⟨θ', p, q⟩ : ∃ θ', level_set_condition L (prime_quotient_substitution_relations L J') (mollify_support_and_fderiv L J') (fun _ => Λ) θ' 0 R ζ ∧
      evaluation_image L (prime_quotient_substitution_relations L J') (mollify_support_and_fderiv L J') θ' = evaluation_image L (prime_quotient_substitution_relations L J) (mollify_support_and_fderiv L J) θ := by
    rw [← quotient_relations_eq L m, ← mollify_congr L m]
    exact ⟨θ, bounded_form_system_iff.1 h, rfl⟩
  exact ⟨θ', bounded_form_system_iff.2 p, q⟩
theorem pair_of_compatible_substitution (m : J ∈ prime_quotient_substitution_relations L J') (h : Pair L J Λ M R) : Pair L J' Λ M R := by
  obtain ⟨r, r', Θ, θ, g, ζ, Z, a, b, c, d⟩ := h
  obtain ⟨scale_eq_1, evr_100, blm_100⟩ := exists_bounded_form_system_same_cone m b
  obtain ⟨θ', c1, c2⟩ := exists_bounded_form_system_same_cone m (bounded_form_system_iff_projective_criterion.2 c)
  rw [kronecker_norm_invariant (quotient_relations_eq L m)] at c1
  exact ⟨r, r', scale_eq_1, θ', g, ζ, Z, a, evr_100, bounded_form_system_iff_projective_criterion.1 c1, fun y u => by rw [blm_100, c2]; exact d y ((quotient_relations_eq L m).ge u)⟩
theorem exists_common_coordinate_indexing {G : Type} [Group G] {Γ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) :
    Γ.relIndex Λ ≠ 0 ∧ Γ.relIndex Λ ≤ T.card := by
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rw [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact (QuotientGroup.out_eq' q).symm.trans (((QuotientGroup.eq (s := Γ.subgroupOf Λ)).2 this).trans (QuotientGroup.out_eq' q'))
  have := Finite.of_injective _ i
  exact ⟨Nat.card_pos.ne', (Nat.card_le_card_of_injective _ i).trans_eq (Nat.card_eq_finsetCard T)⟩

end
open finite_scale_index PolynomialMethods.K PolynomialMethods.U.CoordinateComplexityBounds IntegralExtensionTheory U.Pol_101 MvPolynomial

theorem lt_initial_scale (R : ℕ) : R < A 1 R := lt_ack_right 6 R
theorem legendre_parameter (R : ℕ) : R ≤ A 1 R := (lt_ack_right 6 R).le
attribute [local irreducible] A
theorem pair_of_radius_le {n M R R' : ℕ} {L : IntegralLieBracket n} {J Λ} (h : Pair L J Λ M R) (l : R ≤ R') : Pair L J Λ M R' :=
  let ⟨r, r', Θ, θ, g, ζ, Z, a, b, c, d⟩ := h; ⟨r, r', Θ, θ, g, ζ, Z, a, bounded_form_system_mono b l, bounded_form_system_iff_projective_criterion.1 (bounded_form_system_mono (bounded_form_system_iff_projective_criterion.2 c) l), d⟩
section
variable {D : IsHypersurfacePresentation} {M k r j N m c : ℕ} {θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))} {Γ : Subgroup (matrix_transformation_group D.n)}
theorem triv (z : ContainsSpecialLinear_1 c) : IterateGrowthBounds D M (k * j) (fun _ (_ : Fin 1) => (Fin.elim0 : Fin 0 → ℂ)) (D.norm_kronecker_eq_mul M) 0 ∧
    ZeroFreePolydisc c (X (.inr none) : MvPolynomial (Fin r ⊕ Option (Fin 0)) ℂ) ∧ LocalAutomorphismCompatibility (X (.inr none)) D (fun _ (_ : Fin 1) => (Fin.elim0 : Fin 0 → ℂ)) θ j :=
  ⟨⟨⟨fun _ a => a.elim0, fun _ _ => ⟨1, fun _ _ _ => Subsingleton.elim _ _⟩⟩, fun _ _ => Function.injective_of_subsingleton _, le_rfl,
    fun _ h => iff_of_true h fun _ _ => Subsingleton.elim _ _, fun _ => ⟨1, one_mem _, fun _ _ => Subsingleton.elim _ _⟩⟩,
    ⟨(totalDegree_X _).trans_le (le_trans (by decide) z), fun μ => dependent_of_idempotent z (by rw [coeff_X']; split_ifs <;> simp)⟩,
    fun _ _ _ _ _ _ => by simp [PolynomialSpan_4.ev], 0, fun _ _ => (norm_eq_zero.2 (Subsingleton.elim _ _)).trans_le (zero_mul _).ge⟩
theorem exists_bounded_index_equiv (z : ContainsSpecialLinear_1 c) (l : r + j + m ≤ c) (l' : k ≤ c) :
    ∃ n, k * (j + 1) + n ≤ A 1 c ∧ Nonempty (Fin n ≃ {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m)) := by
  have : ScaleDominates (det_102 z) r 0 := ⟨show r ≤ c by omega⟩
  have : ScaleDominates (det_102 z) j 0 := ⟨show j ≤ c by omega⟩
  have : ScaleDominates (det_102 z) m 0 := ⟨show m ≤ c by omega⟩
  have : ScaleDominates (det_102 z) k 0 := ⟨l'⟩
  exact ⟨Fintype.card ({p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m)), bound_of_contains_special_linear z _, ⟨(Fintype.equivFin _).symm⟩⟩
variable (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (B : D.Base M θ 𝒯) (wt : RationalBoxApproximation.DifferentialHeightData D M θ k)
include M0 lie_word_functional_list B wt
theorem exists_rescaled_parameter_bounds (weierstrass_invariants_and_torsion_mem : analytic_relation_polynomials) (re : independent_multiples_small_span_bound) (dyadic_quadratic_valuation_bound : bounded_forms_realizing_point_cones) (one : ∀ T ∈ 𝒯, T.card = 1) (le : D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul 1) (eventually_eq_of_equal_invariants : 0 < j) (z : ContainsSpecialLinear_1 c)
    (l : r + j + m ≤ c) (l' : k ≤ c) (exists_gl_of_dyadic_inverse : bounded_automorphy_condition c (· ∈ PeriodGrowthBounds D.X θ)) {u : _ → Fin N → Fin m → ℂ} {q Φ} (p : ZeroFreePolydisc c Φ)
    (c1 : IterateGrowthBounds D M (k * j) u Γ q) (exists_invariant_of_bounded_degree : LocalAutomorphismCompatibility Φ D u θ j) : Pair D.L D.y₀ Γ M (A 20 (A 1 c)) := by
  obtain ⟨c2, p2, ist_100⟩ := triv (D := D) (M := M) (k := k) (j := j) (θ := θ) z
  have eval_eq_zero_of_aeval_eq_zero_of_indep : 65536 ≤ A 1 c := Nat.le_trans z (legendre_parameter c)
  obtain ⟨ζ, dyadic_quadratic_valuation_bound⟩ := dyadic_quadratic_valuation_bound (A 1 c) eval_eq_zero_of_aeval_eq_zero_of_indep
  have wei_121 : 0 < k * (j + 1) := Nat.mul_pos wt.1 j.succ_pos
  obtain ⟨n₁, l₁, ⟨e₁⟩⟩ := exists_bounded_index_equiv (𝒯 := 𝒯) z l l'
  obtain ⟨n₂, l₂, ⟨e₂⟩⟩ := exists_bounded_index_equiv (𝒯 := 𝒯) (j := j) (m := 0) z (by omega) l'
  obtain ⟨Θ, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := @dyadic_quadratic_valuation_bound D Γ (c1.2.2.1.trans le) (k * (j + 1)) _ (_) (fun y => mixed_monomial_coordinate 𝒯 j (θ y) (u y q)) n₁ e₁ wei_121 l₁
    (weierstrass_invariants_and_torsion_mem D M k r θ 𝒯 M0 lie_word_functional_list B wt one j N m u Γ q Φ c eventually_eq_of_equal_invariants z l exists_gl_of_dyadic_inverse p c1 exists_invariant_of_bounded_degree)
    (re D M k r θ 𝒯 M0 lie_word_functional_list B wt one j N m u Γ q eventually_eq_of_equal_invariants c1)
  obtain ⟨θ', curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation⟩ := @dyadic_quadratic_valuation_bound D (D.norm_kronecker_eq_mul M) le (k * (j + 1)) _ (_) (fun y => mixed_monomial_coordinate 𝒯 j (θ y) Fin.elim0) n₂ e₂ wei_121 l₂
    (weierstrass_invariants_and_torsion_mem D M k r θ 𝒯 M0 lie_word_functional_list B wt one j 1 0 (fun _ _ => Fin.elim0) _ 0 _ c eventually_eq_of_equal_invariants z (by omega) exists_gl_of_dyadic_inverse p2 c2 ist_100)
    (re D M k r θ 𝒯 M0 lie_word_functional_list B wt one j 1 0 (fun _ _ => Fin.elim0) _ 0 eventually_eq_of_equal_invariants c2)
  refine ⟨n₂, n₁, Θ, θ', e₁.symm ∘ Prod.map id (Sum.map id Fin.elim0) ∘ e₂, ζ, _, e₁.symm.injective.comp ((Function.injective_id.prodMap
    (Function.injective_id.sumMap (Function.injective_of_subsingleton _))).comp e₂.injective), curve_point_vanishing_of_fiber_hypotheses, bounded_form_system_iff_projective_criterion.1 curve_point_bound_of_auxiliary_bounds,
    fun y u => ⟨integer_ring_criterion_of_saturation y u, (valuation_extension_of_approximation y u).trans (congrArg _ (funext fun x => funext fun i => ?_))⟩⟩
  simp only [Function.comp, Equiv.apply_symm_apply]
  obtain ⟨p, a | a⟩ := e₂ i
  exacts [rfl, a.elim0]
theorem local_orbit_comparison (tendsto_diagonal_of_uniform : exists_section_separating_translates) (sh : exists_iterate_growth_bounds) {F : ℕ → ℕ} {R R' : ℕ} (Q : AdjointGeneratingTriple.FilteredSectionBounds F D R) (h : R ≤ R') (v : polynomial_differentiation_condition_1.Sig_100 D Γ R') (le : Γ ≤ D.norm_kronecker_eq_mul M)
    (i0 : Γ.relIndex (D.norm_kronecker_eq_mul M) ≠ 0) (z : ContainsSpecialLinear_1 c) (l₁ : D.n ≤ c) (l₂ : r ≤ c) (l₃ : k ≤ c) (l₄ : A 1 c ≤ j) :
    ∃ m ≤ F R' * (k * j + 1) ^ W.differential_anticommutes_with_action D, ∃ (u : _ → Fin (Γ.relIndex (D.norm_kronecker_eq_mul M)) → Fin m → ℂ), ∃ o, IterateGrowthBounds D M (k * j) u Γ o :=
  sh D M (k * j) _ Γ le lie_word_functional_list i0 (fun n f => Q.dim R' h Γ _ n f v)
    (tendsto_diagonal_of_uniform D M k r θ 𝒯 M0 lie_word_functional_list B wt Γ le c _ z l₁ l₂ l₃ (l₄.trans (Nat.le_mul_of_pos_left j wt.1)))
theorem mid (tendsto_diagonal_of_uniform : exists_section_separating_translates) (sh : exists_iterate_growth_bounds) (cont_diff_at_smul_fderiv_apply : eventual_derivation_bound_comparison) (weierstrass_invariants_and_torsion_mem : analytic_relation_polynomials) (re : independent_multiples_small_span_bound) (dyadic_quadratic_valuation_bound : bounded_forms_realizing_point_cones) {F : ℕ → ℕ} (g : GradedFractionGenerators F) {R : ℕ} (b : ContainsSpecialLinear_1 R)
    (one : ∀ T ∈ 𝒯, T.card = 1) (le : ∀ a, a ∣ M → D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul a) (Q : AdjointGeneratingTriple.FilteredSectionBounds F D ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1)) (reindex_sigma_of_admissible : sta_100 D.L D.y₀ Γ R)
    (l : M ≤ R) (l' : D.n ≤ R) (n1 : r ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2) (power_growth_estimate_of_le_pow : k ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2) (exists_gl_of_dyadic_inverse : bounded_automorphy_condition ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 9) (· ∈ PeriodGrowthBounds D.X θ)) :
    Pair D.L D.y₀ (Γ ⊓ D.norm_kronecker_eq_mul M) M ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 99) := by
  obtain ⟨T, t1, t2⟩ := reindex_sigma_of_admissible.2
  obtain ⟨i0, ist_101⟩ := exists_common_coordinate_indexing (Λ := D.norm_kronecker_eq_mul M) fun γ u => t2 γ (((finite_scale_index.L.canonical_heights D M).1 γ).1 u).1
  rw [← Subgroup.inf_relIndex_right] at i0 ist_101
  have v := polynomial_differentiation_condition_1.J.field_tower_polynomial_criterion (D := D) finite_scale_index.L.canonical_heights M0
  rw [inf_eq_left.2 (le 3 lie_word_functional_list)] at v
  have mu := Subgroup.relIndex_mul_relIndex (Γ ⊓ D.norm_kronecker_eq_mul M) (D.norm_kronecker_eq_mul M) (D.norm_kronecker_eq_mul 3) inf_le_right (le 3 lie_word_functional_list)
  obtain ⟨j, period_pairing_sequence⟩ : ∃ j, j = A 1 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2) := ⟨_, rfl⟩
  have eventually_eq_of_equal_invariants : 0 < j := (Nat.zero_le _).trans_lt ((lt_initial_scale _).trans_eq period_pairing_sequence.symm)
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) M 0 := ⟨l⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) D.n 0 := ⟨l'⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) r 2 := ⟨n1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) k 2 := ⟨power_growth_estimate_of_le_pow⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) j 3 := ⟨period_pairing_sequence.le.trans (specializes_of_normalized_monomials g b 2 1 le_rfl)⟩
  have a1 : R * M ^ D.n ^ 2 ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 3 := o097893 _ _ _
  obtain ⟨m, m1, u, q, commuting_span_involution_bound⟩ := local_orbit_comparison M0 lie_word_functional_list B wt tendsto_diagonal_of_uniform sh Q (R' := (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 3) (product_coordinate_model_of_automorphic_norm g b).up ⟨inf_le_right.trans (le 3 lie_word_functional_list),
    (Nat.mul_pos (Nat.pos_of_ne_zero i0) v.2.1).trans_eq mu, mu.ge.trans ((Nat.mul_le_mul (ist_101.trans t1) v.2.2).trans a1)⟩
    inf_le_right i0 ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 2) (o097893 _ _ _) n1 power_growth_estimate_of_le_pow period_pairing_sequence.ge
  generalize (Γ ⊓ D.norm_kronecker_eq_mul M).relIndex (D.norm_kronecker_eq_mul M) = N at u q commuting_span_involution_bound ist_101
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) N 0 := ⟨ist_101.trans t1⟩
  have a2 : (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 4 * (k * j + 1) ^ D.n ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 9 := o097893 _ _ _
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) m 9 := ⟨m1.trans ((Nat.mul_le_mul ((product_coordinate_model_of_automorphic_norm g b).resolution_step_of_smooth 3).ge (Nat.pow_le_pow_right (Nat.succ_pos _)
    ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)))).trans a2)⟩
  have a3 : D.n + r + j + N + m ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 12 := o097893 _ _ _
  have le_one_sub_inv_mul : r + j + m ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 15 := o097893 _ _ _
  have iterate_two_pow_le_ack : F ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 12 := ((product_coordinate_model_of_automorphic_norm g b).resolution_step_of_smooth 1).ge.trans (product_coordinate_model_of_automorphic_norm g b).up
  obtain ⟨Φ, u', q', p1, c1, exists_invariant_of_bounded_degree⟩ := cont_diff_at_smul_fderiv_apply D M k r θ 𝒯 M0 lie_word_functional_list B wt j N m u _ q _ ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 12) a3
    (AdjointGeneratingTriple.uniform_size_condition_mono (Q.gen _ le_rfl M ⟨M0, lie_word_functional_list, o097893 _ _ _⟩) iterate_two_pow_le_ack) (P.expression_bound_condition_mono exists_gl_of_dyadic_inverse (product_coordinate_model_of_automorphic_norm g b).up) commuting_span_involution_bound
  have e : A 20 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 12) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 15 := (specializes_of_normalized_monomials g b 12 3 le_rfl).trans (product_coordinate_model_of_automorphic_norm g b).up
  have e' : A 1 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 15) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 16 := (specializes_of_normalized_monomials g b 15 1 le_rfl).trans (product_coordinate_model_of_automorphic_norm g b).up
  exact pair_of_radius_le (exists_rescaled_parameter_bounds M0 lie_word_functional_list B wt weierstrass_invariants_and_torsion_mem re dyadic_quadratic_valuation_bound one (le 1 (one_dvd M)) eventually_eq_of_equal_invariants ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 15) le_one_sub_inv_mul (o097893 _ _ _) (P.expression_bound_condition_mono exists_gl_of_dyadic_inverse (product_coordinate_model_of_automorphic_norm g b).up)
    ⟨p1.1.trans e, fun μ => dependent_mono_1 (p1.2 μ) e⟩ c1 exists_invariant_of_bounded_degree) ((specializes_of_normalized_monomials g b 16 3 e').trans (product_coordinate_model_of_automorphic_norm g b).up)
end
theorem exi_114 : analytic_differential_bound := fun tendsto_diagonal_of_uniform sh cont_diff_at_smul_fderiv_apply weierstrass_invariants_and_torsion_mem re dyadic_quadratic_valuation_bound F ok al n L J M s m sl M0 lie_word_functional_list l Γ reindex_sigma_of_admissible => by
  have g := ok.transfer_invariant_valuation_predicate.1.toGradedFractionGenerators
  have b : ContainsSpecialLinear_1 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining i := fun i => le_self_add.trans ((product_coordinate_model_of_automorphic_norm g b).up (Nat.zero_le i))
  have exists_bounded_lie_data_of_finite_index : ∀ i, projective_point_field_condition L ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := ok.frame_residual n L _ b (exists_bounded_lie_data_of_finite_index 0) J m
  rw [← kronecker_norm_invariant (quotient_relations_eq L derivation_coordinate_eq_sum)]
  refine pair_of_compatible_substitution derivation_coordinate_eq_sum ?_
  replace reindex_sigma_of_admissible : sta_100 L J' Γ s := by
    unfold sta_100 at reindex_sigma_of_admissible ⊢
    rwa [real_matrix_condition_invariant (quotient_relations_eq L derivation_coordinate_eq_sum)]
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : IsHypersurfacePresentation, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ derivation_coordinate_eq_sum⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : HeightGrowthBounds D ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) := ⟨(product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 1, exists_bounded_lie_data_of_finite_index 1, deriv_eq_sub_base_value⟩
  have lv : Ari_100 M ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) := ⟨M0, lie_word_functional_list, l.trans (o 1)⟩
  obtain ⟨S, N, not_countable_image_ball⟩ := exists_explicit_unit_ratio_bounds ok.dyadic_quadratic_valuation_bound
  have e2 := (product_coordinate_model_of_automorphic_norm g b).resolution_step_of_smooth 1
  have u0 : fixed_subfield ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2 := (ok.transfer_invariant_valuation_predicate.1.pair_eq_code_of_equality _).trans e2.ge
  obtain ⟨n1, ⟨k, power_growth_estimate_of_le_pow, -, com_109, exists_valuation_comparison_family, -, full⟩, one, -, -⟩ := N.nm D M _ sd lv
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  obtain ⟨α, a1, a2, a3⟩ := G.exists_theta_orbit_separator (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.transfer_invariant_valuation_predicate D D α 0 M M _ sd sd lv lv a1 (fun _ => dependent_of_idempotent sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have exists_gl_of_dyadic_inverse : bounded_automorphy_condition ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 9) (· ∈ PeriodGrowthBounds D.X ((S.C D).θ M)) := P.expression_bound_condition_mono ((((HasBoundedRelationComplexity.reindex_bounded_family (s := product_coordinate_model_of_automorphic_norm g b) (P.expression_bound_condition_mono gp u0)).comp _
    (fun x => (x, x)) _).symplectic_similitude_restriction fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((product_coordinate_model_of_automorphic_norm g b).up (by decide))
  have B := ((S.C D).base M M0 lie_word_functional_list).1
  have weighted_projectors_mul_inverse := fun γ => ((finite_scale_index.L.canonical_heights D M).1 γ).1
  have le : ∀ a, a ∣ M → D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul a := fun a d γ u =>
    ((finite_scale_index.L.canonical_heights D a).1 γ).2 ⟨(weighted_projectors_mul_inverse γ u).1, fun i j => (Int.natCast_dvd_natCast.2 d).trans ((weighted_projectors_mul_inverse γ u).2 i j)⟩
  have wt : RationalBoxApproximation.DifferentialHeightData D M ((S.C D).θ M) k := ⟨com_109, fun j f => ⟨full j f, fun ⟨P, p, e⟩ => ⟨analytic_on_complex_ball.P.mem_of_eq_on_domain (PolynomialEvaluation_10.homogeneous_eval_weight exists_valuation_comparison_family p).1 e, fun γ u y v => by
    rw [e y v, e _ ((weighted_projectors_mul_inverse γ u).1.2.le ⟨y, v, rfl⟩)]
    exact (PolynomialEvaluation_10.homogeneous_eval_weight exists_valuation_comparison_family p).2 γ u y v⟩⟩⟩
  exact pair_of_radius_le (mid M0 lie_word_functional_list B wt tendsto_diagonal_of_uniform sh cont_diff_at_smul_fderiv_apply weierstrass_invariants_and_torsion_mem re dyadic_quadratic_valuation_bound g b one le (al D _ sd).1 ⟨reindex_sigma_of_admissible.1, reindex_sigma_of_admissible.2.imp fun _ t => ⟨t.1.trans (o 0), t.2⟩⟩ (l.trans (o 0))
    (exists_bounded_lie_data_of_finite_index 0).1 (n1.trans u0) (power_growth_estimate_of_le_pow.trans u0) exists_gl_of_dyadic_inverse) (G.transport_le_integral_lift_bound g ok.transfer_invariant_valuation_predicate.2 s b)

end PolynomialMethods.PolynomialSpan_4.AnalyticPolynomial_2
