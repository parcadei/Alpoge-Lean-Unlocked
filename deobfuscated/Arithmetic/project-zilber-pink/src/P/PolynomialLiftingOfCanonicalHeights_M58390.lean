import Mathlib
import P.BlockDiagonalAdjoint_M76958
import P.EvalWeightedHomogeneousScale_M64325
import P.ExistsChartForParameterFiber_M45964
import P.ProjectionSumSmulEqSelf_M82450
import P.PrimeIdealExtensionStep_M77978
import P.NumberFieldValuationConditionHolds_M35202
import P.ValueDirectSumGeLogCard_M06560
import P.BoundedCoefficientFamily_M75164
import P.ExistsPositiveTraceRatio_M58780
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.U.Pol_101
open finite_scale_index finite_scale_index.IsHypersurfacePresentation MvPolynomial Finset PolynomialMatrix_4.U.arithmetic_family_polynomial_lifting
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart)
open differentiable_function_integral_estimate (theta_family_bound)

theorem refinement_le_ack_1 (k x : ℕ) : PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, PolynomialMatrix_4.refinement_succ_eq_mul, pow_add]
    have h1 : 2 ^ PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega

theorem growth_le_ack (R : ℕ) : PolynomialMatrix_4.E 1 R ≤ ack 6 R := by
  show PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images R R ≤ ack 6 R
  exact (refinement_le_ack_1 R R).trans ((ack_mono_right 4 (show R + R ≤ ack 2 R by rw [ack_two]; omega)).trans
    (ack_ack_lt_ack_max_add_two 4 2 R).le)

theorem theta_bound_of_bounded_series {A κ : Type} {θ : A → κ → ℂ} {w ω : ℕ} {W : Set A} (h : PolynomialMatrix_4.U.arithmetic_family_polynomial_lifting.bounded_power_series_subring θ w ω W) : theta_family_bound θ w ω W := fun c =>
  let ⟨_, P, p1, p2, ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, projection_eq_of_bracket_eq_zero⟩, transpose_mul_form_eq_form_mul⟩ := h c; ⟨P, p2, ⟨⟨k, shifted_commutator_sandwich_eq_zero.trans (Nat.cast_le.1 p1), mul_106⟩, projection_eq_of_bracket_eq_zero⟩, transpose_mul_form_eq_form_mul⟩

theorem iterate_growth_le_double_iterate {f : ℕ → ℕ} (f1 : Monotone f) (even_coordinate_form : ∀ x, PolynomialMatrix_4.E 1 x ≤ f x) :
    ∀ k y, (fun e => PolynomialMatrix_4.E 1 (f e))^[k] y ≤ f^[2 * k] y := by
  intro k y
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact (even_coordinate_form _).trans (f1 (f1 ih))

theorem polynomial_lifting_of_matrix_domain (hX : ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily), SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family (C.θ 3)) D.X) : arithmetic_family_polynomial_lifting := by
  rintro D C b f hb hr hd f1 pair_eq_code_of_equality exists_integral_regular_representation δ V ⟨𝒢, g1, hV⟩
  have hM : SiegelGeometry.F.ProjectiveImageCriterion D.X (C.θ 3) (C.𝒯 3) := (C.base 3 (by norm_num) (by norm_num)).1.model
  have fx : PolynomialMatrix_4.ThetaLevelHypotheses := PolynomialMatrix_4.projection_sum_smul_eq_self
  have hb' : PolynomialMatrix_4.ContainsSpecialLinear_1 b := hb
  have hn : Fintype.card (Fin (C.r 3)) ≤ b := by simpa using hr
  have hE := differentiable_function_integral_estimate.A.block_normal_form_of_power_bound fx hM (hX D C) (Nat.add_le_add_right hn 2) (differentiable_function_integral_estimate.A.theta_family_bound.mono hd (Nat.le_add_right b 2))
  have evr_100 : (b + 2) ^ differentiable_function_integral_estimate.A.transfer_of_algebraic_independent_images (Fintype.card (Fin (C.r 3))) + 1 ≤ PolynomialMatrix_4.E 1 b :=
    PolynomialMatrix_4.valuation_comparison_of_relations hb' (PolynomialMatrix_4.Le.add (PolynomialMatrix_4.Le.pow (PolynomialMatrix_4.Le.add (.measure_singleton_eq_zero le_rfl) .exists_exponential_counting_parameters)
      (PolynomialMatrix_4.Le.mul (PolynomialMatrix_4.Le.pow .exists_exponential_counting_parameters (PolynomialMatrix_4.Le.mul (PolynomialMatrix_4.Le.add (.measure_singleton_eq_zero hn) .exists_exponential_counting_parameters) (PolynomialMatrix_4.Le.add (.measure_singleton_eq_zero hn) .exists_exponential_counting_parameters)))
        (PolynomialMatrix_4.Le.pow (PolynomialMatrix_4.Le.add (.measure_singleton_eq_zero hn) .exists_exponential_counting_parameters) .exists_exponential_counting_parameters))) .exists_exponential_counting_parameters)
  generalize (b + 2) ^ differentiable_function_integral_estimate.A.transfer_of_algebraic_independent_images (Fintype.card (Fin (C.r 3))) = b₀ at hE evr_100
  have e : Fin (C.r 3) ≃ Fin (C.r 3) := Equiv.refl _
  have hn' : C.r 3 ≤ b := hr
  have f2 : ∀ x, x ≤ f x := fun x => (lt_ack_right 6 x).le.trans (pair_eq_code_of_equality x)
  have even_coordinate_form : ∀ x, PolynomialMatrix_4.E 1 x ≤ f x := fun x => (growth_le_ack x).trans (pair_eq_code_of_equality x)
  have x1 : δ + b ≤ PolynomialMatrix_4.E 1 (δ + b) := PolynomialMatrix_4.le_expansion 1 (δ + b)
  have deformed_anticommutator : b₀ + 1 ≤ PolynomialMatrix_4.E 1 (δ + b) := evr_100.trans (PolynomialMatrix_4.bound_mono_right 1 (Nat.le_add_left b δ))
  have exi_122 : 65536 ≤ b := hb
  generalize hx₀ : PolynomialMatrix_4.E 1 (δ + b) = x₀ at x1 deformed_anticommutator
  have u := PolynomialMatrix_4.U.arithmetic_family_polynomial_lifting.exists_exponential_counting_parameters (n := C.r 3) hb' hn' f1 f2 (show b ≤ x₀ by omega)
  have sY : ∀ W, SiegelGeometry.F.domain_pair_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family (C.θ 3)) D.is_subalgebra_orbit_image V W → W ⊆ D.X := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun W (h : SiegelGeometry.F.domain_pair_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family (C.θ 3)) D.is_subalgebra_orbit_image V W) => PolynomialMatrix_4.U.arithmetic_family_polynomial_lifting.con_100 fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f d → 1 ≤ d →
      (∀ W, SiegelGeometry.F.domain_pair_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family (C.θ 3)) D.is_subalgebra_orbit_image V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin (C.r 3)) ℂ), Fs.card ≤ f d ∧ (∀ F ∈ Fs, AnalyticFieldExtensions_2.power_series_evaluation_condition ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f d)
        univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | SiegelGeometry.F.domain_pair_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family (C.θ 3)) D.is_subalgebra_orbit_image V W}, p < r → ∃ F ∈ Fs, F ∈ r :=
    fun {d p} G a1 a2 a3 le_one_sub_inv_mul =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, le_one_sub_inv_mul W h l⟩⟩
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := AnalyticFieldExtensions_2.extension_property_of_polynomial_property (AnalyticFieldExtensions_2.polynomial_condition_of_valuation_bounds AnalyticFieldExtensions_2.number_field_valuation_condition_holds_1 AnalyticFieldExtensions_2.number_field_valuation_condition_proved_1) (C.r 3) x₀ ⊤ f
    (q '' {W | SiegelGeometry.F.domain_pair_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family (C.θ 3)) D.is_subalgebra_orbit_image V W}) (by omega) (by omega) f1 f2 (Set.forall_mem_image.2 bracket_quadratic_form_le)
    fun d p hd hp hR => by
      by_cases ex : ∃ W, SiegelGeometry.F.domain_pair_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family (C.θ 3)) D.is_subalgebra_orbit_image V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, tez_100, twm_100⟩ := ex
      obtain ⟨τ, hτ⟩ := tez_100.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := PolynomialMatrix_4.U.arithmetic_family_polynomial_lifting.prime_ideal_extension_step fx hM hE (show b₀ + 1 ≤ d by omega) e hp hR hτ (sY _ tez_100 hτ) twm_100.le
        (eva_104 _ tez_100)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (definable_formula_exists_arrays W h) (eva_104 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, -⟩, ⟨σ, s1, s2⟩, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_integral_regular_representation d V' v1 (theta_bound_of_bounded_series v3)
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k mul_106).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (mul_106.totalDegree_le.trans shifted_commutator_sandwich_eq_zero)) (by omega) fun W h l => (eva_104 W h Θ k mul_106).2 ?_
        have c1 : W ⊆ V' := PolynomialMatrix_4.U.arithmetic_family_polynomial_lifting.exists_finite_submodule_presentation v1.1 h.1.1 fun Q k a b => (eva_104 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine mul_vec_eq_zero_of_det_ne_zero W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (PolynomialMatrix_4.U.arithmetic_family_polynomial_lifting.valuation_subring_le_of_center_le (definable_formula_exists_arrays W h) (eva_104 W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, mul_106⟩, -⟩ := g1 P a
        exact (v2 P k mul_106).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (mul_106.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (eva_104 W h P k mul_106).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family (C.θ 3)) W → SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family (C.θ 3)) W' →
      PolynomialMatrix_4.U.arithmetic_family_polynomial_lifting.BaseChangeCompatibility (C.θ 3) e r W → PolynomialMatrix_4.U.arithmetic_family_polynomial_lifting.BaseChangeCompatibility (C.θ 3) e r W' → W = W' := fun a b c d =>
    (PolynomialMatrix_4.U.arithmetic_family_polynomial_lifting.exists_finite_submodule_presentation b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (PolynomialMatrix_4.U.arithmetic_family_polynomial_lifting.exists_finite_submodule_presentation a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | SiegelGeometry.F.domain_pair_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family (C.θ 3)) D.is_subalgebra_orbit_image V W} := fun W h W' h' z =>
    eq h.1 h'.1 (eva_104 W h) (z ▸ eva_104 W' h')
  have mem_subfield_of_algebraic_sequence : x₀ ≤ (fun e => PolynomialMatrix_4.E 1 (f e))^[b + 2] x₀ :=
    Function.monotone_iterate_of_id_le (f := fun e => PolynomialMatrix_4.E 1 (f e))
    (fun e => (f2 e).trans (PolynomialMatrix_4.le_expansion 1 _)) (Nat.zero_le (b + 2)) x₀
  have triple_sub_one_mul_eq_zero : (fun e => PolynomialMatrix_4.E 1 (f e))^[b + 2] x₀ ≤ f^[3 * b + 9] (δ + b) := by
    have h4 : x₀ ≤ f (δ + b) := by rw [← hx₀]; exact even_coordinate_form _
    refine ((iterate_growth_le_double_iterate f1 even_coordinate_form (b + 2) x₀).trans ((f1.iterate _) h4)).trans ?_
    rw [← Function.iterate_succ_apply f]
    exact Function.monotone_iterate_of_id_le f2 (by omega) (δ + b)
  generalize h_mem_2487 : (fun e => PolynomialMatrix_4.E 1 (f e))^[b + 2] x₀ = ω at u mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero
  refine ⟨t1.of_finite_image inj, ?_, fun W h => ?_⟩
  · have := (inj.ncard_image.ge.trans t2).trans (u.trans triple_sub_one_mul_eq_zero)
    exact_mod_cast this
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := PolynomialMatrix_4.U.arithmetic_family_polynomial_lifting.prime_ideal_extension_step fx hM hE (show b₀ + 1 ≤ ω by omega) e (bracket_quadratic_form_le W h) (AnalyticFieldExtensions_2.R.ideal_degree_condition_mono
    ((Nat.le_self_pow (by positivity) _).trans u) (matrix_submodule_bound_combined _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (eva_104 W h)
  · exact absurd (a3 _ W (sY W h) (definable_formula_exists_arrays W h) (eva_104 W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (eva_104 W h) v2
    intro c
    obtain ⟨e', P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := v3 c
    exact ⟨e', P, p1.trans (by exact_mod_cast triple_sub_one_mul_eq_zero), p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩

theorem matrix_domain_of_theta (al : finite_scale_index.alg_of_size_of_invariant_siegel_quot) (lv : finite_scale_index.F.CanonicalHeights_1) (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) :
    SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family (C.θ 3)) D.X := by
  obtain ⟨B, -⟩ := C.base 3 (by norm_num) (by norm_num)
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses ⊤ D.y₀) = D.X := by
    refine Set.Subset.antisymm ?_ fun x h => finite_scale_index.local_approximation_bound.subset_group_saturation _ _ ⟨h, finite_scale_index.L.mem_derivation_residue_set_top⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    exact finite_scale_index.local_approximation_bound.aeval_mem_valuation_subring_2 (((lv D 3).1 γ).1 a).1 b.1
  have h := (al D 3 _ _ _ (by norm_num) (by norm_num) B ⊤ D.y₀
    (finite_scale_index.L.lie_compatible_of_small_range ⟨x0, fun _ _ _ _ => trivial, finite_scale_index.L.mem_derivation_residue_set_top⟩)).1
  rwa [e] at h

theorem polynomial_lifting_of_canonical_heights (al : finite_scale_index.alg_of_size_of_invariant_siegel_quot) (lv : finite_scale_index.F.CanonicalHeights_1) : arithmetic_family_polynomial_lifting := polynomial_lifting_of_matrix_domain (matrix_domain_of_theta al lv)

end PolynomialMethods.U.Pol_101
