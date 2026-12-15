import P.ConvexCoordinateChart_M24587
import P.SumVanishesIffOnUniquenessSets_M85025
import P.LocalCongruenceOfIntertwining_M27493
import P.ReindexSigmaOfAdmissible_M07028

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.Q
open Matrix finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation Set MvPolynomial ArithmeticAlgebra.DominatesAckermann
open is_admissible_matrix.subfield_descent (combine_coordinate_families mem_of_closed_of_elimination homogeneous_elimination_refl closed_of_separating_functions exists_vanishing_ne_zero)
open PolynomialMethods.B.PolynomialDifferentiation_1 (exists_simple_lie_algebra_realization symplectic_similitude_product_transport)
open PolynomialMethods (ContainsSpecialLinear_1 A GradedFractionGenerators bounded_automorphy_condition)
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family)
open PolynomialMatrix_4 (E)
theorem le_expanded_bound_of_level_le (k R : ℕ) : R ≤ A k R := stage_bound_mono_1 (m := 0) k.zero_le R
attribute [local irreducible] PolynomialMatrix_4.E PolynomialMethods.A
section
variable {n R R' : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {Γ : Subgroup (matrix_transformation_group n)} {P κ : Type} [Fintype κ] {X Z : Set P} {Θ : P → κ → ℂ}
  {𝒯 : Finset (Finset κ)} {is_subalgebra_orbit_image : Set P → Prop} {σ : complex_coordinate_condition n ℂ → P}
theorem theta_separation_of_orbit_image (fx : PolynomialMatrix_4.ThetaLevelHypotheses) (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) (p : μ₀ ∈ ArithmeticMatrix.homogeneous_system_of_integral_extension D) (a : ArithmeticMatrix.is_arithmetic_subgroup D μ₀ Γ) (dyadic_quadratic_valuation_bound : SiegelGeometry.F.ProjectiveImageCriterion X Θ 𝒯) (s0 : SiegelGeometry.F.zilber_pink_height_bound_2 X (exists_valuation_comparison_family Θ) is_subalgebra_orbit_image)
    (mp : ThetaOrbitSeparation D μ₀ Γ X Θ is_subalgebra_orbit_image σ) {c} (exi_145 : polynomial_ideal_point_set_condition D μ₀ Γ X Θ σ c) (up : bounded_lattice_pairs_of_mem D μ₀ Γ X Θ σ c) :
    ∀ V, SiegelGeometry.F.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D.box_parametrization_bot μ₀ Γ) V → SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family Θ) (exists_nsmul_mem_lattice_span X Θ σ V) ∧
      exists_simple_lie_algebra_realization (ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀) σ (exists_nsmul_mem_lattice_span X Θ σ V) = V ∧ ∀ W, ideal_rank_relation D.box_parametrization_bot μ₀ Γ V W →
        ∃ W', SiegelGeometry.F.domain_pair_condition X (exists_valuation_comparison_family Θ) is_subalgebra_orbit_image (exists_nsmul_mem_lattice_span X Θ σ V) W' ∧ exists_simple_lie_algebra_realization (ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀) σ W' = W := by
  have no := (fx.siegel_finiteness _ _ _ _ _ dyadic_quadratic_valuation_bound).1
  have hl := fun W h => (((zero_free_polydisc_iff_ring_bifiltration _ D.box_parametrization_bot μ₀ p Γ a).1 W).1 h).2
  have key : ∀ W ⊆ ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀, is_admissible_matrix.exists_bounded_galois_extension (Eqv D.box_parametrization_bot Γ) W ⊆ W → exists_simple_lie_algebra_realization (ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀) σ (exists_nsmul_mem_lattice_span X Θ σ W) = W := fun W s h =>
    Subset.antisymm (fun x ⟨u, _, y, v, q⟩ => h ⟨y, v, equiv_iff_exists_matrix.2 ((mp.sep y (s v) x u).1 q)⟩)
      fun x u => ⟨s u, mp.mem (s u), x, u, homogeneous_elimination_refl _⟩
  have eventually_residue_span_bound := fun W h => key W (combine_coordinate_families h) (hl W h).le
  have total_degree_X_and_coeff_le_one : CutOutInWeight_1 D.box_parametrization_bot μ₀ Γ 0 (ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀) := ⟨∅, empty_subset _, by simp⟩
  have sp : ∀ S, ArithmeticMatrix.dyadic_derivation_condition D.box_parametrization_bot μ₀ Γ S → S ⊆ ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀ ∧ exists_simple_lie_algebra_realization (ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀) σ (exists_nsmul_mem_lattice_span X Θ σ S) = S := by
    rintro _ ⟨U, -, -, -, rfl⟩
    have s : is_admissible_matrix.exists_bounded_galois_extension (Eqv D.box_parametrization_bot Γ) (ArithmeticMatrix.exists_uniform_specialization_bounds D.box_parametrization_bot μ₀ U) ⊆ ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀ := fun x ⟨y, v, q⟩ => (hl _ (cut_out_in_weight_implies_filtered_bound total_degree_X_and_coeff_le_one)).le ⟨y, v.1, q⟩
    refine ⟨s, key _ s fun x ⟨y, ⟨z, v, q⟩, q'⟩ => ⟨z, v, ?_⟩⟩
    obtain ⟨γ, u, rfl⟩ := equiv_iff_exists_matrix.1 q
    obtain ⟨γ', u', rfl⟩ := equiv_iff_exists_matrix.1 q'
    exact equiv_iff_exists_matrix.2 ⟨γ' * γ, mul_mem u' u, (ArithmeticMatrix.RationalBoxApproximation.action_mul _ _ _).symm⟩
  have sc : ∀ Y, SiegelGeometry.F.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D.box_parametrization_bot μ₀ Γ) Y → SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family Θ) (exists_nsmul_mem_lattice_span X Θ σ Y) := fun Y y =>
    closed_of_separating_functions (fun _ h => h.1) fun q u n => by
      by_cases s : q ∈ exists_nsmul_mem_lattice_span X Θ σ (ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀)
      · obtain ⟨-, x, v, w⟩ := s
        obtain ⟨F, f, f1, f2⟩ := exists_vanishing_ne_zero y v fun h => n ⟨u, x, h, w⟩
        obtain ⟨δ, f'⟩ := exists_filtration_index f
        have k : CutOutInWeight_1 D.box_parametrization_bot μ₀ Γ δ _ := ⟨{F}, singleton_subset_iff.2 f', rfl⟩
        have c := closed_and_bounded_of_bounded_family (exi_145 _ _ k)
        have o : Y ⊆ {p ∈ ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀ | ∀ f ∈ ({F} : Set _), f p = 0} := fun z i => ⟨combine_coordinate_families y i, by rintro _ rfl; exact f1 z i⟩
        exact (exists_vanishing_ne_zero c u fun h => f2 (((eventually_residue_span_bound _ (cut_out_in_weight_implies_filtered_bound k)).le ⟨v, (mem_of_closed_of_elimination c (mp.mem v) u w).1 h⟩).2 F rfl)).imp fun G g =>
          ⟨g.1, fun t h => g.2.1 t (lattice_span_locus_mono o h), g.2.2⟩
      · exact (exists_vanishing_ne_zero (closed_and_bounded_of_bounded_family (exi_145 _ _ total_degree_X_and_coeff_le_one)) u s).imp fun G g => ⟨g.1, fun t h => g.2.1 t (lattice_span_locus_mono (combine_coordinate_families y) h), g.2.2⟩
  have iterated_directional_deriv : ∀ Z, SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family Θ) Z → ∃ δ, CutOutInWeight_1 D.box_parametrization_bot μ₀ Γ δ (exists_simple_lie_algebra_realization (ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀) σ Z) := fun Z z =>
    (exists_polynomial_family_bound no z).elim fun _ k => ⟨_, up _ _ k⟩
  intro V v
  have i := symplectic_similitude_product_transport (X := ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀) (τ := σ) (SubspaceDivisorData := SiegelGeometry.F.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D.box_parametrization_bot μ₀ Γ))
    (GermExpressionBound := ArithmeticMatrix.dyadic_derivation_condition D.box_parametrization_bot μ₀ Γ) (h_arg_5772 := SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family Θ)) (h_arg_151 := is_subalgebra_orbit_image) (S := exists_nsmul_mem_lattice_span X Θ σ (ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀))
    (fun Z z => (iterated_directional_deriv Z z).elim fun _ => cut_out_in_weight_implies_filtered_bound) (fun Y y => ⟨_, sc Y y, lattice_span_locus_mono (combine_coordinate_families y), eventually_residue_span_bound Y y⟩)
    (fun Z Z' z z' s h q u => let ⟨t, x, v, w⟩ := s u
      (mem_of_closed_of_elimination z' (mp.mem v) t w).2 (h ⟨v, (mem_of_closed_of_elimination z (mp.mem v) t w).1 u⟩).2) no.empty no.union
    (fun Y => ⟨fun y => ⟨_, mp.exists_nonzero_specialization_factor.1 Y y, lattice_span_locus_mono (sp Y y).1, (sp Y y).2.symm⟩, fun ⟨T, t1, t2, e⟩ => by
      obtain ⟨S, s, rfl⟩ := mp.exists_nonzero_specialization_factor.2 T t2 t1
      rwa [e, (sp S s).2]⟩)
    (mp.exists_nonzero_specialization_factor.1 _ ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, sum_vanishes_iff_on_uniqueness_sets.ge (mem_connectedComponentIn p)⟩, by rw [sum_vanishes_iff_on_uniqueness_sets, hl _ (cut_out_in_weight_implies_filtered_bound total_degree_X_and_coeff_le_one)]⟩)
    (fun T t => (s0.1 T t).1) s0.2 (fx.symplectic_shift _ _ _ no).2.2.2.1 (sc V v) (lattice_span_locus_mono (combine_coordinate_families v))
  rw [eventually_residue_span_bound V v] at i
  exact ⟨sc V v, eventually_residue_span_bound V v, fun W w => i w⟩
theorem automorphy_bound_mono {S : (κ → ℂ) → Prop} (h : bounded_automorphy_condition R S) (l : R ≤ R') : bounded_automorphy_condition R' S := fun w x w' x' e => h w x w' x' fun P Q u v =>
  e P Q ⟨u.1.trans l, fun m => dependent_mono_1 (u.2 m) l⟩ ⟨v.1.trans l, fun m => dependent_mono_1 (v.2 m) l⟩
omit [Fintype κ] in
theorem PolynomialExpressionBound.up {f : MvPolynomial κ ℤ} (h : PolynomialExpressionBound R f) (l : R ≤ R') : PolynomialExpressionBound R' f := ⟨h.1.trans l, fun m => (h.2 m).trans (Int.ofNat_le.2 l)⟩
theorem NaturalScalarFamilyCondition.up {η : ℂ} (h : NaturalScalarFamilyCondition R η) (l : R ≤ R') : NaturalScalarFamilyCondition R' η := h.imp fun _ u => ⟨u.1, u.2.1.up l, u.2.2⟩
omit [Fintype κ] in
theorem valuation_polynomial_transfer {x y z : κ → ℂ} (h : HomogeneousEliminationData x y) (h' : HomogeneousEliminationData y z) : HomogeneousEliminationData x z := by
  obtain ⟨s, s0, rfl⟩ := h
  obtain ⟨t, t0, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero t0 s0, smul_smul _ _ _⟩
omit [Fintype κ] in
theorem mem_of_vanishing_relations (z : SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family Θ) Z) {p x} (m : p ∈ X) (e : HomogeneousEliminationData (Θ p) x)
    (h : ∀ f : MvPolynomial κ ℂ, (∀ y, (∃ q ∈ Z, HomogeneousEliminationData (Θ q) y) → eval y f = 0) → eval x f = 0) : p ∈ Z := by_contra fun u => by
  obtain ⟨_, ⟨k, f, hk, -, rfl⟩, f1, f2⟩ := exists_vanishing_ne_zero z m u
  exact f2 ((differentiable_function_integral_estimate.P.homogeneous_eval_zero_iff hk e).1 (h f fun y ⟨q, v, w⟩ => (differentiable_function_integral_estimate.P.homogeneous_eval_zero_iff hk w).2 (f1 q v)))
theorem differential_elimination_bound (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : exists_nonvanishing_differentiable_multiplier) (b : ContainsSpecialLinear_1 R) (k : Fintype.card κ ≤ R) (m : MapsTo σ (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) X) (z : SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family Θ) Z) (d : ConvexCoordinateChart Θ R Z)
    (l : A 20 R ≤ R') : has_bounded_height_1 D μ₀ (fun μ => Θ (σ μ)) R' (exists_simple_lie_algebra_realization (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) σ Z) := by
  obtain ⟨η, a, 𝓔, e1, e2⟩ := (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero κ R b k).2 _ d
  refine ⟨η, a.up l, 𝓔, fun f u => (e1 f u).up l, Set.ext fun μ => and_congr_right fun u => ⟨?_, fun h => ?_⟩⟩
  · rintro h f v x ⟨_, rfl, w⟩
    exact (e2 x).2 (fun f t => t x ⟨_, h, w⟩) f v
  · exact mem_of_vanishing_relations z (m u) (homogeneous_elimination_refl _) ((e2 _).1 fun f v => h f v _ ⟨μ, rfl, homogeneous_elimination_refl _⟩)
theorem split_frame_polynomial_bound (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : exists_nonvanishing_differentiable_multiplier) (b : ContainsSpecialLinear_1 R) (k : Fintype.card κ ≤ R) (d : ConvexCoordinateChart Θ R (exists_nsmul_mem_lattice_span X Θ σ (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀))) {V}
    (v : has_bounded_height_1 D μ₀ (fun μ => Θ (σ μ)) R' V) (l : R' ≤ R) : ConvexCoordinateChart Θ (A 9 R) (exists_nsmul_mem_lattice_span X Θ σ V) := by
  obtain ⟨η, a, 𝓔, e1, rfl⟩ := v
  rintro w x w' x' e ⟨p, ⟨m, μ, u, q⟩, t⟩
  obtain ⟨p', ⟨m', ν, u', q'⟩, t'⟩ := automorphy_bound_mono d (le_expanded_bound_of_level_le 9 R) w x w' x' e ⟨p, ⟨m, μ, u.1, q⟩, t⟩
  have := (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero κ R b k).1 η 𝓔 (a.up l) (fun f u => (e1 f u).up l) w x w' x' e fun f i s s0 =>
    u.2 f i _ ⟨μ, rfl, valuation_polynomial_transfer (valuation_polynomial_transfer q t) ⟨s, s0, rfl⟩⟩
  refine ⟨p', ⟨m', ν, ⟨u', ?_⟩, q'⟩, t'⟩
  rintro f i _ ⟨_, rfl, s, s0, rfl⟩
  obtain ⟨s', s1, rfl⟩ := valuation_polynomial_transfer q' t'
  have := this f i (s * s'⁻¹) (mul_ne_zero s0 (inv_ne_zero s1))
  rwa [mul_smul, inv_smul_smul₀ s1] at this
theorem alg_hom_eq_of_separable_pow (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : exists_nonvanishing_differentiable_multiplier) (b : ContainsSpecialLinear_1 R) (k : Fintype.card κ + 1 ≤ R) (m : MapsTo σ (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) X) (dyadic_quadratic_valuation_bound : SiegelGeometry.F.ProjectiveImageCriterion X Θ 𝒯)
    (z : SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family Θ) (exists_nsmul_mem_lattice_span X Θ σ (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀))) (d : ConvexCoordinateChart Θ R (exists_nsmul_mem_lattice_span X Θ σ (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀))) (l : A 20 R ≤ R') :
    ∃ ζ, NaturalScalarFamilyCondition R' ζ ∧ ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, PolynomialExpressionBound R' P) ∧ con_100 (fun μ => Θ (σ μ)) (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) =
      {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0} := by
  classical
  obtain ⟨η, a, 𝓔, e1, e2⟩ := (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero κ R b (by omega)).2 _ d
  have ev : ∀ (x : κ → ℂ) i (T : Finset κ), aeval (fun o : Option κ => o.elim η x)
      (MvPolynomial.X (some i) * ∏ j ∈ T, MvPolynomial.X (some j) : MvPolynomial (Option κ) ℤ) = x i * ∏ j ∈ T, x j := fun x i T => by simp
  refine ⟨η, a.up l, 𝓔, {f | ∃ i, ∃ T ∈ 𝒯, f = MvPolynomial.X (some i) * ∏ j ∈ T, MvPolynomial.X (some j)}, ?_, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro f (u | ⟨i, T, -, rfl⟩)
    · exact (e1 f u).up l
    refine PolynomialExpressionBound.up (R := Fintype.card κ + 1) ⟨(totalDegree_mul _ _).trans ?_, fun m => ?_⟩ (k.trans ((le_expanded_bound_of_level_le 20 R).trans l))
    · have := totalDegree_finset_prod (R := ℤ) T fun j => MvPolynomial.X (some j)
      simp only [totalDegree_X, Finset.sum_const, smul_eq_mul, mul_one] at this ⊢
      have := T.card_le_univ
      omega
    · simp only [MvPolynomial.X]
      rw [← monomial_sum_one, monomial_mul, coeff_monomial]
      split_ifs <;> simp <;> positivity
  · rintro ⟨μ, u, s, s0, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (dyadic_quadratic_valuation_bound.ne _ (m u))
    obtain ⟨T, t1, t2⟩ := dyadic_quadratic_valuation_bound.exists_bounded_eliminant_of_invariant_family _ (m u)
    refine ⟨(e2 _).2 fun f t => t _ ⟨_, ⟨m u, μ, u, homogeneous_elimination_refl _⟩, s, s0, rfl⟩, _, ⟨i, T, t1, rfl⟩, ?_⟩
    rw [ev]
    exact mul_ne_zero (mul_ne_zero s0 hi) (Finset.prod_ne_zero_iff.2 fun j v => mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 j v))
  · rintro ⟨h, _, ⟨i, T, t, rfl⟩, u⟩
    rw [ev, mul_ne_zero_iff] at u
    obtain ⟨p, v, w⟩ := dyadic_quadratic_valuation_bound.image x (Function.ne_iff.2 ⟨i, u.1⟩) ⟨T, t, u.2⟩ fun k f hk o =>
      (e2 x).1 h f fun y ⟨q, v, w⟩ => (differentiable_function_integral_estimate.P.homogeneous_eval_zero_iff hk w).2 (o q v.1)
    obtain ⟨-, μ, m', q⟩ := mem_of_vanishing_relations z v w ((e2 x).1 h)
    exact ⟨μ, m', valuation_polynomial_transfer q w⟩
end
theorem iterate_growth_of_polynomial_relation {F : ℕ → ℕ} (g : GradedFractionGenerators F) (hF : ∀ R, ContainsSpecialLinear_1 R → F R ≤ ack 23 R) {s Q : ℕ} (h : Q ≤ F^[12] (s + 65536)) (δ : ℕ) :
    F^[9] (δ + Q) ≤ exists_integral_lift_of_integer (δ + s) := by
  have t : δ + s + 65536 + (9 + 13) ≤ ack 26 (δ + s) := by
    refine le_trans ?_ (CoordinateSubmodule.ack_lower_bounds 3 (δ + s) 23)
    have := Nat.lt_two_pow_self (n := δ + s)
    rw [ack_three, add_assoc (δ + s) 23 3, pow_add]
    omega
  refine le_trans ?_ (((CoordinateSubmodule.fin g hF (Nat.le_add_left _ (δ + s)) (9 + 13)).trans (ack_le_ack (by norm_num) t)).trans (ack_succ_succ 25 _).ge)
  rw [Function.iterate_add_apply]
  exact g.mono.iterate 9 (CoordinateSubmodule.L.ad g (x := δ + s + 65536) (i := 0) (j := 12) (show δ ≤ δ + s + 65536 by omega)
    (h.trans (g.mono.iterate 12 (by omega))))

def polynomial_growth_bound_14 (F : ℕ → ℕ) : Prop := valuation_derivation_principle fun _ D μ₀ => ∀ R N, ContainsSpecialLinear_1 R → projective_point_field_condition D R → 0 < N → N ≤ R → ∃ (g r : ℕ) (B : PeriodDomainRepresentation g) (𝔲 : is_admissible_matrix.Sub r)
  (e : TaggedMatrixPreservation D μ₀ r B 𝔲), matrix_transform_bound e (F R) ∧ ∀ M Λ, differentiable_function_integral_estimate.Ari_100 9 g M → (F R).factorial ∣ M → e.matrix_subgroup_level_condition M Λ → ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
theorem theta_level_of_graded_fraction_generators (fx : PolynomialMatrix_4.ThetaLevelHypotheses) (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) (l1 : analytic_regularity_hypothesis_3) (h_loc_9589 : local_conjugate_weight_compatibility) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : exists_nonvanishing_differentiable_multiplier) (opt : coordinate_field_polynomial_solution_condition) (lm : transformation_condition_1) (map_linear_vector_field : analytic_continuity_condition_3) {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (transfer_invariant_valuation_predicate : GradedFractionGenerators F)
    (hF : ∀ R, ContainsSpecialLinear_1 R → F R ≤ ack 23 R) (nm : PolynomialMethods.ExplicitInequalities_1 F S) (emb : polynomial_growth_bound_14 F) (grp : exists_level_subgroup_with_monomial_index F) (polynomial_bound_of_canonical_heights : number_field_bound_2 F S) (hx : commutator_eq_pairing_smul F S) (rat : theta_valuation_condition F S)
    (submodule_condition_of_graded_generators : lie_closed_subspace_expression_bound F) : number_field_zeta_condition := fun n D μ₀ N s h₀ h₁ is_compatible_lie_extension analytic_germ_over => by
  have lt := lt_growth_function transfer_invariant_valuation_predicate
  obtain ⟨g, r, B, 𝔲, e, s1, norm_kronecker_eq_mul⟩ := emb n D μ₀ h₀ (s + 65536) N (Nat.le_add_left _ _) (CoordinateSubmodule.analytic_bound_of_arithmetic_data h₁ (Nat.le_add_right _ _)) is_compatible_lie_extension (by omega)
  have tendsto_inv_pow_at_top_zero := (lt (s + 65536)).le
  generalize hR : F (s + 65536) = R at s1 tendsto_inv_pow_at_top_zero norm_kronecker_eq_mul
  obtain ⟨M, hM⟩ : ∃ M, M = N * (E 9 (g + 65536) + F R).factorial := ⟨_, rfl⟩
  have m0 : 0 < M := (Nat.mul_pos is_compatible_lie_extension (Nat.factorial_pos _)).trans_eq hM.symm
  have lv : ∀ k ≤ 9, differentiable_function_integral_estimate.Ari_100 k g M := fun k l => ⟨m0,
    ((Nat.factorial_dvd_factorial ((PolynomialMatrix_4.exp_bound_mono l _).trans (Nat.le_add_right _ _))).mul_left N).trans hM.symm.dvd⟩
  have polynomial_continuity_2 := lv 9 le_rfl
  have ad_cube_apply_eq_ad_apply : 3 ∣ M := polynomial_continuity_2.dvd_of_eval_norm_le (by norm_num) (PolynomialMatrix_4.exists_alg_hom_of_relations 9 (by omega))
  have exists_monic_division_degree_bound : N * (F R).factorial ∣ M := (mul_dvd_mul_left N (Nat.factorial_dvd_factorial (Nat.le_add_left _ _))).trans hM.symm.dvd
  obtain ⟨Λ, gp, ist_101⟩ := grp n D μ₀ h₀ g r B 𝔲 e R s1 M m0 ((dvd_mul_left _ N).trans exists_monic_division_degree_bound)
  have leibniz_defect_le_1 := PolynomialMatrix_4.le_expansion 95 M
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Fintype.card (is_admissible_matrix.is_admissible_complex_matrix g r M × Fin ((S.C B.D).r M)) + 1 + (E 95 M + R) := ⟨_, rfl⟩
  have generated_coordinate_element : Q ≤ F^[12] (s + 65536) := by
    have h_loc_20146 := s1.2.1
    have c0 : ∀ {y}, y ≤ s + 65536 → CoordinateSubmodule.L F (s + 65536) 0 y := id
    have c1 : ∀ {y}, y ≤ R → CoordinateSubmodule.L F (s + 65536) 1 y := fun h => h.trans hR.ge
    have scaled_different_family : CoordinateSubmodule.L F (s + 65536) 6 M := hM ▸ (c0 (by omega)).exists_bounded_conjugate_cocharacter transfer_invariant_valuation_predicate (CoordinateSubmodule.L.commutator_invariant_under_normalizer transfer_invariant_valuation_predicate (CoordinateSubmodule.L.ad transfer_invariant_valuation_predicate (i := 3)
      (special_linear_of_iterate transfer_invariant_valuation_predicate (Nat.le_add_left _ g) ((c1 (show g ≤ R by omega)).ad transfer_invariant_valuation_predicate (c0 (Nat.le_add_left _ _)))) ((c1 le_rfl).up transfer_invariant_valuation_predicate)))
    have a2 : CoordinateSubmodule.L F (s + 65536) 8 (E 95 M + R) := CoordinateSubmodule.L.ad transfer_invariant_valuation_predicate (i := 7) (special_linear_of_iterate transfer_invariant_valuation_predicate polynomial_continuity_2.indexed_integral_expression scaled_different_family) (c1 le_rfl)
    have ar := c1 (show r ≤ R by omega)
    have integral_projection_criterion := c1 (show g ≤ R by omega)
    have o := c0 (show 1 ≤ s + 65536 by omega)
    refine le_trans ?_ ((((((ar.exists_bounded_conjugate_cocharacter transfer_invariant_valuation_predicate ar).ad transfer_invariant_valuation_predicate o).exists_bounded_conjugate_cocharacter transfer_invariant_valuation_predicate (scaled_different_family.chart_linear_comp_eq_transition transfer_invariant_valuation_predicate (integral_projection_criterion.ad transfer_invariant_valuation_predicate integral_projection_criterion))).exists_bounded_conjugate_cocharacter transfer_invariant_valuation_predicate (a2.up transfer_invariant_valuation_predicate)).ad transfer_invariant_valuation_predicate o).ad transfer_invariant_valuation_predicate a2)
    rw [hQ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.succ_le_succ (Nat.mul_le_mul (CoordinateSubmodule.card_admissible_matrix_le _ _ _)
      (nm.nm _ M _ (height_growth_bounds_mono_1 s1.2.2.1.1 (Nat.le_add_left _ _)) ⟨m0, ad_cube_apply_eq_ad_apply, by omega⟩).r)) _
  have group_action_of_lie_data := fun δ {i} (l : i ≤ 9) => (iterate_le_iterate_of_le_1 transfer_invariant_valuation_predicate l (δ + Q)).trans (iterate_growth_of_polynomial_relation transfer_invariant_valuation_predicate hF generated_coordinate_element δ)
  have sq := fun y (l : Q ≤ y) => CoordinateSubmodule.matrix_transform_bound_mono_1 s1 (show R ≤ y by omega)
  replace hx := fun y (l : Q ≤ y) => hx g r M y B polynomial_continuity_2 ⟨by omega, (sq y l).2.1⟩ (sq y l).2.2.1
  have definable_vector_combination := fun y (l : Q ≤ y) => show ContainsSpecialLinear_1 y from (sq y l).2.2.1.1.1
  have L := lm g M (lv 7 (by norm_num)) r B _ _ _ ((S.C B.D).base M m0 ad_cube_apply_eq_ad_apply).1
  obtain ⟨subgroup_image_eq_orbit, mp, du⟩ := map_linear_vector_field n D μ₀ h₀ g r B 𝔲 e M _ _ Λ L gp
  obtain ⟨exi_145, up⟩ := du _ (polynomial_bound_of_canonical_heights n D μ₀ h₀ g r B 𝔲 e Q M Λ (sq Q le_rfl) polynomial_continuity_2 (by omega) gp)
  replace rat := rat n D μ₀ h₀ g r B 𝔲 e Q M Λ (sq Q le_rfl) polynomial_continuity_2 (by omega) gp
  obtain ⟨𝒯, dyadic_quadratic_valuation_bound⟩ := L.mod
  have sep := L.sep
  have alg := L.alg
  dsimp only at hx
  generalize exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M) = Θ at *
  have op := theta_separation_of_orbit_image fx zero_free_polydisc_iff_ring_bifiltration h₀ gp.1 dyadic_quadratic_valuation_bound subgroup_image_eq_orbit mp exi_145 up
  have no := (fx.siegel_finiteness _ _ _ _ _ dyadic_quadratic_valuation_bound).1
  have le : ∀ y i, y ≤ F^[i] y := fun y i => iterate_le_iterate_of_le_1 (m := 0) (n := i) transfer_invariant_valuation_predicate (Nat.zero_le _) y
  have a3 : ∀ y i, A 20 (F^[i] y) ≤ F^[3 + i] y := fun y i =>
    ((stage_bound_mono_1 (by norm_num) _).trans (iterate_mono_3 transfer_invariant_valuation_predicate 3 _)).trans (Function.iterate_add_apply F 3 i y).ge
  have hU : ∀ y ≥ Q, ∀ U : RootCorootAxioms n, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → U ≤ Submodule.span ℚ {x ∈ U | HeightAxioms y x} →
      SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family Θ) (exists_nsmul_mem_lattice_span (B.X r) Θ e.σ (exists_uniform_specialization_bounds D μ₀ U)) ∧ ConvexCoordinateChart Θ (F^[2] y) (exists_nsmul_mem_lattice_span (B.X r) Θ e.σ (exists_uniform_specialization_bounds D μ₀ U)) := fun y l U u v => by
    rcases (exists_uniform_specialization_bounds D μ₀ U).eq_empty_or_nonempty with z | ⟨μ, m⟩
    · rw [show exists_nsmul_mem_lattice_span (B.X r) Θ e.σ (exists_uniform_specialization_bounds D μ₀ U) = ∅ from eq_empty_of_forall_notMem fun _ ⟨_, _, t, _⟩ => z.le t]
      exact ⟨no.empty, fun _ _ _ _ _ ⟨_, t, _⟩ => t.elim⟩
    obtain ⟨ad, -, weighted_idempotent_presentation⟩ := (h_loc_9589 n D μ₀ h₀ g r B 𝔲 e).2.2.1 U u μ m
    have c := (alg _ _ (((l1 g r B).2 _ _).1 ad).1).1.1
    rw [show exists_nsmul_mem_lattice_span (B.X r) Θ e.σ (exists_uniform_specialization_bounds D μ₀ U) = mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (e.root_system_element U) (e.σ μ)) from Subset.antisymm
      (fun p ⟨a, ν, b, q⟩ => orbit_locus_mono (singleton_subset_iff.2 (weighted_idempotent_presentation.ge ⟨ν, b, rfl⟩)) ((sep _ (mp.mem b.1) _ a).1 q)) fun p a => by
        have elimination_ideal := combine_coordinate_families c a
        obtain ⟨γ, c1, δ, c2, p₀, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := a
        obtain ⟨ν, b, rfl⟩ := weighted_idempotent_presentation.le curve_point_vanishing_of_fiber_hypotheses
        exact ⟨elimination_ideal, ν, b, (sep _ (mp.mem b.1) _ elimination_ideal).2 ⟨γ, c1, δ, c2, _, rfl, integer_ring_criterion_of_saturation⟩⟩]
    exact ⟨c, (hx (F y) (l.trans (lt y).le)).1 _ _ ad (submodule_condition_of_graded_generators n D μ₀ h₀ g r B 𝔲 e y U (sq y l) u v ⟨μ, m⟩)⟩
  have hT := fun y (l : Q ≤ y) => hU y l ⊤ (fun _ _ _ _ => trivial) fun x _ => by
    rw [pi_eq_sum_univ' x]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, fun j => ?_⟩)
    rw [Pi.single_apply]
    split_ifs <;> simp <;> omega
  simp only [sum_vanishes_iff_on_uniqueness_sets] at hT
  have pair_eq_code_of_equality := fun {i} (l : i ≤ 9) => group_action_of_lie_data 0 l
  simp only [zero_add] at pair_eq_code_of_equality
  have f1 : F Q ≤ exists_integral_lift_of_integer s := pair_eq_code_of_equality (i := 1) (by norm_num)
  refine ⟨Λ, _, inferInstance, fun μ => Θ (e.σ μ), CoordinateSubmodule.exists_common_coordinate_indexing ist_101 ((transfer_invariant_valuation_predicate.mono (by omega)).trans f1), 
    norm_kronecker_eq_mul M Λ polynomial_continuity_2 ((Nat.factorial_dvd_factorial (lt R).le).trans ((dvd_mul_left _ N).trans exists_monic_division_degree_bound)) gp,
    ⟨le_trans (by omega) ((lt Q).le.trans f1), fun μ₁ m => ?_, ?_, fun μ m μ' m' h => ?_, fun V v => ?_,
      alg_hom_eq_of_separable_pow prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (definable_vector_combination _ (le Q 2)) (le_trans (by omega) (le Q 2)) mp.mem dyadic_quadratic_valuation_bound (hT Q le_rfl).1 (hT Q le_rfl).2 ((a3 Q 2).trans (pair_eq_code_of_equality (by norm_num)))⟩,
    fun ω U u v => ?_, fun Γ l a V b v c => ?_⟩
  · obtain ⟨k, shifted_commutator_sandwich_eq_zero, χ, f, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := rat μ₁ m
    exact ⟨k, shifted_commutator_sandwich_eq_zero.trans f1, χ, f, fun i => ⟨CoordinateSubmodule.ht (mul_106 i).1 f1, (mul_106 i).2⟩, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩
  · rintro ⟨μ, m, t, t0, z⟩
    exact dyadic_quadratic_valuation_bound.ne _ (mp.mem m) ((smul_eq_zero_iff_right t0).1 z.symm)
  · obtain ⟨_, rfl, q⟩ := h.ge ⟨μ', rfl, homogeneous_elimination_refl _⟩
    exact (mp.sep _ m _ m').1 q
  · obtain ⟨c1, c2, -⟩ := op V (opt n D μ₀ h₀ Λ Λ V le_rfl gp.1 gp.1 v).1
    refine ⟨{f | ∀ y, (∃ q ∈ exists_nsmul_mem_lattice_span (B.X r) Θ e.σ V, HomogeneousEliminationData (Θ q) y) → eval y f = 0}, c2.symm.trans (Set.ext fun μ => and_congr_right fun u =>
      ⟨?_, fun h => mem_of_vanishing_relations c1 (mp.mem u) (homogeneous_elimination_refl _) fun f t => h f t _ ⟨μ, rfl, homogeneous_elimination_refl _⟩⟩)⟩
    rintro h f t x ⟨_, rfl, w⟩
    exact t x ⟨_, h, w⟩
  · have q := (Nat.le_add_left Q ω).trans (le _ 2)
    obtain ⟨c1, c2⟩ := hU (ω + Q) (Nat.le_add_left _ _) U u (v.trans (Submodule.span_mono fun _ t => ⟨t.1, CoordinateSubmodule.ht t.2 (Nat.le_add_right _ _)⟩))
    convert differential_elimination_bound prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (definable_vector_combination _ q) (by omega) mp.mem c1 c2 ((a3 _ 2).trans (group_action_of_lie_data ω (by norm_num))) using 1
    refine Set.ext fun μ => ⟨?_, fun ⟨m, _, ν, t, w⟩ => let ⟨γ, i, z⟩ := (mp.sep _ t.1 _ m).1 w; ⟨γ, i, ν, t, z⟩⟩
    rintro ⟨γ, i, ν, t, rfl⟩
    have m := ArithmeticMatrix.RationalBoxApproximation.InvariantTensorStabilizer.pow_mul_mem_of_span_mul_le (γ := γ) (gp.1.1 γ i) t.1
    exact ⟨m, mp.mem m, ν, t, (mp.sep _ t.1 _ m).2 ⟨γ, i, rfl⟩⟩
  · obtain ⟨v', o⟩ := opt n D μ₀ h₀ Λ Γ V l gp.1 a v
    obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses⟩ := op V v'
    have q := fun i => (Nat.le_add_left Q b).trans (le _ i)
    have definable_formula_exists_arrays := q 2
    have definable_exists_finite_coefficient_data := q 4
    obtain ⟨d1, d2, d3⟩ := (hx _ (q 3)).2 _ c1 (automorphy_bound_mono (split_frame_polynomial_bound prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (definable_vector_combination _ definable_formula_exists_arrays) (by omega) (hT _ (Nat.le_add_left Q b)).2 c
      ((Nat.le_add_right b Q).trans (le _ 2))) ((transfer_invariant_valuation_predicate.le _).trans (map_le_succ_iterate transfer_invariant_valuation_predicate le_rfl)))
    have u4 : F (F^[3] (b + Q)) ≤ F^[4] (b + Q) := map_le_succ_iterate transfer_invariant_valuation_predicate le_rfl
    have i : {W | ideal_rank_relation D μ₀ Γ V W} ⊆ (fun 𝒮 => exists_simple_lie_algebra_realization (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) e.σ (Set.sUnion 𝒮)) ''
        𝒫 {W | SiegelGeometry.F.domain_pair_condition (B.X r) (exists_valuation_comparison_family Θ) (is_subalgebra_orbit_image M ⊥) (exists_nsmul_mem_lattice_span (B.X r) Θ e.σ V) W} := fun W w => by
      obtain ⟨𝒲, tez_100, rfl⟩ := o W w
      refine ⟨{W' | SiegelGeometry.F.domain_pair_condition (B.X r) (exists_valuation_comparison_family Θ) (is_subalgebra_orbit_image M ⊥) (exists_nsmul_mem_lattice_span (B.X r) Θ e.σ V) W' ∧ exists_simple_lie_algebra_realization (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) e.σ W' ∈ 𝒲}, fun _ t => t.1,
        Subset.antisymm (fun μ ⟨m, W', t, z⟩ => ⟨_, t.2, m, z⟩) fun μ ⟨W₀, t, z⟩ => ?_⟩
      obtain ⟨W', t1, rfl⟩ := curve_point_vanishing_of_fiber_hypotheses W₀ (tez_100 W₀ t)
      exact ⟨z.1, W', ⟨t1, t⟩, z.2⟩
    refine ⟨(d1.powerset.image _).subset i, (ncard_le_ncard i (d1.powerset.image _)).trans ((ncard_image_le d1.powerset).trans ?_), fun W w => ?_⟩
    · rw [ncard_powerset _ d1]
      exact le_trans (CoordinateSubmodule.L.chart_linear_comp_eq_transition transfer_invariant_valuation_predicate (x := b + Q) (i := 0) (j := 4) (show 2 ≤ b + Q by omega) (d2.trans u4)) (group_action_of_lie_data b (by norm_num))
    obtain ⟨𝒮, t, rfl⟩ := i w
    refine differential_elimination_bound prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (definable_vector_combination _ definable_exists_finite_coefficient_data) (by omega) mp.mem ?_ (fun w x w' x' z ⟨p, ⟨W', t1, t2⟩, matrix_submodule_bound_combined⟩ =>
      let ⟨p', integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := automorphy_bound_mono (d3 W' (t t1)) u4 w x w' x' z ⟨p, t2, matrix_submodule_bound_combined⟩; ⟨p', ⟨W', t1, integral_base_of_positive_level⟩, valuation_of_lie_reduction_1⟩) ((a3 _ 4).trans (group_action_of_lie_data b (by norm_num)))
    have f := d1.subset t
    clear w
    induction 𝒮, f using Set.Finite.induction_on with
    | empty => rw [sUnion_empty]; exact no.empty
    | insert _ _ ih => rw [sUnion_insert]; exact no.union _ _ (t (mem_insert _ _)).1.1 (ih fun _ u => t (mem_insert_of_mem _ u))
end ArithmeticAlgebra.Q
