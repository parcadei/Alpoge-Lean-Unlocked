import P.ArithmeticCompatibility_M34877
import P.StageBoundMono_M44305
import P.BoundedPolynomialProjection_M73714
import P.EvalWeightedHomogeneousScale_M64325
import P.ExistsFixedTripotentOfIdempotent_M64916
import P.ExistsNearbyValueWithBoundedFinset_M50068

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.DominatesAckermann
open Matrix finite_scale_index ArithmeticMatrix Set MvPolynomial
open is_admissible_matrix.subfield_descent (combine_coordinate_families mem_of_closed_of_elimination homogeneous_elimination_refl closed_of_separating_functions exists_vanishing_ne_zero)
open PolynomialMethods.B.PolynomialDifferentiation_1 (exists_simple_lie_algebra_realization symplectic_similitude_product_transport)
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart Le valuation_comparison_of_relations)
open differentiable_function_integral_estimate.A (local_mean_square_mono bounded_family_inter global_bound_of_projective_image transfer_of_algebraic_independent_images)
open SiegelGeometry.F (exists_valuation_comparison_family)

section
variable {P κ : Type} {X Y : Set P} {θ : P → κ → ℂ} {b : ℕ}
theorem closed_and_bounded_of_bounded_family (h : is_relative_polynomial_zero_locus X θ univ b Y) : SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family θ) Y := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨(fun P τ => eval (θ τ) P) '' 𝒢, image_subset_iff.2 fun P m => let ⟨⟨k, _, u⟩, v⟩ := a P m; ⟨k, P, u, v, rfl⟩,
    Set.ext fun σ => and_congr_right fun _ => by rw [forall_mem_image]⟩
theorem exists_polynomial_family_bound (no : SiegelGeometry.F.NoetherianHeightHypotheses X (exists_valuation_comparison_family θ)) (h : SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family θ) Y) : ∃ b, is_relative_polynomial_zero_locus X θ univ b Y := by
  obtain ⟨Z, ⟨⟨b, c⟩, l⟩, m⟩ := no.wf {Z | (∃ b, is_relative_polynomial_zero_locus X θ univ b Z) ∧ Y ⊆ Z} ⟨X, ⟨0, ∅, by simp, by simp⟩, combine_coordinate_families h⟩
    fun Z z => z.1.elim fun _ => closed_and_bounded_of_bounded_family
  refine ⟨b, (l.antisymm fun σ u => by_contra fun n => ?_) ▸ c⟩
  obtain ⟨_, ⟨e, Q, p, q, rfl⟩, w, v⟩ := exists_vanishing_ne_zero h (combine_coordinate_families (closed_and_bounded_of_bounded_family c) u) n
  have k : is_relative_polynomial_zero_locus X θ univ (max b e) {τ ∈ X | ∀ P ∈ ({Q} : Set _), eval (θ τ) P = 0} :=
    ⟨{Q}, by rintro _ rfl; exact ⟨⟨e, le_max_right b e, p⟩, q⟩, rfl⟩
  exact v ((m ⟨⟨_, bounded_family_inter (local_mean_square_mono c (le_max_left b e)) k⟩, fun x y => ⟨l y, combine_coordinate_families h y, by rintro _ rfl; exact w x y⟩⟩
    inter_subset_left u).2.2 Q rfl)
end

variable {n δ : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ μ' : complex_coordinate_condition n ℂ} {Γ : Subgroup (matrix_transformation_group n)} {V : Set (complex_coordinate_condition n ℂ)}
theorem equiv_iff_exists_matrix : Eqv D.box_parametrization_bot Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ :=
  ⟨fun ⟨γ, u, s, v, e⟩ => ⟨γ, u, by
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (forall_mem_image.2 fun x v => by
      rw [show x = 0 from v]; exact funext fun _ => Rat.cast_zero) v, finite_scale_index.L.ad_zero_2, add_zero, mul_one] at e⟩,
    fun ⟨_, u, e⟩ => e ▸ ArithmeticMatrix.RationalBoxApproximation.map_sub_sum_zsmul u μ⟩
theorem exists_filtration_index {F} (h : F ∈ ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ) : ∃ δ, F ∈ bounded_degree_functions_1 D μ₀ Γ δ :=
  let ⟨k, s, f, a, b⟩ := h
  ⟨k + ∑ χ ∈ s, ∑ i, ((χ i).num.natAbs + (χ i).den), k, Nat.le_add_right _ _, s, f, fun χ u => ⟨fun i => by
    have := (Finset.single_le_sum (f := fun i => (χ i).num.natAbs + (χ i).den) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun χ : complex_coordinate_condition n ℚ => ∑ i, ((χ i).num.natAbs + (χ i).den)) (fun _ _ => Nat.zero_le _) u)
    exact ⟨le_add_left (le_of_add_le_left this), le_add_left (le_of_add_le_right this)⟩, a χ u⟩, b⟩
theorem cut_out_in_weight_implies_filtered_bound (h : CutOutInWeight_1 D μ₀ Γ δ V) : SiegelGeometry.F.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ) V := h.imp fun _ u =>
  ⟨fun _ v => let ⟨k, _, s, f, a, b⟩ := u.1 v; ⟨k, s, f, fun χ u => (a χ u).2, b⟩, u.2⟩
theorem sum_vanishes_iff_on_uniqueness_sets : ArithmeticMatrix.exists_uniform_specialization_bounds D μ₀ ⊤ = ArithmeticMatrix.prime_quotient_substitution_relations D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => finite_scale_index.L.mem_rat_span_iff_forall_linear.2 fun _ => trivial
theorem lattice_span_locus_mono {P κ : Type} {X : Set P} {Θ : P → κ → ℂ} {σ : complex_coordinate_condition n ℂ → P} {W W'} (s : W ⊆ W') : exists_nsmul_mem_lattice_span X Θ σ W ⊆ exists_nsmul_mem_lattice_span X Θ σ W' :=
  fun _ ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩

theorem finite_type_of_theta_level (fx : PolynomialMatrix_4.ThetaLevelHypotheses) (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) : theta_family_composed_bound := by
  intro n D μ₀ p Γ P κ _ X Θ 𝒯 is_subalgebra_orbit_image σ b c c' a dyadic_quadratic_valuation_bound s0 mp map_polynomial_family_comp analytic_growth_bound_of_local_estimates _ le exi_145 up integral_coordinate_specialization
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
  refine fun V v => ⟨eventually_residue_span_bound V v ▸ iterated_directional_deriv _ (sc V v), fun δ k => ?_⟩
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := integral_coordinate_specialization _ _ (exi_145 _ _ k)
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
  have uniform_arithmetic_bounds : 65536 ≤ c' (c δ) + b := le_add_left map_polynomial_family_comp
  have h : Fintype.card κ ≤ c' (c δ) + b := le_add_left analytic_growth_bound_of_local_estimates
  have nb : (c' (c δ) + b + 2) ^ transfer_of_algebraic_independent_images (Fintype.card κ) ≤ PolynomialMethods.A 1 (c' (c δ) + b) := (valuation_comparison_of_relations uniform_arithmetic_bounds (Le.pow (Le.add (Le.measure_singleton_eq_zero le_rfl) Le.exists_exponential_counting_parameters)
    (Le.mul (Le.pow Le.exists_exponential_counting_parameters (Le.mul (Le.add (Le.measure_singleton_eq_zero h) Le.exists_exponential_counting_parameters) (Le.add (Le.measure_singleton_eq_zero h) Le.exists_exponential_counting_parameters))) (Le.pow (Le.add (Le.measure_singleton_eq_zero h) Le.exists_exponential_counting_parameters)
      Le.exists_exponential_counting_parameters)))).trans (exponential_bound_le_ackermann (by omega) (by omega))
  refine ⟨(f1.image _).subset i, (ncard_le_ncard i (f1.image _)).trans ((ncard_image_le f1).trans (f2.trans
    (((Nat.le_add_right _ b).trans (lt_ack_right 6 _).le).trans (le _)))), fun Y y => ?_⟩
  obtain ⟨W, u, rfl⟩ := i y
  exact ⟨_, up _ W (local_mean_square_mono (global_bound_of_projective_image fx dyadic_quadratic_valuation_bound u.1 (by omega) (differentiable_function_integral_estimate.A.theta_family_bound.mono (map_ring_bifiltration_exp_mul_exp W u) (by omega))) nb), ⟨y.1, subset_rfl⟩, fun _ v _ => v.2⟩
end ArithmeticAlgebra.DominatesAckermann
