import P.SharpConductorHypotheses_M17918
import P.AlgebraicIndependentOfAdjoinEqTop_M63234
import P.Count_M53318

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.C.polynomial_descent_property
open MvPolynomial NumberField Module IntermediateField SmoothHypersurfaces_1 ProjectiveVarieties_1.BirationalCase_1 ProjectiveVarieties_1.B ProjectiveVarieties_1.B.DifferentiableFieldMaps
variable {N n d c : ℕ} {K : Type} [Field K] [NumberField K]

def Q (P : Ideal (MvPolynomial (Fin (n + 1)) (AlgebraicClosure K))) (I : Ideal (is_polynomial_map N K)) : Prop :=
  ∃ (R : Type) (_ : Field R) (_ : Algebra (AlgebraicClosure K) R) (x : Fin N → R) (t : Fin (n + 1) → R),
    IsFunctionField_1 (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ adjoin (AlgebraicClosure K) (Set.range t) = ⊤ ∧
      RingHom.ker (aeval t : _ →ₐ[AlgebraicClosure K] R) = P

theorem addition_formula_derivatives (exists_subst_hom_preserving_constant : analytic_polynomial_condition_14) (gb : polynomial_system_jacobian_and_base_change) (fb : analytic_section_coordinate_condition) (ge : projective_polynomial_condition) (admissible_polynomial_family_estimate : finite_fiber_dedekind_condition) (pb : dedekind_field_condition_8) {S} {B : ℝ} {I : Ideal (is_polynomial_map N K)}
    (g : BirationalCase_1.PointTransferHypotheses n d S I) (h : bounded_polynomial_ideal n c B I) : n + 1 ≤ N ∧ ∃ χ : is_polynomial_map (n + 1) K, χ ≠ 0 ∧ χ.totalDegree ≤ c ∧
      (∀ α, Height.logHeight₁ (χ.coeff α) ≤ B) ∧ ∃ P ∈ (Ideal.span {map (algebraMap K (AlgebraicClosure K)) χ}).minimalPrimes, Q P I := by
  classical
  let Ω := AlgebraicClosure K
  obtain ⟨L, R, _, _, _, _, _, x, t, χ, lc, fx, gt, c0, matrix_reduction_of_auxiliary_bounds, bounded_polynomial_projection, ht⟩ := h
  have dyadic_quadratic_valuation_bound : IntegralProjectiveFamily n d 0 0 (I.map (map (algebraMap K L))) := up exists_subst_hom_preserving_constant fb ⟨g.2.1, g.1.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _,
    fun k _ φ y frame_residual z => (g.1.smooth k φ y frame_residual z).imp fun w q => ⟨1, q.1, q.2, one_ne_zero, fun _ _ => by simp⟩⟩
  obtain ⟨s, exists_valuation_comparison_family, e⟩ := pro_100 exists_subst_hom_preserving_constant gb ge dyadic_quadratic_valuation_bound
  obtain ⟨R₀, _, _, x₀, g₀, r₀, u₀⟩ := pb N n d L s _ exists_valuation_comparison_family (by rw [lattice_generator_map fb, e]; exact (linear_dependence_of_minpoly_degree_bound exists_subst_hom_preserving_constant (up exists_subst_hom_preserving_constant fb dyadic_quadratic_valuation_bound)).2.1)
  have exists_uniform_factorial_threshold : polynomial_system_point_condition (Subtype.val : s → _) x := ⟨⟨fun z => g₀.1.1 (funext fun l => ((linear_dependence_of_minpoly_degree_bound exists_subst_hom_preserving_constant dyadic_quadratic_valuation_bound).2.2 l ((fx.1 _ 1 (isHomogeneous_X L l)).2 (by simp [z]))).elim),
    fun p k h => (Iff.of_eq (congrArg (p ∈ ·) e)).trans (fx.1 p k h)⟩, fx.2⟩
  obtain ⟨pt, -, un, ex⟩ := admissible_polynomial_family_estimate N d L R s _ x exists_valuation_comparison_family.1 exists_uniform_factorial_threshold
  obtain ⟨ε⟩ := un R₀ x₀ g₀
  let φ : L →ₐ[K] Ω := IsAlgClosed.lift
  obtain ⟨⟨R', _, _, j, li⟩, ex⟩ := ex Ω φ.toRingHom
  have configuration_subgroup := (ex R' j (fun a h => (IntermediateField.mem_bot.1 (u₀ _ (h.algHom ε.toAlgHom))).elim fun b q => IntermediateField.mem_bot.2 ⟨b, ε.injective ((ε.commutes b).trans q)⟩) li).1
  let _ : Algebra L Ω := φ.toRingHom.toAlgebra
  have e' : exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ.toRingHom (Subtype.val : s → _))) = I.map (map (algebraMap K Ω)) := (lattice_generator_map fb _).trans (by
    rw [e, Ideal.map_map]
    exact congrArg (Ideal.map · I) (RingHom.ext fun p => (MvPolynomial.map_map _ _ p).trans (congrArg (map · p) φ.comp_algebraMap)))
  have measure_estimate_of_continuous_graph : ∀ p, aeval (j ∘ t) (map φ.toRingHom p) = j (aeval t p) := RingHom.congr_fun (show (aeval (j ∘ t) : _ →ₐ[Ω] R').toRingHom.comp (map φ.toRingHom) = j.comp (aeval t : _ →ₐ[L] R).toRingHom from
    ringHom_ext (fun a => by simp [li.1]) fun i => by simp)
  have gt' : adjoin Ω (Set.range (j ∘ t)) = ⊤ := top_le_iff.1 (li.2.1.ge.trans (adjoin_le_iff.2 (by
    rintro _ ⟨a, rfl⟩
    obtain ⟨p, q, rfl⟩ := (mem_adjoin_range_iff L t a).1 (gt.ge trivial)
    exact (mem_adjoin_range_iff Ω _ _).2 ⟨map φ.toRingHom p, map φ.toRingHom q, by rw [measure_estimate_of_continuous_graph, measure_estimate_of_continuous_graph, map_div₀]⟩)))
  have fx' : IsFunctionField_1 (I.map (map (algebraMap K Ω))) (j ∘ x) := ⟨fun p k h => (Iff.of_eq (congrArg (p ∈ ·) e')).symm.trans (configuration_subgroup.1.2 p k h), configuration_subgroup.2⟩
  have mm : map φ.toRingHom (map (algebraMap K L) χ) = map (algebraMap K Ω) χ :=
    (MvPolynomial.map_map _ _ χ).trans (congrArg (map · χ) φ.comp_algebraMap)
  refine ⟨?_, χ, c0, bounded_polynomial_projection, ht, _, field_membership_of_fixed_points (j ∘ t) gt' (li.2.2.trans (ε.trdeg_eq.trans r₀))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K Ω).injective)).2 c0) (by rw [← mm, measure_estimate_of_continuous_graph, matrix_reduction_of_auxiliary_bounds, map_zero]), R', _, _, _, _, fx', gt', rfl⟩
  have on := ((exists_subst_hom_preserving_constant N L _).2.2.2.1 R (algebraMap L R) x).1.2 pt.1
  obtain ⟨w, hw, -⟩ := g.1.smooth R ((algebraMap L R).comp (algebraMap K L)) x on.1 fun f m =>
    (eval₂_map (algebraMap K L) x (algebraMap L R) f).symm.trans (on.2 _ (e.ge (Ideal.mem_map_of_mem _ m)))
  simpa using hw.fintype_card_le_finrank
end ProjectiveVarieties_1.C.polynomial_descent_property

namespace ProjectiveVarieties_1.C
open NumberField Module ProjectiveVarieties_1.B
theorem ideal_finset_of_sharp_conductor : SharpConductorHypotheses → bounded_polynomial_ideal_of_point_transfer → arithmetic_local_condition := by
  rintro o ⟨c, cc, hc⟩
  classical
  have ad := fun f g a b => ((o.primitive_recursive f g).2 a b).1
  have mu := fun f g a b => ((o.primitive_recursive f g).2 a b).2.1
  have exists_uniform_valuation_bound_of_is_algebraic := fun f g a b => ((o.primitive_recursive f g).2 a b).2.2.1
  have c1 := ad _ _ cc (Computable.const 1)
  refine ⟨fun σ => 16 * σ ^ 2 * (c σ + 1) * (c σ + 1) ^ σ + c σ, ad _ _ (mu _ _ (mu _ _ (mu _ _ (Computable.const 16)
    (exists_uniform_valuation_bound_of_is_algebraic _ _ Computable.id (Computable.const 2))) c1) (exists_uniform_valuation_bound_of_is_algebraic _ _ c1 Computable.id)) cc, fun σ N n d K _ _ S l => ?_⟩
  have k := fun I g => polynomial_descent_property.addition_formula_derivatives o.sat o.gen o.field o.local_ratio_and_ne_zero o.finite_field_condition_10 o.finite_prime_condition_9 g (hc σ N n d K S l I g)
  by_cases nN : n + 1 ≤ N
  swap
  · exact ⟨∅, by rw [Finset.card_empty, Nat.cast_zero]; exact (Real.exp_pos _).le, fun I g => (nN (k I g).1).elim⟩
  have u1 : 1 ≤ SmoothHypersurfaces_1.EffectiveCase_1.cond_1 S := by
    have a : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
    have b := Real.log_intCast_nonneg (discr K)
    rw [SmoothHypersurfaces_1.EffectiveCase_1.cond_1, Real.log_abs]
    linarith
  have c0 : (0 : ℝ) ≤ c σ := Nat.cast_nonneg _
  obtain ⟨T, t1, t2⟩ := o.number_field_finset_hypothesis K ((c σ + 1) * SmoothHypersurfaces_1.EffectiveCase_1.cond_1 S) (by nlinarith)
  obtain ⟨F, f1, f2⟩ := polynomial_descent_property.count_1 (algebraMap K (AlgebraicClosure K)) T (m := n + 1) (σ := σ) u1 (by omega) (by omega) t1
  refine ⟨F.image fun P => Classical.epsilon fun J => BirationalCase_1.PointTransferHypotheses n d S J ∧ polynomial_descent_property.Q P J, (Nat.cast_le.2 Finset.card_image_le).trans f1, fun I g => ?_⟩
  obtain ⟨-, χ, x0, bounded_polynomial_projection, ht, P, m, q⟩ := k I g
  obtain ⟨g₁, R₁, _, _, x₁, t₁, f₁, a₁, k₁⟩ := Classical.epsilon_spec (p := fun J => BirationalCase_1.PointTransferHypotheses n d S J ∧ polynomial_descent_property.Q P J) ⟨I, g, q⟩
  obtain ⟨R, _, _, x, t, f, a, e⟩ := q
  obtain ⟨η, w⟩ := DifferentiableFieldMaps.symplectic_similitude_product_transport t₁ t a₁ a (k₁.trans e.symm)
  exact ⟨_, Finset.mem_image_of_mem _ (f2 χ x0 bounded_polynomial_projection (fun α => t2 _ ((ht α).trans (by nlinarith))) P m), g₁, R, _, _, _, _, f, DifferentiableFieldMaps.eventually_analytic_orbit_relation f₁ η w⟩
end ProjectiveVarieties_1.C
