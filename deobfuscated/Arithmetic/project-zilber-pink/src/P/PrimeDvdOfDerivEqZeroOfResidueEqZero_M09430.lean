import P.ConvexCoordinateChart_M24587
import P.WeightedProductPosAndBound_M69756
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.EvalEqZeroOfMappedThetaVanishing_M81562
import P.IsDependentOverSetMono_M79974

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.Q.PolynomialSpecialization_20
open MvPolynomial PolynomialMethods PolynomialMethods.PadicComplexRealization
variable {κ : Type} [Fintype κ] {R : ℕ} {η : ℂ}
attribute [local irreducible] PolynomialMethods.A

theorem exists_bounded_projective_scaling (h : NaturalScalarFamilyCondition R η) : is_dependent_over_set R η := by
  obtain ⟨P, p0, ⟨d, s⟩, e⟩ := h
  have u : ∀ m : Unit →₀ ℕ, Finsupp.single () (m ()) = m := fun m => Finsupp.ext fun _ => Finsupp.single_eq_same
  have c : ∀ i, (∑ m ∈ P.support, Polynomial.monomial (m ()) (P.coeff m)).coeff i = P.coeff (Finsupp.single () i) := fun i => by
    refine (map_sum (Polynomial.lcoeff ℤ i) _ _).trans ((Finset.sum_eq_single (Finsupp.single () i) (fun m _ n => ?_) fun n => ?_).trans ?_)
    · rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, if_neg]
      rintro rfl
      exact n (u m).symm
    · rw [notMem_support_iff.1 n, map_zero, map_zero]
    · simp
  refine ⟨∑ m ∈ P.support, Polynomial.monomial (m ()) (P.coeff m), fun z => p0 (MvPolynomial.ext _ _ fun m => ?_),
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => (c i).trans (by_contra fun n => ?_), fun i => (c i).symm ▸ s _, ?_⟩
  · have := c (m ())
    rw [z, u] at this
    simpa using this.symm
  · have := AckermannBounds_1.norm_eval_monomial_le d (mem_support_iff.2 n) ()
    rw [Finsupp.single_eq_same] at this
    omega
  · rw [aeval_def, eval₂_eq'] at e
    simpa using e
theorem eval_eq_zero_iff_of_equiv {x x' : κ → ℂ} {P : MvPolynomial κ ℂ} (l : 1 ≤ R) (e : Eqv period_point_functional R () x () x') (h : ZeroFreePolydisc R P) : eval x P = 0 ↔ eval x' P = 0 := by
  have k : ∀ x : κ → ℂ, ev x (rename (fun i => (i, ())) P : MvPolynomial (κ × Unit) ℂ) = eval x P := fun x => eval_rename _ _ _
  have := e _ 0 (zero_free_polydisc_rename_2 (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h) ⟨Nat.zero_le _, fun _ => AckermannBounds_1.zero_is_dependent l⟩
  rwa [k, k, ev, ev, map_zero, map_zero] at this
theorem exists_zero_free_specialization (b : ContainsSpecialLinear_1 R) (c : Fintype.card κ ≤ R) (a : is_dependent_over_set R η) {P : MvPolynomial (Option κ) ℤ} (h : PolynomialExpressionBound R P) :
    ∃ Q, ZeroFreePolydisc (A 2 R) Q ∧ ∀ x, eval x Q = aeval (fun o => o.elim η x) P := by
  refine ⟨bind₁ (fun o => o.elim (C η) X) (map (algebraMap ℤ ℂ) P), zero_free_polydisc_mono (AckermannBounds_1.zero_free_polydisc_bind_1 (R := A (0 + 1) R) (NumberFieldPolynomials_5.polynomial_sum_range_bound c)
    (Fintype.card_option.trans_le (NumberFieldPolynomials_5.ad b (NumberFieldPolynomials_5.polynomial_sum_range_bound c) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by decide)))) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by decide)) (fun o => ?_)
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans (NumberFieldPolynomials_5.polynomial_sum_range_bound h.1), fun m => ?_⟩) ((AckermannBounds_1.special_linear_small_rank (NumberFieldPolynomials_5.exi_138 b)).trans NumberFieldPolynomials_5.iterate_bound_add.le), fun x => ?_⟩
  · cases o
    exacts [AckermannBounds_1.zero_free_polydisc_const (is_dependent_over_set_mono a (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)), zero_free_polydisc_variable (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by decide)) _]
  · rw [coeff_map]
    exact is_dependent_over_set_mono (AckermannBounds_1.exists_int_eq_coordinate (h.2 m) (le_trans (by decide) b)) (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)
  · exact (aeval_bind₁ x _ _).trans ((aeval_map_algebraMap ℂ _ _).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp)))
theorem snd {S : (κ → ℂ) → Prop} (l : 1 ≤ R) (d : bounded_automorphy_condition R S) : bounded_automorphy_condition R fun w : Unit × (κ → ℂ) => S w.2 :=
  fun _ w _ w' u => d () _ () _ fun P Q a b => by
    let e : κ × Unit → Empty ⊕ κ × Unit := .inr
    have v : ∀ (w : Unit × (κ → ℂ)) P, ev (K := ℂ) w (rename e P) = ev (K := ℂ) w.2 P := fun w P => eval_rename e _ P
    rw [← v, ← v, ← v, ← v]
    exact u _ _ (zero_free_polydisc_rename_2 l Sum.inr_injective a) (zero_free_polydisc_rename_2 l Sum.inr_injective b)

theorem prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : exists_nonvanishing_differentiable_multiplier := fun κ _ R b c => ⟨fun η 𝓔 a h _ x _ x' e u P p s s0 => by
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_zero_free_specialization b c (exists_bounded_projective_scaling a) (h P p)
  have l : 1 ≤ A 9 R := NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by decide)
  replace bracket_quadratic_form_le : ZeroFreePolydisc (A 9 R) Q := zero_free_polydisc_mono bracket_quadratic_form_le (NumberFieldPolynomials_5.level_bound_mono (by decide))
  refine (definable_formula_exists_arrays _).symm.trans ((exists_branched_fibers_and_pullback Q x').2 (fun n k => (eval_eq_zero_iff_of_equiv l e ⟨(homogeneousComponent_isHomogeneous n Q).totalDegree_le.trans
    (k.trans bracket_quadratic_form_le.1), fun m => ?_⟩).1 ((exists_branched_fibers_and_pullback Q x).1 (fun s s0 => (definable_formula_exists_arrays _).trans (u P p s s0)) n k)) s s0)
  rw [coeff_homogeneousComponent]
  split_ifs
  exacts [bracket_quadratic_form_le.2 m, AckermannBounds_1.zero_is_dependent l], fun S d => by
  have id := ((K.box_parametrization_principle.eval_eq_zero_of_mapped_theta_vanishing Unit κ R _ () b (Nat.zero_le _) c (snd (le_trans (by decide) b) d)).2 _ (Or.inl rfl)).2 (·.elim)
  obtain ⟨-, -, ζ, a1, -, -, a3, -⟩ := K.box_parametrization_principle.exists_bounded_conjugate_fields (A 9 R) {z | is_dependent_over_set (A 9 R) z} (NumberFieldPolynomials_5.exi_138 b) fun _ h => h
  have e : A 1 (A 9 R) ≤ A 10 R := NumberFieldPolynomials_5.iterate_bound_add.le
  choose H h1 h2 using fun g : {f ∈ vanishingIdeal ℂ {x | S x} | ZeroFreePolydisc (A 9 R) f} => weighted_product_pos_and_bound K.box_parametrization_principle.arithmetic_valuation_condition_holds a3 (R := A 20 R)
    (NumberFieldPolynomials_5.up (NumberFieldPolynomials_5.ad b e (NumberFieldPolynomials_5.level_bound_mono (by decide)))) (NumberFieldPolynomials_5.up (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b (NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero b e) (NumberFieldPolynomials_5.up e))) g.2.2
  refine ⟨ζ, frame_root_cubic_eq_zero (is_dependent_over_set_mono a1 (NumberFieldPolynomials_5.up e)), Set.range H, Set.forall_mem_range.2 h1, fun x => ?_⟩
  simp only [Set.forall_mem_range, h2]
  exact ⟨fun h f z => (id.le.trans (Ideal.span_le.2 fun g m => h ⟨g, m⟩) : _ ≤ RingHom.ker (eval x)) z, fun h g => h g g.2.1⟩⟩
end ArithmeticAlgebra.Q.PolynomialSpecialization_20
