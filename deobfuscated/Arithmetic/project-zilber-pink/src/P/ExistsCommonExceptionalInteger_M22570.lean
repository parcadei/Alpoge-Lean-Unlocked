import P.ExistsComplementaryRankMinor_M01072
import P.ExistsUniformValuationBoundOfIsAlgebra_M87142
import P.IsIntegralOfPrimeLocalTests_M52667
import P.ExistsBranchedFibersAndPullback_M45754

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.U
open MvPolynomial PolynomialMethods.K PolynomialMethods.U.CoordinateComplexityBounds Set
open SiegelGeometry.F (exists_valuation_comparison_family)
open differentiable_function_integral_estimate (theta_family_bound)
open finite_scale_index.RationalBoxApproximation (ev_algebra_map_mul)

def bounded_homogeneous_relation : Prop := ∀ (κ : Type) [Fintype κ] v d j R, ContainsSpecialLinear_1 R → Fintype.card κ ≤ R → d ≤ R → j ≤ R →
  ∀ c : Fin (exists_bounded_conjugate_cocharacter (Fintype.card κ) d + j * v + 2) → Fin j → κ, ∃ (P : MvPolynomial _ ℂ) (k : ℕ), P ≠ 0 ∧ k ≤ A 45 R ∧ P.IsHomogeneous k ∧
    (∀ σ : ℂ ≃+* ℂ, (∀ z, is_dependent_over_set (A 45 R) z → σ z = z) → ∀ m, σ (P.coeff m) = P.coeff m) ∧
    ∀ (B : Type) (X : Set B) (θ : B → κ → ℂ) 𝒯 V, SiegelGeometry.F.ProjectiveImageCriterion X θ 𝒯 → SiegelGeometry.F.matrix_domain_condition X (exists_valuation_comparison_family θ) V → SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) V = v →
      theta_family_bound θ v d V → ∀ p : Fin j → B, (∀ i, p i ∈ V) → eval (fun l => ∏ i, θ (p i) (c l i)) P = 0
theorem polynomial_bound_of_identity (h : polynomial_identity_condition_1) : bounded_homogeneous_relation := fun κ _ v d j R b h1 h2 h3 c => let ⟨P, a, ⟨⟨k, l, w⟩, q⟩, e⟩ := h κ v d j R b h1 h2 h3 c
  ⟨P, k, a, l.trans ((coordinate_row_pairing b).up (i := 1) (j := 45)), w, fun σ _ m => (q m).elim fun r t => t ▸ map_ratCast σ r, e⟩

theorem eventually_ne_of_injective_fderiv {σ : Type} {P : MvPolynomial σ ℂ} (h : P ≠ 0) : ∃ x, eval x P ≠ 0 :=
  not_forall.1 fun z => h (MvPolynomial.funext fun x => (z x).trans (map_zero _).symm)
theorem faithful_killing_representation (fl : power_series_valuation_hypothesis) {α : Type} [WeightedAutomorphyFactor ℂ α] {R : ℕ} (b : ContainsSpecialLinear_1 R) {S : α → Prop} (h : bounded_automorphy_condition R S) {a : α}
    (g : AlgebraicIndependent (algebraicClosure ℚ ℂ) (WeightedAutomorphyFactor.e (K := ℂ) a)) (n : ¬ S a) : ∃ f ≠ 0, ∀ x, S x → ev (K := ℂ) x f = 0 := by
  classical
  have f : {P : MvPolynomial (WeightedAutomorphyFactor.ι ℂ α) ℂ | ZeroFreePolydisc R P}.Finite := Finite.of_injOn (t := pi univ fun _ => {z | is_dependent_over_set R z})
    (f := fun P (m : WeightedAutomorphyFactor.ι ℂ α → Fin (R + 1)) => P.coeff (Finsupp.equivFunOnFinite.symm fun i => m i)) (fun P p m _ => p.2 _)
    (fun P p Q q e => MvPolynomial.funext fun x => by simp only [eval_eq_sum_bounded_exponents p.1, eval_eq_sum_bounded_exponents q.1, congrFun e])
    (Finite.pi fun _ => (fl R _ b fun _ => id).1)
  refine ⟨∏ p ∈ f.toFinset.offDiag, (p.1 - p.2), Finset.prod_ne_zero_iff.2 fun p u => sub_ne_zero.2 (Finset.mem_offDiag.1 u).2.2,
    fun x s => by_contra fun z => n (h () x () a (fun P Q p q => ⟨fun e => congrArg _ (by_contra fun t => z ?_), fun e => ?_⟩) s)⟩
  · exact (map_prod (eval _) _ _).trans (Finset.prod_eq_zero (i := (P, Q)) (by simp [p, q, t]) ((map_sub _ _ _).trans (sub_eq_zero.2 e)))
  · have k : ∀ z : ℂ, is_dependent_over_set R z → z ∈ algebraicClosure ℚ ℂ := fun z ⟨T, t, _, _, o⟩ => mem_algebraicClosure_iff.2
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨T, t, o⟩)
    obtain ⟨T, t⟩ := (PolynomialMethods.PadicComplexRealization.compatible_iff_mem_range (P := P - Q)).2 fun m => coeff_sub _ m P Q ▸ sub_mem (k _ (p.2 m)) (k _ (q.2 m))
    obtain rfl := algebraicIndependent_iff.1 g T ((eval_map _ _ T).symm.trans ((congrArg _ t).trans ((map_sub _ _ _).trans (sub_eq_zero.2 e))))
    exact congrArg _ (sub_eq_zero.1 (t.symm.trans (map_zero _)))
theorem exists_integer_basis_of_coeff_bound (f : PolynomialMatrix_4.finite_family_element.K.ThetaLevelHypotheses) {B κ : Type} [Fintype κ] {Y V : Set B} {θ : B → κ → ℂ} {𝒯} (m : SiegelGeometry.F.ProjectiveImageCriterion Y θ 𝒯)
    (h : SiegelGeometry.F.matrix_domain_condition Y (exists_valuation_comparison_family θ) V) {v : ℕ} (d : SiegelGeometry.F.dim Y (exists_valuation_comparison_family θ) V = v) : ∃ e : Fin (v + 1) → κ,
      ∀ P k, P ≠ 0 → IsHomogeneous P k → ∃ y ∈ V, eval (θ y ∘ e) P ≠ 0 := by
  cases v with
  | zero =>
    obtain ⟨y, u⟩ := h.2.1
    obtain ⟨c, a⟩ := Function.ne_iff.1 (m.ne y (SubfieldPolynomials.combine_coordinate_families h.1 u))
    refine ⟨fun _ => c, fun P k p w => ⟨y, u, fun z => (eventually_ne_of_injective_fderiv p).elim fun x t => t ?_⟩⟩
    rw [show x = (x 0 / θ y c) • (θ y ∘ fun _ => c) from funext fun i => (congrArg x (Subsingleton.elim (α := Fin 1) i 0)).trans
      (div_mul_cancel₀ _ a).symm, ev_algebra_map_mul w, z, mul_zero]
  | succ v =>
    by_contra! n
    exact (Nat.lt_succ_self v).not_ge (d.ge.trans (PolynomialMethods.F.homogeneous_relation_of_integral_extension f m h n))
theorem exists_common_exceptional_integer {B κ : Type} {Y V : Set B} {θ : B → κ → ℂ} {j k l : ℕ} (u : SiegelGeometry.F.matrix_domain_condition Y (exists_valuation_comparison_family θ) V) {P : MvPolynomial (Fin j → κ) ℂ}
    (w : P.IsHomogeneous k) {g : MvPolynomial κ ℂ} (hg : g.IsHomogeneous l) {y} (mixed_anticommutator_eq_scaled_delta : y ∈ V) (y2 : eval (θ y) g ≠ 0) (n : SubfieldPolynomials.vanishes_on_lifts θ V P)
    (S : Finset (Fin j)) : ∃ τ : Fin j → B, (∀ i, τ i ∈ V) ∧ eval (SubfieldPolynomials.exists_uniform_valuation_bound_of_is_algebraic θ τ) P ≠ 0 ∧ ∀ i ∈ S, eval (θ (τ i)) g ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact n.imp fun _ a => ⟨a.1, a.2, nofun⟩
  | insert i S _ ih =>
    obtain ⟨τ, a1, a2, a3⟩ := ih
    obtain ⟨H, evr_100, blm_100⟩ := SubfieldPolynomials.exists_homogeneous_block_restriction θ w τ i
    obtain ⟨t, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := SubfieldPolynomials.both u evr_100 hg (a1 i) mixed_anticommutator_eq_scaled_delta (by rwa [blm_100, Function.update_eq_self]) y2
    refine ⟨_, SubfieldPolynomials.valuation_of_transcendence_basis a1 i c1, blm_100 t ▸ c2, fun o t => ?_⟩
    rw [Function.update_apply]
    split_ifs with z
    exacts [curve_point_vanishing_of_fiber_hypotheses, a3 o ((Finset.mem_insert.1 t).resolve_left z)]
variable {κ : Type} [Fintype κ] [DecidableEq κ] (v d : ℕ) {j N : ℕ} (c : Fin N → Fin j → κ)
def Val (z : Fin N → ℂ) : Prop := ∃ e : Fin (v + 1) → κ, ∃ (s : ℂ) (a : κ → (Fin (v + 2) → Fin (d + 1)) → ℂ) (y t : Fin j → κ → ℂ),
  (∀ l, z l = s * ∏ i, y i (c l i)) ∧ ∀ i, y i (e 0) = 1 ∧ ∀ o, ∑ m, a o m * (y i o ^ (m 0 : ℕ) * ∏ l, y i (e l) ^ (m l.succ : ℕ)) = 0 ∧
    ¬ ∑ m, a o m * (t i o ^ (m 0 : ℕ) * ∏ l, y i (e l) ^ (m l.succ : ℕ)) = 0
theorem degree_bound_of_algebraic {K : Type} [Field K] [Algebra K ℂ] {z} (h : Val v d c z) (g : AlgebraicIndependent K z) :
    N ≤ Fintype.card κ * (d + 1) ^ (v + 2) + j * v + 1 := by
  obtain ⟨e, s, a, y, t, h1, h2⟩ := h
  let G := range fun o : Option ((κ × (Fin (v + 2) → Fin (d + 1))) ⊕ Fin j × Fin v) =>
    o.elim s (Sum.elim (fun p => a p.1 p.2) fun p => y p.1 (e p.2.succ))
  have k : ∀ i l, y i (e l) ∈ Algebra.adjoin K G := fun i => Fin.cases ((h2 i).1 ▸ one_mem _) fun l =>
    Algebra.subset_adjoin ⟨some (.inr (i, l)), rfl⟩
  have r : range z ⊆ (AlgebraicIndependent.matroid K ℂ).closure G := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    refine forall_mem_range.2 fun l => h1 l ▸ mul_mem (Subalgebra.algebraMap_mem _ (⟨s, Algebra.subset_adjoin ⟨none, rfl⟩⟩ :
      Algebra.adjoin K G)) (prod_mem fun i _ => ?_)
    have q : ∀ x : ℂ, Polynomial.aeval x (∑ m : Fin (v + 2) → Fin (d + 1), Polynomial.monomial (m 0 : ℕ) (⟨_, mul_mem
      (Algebra.subset_adjoin ⟨some (.inl (c l i, m)), rfl⟩) (prod_mem fun n (_ : n ∈ Finset.univ) => pow_mem (k i n) (m n.succ : ℕ))⟩ :
        Algebra.adjoin K G)) = ∑ m, a (c l i) m * (x ^ (m 0 : ℕ) * ∏ n, y i (e n) ^ (m n.succ : ℕ)) := fun x =>
      (map_sum _ _ _).trans (Finset.sum_congr rfl fun m _ => (Polynomial.aeval_monomial x).trans ((mul_assoc _ _ _).trans
        (congrArg _ (mul_comm _ _))))
    exact ⟨_, fun o => ((h2 i).2 _).2 ((q _).symm.trans ((congrArg _ o).trans (map_zero _))), (q _).trans ((h2 i).2 _).1⟩
  have := ((Matroid.Indep.encard_le_eRk_of_subset (AlgebraicIndependent.matroid_indep_iff.2 g.to_subtype_range) r).trans_eq
    (Matroid.eRk_closure_eq _ _)).trans ((Matroid.eRk_le_encard _ _).trans (image_univ ▸ encard_image_le _ _))
  rw [g.injective.encard_range] at this
  simp only [encard_univ, ENat.card_eq_coe_fintype_card, Nat.cast_le] at this
  simpa using this

theorem homogeneous_elimination_transfer (f : PolynomialMatrix_4.finite_family_element.K.ThetaLevelHypotheses) (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) (finite_closure_of_mul_sub_mul : number_field_valuation_condition_21) (fl : power_series_valuation_hypothesis) : bounded_homogeneous_relation := fun κ _ v d j R b h1 h2 h3 c => by
  classical
  by_cases l : Fintype.card κ < v + 1
  · refine ⟨1, 0, one_ne_zero, Nat.zero_le _, isHomogeneous_one _ _, fun σ _ m => by rw [coeff_one]; split_ifs <;> simp,
      fun B Y θ 𝒯 V m w exists_monic_division_degree_bound _ _ _ => ?_⟩
    obtain ⟨e, h⟩ := exists_integer_basis_of_coeff_bound f m w exists_monic_division_degree_bound
    obtain ⟨x, y, n, o⟩ := Fintype.exists_ne_map_eq_of_card_lt e (by simpa using l)
    obtain ⟨_, -, t⟩ := h (X x - X y) 1 (sub_ne_zero.2 (X_injective.ne n)) ((isHomogeneous_X ℂ x).sub (isHomogeneous_X ℂ y))
    simp [o] at t
  have := finite_closure_of_mul_sub_mul.coordinate_row_pairing b
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card κ) 0 := ⟨h1⟩
  have : ScaleDominates (coordinate_row_pairing b) d 0 := ⟨h2⟩
  have : ScaleDominates (coordinate_row_pairing b) j 0 := ⟨h3⟩
  have : ScaleDominates (coordinate_row_pairing b) v 0 := ⟨le_trans (by omega) h1⟩
  have : ScaleDominates (coordinate_row_pairing b) (exists_bounded_conjugate_cocharacter (Fintype.card κ) d) 4 := ⟨by rw [exists_bounded_conjugate_cocharacter]; exact o097893 _ _ _⟩
  have bounded_polynomial_projection : bounded_automorphy_condition (A 36 R) fun p : Unit × _ => Val v d c p.2 := by unfold Val; exact quotient_mem_of_not_exceptional (coordinate_row_pairing b) 36
  obtain ⟨z, g⟩ := (f.siegel_algebra_condition SiegelGeometry.F.Alg_100 ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype).2
    (exists_bounded_conjugate_cocharacter (Fintype.card κ) d + j * v + 2)
  have i : Function.Injective (Sum.elim Empty.elim Prod.fst : Empty ⊕ Fin (exists_bounded_conjugate_cocharacter (Fintype.card κ) d + j * v + 2) × Unit → _) := by
    rintro (⟨⟨⟩⟩ | x) (⟨⟨⟩⟩ | y) e
    exact congrArg _ (Prod.ext e rfl)
  have q : ∀ x : Fin (exists_bounded_conjugate_cocharacter (Fintype.card κ) d + j * v + 2) → ℂ, WeightedAutomorphyFactor.e (K := ℂ) ((), x) = x ∘ Sum.elim Empty.elim Prod.fst := fun x =>
    funext (Sum.rec nofun fun _ => rfl)
  obtain ⟨T, t0, t1⟩ := faithful_killing_representation fl ((coordinate_row_pairing b).definable_vector_combination 36) bounded_polynomial_projection (a := ((), z)) (q z ▸ g.comp _ i) fun w => by
    have := degree_bound_of_algebraic v d c w g
    have := Nat.mul_le_mul_left (Fintype.card κ) (Nat.pow_le_pow_right d.succ_pos (show v + 2 ≤ Fintype.card κ + 1 by omega))
    simp only [exists_bounded_conjugate_cocharacter, Nat.succ_eq_add_one] at *
    omega
  obtain ⟨P, ⟨p1, p2⟩, p0⟩ : ∃ P ∈ {f ∈ vanishingIdeal ℂ {x | Val v d c x} | ZeroFreePolydisc (A 9 (A 36 R)) f}, P ≠ 0 := by
    by_contra! n
    exact t0 (rename_injective _ i ((Ideal.span_eq_bot.2 n).le ((((eval_eq_zero_of_mapped_theta_vanishing Unit _ _ _ () ((coordinate_row_pairing b).definable_vector_combination 36) (o097893 _ _ _) (o097893 _ _ _) bounded_polynomial_projection).2 _
      (mem_insert _ _)).2 nofun).le fun x w => (eval_rename _ x T).trans ((congrArg (eval · T) (q x).symm).trans (t1 _ w)))
        |>.trans (map_zero _).symm))
  rw [show A 9 (A 36 R) = A 45 R from (Function.iterate_add_apply _ 9 36 R).symm] at p2
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, com_109⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_homogeneousComponent P).trans_ne p0)
  have w := homogeneousComponent_isHomogeneous k P
  refine ⟨_, k, com_109, (Finset.mem_range_succ_iff.1 shifted_commutator_sandwich_eq_zero).trans p2.1, w, fun σ o m => by
    rw [coeff_homogeneousComponent]; split_ifs; exacts [o _ (p2.2 m), map_zero σ], fun B Y θ 𝒯 V m u exists_monic_division_degree_bound dg p r => by_contra fun n => ?_⟩
  obtain ⟨e, h⟩ := exists_integer_basis_of_coeff_bound f m u exists_monic_division_degree_bound
  choose Q q0 bracket_quadratic_form_le definable_formula_exists_arrays using fun o => dg (Fin.cons o e)
  choose n' n1 power_growth_estimate_of_le_pow using fun o => (bracket_quadratic_form_le o).1
  choose x x0 using fun o => eventually_ne_of_injective_fderiv (mul_ne_zero (X_ne_zero (Fin.succ 0)) (q0 o))
  simp only [map_mul, eval_X, mul_ne_zero_iff] at x0
  have s : ∀ o (y : Fin (v + 1) → ℂ), eval y (aeval (Fin.cons (C (x o 0 / x o (Fin.succ 0)) * X 0) X : Fin (v + 2) → _) (Q o)) =
      eval (Fin.cons (x o 0 / x o (Fin.succ 0) * y 0) y : Fin (v + 2) → ℂ) (Q o) := fun o y =>
    (comp_aeval_apply _ (aeval y) _).trans (congrArg (aeval · (Q o)) (funext (Fin.cases (by simp) fun _ => by simp)))
  have hg := (isHomogeneous_X ℂ 0).mul (IsHomogeneous.prod Finset.univ _ _ fun o _ => (power_growth_estimate_of_le_pow o).aeval
    (Fin.cons (C (x o 0 / x o (Fin.succ 0)) * X 0) X : Fin (v + 2) → MvPolynomial (Fin (v + 1)) ℂ)
      (Fin.cases (isHomogeneous_C_mul_X _ _) (isHomogeneous_X ℂ)))
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := h _ _ (mul_ne_zero (X_ne_zero 0) (Finset.prod_ne_zero_iff.2 fun o _ t => (x0 o).2 (by
    have := s o (Fin.tail (x o))
    rwa [t, map_zero, Fin.tail, div_mul_cancel₀ _ (x0 o).1, Fin.cons_self_tail, eq_comm] at this))) hg
  rw [← eval_rename] at y2
  obtain ⟨τ, a1, a2, a3⟩ := exists_common_exceptional_integer u (w.rename_isHomogeneous (f := c)) (hg.rename_isHomogeneous (f := e)) mixed_anticommutator_eq_scaled_delta y2
    ⟨p, r, by rwa [eval_rename]⟩ Finset.univ
  simp only [eval_rename, map_mul, map_prod, eval_X, s, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left,
    Function.comp_apply] at a2 a3
  have lie_generators_eq_smul := fun o y => (eval_eq_sum_bounded_exponents ((power_growth_estimate_of_le_pow o).totalDegree_le.trans (n1 o)) y).symm
  simp only [Fin.prod_univ_succ (n := v + 1)] at lie_generators_eq_smul
  refine a2 (aeval_homogeneous_component_eq_zero_2 (fun t _ => p1 _ ⟨e, t * ∏ i, θ (τ i) (e 0), _, fun i => (θ (τ i) (e 0))⁻¹ • θ (τ i),
    fun _ o => x o 0 / x o (Fin.succ 0), fun l => ?_, fun i => ⟨inv_mul_cancel₀ (a3 i).1, fun o => ⟨(lie_generators_eq_smul o ((θ (τ i) (e 0))⁻¹ •
      (θ (τ i) ∘ Fin.cons o e))).trans ((ev_algebra_map_mul (power_growth_estimate_of_le_pow o) _ _).trans (mul_eq_zero_of_right _ (definable_formula_exists_arrays o _ (a1 i)))), fun z => (a3 i).2 o ?_⟩⟩⟩)
    (Finset.mem_range.1 shifted_commutator_sandwich_eq_zero))
  · rw [mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg (t * ·) (Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) => (mul_inv_cancel_left₀ (a3 i).1 (θ (τ i) (c l i))).symm :)
  · refine Eq.trans (congrArg (eval · (Q o)) (funext (Fin.cases (mul_comm _ _) fun l => (mul_inv_cancel_left₀ (a3 i).1 _).symm)))
      ((ev_algebra_map_mul (power_growth_estimate_of_le_pow o) (θ (τ i) (e 0)) (Fin.cons (x o 0 / x o (Fin.succ 0)) fun l => ((θ (τ i) (e 0))⁻¹ • θ (τ i)) (e l))).trans
        (mul_eq_zero_of_right _ ((lie_generators_eq_smul o _).symm.trans z)))

end PolynomialMethods.U
