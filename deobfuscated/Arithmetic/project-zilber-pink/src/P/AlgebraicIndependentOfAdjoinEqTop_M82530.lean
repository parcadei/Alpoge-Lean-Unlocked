import P.FiniteRelationWitnesses_M03304
import P.HomogeneousIdealVanishesSmul_M49144

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PolynomialMethods.weight_submonoid.BoundedMatrixComparison
open Matrix MvPolynomial finite_scale_index
variable {Ω ι τ : Type} [CommRing Ω] [Algebra ℂ Ω] [Fintype ι] [Fintype τ] {N e : ℕ} (valuation_filtration_piece : finite_scale_index.weight_submonoid.PointedDifferentialAlgebra Ω N) (G v : ι → Ω)
  {f : MvPolynomial ι ℂ}

def exists_monic_division_degree_bound (f : MvPolynomial ι ℂ) : Ω := ∑ t, aeval G (pderiv t f) * v t
theorem eventually_transform_add_1 (f g : MvPolynomial ι ℂ) : exists_monic_division_degree_bound G v (f + g) = exists_monic_division_degree_bound G v f + exists_monic_division_degree_bound G v g := by
  simp only [exists_monic_division_degree_bound, map_add, add_mul, Finset.sum_add_distrib]
theorem deriv_mul_eventually (f g : MvPolynomial ι ℂ) : exists_monic_division_degree_bound G v (f * g) = aeval G f * exists_monic_division_degree_bound G v g + aeval G g * exists_monic_division_degree_bound G v f := by
  simp only [exists_monic_division_degree_bound, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem coordinate_vanishes_on_variable (i : ι) : exists_monic_division_degree_bound G v (X i) = v i := by
  classical
  simp [exists_monic_division_degree_bound, pderiv_X, Pi.single_apply, apply_ite (aeval G)]
theorem directional_derivative_rename (u : τ → ι) (f : MvPolynomial τ ℂ) : exists_monic_division_degree_bound G v (rename u f) = exists_monic_division_degree_bound (G ∘ u) (v ∘ u) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [exists_monic_division_degree_bound]
  | add p q hp hq => rw [map_add, eventually_transform_add_1, eventually_transform_add_1, hp, hq]
  | mul_X p j hp => rw [map_mul, rename_X, deriv_mul_eventually, deriv_mul_eventually, hp, coordinate_vanishes_on_variable, coordinate_vanishes_on_variable, aeval_rename, aeval_X, aeval_X]; rfl
theorem directional_derivative_eq_deriv_aeval (d : Derivation ℂ Ω Ω) (f : MvPolynomial ι ℂ) : exists_monic_division_degree_bound G (fun t => d (G t)) f = d (aeval G f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [exists_monic_division_degree_bound]
  | add p q hp hq => rw [eventually_transform_add_1, hp, hq, map_add, map_add]
  | mul_X p j hp => rw [deriv_mul_eventually, hp, coordinate_vanishes_on_variable, map_mul, aeval_X, Derivation.leibniz]; rfl
def tendsto_diagonal_of_uniform (a : Fin (N + 1)) (x : Ω) : Ω := (Fin.cons x fun p => valuation_filtration_piece.d p x : Fin (N + 1) → Ω) a
variable {G v}
theorem row (h : f.IsHomogeneous e) (z : aeval G f = 0) (a : Fin (N + 1)) : exists_monic_division_degree_bound G (fun t => tendsto_diagonal_of_uniform valuation_filtration_piece a (G t)) f = 0 := by
  refine Fin.cases ?_ (fun p => (directional_derivative_eq_deriv_aeval G (valuation_filtration_piece.d p) f).trans (by rw [z, map_zero])) a
  have := congrArg (aeval G) h.sum_X_mul_pderiv
  simp only [map_sum, map_mul, aeval_X, map_nsmul, z, smul_zero, mul_comm (G _)] at this
  exact this
theorem lift_unique_of_jacobian [IsDomain Ω] {b : Fin (N + 1) → ι} (wed_100 : ∀ e (f : MvPolynomial ι ℂ), f.IsHomogeneous e → aeval G f = 0 → exists_monic_division_degree_bound G v f = 0)
    (h0 : ∀ r, v (b r) = 0) (d : (valuation_filtration_piece.wei_130 (G ∘ b)).det ≠ 0) {t : ι} (n : v t ≠ 0) (e : ℕ) : ∀ f : MvPolynomial (Option (Fin (N + 1))) ℂ,
      f.IsHomogeneous e → aeval (fun o : Option _ => G (o.elim t b)) f = 0 → f = 0 := by
  induction e with
  | zero =>
    intro F h1 h2
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h1.totalDegree_le)] at h2 ⊢
    simpa using h2
  | succ e ih =>
    intro F h1 h2
    have a0 : aeval (fun o : Option _ => G (o.elim t b)) (pderiv none F) = 0 := by
      have := wed_100 _ (rename (fun o : Option _ => o.elim t b) F) h1.rename_isHomogeneous ((aeval_rename _ _ _).trans h2)
      rw [directional_derivative_rename, exists_monic_division_degree_bound, Fintype.sum_option] at this
      simp only [Function.comp_apply, Option.elim, h0, mul_zero, Finset.sum_const_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right n
    have a1 := eq_zero_of_vecMul_eq_zero d (v := fun r => aeval (fun o : Option _ => G (o.elim t b)) (pderiv (some r) F))
      (funext fun a => by
        have := row valuation_filtration_piece h1 h2 a
        rw [exists_monic_division_degree_bound, Fintype.sum_option, a0, zero_mul, zero_add] at this
        exact this)
    have a2 : ∀ o, pderiv o F = 0 := fun o => ih _ h1.pderiv (Option.rec a0 (congrFun a1) o)
    have map_partial_sum := h1.sum_X_mul_pderiv
    simp only [a2, mul_zero, Finset.sum_const_zero] at map_partial_sum
    exact (smul_eq_zero.1 map_partial_sum.symm).resolve_left e.succ_ne_zero
omit [Fintype ι] in
theorem power_series_map_of_derivations {p : ι → ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • p) f = 0) (e : ℕ) : eval p (homogeneousComponent e f) = 0 := by
  rcases lt_or_ge f.totalDegree e with l | l
  · rw [homogeneousComponent_eq_zero _ _ l, map_zero]
  have : ∑ i ∈ Finset.range (f.totalDegree + 1), Polynomial.monomial i (eval p (homogeneousComponent i f)) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun s n => by
      have := h s n
      rw [← sum_homogeneousComponent f, map_sum] at this
      simp only [BoundedIntegralSolution.homogeneous_ideal_vanishes_smul (homogeneousComponent_isHomogeneous _ f), mul_comm (s ^ _)] at this
      simpa only [Set.mem_setOf_eq, Polynomial.IsRoot, Polynomial.eval_finset_sum, Polynomial.eval_monomial] using this)
  replace this := congrArg (·.coeff e) this
  simpa only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le l)),
    Polynomial.coeff_zero] using this
variable [IsDomain Ω] {b : Fin (N + 1) → ι} {Z : (ι → ℂ) → Prop} (c : ∀ p, Z p → ∀ s : ℂ, s ≠ 0 → Z (s • p))
  (hG : ∀ e (f : MvPolynomial ι ℂ), f.IsHomogeneous e → (aeval G f = 0 ↔ ∀ p, Z p → eval p f = 0)) (d : (valuation_filtration_piece.wei_130 (G ∘ b)).det ≠ 0)
  {P : MvPolynomial ι ℂ} {Q : ι → Fin (N + 1) → MvPolynomial ι ℂ}
theorem polynomial_expression_bound_map_of_monomials (P : Ω) (Q : ι → Fin (N + 1) → Ω) (x : ι → Ω) (f) : exists_monic_division_degree_bound G (fun t => P * x t - ∑ r, Q t r * x (b r)) f =
    P * exists_monic_division_degree_bound G x f - ∑ r, (∑ t, aeval G (pderiv t f) * Q t r) * x (b r) := by
  simp only [exists_monic_division_degree_bound, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_left_comm P, mul_assoc]
  rw [Finset.sum_comm]
include c hG
theorem algebraic_independent_of_adjoin_eq_top {M : Type} [AddCommGroup M] (φ : MvPolynomial ι ℂ → M) (a : ∀ f g, φ (f + g) = φ f + φ g)
    (k : ∀ e f, f.IsHomogeneous e → aeval G f = 0 → φ f = 0) (z : ∀ p, Z p → eval p f = 0) : φ f = 0 := by
  rw [← sum_homogeneousComponent f]
  exact (map_sum (AddMonoidHom.mk' φ a) _ _).trans (Finset.sum_eq_zero fun e _ => k e _ (homogeneousComponent_isHomogeneous _ _)
    ((hG e _ (homogeneousComponent_isHomogeneous _ _)).2 fun p u => power_series_map_of_derivations (fun s n => z _ (c p u s n)) e))
theorem local_bound_matrix_image (z : ∀ p, Z p → eval p f = 0) : aeval G f = 0 := algebraic_independent_of_adjoin_eq_top c hG _ (map_add _) (fun _ _ _ k => k) z
include d
theorem exists_local_pairing_coordinates {j : ℕ} (hP : P.IsHomogeneous j ∧ ∀ t r, (Q t r).IsHomogeneous j)
    (p1 : ∀ t a, aeval G P * tendsto_diagonal_of_uniform valuation_filtration_piece a (G t) = ∑ r, aeval G (Q t r) * tendsto_diagonal_of_uniform valuation_filtration_piece a (G (b r))) (p) (z : Z p) :
    (∀ f, (∀ p, Z p → eval p f = 0) → ∀ r, ∑ t, eval p (pderiv t f) * eval p (Q t r) = 0) ∧
      ∀ s r, eval p (Q (b s) r) = if s = r then eval p P else 0 := by
  refine ⟨fun f u r => algebraic_independent_of_adjoin_eq_top c hG (fun f => ∑ t, eval p (pderiv t f) * eval p (Q t r)) (fun f g => by
    simp only [map_add, add_mul, Finset.sum_add_distrib]) (fun e f o k => ?_) u, fun s r => ?_⟩
  · have := (hG _ _ (IsHomogeneous.sum Finset.univ _ _ fun t _ => (o.pderiv (i := t)).mul (hP.2 t r))).1 (by
      simp only [map_sum, map_mul]
      refine congrFun (eq_zero_of_vecMul_eq_zero d (v := fun r => ∑ t, aeval G (pderiv t f) * aeval G (Q t r))
        (funext fun a => ?_)) r
      have := polynomial_expression_bound_map_of_monomials (G := G) (b := b) (aeval G P) (fun t r => aeval G (Q t r)) (fun t => tendsto_diagonal_of_uniform valuation_filtration_piece a (G t)) f
      simp only [p1, sub_self, row valuation_filtration_piece o k a, mul_zero, zero_sub] at this
      exact neg_eq_zero.1 (this.symm.trans (by simp [exists_monic_division_degree_bound]))) p z
    simpa only [map_sum, map_mul] using this
  · have := (hG j (Q (b s) r - if s = r then P else 0) ((hP.2 _ _).sub (by
      split_ifs; exacts [hP.1, isHomogeneous_zero _ _ _]))).1 (congrFun (eq_zero_of_vecMul_eq_zero d
        (v := fun r => aeval G (Q (b s) r - if s = r then P else 0)) (funext fun a => by
          simp only [vecMul, dotProduct, map_sub, sub_mul, Finset.sum_sub_distrib, apply_ite (aeval G), map_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, if_true]
          exact sub_eq_zero.2 (p1 _ a).symm)) r) p z
    rwa [map_sub, sub_eq_zero, apply_ite (eval p), map_zero] at this
theorem derivative_of_vanishing_curve {𝓕 : MvPolynomial ι ℂ → Prop} (gen : ∀ J : Ideal (MvPolynomial ι ℂ), (∀ f, 𝓕 f → (∀ p, Z p → eval p f = 0) → f ∈ J) →
      ∀ f, (∀ p, Z p → eval p f = 0) → f ∈ J) (x1 : ∀ p, Z p → (∀ f, 𝓕 f → (∀ p, Z p → eval p f = 0) →
      ∀ r, ∑ t, eval p (pderiv t f) * eval p (Q t r) = 0) ∧ ∀ s r, eval p (Q (b s) r) = if s = r then eval p P else 0) (t a)
    (al : ∃ e, ∃ f : MvPolynomial (Option (Fin (N + 1))) ℂ, f ≠ 0 ∧ f.IsHomogeneous e ∧ aeval (fun o : Option _ => G (o.elim t b)) f = 0) :
    aeval G P * tendsto_diagonal_of_uniform valuation_filtration_piece a (G t) = ∑ r, aeval G (Q t r) * tendsto_diagonal_of_uniform valuation_filtration_piece a (G (b r)) := sub_eq_zero.1 (by_contra fun q => by
  obtain ⟨e, f, pair_eq_code_of_equality, f1, f2⟩ := al
  obtain ⟨v, wed_100⟩ : ∃ v, v = fun t => aeval G P * tendsto_diagonal_of_uniform valuation_filtration_piece a (G t) - ∑ r, aeval G (Q t r) * tendsto_diagonal_of_uniform valuation_filtration_piece a (G (b r)) := ⟨_, rfl⟩
  refine pair_eq_code_of_equality (lift_unique_of_jacobian valuation_filtration_piece (v := v) (fun e f o k => ?_) (fun s => ?_) d (wed_100 ▸ q) e f f1 f2)
  · refine (gen ⟨⟨⟨{f | aeval G f = 0 ∧ exists_monic_division_degree_bound G v f = 0}, fun u w => ⟨by rw [map_add, u.1, w.1, add_zero],
      by rw [eventually_transform_add_1, u.2, w.2, add_zero]⟩⟩, map_zero _, by simp [exists_monic_division_degree_bound]⟩, fun g f u => ⟨by rw [smul_eq_mul, map_mul, u.1, mul_zero],
        by rw [smul_eq_mul, deriv_mul_eventually, u.1, u.2, mul_zero, zero_mul, add_zero]⟩⟩ (fun f u w => ⟨local_bound_matrix_image c hG w, ?_⟩) f ((hG e f o).1 k)).2
    rw [wed_100, polynomial_expression_bound_map_of_monomials (x := fun t => tendsto_diagonal_of_uniform valuation_filtration_piece a (G t)), algebraic_independent_of_adjoin_eq_top c hG _ (eventually_transform_add_1 G _) (fun _ _ o k => row valuation_filtration_piece o k a) w, mul_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun r _ => mul_eq_zero_of_left ?_ _
    simpa only [map_sum, map_mul] using local_bound_matrix_image c hG (f := ∑ t, pderiv t f * Q t r) fun p z => by
      simpa only [map_sum, map_mul] using (x1 p z).1 f u w r
  · have : ∀ r, aeval G (Q (b s) r) = if s = r then aeval G P else 0 := fun r => by
      have := local_bound_matrix_image c hG (f := Q (b s) r - if s = r then P else 0) fun p z => by
        rw [map_sub, (x1 p z).2, apply_ite (eval p), map_zero, sub_self]
      rwa [map_sub, sub_eq_zero, apply_ite (aeval G), map_zero] at this
    simp only [wed_100, this, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self])
end PolynomialMethods.weight_submonoid.BoundedMatrixComparison
