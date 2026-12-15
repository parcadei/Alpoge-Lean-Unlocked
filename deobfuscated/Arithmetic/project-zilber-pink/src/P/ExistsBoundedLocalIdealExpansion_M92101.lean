import P.LeExpandedBoundOfLevelLe_M09462
import P.ContDiffAndPolynomialOfLinearGenerator_M02065

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.Z.PolynomialMatrixSpaces
open MvPolynomial Finset PolynomialMethods.AckermannBounds_1 Matrix
open scoped Classical
variable {α β σ : Type} [WeightedAutomorphyFactor ℂ α] [WeightedAutomorphyFactor ℂ β] [Fintype σ] {R R' N : ℕ} {f g : α → ℂ} {a a' : α} {w w' : period_point_functional.W}

def indexed_substitution_condition (R : ℕ) (f : α → ℂ) : Prop := ∃ P, ZeroFreePolydisc R P ∧ ∀ a, f a = ev a P
theorem indexed_substitution_condition.mono (h : indexed_substitution_condition R f) (l : R ≤ R') : indexed_substitution_condition R' f := h.imp fun _ h => ⟨closed_projective_embedding_mono h.1 l, h.2⟩
theorem indexed_substitution_condition.co (l : 1 ≤ R) (j : WeightedAutomorphyFactor.ι ℂ α) : indexed_substitution_condition R fun a : α => WeightedAutomorphyFactor.e a j := ⟨X j, zero_free_polydisc_variable l j, fun _ => (eval_X j).symm⟩
theorem indexed_substitution_condition.exists_bounded_local_ideal_expansion (l : 1 ≤ R) : indexed_substitution_condition R fun _ : α => 0 := ⟨C 0, zero_free_polydisc_const (zero_is_dependent l), fun _ => (eval_C 0).symm⟩
theorem indexed_substitution_condition.eq (h : indexed_substitution_condition R f) (h' : indexed_substitution_condition R g) (q : Eqv period_point_functional R w a w' a') : f a = g a ↔ f a' = g a' := by
  obtain ⟨P, p, e⟩ := h
  obtain ⟨Q, p', e'⟩ := h'
  rw [e a, e a', e' a, e' a']
  exact q P Q p p'
theorem bounded_automorphy_exists (finite_closure_of_mul_sub_mul : K.number_field_valuation_condition_21) (b : ContainsSpecialLinear_1 R) (n : smooth_transition_chain_rule ℂ α ≤ R) (n' : smooth_transition_chain_rule ℂ β ≤ R) {S : α × β → Prop} (h : bounded_automorphy_condition R S) :
    bounded_automorphy_condition (A 1 R) fun a => ∃ y, S (a, y) := fun w a w' a' q ⟨y, k⟩ => (finite_closure_of_mul_sub_mul α β R b n n' w a w' a' q y).imp fun _ e => h _ _ _ _ e k
variable (n : smooth_transition_chain_rule ℂ α ≤ R) (l : 2 ≤ R)
include n l
theorem indexed_substitution_condition.mul (h : indexed_substitution_condition R f) (h' : indexed_substitution_condition R g) : indexed_substitution_condition (exists_uniform_valuation_bound_of_is_algebraic^[8] R) fun a => f a * g a :=
  let ⟨P, p, e⟩ := h; let ⟨Q, p', e'⟩ := h'; ⟨P * Q, zero_free_polydisc_mul_1 n p p' l, fun a => (congrArg₂ (· * ·) (e a) (e' a)).trans (map_mul (eval _) P Q).symm⟩
variable (n' : Fintype.card σ ≤ R) {v : α → σ → ℂ} (wed_100 : ∀ j, indexed_substitution_condition R (v · j))
include n' wed_100
theorem indexed_substitution_condition.ev {T : MvPolynomial σ ℂ} (t : ZeroFreePolydisc R T) : indexed_substitution_condition (exists_uniform_valuation_bound_of_is_algebraic^[28] R) fun a => eval (v a) T := by
  choose P p e using wed_100
  exact ⟨bind₁ P T, zero_free_polydisc_bind_1 n n' l p t, fun a => ((eval₂Hom_bind₁ (RingHom.id ℂ) _ P T).trans
    (congrArg (eval₂Hom (RingHom.id ℂ) · T) (funext fun j => (e j a).symm))).symm⟩
theorem indexed_substitution_condition.cont_diff_and_polynomial_of_linear_generators (k : N ≤ R) {c : α → (σ → Fin (N + 1)) → ℂ} (hc : ∀ m, indexed_substitution_condition R (c · m)) :
    indexed_substitution_condition (exists_uniform_valuation_bound_of_is_algebraic^[28] R) fun a => eval (v a) (cont_diff_and_polynomial_of_linear_generators N (c a)) := by
  choose P p e using wed_100
  choose Q p' e' using hc
  refine ⟨∑ m, Q m * ∏ j, P j ^ (m j).1, monomial_sum_bound (R := exists_uniform_valuation_bound_of_is_algebraic^[24] R) (le_trans ?_ (iterate_le_iterate_of_le (k := 1) (by omega) R)) fun m _ =>
    zero_free_polydisc_mul_1 (R := exists_uniform_valuation_bound_of_is_algebraic^[16] R) (n.trans (le_iterate_bounded_step _ _)) (closed_projective_embedding_mono (p' m) (le_iterate_bounded_step _ _)) (polynomial_bounds_prod (R := exists_uniform_valuation_bound_of_is_algebraic^[8] R) (n.trans (le_iterate_bounded_step _ _))
      (n'.trans (le_iterate_bounded_step _ _)) fun j _ => ?_) (l.trans (le_iterate_bounded_step _ _)), fun a => ?_⟩
  · rw [card_univ, Fintype.card_fun, Fintype.card_fin]; exact pow_le_span_bounded_monomials (x := R) (by omega) (by omega)
  · simpa only [prod_const, card_range] using polynomial_bounds_prod n (s := range (m j)) ((card_range _).trans_le (by omega)) fun _ _ => p j
  · simp only [special_dimension_at_place, PolynomialMethods.ev, map_sum, map_mul, map_prod, map_pow, eval_C, eval_X] at e e' ⊢
    simp only [e, e']
omit n l wed_100 in
theorem exists_adjoin_coeffs_of_valuation_cover (he : K.polynomial_matrix_kernel_and_preimage_bounds) (b : ContainsSpecialLinear_1 R) {I : Ideal (MvPolynomial σ ℂ)} (h : I = Ideal.span {f ∈ I | f.totalDegree ≤ R}) (i : σ)
    {B : MvPolynomial σ ℂ} (m : 1 - X i * B ∈ I) : ∃ B, B.totalDegree ≤ A 2 R ∧ 1 - X i * B ∈ I := by
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, f, f1, f2⟩ := exists_finite_bihomogeneous_relations {f ∈ I | f.totalDegree ≤ R} fun f m => m.2
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 (f2 (h.le m))
  have r := le_expanded_bound_of_level_le 1 R
  have e : ∀ y : Option (Fin k) → MvPolynomial σ ℂ, ((of fun (_ : Unit) (o : Option (Fin k)) => o.elim (X i) f) *ᵥ y) () =
      X i * y none + ∑ j, y (some j) * f j := fun y => by simp [mulVec, dotProduct, mul_comm]
  have e1 : ((of fun (_ : Unit) (o : Option (Fin k)) => o.elim (X i) f) *ᵥ fun o => o.elim B g) () = 1 :=
    (e _).trans ((congrArg _ hg).trans (add_sub_cancel _ _))
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := (he ℂ σ Unit (Option (Fin k)) (A 1 R) (of fun _ o => o.elim (X i) f) (le_trans b r) (n'.trans r) (by
    have := shifted_commutator_sandwich_eq_zero.trans (pow_le_span_bounded_monomials (x := R) (by omega) (by omega))
    have := reduced_gram_coordinate_bound (exists_uniform_valuation_bound_of_is_algebraic R)
    rw [Fintype.card_option, Fintype.card_fin]
    exact le_trans (show _ ≤ exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic R) by nlinarith) (special_linear_small_rank (k := 2) b)) (by
      rintro _ (_ | j)
      exacts [(totalDegree_X i).trans_le (le_trans (le_trans (by omega) (show 65536 ≤ R from b)) r), (f1 j).2.trans r])).2
    (fun o => o.elim B g) 0 fun _ => (congrArg totalDegree e1).trans_le totalDegree_one.le
  refine ⟨y none, (y2 none).trans_eq ((mul_one _).trans (iterate_bound_add 1 1 R)), ?_⟩
  rw [← e1, ← mixed_anticommutator_eq_scaled_delta, e, add_sub_cancel_left]
  exact sum_mem fun j _ => I.mul_mem_left _ (f1 j).1

end PolynomialMethods.Z.PolynomialMatrixSpaces
