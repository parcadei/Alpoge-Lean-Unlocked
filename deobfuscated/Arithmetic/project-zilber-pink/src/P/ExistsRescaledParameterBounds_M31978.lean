import P.PowerSeriesEvaluationCondition_M24435
import P.IsDependentOverSetMono_M79974
import P.ArithmeticValuationConditionHolds_M06449
import P.PolynomialExpressionBoundMapOfMonomial_M75234
import P.InvariantSiegelFamily_M64941

set_option autoImplicit false
set_option pp.maxSteps 200
noncomputable section
namespace PolynomialMethods.K.admissible_parameter_pair
open MvPolynomial Filter Topology SignType Set AckermannBounds_1

theorem orbit_approximation_of_entry_bound {a b : ℝ} (h : a ≤ 0 ↔ b ≤ 0) (k : 0 ≤ a ↔ 0 ≤ b) : sign a = sign b := by
  rcases lt_trichotomy a 0 with c | c | c
  · rw [sign_neg c, sign_neg (lt_of_not_ge fun e => c.not_ge (k.2 e))]
  · rw [c, le_antisymm (h.1 c.le) (k.1 c.ge)]
  · rw [sign_pos c, sign_pos (lt_of_not_ge fun e => c.not_ge (h.2 e))]
theorem valuation_subring_le_of_center_le {a b c d : ℝ} (h : sign (a - b) = sign (c - d)) : a ≤ b ↔ c ≤ d := by
  rw [← sub_nonpos, ← sign_nonpos_iff, h, sign_nonpos_iff, sub_nonpos]
theorem exists_quartic_duplication_matrix : estimate_le_of_index_le.Core (K := ℝ) (K' := ℝ) (· ≤ ·) (· ≤ ·) := fun d S f ok b => by
  have l : d + 2 + 3 * (d * (d + 1)) ≤ ack 4 (ack 4 d) := by
    refine le_trans ?_ ((span_bound_le_double_ack d).trans (ack_le_ack (by omega) (ack_le_ack (by omega) le_rfl)))
    rcases d with _ | d
    · decide
    · exact le_trans (by nlinarith [Nat.zero_le (d ^ 3), Nat.zero_le (d ^ 2)]) (pow_le_span_bounded_monomials (a := d + 1 + 2) (b := 3) le_rfl (by omega))
  obtain ⟨b', h⟩ := finite_closure_of_mul_sub_mul d (fun m => estimate_le_of_index_le.is_algebraic_of_mem_adjoin_1 (d + 2 + 3 * m) S) (fun _ => estimate_le_of_index_le.finite_subspace_divisor_data f) (fun _ _ l _ a => estimate_le_of_index_le.up a (by omega))
    (fun k l => estimate_le_of_index_le.up (estimate_le_of_index_le.linear_differential_operator_identity k) (by omega)) (fun m x a y b z c w e => estimate_le_of_index_le.up (estimate_le_of_index_le.fg_adjoin_and_is_transcendence_basis (estimate_le_of_index_le.mul a b) (estimate_le_of_index_le.mul c e)) (by omega))
    (fun x a => orbit_approximation_of_entry_bound (ok x (estimate_le_of_index_le.up a l) 0 estimate_le_of_index_le.annihilate_creation_prod_of_vanish) (ok 0 estimate_le_of_index_le.annihilate_creation_prod_of_vanish x (estimate_le_of_index_le.up a l))) b
  refine ⟨b', forall_mem_image.2 fun P p => forall_mem_image.2 fun Q q => valuation_subring_le_of_center_le ?_⟩
  simpa using h (P - Q) (estimate_le_of_index_le.is_polynomial_map.fg_adjoin_and_is_transcendence_basis p q).1 fun k => estimate_le_of_index_le.up ((estimate_le_of_index_le.is_polynomial_map.fg_adjoin_and_is_transcendence_basis p q).2 k) (by omega)

theorem bilinear_span_mem {α β : Type} {A : Set α} {f : α → Set β} {m n : ℕ} (h : A.encard ≤ m) (k : ∀ a ∈ A, (f a).encard ≤ n) :
    (⋃ a ∈ A, f a).encard ≤ (m * n : ℕ) := by
  refine le_trans ?_ ((mul_le_mul_left h (n : ℕ∞)).trans_eq (Nat.cast_mul m n).symm)
  have := finite_of_encard_le_coe h
  clear h
  induction A, this using Finite.induction_on with
  | empty => simp
  | insert i _ ih =>
    rw [biUnion_insert, encard_insert_of_notMem i, add_mul, one_mul, add_comm]
    exact (encard_union_le _ _).trans (add_le_add (k _ (.inl rfl)) (ih fun a m => k a (.inr m)))
theorem encard_le_pow_of_inj_on {α β ι : Type} [Fintype ι] {A : Set α} {B : Set β} {m : ℕ} (f : β → ι → α) (h : A.encard ≤ m) (k : ∀ b ∈ B, ∀ i, f b i ∈ A)
    (i : InjOn f B) : B.encard ≤ (m ^ Fintype.card ι : ℕ) := by
  refine (encard_le_encard_of_injOn (t := univ.pi fun _ => A) (fun b m i _ => k b m i) i).trans ?_
  rw [encard_pi_eq_prod_encard, Finset.prod_const, Nat.cast_pow]
  exact pow_le_pow_left' h _
theorem exists_integer_approximation {p : Polynomial ℝ} {n : ℕ} (z : p ≠ 0) (d : p.natDegree ≤ n) : {t | p.eval t = 0}.encard ≤ n :=
  (encard_le_encard (t := p.roots.toFinset) fun t m => by simpa [z] using m).trans (by
    rw [encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.2 ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans d)))
theorem encard_dependent_reals_le (s : ℕ) : {z : ℝ | is_dependent_over_set s z}.encard ≤ exists_uniform_valuation_bound_of_is_algebraic^[3] s := by
  have a := encard_le_pow_of_inj_on (A := Icc (-s : ℤ) s) (B := {P : Polynomial ℤ | P ≠ 0 ∧ P.natDegree ≤ s ∧ ∀ i, |P.coeff i| ≤ s}) (m := exists_uniform_valuation_bound_of_is_algebraic s)
    (fun P (i : Fin (s + 1)) => P.coeff i) (by
      rw [← Finset.coe_Icc, encard_coe_eq_coe_finsetCard, Int.card_Icc]
      exact Nat.cast_le.2 (le_trans (show _ ≤ 2 * (s + 2) by omega) ((Nat.mul_le_mul_right _ (by omega)).trans (reduced_gram_coordinate_bound s))))
    (fun P m i => abs_le.1 (m.2.2 i)) fun _ a _ b e =>
      (Polynomial.ext_iff_natDegree_le a.2.1 b.2.1).2 fun i l => congrFun e ⟨i, Nat.lt_succ_of_le l⟩
  refine le_trans (encard_le_encard fun z (⟨P, h⟩ : is_dependent_over_set s z) => mem_biUnion (x := P) (by exact ⟨h.1, h.2.1, h.2.2.1⟩)
    (by exact (Polynomial.eval_map_algebraMap P z).trans h.2.2.2)) ((bilinear_span_mem a fun P m => exists_integer_approximation ((Polynomial.map_ne_zero_iff
      (algebraMap ℤ ℝ).injective_int).2 m.1) (Polynomial.natDegree_map_le.trans m.2.1)).trans (Nat.cast_le.2 ?_))
  have := translated_subobject_le s
  exact mat_101 (x := exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic s)) (pow_le_span_bounded_monomials (by omega) (by simp; omega)) (le_iterate_bounded_step 2 s)
variable {σ τ : Type} {R R' : ℕ} {x y z : σ → ℝ} {P Q : MvPolynomial σ ℝ} {c t : ℝ}
theorem support_exponent_le_of_total_degree_le (h : P.totalDegree ≤ R) {m : σ →₀ ℕ} (k : m ∈ P.support) (i : σ) : m i ≤ R :=
  (monomial_le_degreeOf i k).trans ((degreeOf_le_totalDegree P i).trans h)
theorem encard_zero_free_polynomials_le [Fintype σ] (n : Fintype.card σ ≤ R) : {P : MvPolynomial σ ℝ | ZeroFreePolydisc R P}.encard ≤ exists_uniform_valuation_bound_of_is_algebraic^[4] R := by
  classical
  refine (encard_le_pow_of_inj_on (fun P (m : σ → Fin (R + 1)) => P.coeff (Finsupp.equivFunOnFinite.symm fun i => m i)) (encard_dependent_reals_le R) (fun P h _ => h.2 _)
    fun P a Q b e => MvPolynomial.ext _ _ fun m => ?_).trans (Nat.cast_le.2 ?_)
  · by_cases l : ∀ i, m i ≤ R
    · simpa using congrFun e fun i => ⟨m i, Nat.lt_succ_of_le (l i)⟩
    · rw [notMem_support_iff.1 fun k => l (support_exponent_le_of_total_degree_le a.1 k), notMem_support_iff.1 fun k => l (support_exponent_le_of_total_degree_le b.1 k)]
  · have := (card_fin_functions_le n).trans (le_iterate_bounded_step 2 (exists_uniform_valuation_bound_of_is_algebraic R))
    exact pow_le_span_bounded_monomials (x := exists_uniform_valuation_bound_of_is_algebraic^[3] R) (by omega) (this.trans (Nat.le_add_right _ _))

def E (R : ℕ) (x y : σ → ℝ) : Prop := ∀ P Q, ZeroFreePolydisc R P → ZeroFreePolydisc R Q → (eval x P ≤ eval x Q ↔ eval y P ≤ eval y Q)
theorem E.mono (h : E R' x y) (l : R ≤ R') : E R x y := fun P Q p q => h P Q (closed_projective_embedding_mono p l) (closed_projective_embedding_mono q l)
theorem E.symm (h : E R x y) : E R y x := fun P Q p q => (h P Q p q).symm
theorem E.trans (h : E R x y) (k : E R y z) : E R x z := fun P Q p q => (h P Q p q).trans (k P Q p q)
theorem E.eq (h : E R x y) (p : ZeroFreePolydisc R P) (q : ZeroFreePolydisc R Q) (e : eval x P = eval x Q) : eval y P = eval y Q :=
  le_antisymm ((h P Q p q).1 e.le) ((h Q P q p).1 e.ge)
theorem zero_free_polydisc_zero_iff (p : ZeroFreePolydisc R P) : ZeroFreePolydisc R (0 : MvPolynomial τ ℝ) := ⟨R.zero_le, fun _ => zero_is_dependent (projective_scaling_pos (p.2 0))⟩
theorem E.comp (h : E R x y) {f : τ → σ} (i : Function.Injective f) {x' y' : τ → ℝ} (a : ∀ j, x (f j) = x' j) (b : ∀ j, y (f j) = y' j) :
    E R x' y' := fun P Q p q => by
  have k : ∀ P : MvPolynomial τ ℝ, ZeroFreePolydisc R P → ZeroFreePolydisc R (rename f P) := fun P p => ⟨(totalDegree_rename_le _ _).trans p.1, fun m => by
    by_cases z : (rename f P).coeff m = 0
    · exact z ▸ zero_is_dependent (projective_scaling_pos (p.2 0))
    · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ z
      exact coeff_rename_mapDomain f i P u ▸ p.2 u⟩
  simpa only [eval_rename, show x ∘ f = x' from funext a, show y ∘ f = y' from funext b] using h _ _ (k P p) (k Q q)
theorem zero_free_polydisc_sub (p : ZeroFreePolydisc R P) (q : ZeroFreePolydisc R Q) (l : 2 ≤ R) : ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[8] R) (P - Q) :=
  ⟨(totalDegree_sub P Q).trans ((max_le p.1 q.1).trans (le_iterate_bounded_step 8 R)), fun m => by
    simpa [sub_eq_add_neg] using dependent_add_1 (is_dependent_over_set_mono_1 (p.2 m) (le_iterate_bounded_step 4 R)) (dependent_mul (exists_int_eq_coordinate (c := -1) (by simp; omega) (by omega)) (q.2 m) l)
      (l.trans (le_iterate_bounded_step 4 R))⟩
theorem sta_101 (l : 2 ≤ R) (h : ∀ D, ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[8] R) D → sign (eval x D) = sign (eval y D)) : E R x y := fun P Q p q =>
  valuation_subring_le_of_center_le (by simpa using h _ (zero_free_polydisc_sub p q l))
theorem exists_rescaled_parameter_bounds (b : ContainsSpecialLinear_1 R) : 2 ≤ R := le_trans (by omega) b

theorem exists_principal_prime_above (l : 2 ≤ R) {u u' : ℝ} (h : (exists_uniform_valuation_bound_of_is_algebraic^[10] R : ℕ) ≤ t) (a : t ^ exists_uniform_valuation_bound_of_is_algebraic^[10] R ≤ u) (b : t ^ exists_uniform_valuation_bound_of_is_algebraic^[10] R ≤ u') :
    E R (Sum.elim (fun _ : Unit => t) fun _ : Unit => u) (Sum.elim (fun _ => t) fun _ => u') := sta_101 l fun D d => by
  rw [show exists_uniform_valuation_bound_of_is_algebraic^[10] R = exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic^[8] R)) from rfl] at h a b
  have s2 := l.trans (le_iterate_bounded_step 8 R)
  generalize exists_uniform_valuation_bound_of_is_algebraic^[8] R = s at *
  rcases eq_or_ne D 0 with rfl | z
  · simp
  obtain ⟨i, m, M⟩ := D.support.exists_max_image (fun m => toLex (m (.inr ()), m (.inl ()))) (support_nonempty.2 z)
  have mul_vec_eq_zero_of_det_ne_zero := reduced_gram_coordinate_bound s
  have determinant_product_equations_of_pos := reduced_gram_coordinate_bound (exists_uniform_valuation_bound_of_is_algebraic s)
  have t1 : 1 ≤ t := le_trans (by exact_mod_cast by nlinarith) h
  have A := fun m => ValuedSubfields_1.arithmetic_valuation_condition_holds s _ (ValuedSubfields_1.dependent_map Complex.ofRealHom (d.2 m))
  have k : ∀ u, t ^ exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic s) ≤ u → sign (eval (Sum.elim (fun _ : Unit => t) fun _ : Unit => u) D) = sign (D.coeff i) := fun u a => by
    have u1 : 1 ≤ u := (one_le_pow₀ t1).trans a
    rw [eval_eq']
    refine prime_quotient_substitution_relations (M := s + 1) (B := t) m (fun j => Finset.prod_pos fun o _ => pow_pos (by rcases o with _ | _ <;> simp <;> linarith) _)
      (fun j n e => ?_) (fun j => by simpa using (A j).1) (by simpa using (A i).2.1 (by simpa using m)) (lt_of_lt_of_le ?_ h)
    · simp only [Fintype.prod_sum_type, Finset.univ_unique, Finset.prod_singleton, Sum.elim_inl, Sum.elim_inr, PUnit.default_eq_unit]
      rw [← mul_assoc, ← pow_succ']
      rcases Prod.Lex.toLex_le_toLex.1 (M j n) with o | o
      · have := support_exponent_le_of_total_degree_le d.1 n (.inl ())
        exact (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ t1 (by nlinarith)).trans a) (by positivity)).trans ((pow_succ' _ _).ge.trans
          ((pow_le_pow_right₀ u1 o).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ t1))))
      · rw [show j (.inr ()) = i (.inr ()) from o.1]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ t1 (lt_of_le_of_ne o.2 fun w => e (Finsupp.ext fun
          | .inl _ => w
          | .inr _ => o.1))) (by positivity)
    · have := support_card_and_exponents_le (σ := Unit ⊕ Unit) (by simpa using s2) d.1
      exact_mod_cast (Nat.mul_le_mul this (show (s + 1) * (s + 1) ≤ exists_uniform_valuation_bound_of_is_algebraic s by nlinarith)).trans_lt (by nlinarith)
  rw [k u a, k u' b]
theorem difference_eq_sum_self_pairings : power_series_local_valuation_condition := fun R b => ⟨fun S d f u l => by
    obtain ⟨u', s, a⟩ := (f.and_eventually (eventually_ge_atTop _)).exists
    refine d () u' () u ((exists_principal_prime_above (exists_rescaled_parameter_bounds b) le_rfl a (le_trans ?_ l)).comp Sum.inr_injective (fun _ => rfl) fun _ => rfl) s
    exact_mod_cast (pow_le_span_bounded_monomials (x := exists_uniform_valuation_bound_of_is_algebraic^[10] R) (by omega) (by omega)).trans (special_linear_small_rank (k := 11) b), fun S d t l f u m => by
    obtain ⟨u', s, a⟩ := (f.and_eventually (eventually_ge_atTop _)).exists
    have k := special_linear_small_rank (k := 10) b
    have h := (Nat.cast_le.2 k).trans l
    exact d () (t, u') () (t, u) (exists_principal_prime_above (exists_rescaled_parameter_bounds b) h a ((pow_le_pow_right₀ (le_trans (by
      exact_mod_cast one_le_two.trans ((exists_rescaled_parameter_bounds b).trans (le_iterate_bounded_step 10 R))) h) k).trans m)) s⟩
end PolynomialMethods.K.admissible_parameter_pair
