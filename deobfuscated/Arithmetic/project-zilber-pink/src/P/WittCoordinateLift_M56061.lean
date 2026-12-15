import P.BoundedProjectionData_M33457
import P.TangentFinrankEqTrdegOfAdjoinEqTop_M02680

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.polynomial_ideal_degree_condition
open Matrix MvPolynomial Function
open is_admissible_matrix.galois_equivariant_correspondence_growth (polynomial_intertwine_of_linear)
variable {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {s : ℕ}

section
variable (L : Set K)
def BoundedProductRing : Subalgebra ℚ K := (aeval (Subtype.val : L → K)).range
def cont_diff_and_polynomial_of_linear_generators (a : K) : MvPolynomial L ℚ := invFun (aeval (R := ℚ) (Subtype.val : L → K)) a
variable {L}
def ev (y : L → F) (a : K) : F := aeval y (cont_diff_and_polynomial_of_linear_generators L a)
def WittCoordinateLift (y : L → F) : Prop := ∀ P : MvPolynomial L ℚ, aeval (Subtype.val : L → K) P = 0 → aeval y P = 0
variable {y : L → F} {a b : K}
lemma aeval_representative_eq_self (h : a ∈ BoundedProductRing L) : aeval Subtype.val (cont_diff_and_polynomial_of_linear_generators L a) = a := invFun_eq h
lemma mem_generated_algebra_iff_aeval (h : a ∈ L) : a ∈ BoundedProductRing L := ⟨X ⟨a, h⟩, aeval_X _ _⟩
lemma WittCoordinateLift.cont_diff_and_polynomial_of_linear_generators (h : WittCoordinateLift y) (P : MvPolynomial L ℚ) : ev y (aeval Subtype.val P) = aeval y P :=
  sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h _ (by rw [map_sub, aeval_representative_eq_self (a := aeval Subtype.val P) ⟨P, rfl⟩, sub_self])))
lemma WittCoordinateLift.val (h : WittCoordinateLift y) (a : L) : ev y a.1 = y a := by simpa using h.cont_diff_and_polynomial_of_linear_generators (X a)
lemma WittCoordinateLift.comp (h : WittCoordinateLift y) {σ : Type} {x : σ → K} (m : ∀ i, x i ∈ BoundedProductRing L) (G : MvPolynomial σ ℚ) :
    ev y (aeval x G) = aeval (fun i => ev y (x i)) G := by
  have := polynomial_intertwine_of_linear (aeval (R := ℚ) (Subtype.val : L → K)) (fun i => polynomial_ideal_degree_condition.cont_diff_and_polynomial_of_linear_generators L (x i)) G
  simp only [aeval_representative_eq_self (m _)] at this
  rw [show aeval x G = _ from this, h.cont_diff_and_polynomial_of_linear_generators]
  exact (polynomial_intertwine_of_linear (aeval y) _ G).symm
lemma WittCoordinateLift.mul (h : WittCoordinateLift y) (ha : a ∈ BoundedProductRing L) (hb : b ∈ BoundedProductRing L) : ev y (a * b) = ev y a * ev y b := by
  have := h.cont_diff_and_polynomial_of_linear_generators (polynomial_ideal_degree_condition.cont_diff_and_polynomial_of_linear_generators L a * polynomial_ideal_degree_condition.cont_diff_and_polynomial_of_linear_generators L b)
  rwa [map_mul, map_mul, aeval_representative_eq_self ha, aeval_representative_eq_self hb] at this
lemma WittCoordinateLift.dot_singleton_coordinate (h : WittCoordinateLift y) {σ : Type} [Fintype σ] {x x' : σ → K} (m : ∀ i, x i ∈ BoundedProductRing L) (m' : ∀ i, x' i ∈ BoundedProductRing L) :
    ev y (∑ i, x i * x' i) = ∑ i, ev y (x i) * ev y (x' i) := by
  have := h.cont_diff_and_polynomial_of_linear_generators (∑ i, polynomial_ideal_degree_condition.cont_diff_and_polynomial_of_linear_generators L (x i) * polynomial_ideal_degree_condition.cont_diff_and_polynomial_of_linear_generators L (x' i))
  simp only [map_sum, map_mul, aeval_representative_eq_self (m _), aeval_representative_eq_self (m' _)] at this
  exact this
lemma WittCoordinateLift.det (h : WittCoordinateLift y) {M : Matrix (Fin s) (Fin s) K} (m : ∀ i j, M i j ∈ BoundedProductRing L) :
    ev y M.det = (of fun i j => ev y (M i j)).det := by
  have := h.comp (x := fun p : Fin s × Fin s => M p.1 p.2) (fun p => m _ _) (mvPolynomialX _ _ ℚ).det
  rw [AlgHom.map_det, AlgHom.map_det, mvPolynomialX_mapMatrix_aeval] at this
  exact this.trans (congrArg Matrix.det (mvPolynomialX_mapMatrix_aeval ℚ (of fun i j => ev y (M i j))))
end

structure NormalizedMultiplicativeWeight (R : Subalgebra ℚ K) (v : K → ℝ) : Prop where
  nn : ∀ a, 0 ≤ v a
  zero : v 0 = 0
  one : v 1 = 1
  neg : v (-1) = 1
  mul : ∀ a ∈ R, ∀ b ∈ R, v (a * b) = v a * v b
lemma WittCoordinateLift.eigenvalue_valuation_eq_of_integral_left_mul {L : Set K} {y : L → F} (h : WittCoordinateLift y) (u : AbsoluteValue F ℝ) : NormalizedMultiplicativeWeight (BoundedProductRing L) fun a => u (ev y a) :=
  ⟨fun _ => u.nonneg _, by simpa using h.cont_diff_and_polynomial_of_linear_generators 0, by simpa using congrArg u (h.cont_diff_and_polynomial_of_linear_generators 1), by simpa using congrArg u (h.cont_diff_and_polynomial_of_linear_generators (-1)),
    fun a ha b hb => by rw [h.mul ha hb, map_mul]⟩
variable {R : Subalgebra ℚ K} {v : K → ℝ}
lemma NormalizedMultiplicativeWeight.witt_filtration_finset_prod (V : NormalizedMultiplicativeWeight R v) {ι : Type} (t : Finset ι) {x : ι → K} (m : ∀ i, x i ∈ R) : v (∏ i ∈ t, x i) = ∏ i ∈ t, v (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using V.one
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, V.mul _ (m i) _ (prod_mem fun i _ => m i), ih]
lemma NormalizedMultiplicativeWeight.pow (V : NormalizedMultiplicativeWeight R v) {a : K} (m : a ∈ R) (n : ℕ) : v (a ^ n) = v a ^ n := by
  simpa using V.witt_filtration_finset_prod (Finset.range n) fun _ => m
lemma NormalizedMultiplicativeWeight.exi_104 (V : NormalizedMultiplicativeWeight R v) {a : K} (m : a ∈ R) (m' : a⁻¹ ∈ R) : v a⁻¹ = (v a)⁻¹ := by
  by_cases h : a = 0
  · simp [h, V.zero]
  exact eq_inv_of_mul_eq_one_right (by rw [← V.mul _ m _ m', mul_inv_cancel₀ h, V.one])

variable (δ : Fin s → Derivation ℚ K K)
def transform_bivariate (x : Fin s → K) : K := (of fun a b => δ a (x b)).det
def deriv_eval_eq_sum_linear_coeff_mul_deriv (x : Fin s → K) (b : Fin s) (q : K) : K := transform_bivariate δ (update x b q) / transform_bivariate δ x
def exists_uniform_valuation_bound_of_is_algebraic (x : Fin s → K) : List (Fin s) → K → K
  | [], q => q
  | b :: l, q => deriv_eval_eq_sum_linear_coeff_mul_deriv δ x b (exists_uniform_valuation_bound_of_is_algebraic x l q)
def iterated_ratio_closure (L₀ : Set K) : ℕ → Set K
  | 0 => L₀
  | n + 1 => iterated_ratio_closure L₀ n ∪ Set.image2 (fun x x' => transform_bivariate δ x / transform_bivariate δ x') {x | ∀ a, x a ∈ iterated_ratio_closure L₀ n} {x | ∀ a, x a ∈ iterated_ratio_closure L₀ n}
structure RationalBoxApproximation (L₀ : Set K) (w : Fin s → K) : Prop where
  fin : L₀.Finite
  inv : ∀ a ∈ L₀, a⁻¹ ∈ L₀
  mem : ∀ a, w a ∈ L₀
  dual : (of fun a b => δ a (w b)) = 1
def Top (L₀ : Set K) (v : K → ℝ) (n : ℕ) (x : Fin s → K) : Prop := (∀ a, x a ∈ iterated_ratio_closure δ L₀ n ∧ v (x a) ≤ 1) ∧
  ∀ x' : Fin s → K, (∀ a, x' a ∈ iterated_ratio_closure δ L₀ n) → v (transform_bivariate δ x') ≤ v (transform_bivariate δ x) * ∏ a, max 1 (v (x' a)) ^ 2
variable {δ} {L₀ : Set K} {w x x' : Fin s → K} {n : ℕ} {q : K}
lemma mono : Monotone (iterated_ratio_closure δ L₀) := monotone_nat_of_le_succ fun _ => Set.subset_union_left
lemma local_integrality_bound (h : ∀ a, x a ∈ iterated_ratio_closure δ L₀ n) (h' : ∀ a, x' a ∈ iterated_ratio_closure δ L₀ n) : transform_bivariate δ x / transform_bivariate δ x' ∈ iterated_ratio_closure δ L₀ (n + 1) :=
  .inr ⟨x, h, x', h', rfl⟩
lemma update_mem_iterated_ratio_closure (h : ∀ a, x a ∈ iterated_ratio_closure δ L₀ n) (hq : q ∈ iterated_ratio_closure δ L₀ n) (b a : Fin s) : update x b q a ∈ iterated_ratio_closure δ L₀ n := by
  rw [update_apply]; split_ifs; exacts [hq, h a]
lemma pderiv_mem (h : ∀ a, x a ∈ iterated_ratio_closure δ L₀ n) (hq : q ∈ iterated_ratio_closure δ L₀ n) (b : Fin s) : deriv_eval_eq_sum_linear_coeff_mul_deriv δ x b q ∈ iterated_ratio_closure δ L₀ (n + 1) :=
  local_integrality_bound (update_mem_iterated_ratio_closure h hq b) h
lemma iterate_mem_ratio_closure (h : ∀ a, x a ∈ iterated_ratio_closure δ L₀ n) (hq : q ∈ iterated_ratio_closure δ L₀ n) : ∀ l, exists_uniform_valuation_bound_of_is_algebraic δ x l q ∈ iterated_ratio_closure δ L₀ (n + l.length)
  | [] => hq
  | b :: l => pderiv_mem (fun a => mono (Nat.le_add_right _ _) (h a)) (iterate_mem_ratio_closure h hq l) b
lemma derivative_chart_column (h : transform_bivariate δ x ≠ 0) (b : Fin s) (q : K) : deriv_eval_eq_sum_linear_coeff_mul_deriv δ x b q = ((of fun a b => δ a (x b))⁻¹ *ᵥ fun a => δ a q) b := by
  have := congrFun (det_smul_inv_mulVec_eq_cramer (of fun a b => δ a (x b)) (fun a => δ a q) h.isUnit) b
  rw [deriv_eval_eq_sum_linear_coeff_mul_deriv, div_eq_iff h, mul_comm]
  refine Eq.trans (congrArg det ?_) this.symm
  ext a c
  rw [updateCol_apply, of_apply, update_apply]; split_ifs <;> rfl
lemma flat_condition_transpose (p : Fin s → Prop) [DecidablePred p] (x : Fin s → K) :
    transform_bivariate δ x = (∏ a, if p a then -1 * x a ^ 2 else 1) * transform_bivariate δ fun a => if p a then (x a)⁻¹ else x a := by
  rw [transform_bivariate, transform_bivariate, ← det_mul_row]
  refine congrArg det (Matrix.ext fun a b => ?_)
  simp only [of_apply]
  split_ifs
  · simpa using (δ a).leibniz_inv (x b)⁻¹
  · rw [one_mul]
lemma Top.le (t : Top δ L₀ v n x) (h : ∀ a, x' a ∈ iterated_ratio_closure δ L₀ n ∧ v (x' a) ≤ 1) : v (transform_bivariate δ x') ≤ v (transform_bivariate δ x) := by
  simpa [max_eq_left (h _).2] using t.2 x' fun a => (h a).1

variable (S : RationalBoxApproximation δ L₀ w)
include S
lemma RationalBoxApproximation.arithmetic_matrix_domain_of_action : ∀ n, (iterated_ratio_closure δ L₀ n).Finite
  | 0 => S.fin
  | n + 1 => (RationalBoxApproximation.arithmetic_matrix_domain_of_action n).union ((Set.Finite.pi' fun _ => RationalBoxApproximation.arithmetic_matrix_domain_of_action n).image2 _ (Set.Finite.pi' fun _ => RationalBoxApproximation.arithmetic_matrix_domain_of_action n))
lemma RationalBoxApproximation.inv' : ∀ n, ∀ a ∈ iterated_ratio_closure δ L₀ n, a⁻¹ ∈ iterated_ratio_closure δ L₀ n
  | 0, a, h => S.inv a h
  | n + 1, a, .inl h => .inl (RationalBoxApproximation.inv' n a h)
  | _ + 1, _, .inr ⟨_, h, _, h', e⟩ => by rw [← e, inv_div]; exact local_integrality_bound h' h
lemma RationalBoxApproximation.mem' (n : ℕ) (a : Fin s) : w a ∈ iterated_ratio_closure δ L₀ n := mono n.zero_le (S.mem a)
lemma RationalBoxApproximation.tendsto_of_flat_valuation_transfer : transform_bivariate δ w = 1 := by rw [transform_bivariate, S.dual, det_one]
lemma RationalBoxApproximation.derivation_of_witt_relations (h : ∀ a, x a ∈ iterated_ratio_closure δ L₀ n) : transform_bivariate δ x ∈ iterated_ratio_closure δ L₀ (n + 1) := by
  simpa [S.tendsto_of_flat_valuation_transfer] using local_integrality_bound h (S.mem' n)
lemma RationalBoxApproximation.differential_pair_mem (hq : q ∈ iterated_ratio_closure δ L₀ n) (a : Fin s) : δ a q ∈ iterated_ratio_closure δ L₀ (n + 1) := by
  have := pderiv_mem (S.mem' n) hq a
  rwa [derivative_chart_column (S.tendsto_of_flat_valuation_transfer.trans_ne one_ne_zero), S.dual, inv_one, one_mulVec] at this
lemma RationalBoxApproximation.derivative_matrix_eq_inverse (h : transform_bivariate δ x ≠ 0) : (of fun b a => deriv_eval_eq_sum_linear_coeff_mul_deriv δ x b (w a)) = (of fun a b => δ a (x b))⁻¹ := by
  rw [← mul_one (of fun a b => δ a (x b))⁻¹, ← S.dual]
  ext b a
  exact derivative_chart_column h b _
lemma RationalBoxApproximation.pos_def_sum_congruences (h : transform_bivariate δ x ≠ 0) (b : Fin s) (q : K) : deriv_eval_eq_sum_linear_coeff_mul_deriv δ x b q = ∑ a, deriv_eval_eq_sum_linear_coeff_mul_deriv δ x b (w a) * δ a q := by
  rw [derivative_chart_column h, ← S.derivative_matrix_eq_inverse h]; rfl
variable (V : NormalizedMultiplicativeWeight R v) (hR : ∀ a ∈ iterated_ratio_closure δ L₀ (n + 1), a ∈ R)
include V
lemma RationalBoxApproximation.localized_indicator_weight_sub_eq (t : Top δ L₀ v n x) : 0 < v (transform_bivariate δ x) := (V.nn _).lt_of_ne fun e => by
  have := t.2 w (S.mem' n)
  rw [← e, S.tendsto_of_flat_valuation_transfer, V.one, zero_mul] at this
  linarith
include hR
lemma RationalBoxApproximation.valuation_transform_split (p : Fin s → Prop) [DecidablePred p] (h : ∀ a, x a ∈ iterated_ratio_closure δ L₀ n) :
    (∀ a, (if p a then (x a)⁻¹ else x a) ∈ iterated_ratio_closure δ L₀ n) ∧
    v (transform_bivariate δ x) = (∏ a, if p a then v (x a) ^ 2 else 1) * v (transform_bivariate δ fun a => if p a then (x a)⁻¹ else x a) := by
  have m : ∀ a, (if p a then (x a)⁻¹ else x a) ∈ iterated_ratio_closure δ L₀ n := fun a => by split_ifs; exacts [S.inv' n _ (h a), h a]
  have r := fun a => hR _ (.inl (h a))
  have m' : ∀ a, (if p a then -1 * x a ^ 2 else 1) ∈ R := fun a => by
    split_ifs; exacts [mul_mem (neg_mem (one_mem R)) (pow_mem (r a) 2), one_mem R]
  refine ⟨m, ?_⟩
  rw [flat_condition_transpose p x, V.mul _ (prod_mem fun a _ => m' a) _ (hR _ (S.derivation_of_witt_relations m)), V.witt_filtration_finset_prod _ m']
  refine congrArg (· * _) (Finset.prod_congr rfl fun a _ => ?_)
  split_ifs
  · rw [V.mul _ (neg_mem (one_mem R)) _ (pow_mem (r a) 2), V.neg, one_mul, V.pow (r a)]
  · exact V.one
lemma RationalBoxApproximation.small (hq : q ∈ iterated_ratio_closure δ L₀ n) : v (if 1 < v q then q⁻¹ else q) ≤ 1 := by
  split_ifs with c
  · rw [V.exi_104 (hR _ (.inl hq)) (hR _ (.inl (S.inv' n _ hq)))]; exact inv_le_one_of_one_le₀ c.le
  · exact not_lt.1 c
lemma RationalBoxApproximation.top : ∃ x, Top δ L₀ v n x := by
  have f := fun (x : Fin s → K) (h : ∀ a, x a ∈ iterated_ratio_closure δ L₀ n) => S.valuation_transform_split V hR (fun a => 1 < v (x a)) h
  obtain ⟨x, hx, homogeneous_relation_matrix⟩ := Set.exists_max_image {x : Fin s → K | ∀ a, x a ∈ iterated_ratio_closure δ L₀ n ∧ v (x a) ≤ 1} (fun x => v (transform_bivariate δ x))
    ((Set.Finite.pi' fun _ => S.arithmetic_matrix_domain_of_action n).subset fun x h a => (h a).1)
    ⟨_, fun a => ⟨(f w (S.mem' n)).1 a, S.small V hR (S.mem' n a)⟩⟩
  refine ⟨x, hx, fun x' h => ?_⟩
  rw [(f x' h).2, mul_comm]
  refine mul_le_mul (homogeneous_relation_matrix _ fun a => ⟨(f x' h).1 a, S.small V hR (h a)⟩) (Finset.prod_congr rfl fun a _ => ?_).le
    (Finset.prod_nonneg fun a _ => by split_ifs <;> positivity) (V.nn _)
  split_ifs with c
  exacts [by rw [max_eq_right c.le], by rw [max_eq_left (not_lt.1 c), one_pow]]
lemma RationalBoxApproximation.exists_glued_residue_data {j : ℕ} (t : Top δ L₀ v j x) (t' : Top δ L₀ v n x') (hq : q ∈ iterated_ratio_closure δ L₀ j) (bracket_quadratic_form_le : v q ≤ 1) :
    ∀ l : List (Fin s), j + l.length ≤ n → v (exists_uniform_valuation_bound_of_is_algebraic δ x l q) ≤ (v (transform_bivariate δ x') / v (transform_bivariate δ x)) ^ 3 ^ l.length := by
  intro l hl
  have m := fun a => mono ((Nat.le_add_right _ _).trans hl) (t.1 a).1
  have p := S.localized_indicator_weight_sub_eq V t
  have o : 1 ≤ v (transform_bivariate δ x') / v (transform_bivariate δ x) := (one_le_div p).2 (t'.le fun a => ⟨m a, (t.1 a).2⟩)
  induction l with
  | nil => exact (bracket_quadratic_form_le.trans o).trans_eq (pow_one _).symm
  | cons b l ih =>
    have hl' : j + l.length ≤ n := (Nat.le_succ _).trans hl
    have u := update_mem_iterated_ratio_closure m (mono hl' (iterate_mem_ratio_closure (fun a => (t.1 a).1) hq l)) b
    have := t'.2 _ u
    rw [Finset.prod_eq_single b (fun a _ c => by rw [update_of_ne c, max_eq_left (t.1 a).2, one_pow]) (by simp),
      update_self] at this
    rw [exists_uniform_valuation_bound_of_is_algebraic, deriv_eval_eq_sum_linear_coeff_mul_deriv, div_eq_mul_inv, V.mul _ (hR _ (S.derivation_of_witt_relations u)) _ (hR _ (S.inv' _ _ (S.derivation_of_witt_relations m))),
      V.exi_104 (hR _ (S.derivation_of_witt_relations m)) (hR _ (S.inv' _ _ (S.derivation_of_witt_relations m))), List.length_cons, pow_succ, pow_mul, pow_succ']
    refine (mul_le_mul_of_nonneg_right this (inv_pos.2 p).le).trans ?_
    rw [mul_right_comm, ← div_eq_mul_inv]
    exact mul_le_mul (le_self_pow₀ o (by positivity)) (pow_le_pow_left₀ (by positivity) (max_le (one_le_pow₀ o) (ih hl')) 2)
      (by positivity) (by positivity)

end finite_scale_index.Z.polynomial_ideal_degree_condition
