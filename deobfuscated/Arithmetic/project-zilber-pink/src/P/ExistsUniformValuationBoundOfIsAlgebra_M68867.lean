import P.PolynomialExpressionBoundMapOfMonomial_M39928

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.W.PolynomialDifferentiation_2
open MvPolynomial Matrix Pointwise
open SiegelGeometry.F (Alg_100)

abbrev IteratedIdealBounds := Submodule Alg_100 ℂ
def V {κ : Type} (t : κ → ℂ) : IteratedIdealBounds := Submodule.span Alg_100 (insert 1 (Set.range t))
def map_aeval_eq_zero_of_ker_le (z : ℂ) : IteratedIdealBounds := Submodule.span Alg_100 {z}
theorem span_theta_mul_le (z w : ℂ) : map_aeval_eq_zero_of_ker_le (z * w) = map_aeval_eq_zero_of_ker_le z * map_aeval_eq_zero_of_ker_le w := by
  rw [map_aeval_eq_zero_of_ker_le, map_aeval_eq_zero_of_ker_le, map_aeval_eq_zero_of_ker_le, Submodule.span_mul_span, Set.singleton_mul_singleton]
theorem chart_bound_le_of_column_choice {z : ℂ} {U : IteratedIdealBounds} : map_aeval_eq_zero_of_ker_le z ≤ U ↔ z ∈ U := by
  exact Submodule.span_singleton_le_iff_mem _ _
theorem pow_le_span_theta_addition (z : ℂ) (n : ℕ) : map_aeval_eq_zero_of_ker_le (z ^ n) = map_aeval_eq_zero_of_ker_le z ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]; rfl
  | succ n ih => rw [pow_succ, pow_succ, span_theta_mul_le, ih]
theorem exists_uniform_valuation_bound_of_is_algebraic {U : IteratedIdealBounds} (h : 1 ∈ U) {a b : ℕ} (hab : a ≤ b) : U ^ a ≤ U ^ b := by
  exact pow_le_pow_right' (Submodule.one_le.2 h) hab
theorem exists_unit_scalar_local_factorization {κ : Type} (t : κ → ℂ) : 1 ∈ V t := by
  exact Submodule.subset_span (Set.mem_insert _ _)
theorem coordinate_mem_span {κ : Type} (t : κ → ℂ) (i : κ) : t i ∈ V t := by
  exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
theorem prod_mem_both_filtrations {ι : Type} (U : IteratedIdealBounds) (s : Finset ι) (f : ι → ℂ) (d : ι → ℕ) (h : ∀ i ∈ s, f i ∈ U ^ d i) :
    ∏ i ∈ s, f i ∈ U ^ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Submodule.one_le.1 (le_refl (1 : IteratedIdealBounds))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, pow_add]
    exact Submodule.mul_mem_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem normalized_relation_descent {κ : Type} (t : κ → ℂ) (D : ℕ) (p : MvPolynomial κ ℂ) (h : p.totalDegree ≤ D) (hc : ∀ μ, p.coeff μ ∈ Alg_100) :
    eval t p ∈ V t ^ D := by
  rw [eval_eq]
  refine Submodule.sum_mem _ fun μ hμ => Submodule.smul_mem _ (⟨_, hc μ⟩ : Alg_100) ?_
  exact exists_uniform_valuation_bound_of_is_algebraic (exists_unit_scalar_local_factorization t) ((le_totalDegree hμ).trans h)
    (prod_mem_both_filtrations _ _ _ μ fun i _ => Submodule.pow_mem_pow _ (coordinate_mem_span t i) _)
theorem weight_parity_of_finite_steps {κ : Type} (t : κ → ℂ) (D : ℕ) (c : ℂ) (h : c ∈ V t ^ D) :
    ∃ p : MvPolynomial κ Alg_100, p.totalDegree ≤ D ∧ aeval t p = c := by
  let T : ℕ → IteratedIdealBounds := fun D => (restrictTotalDegree κ Alg_100 D).map (aeval t : MvPolynomial κ Alg_100 →ₐ[Alg_100] ℂ).toLinearMap
  have h1 : V t ≤ T 1 := Submodule.span_le.2 (by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨1, (mem_restrictTotalDegree _ _ _).2 (by simp), map_one (aeval t)⟩
    · exact ⟨X i, (mem_restrictTotalDegree _ _ _).2 (by simp), aeval_X t i⟩)
  have h2 : ∀ D, V t ^ D ≤ T D := fun D => by
    induction D with
    | zero => rw [pow_zero, Submodule.one_le]; exact ⟨1, (mem_restrictTotalDegree _ _ _).2 (by simp), map_one (aeval t)⟩
    | succ D ih =>
      rw [pow_succ, Submodule.mul_le]
      intro m hm n hn
      obtain ⟨p, hp, rfl⟩ := ih hm
      obtain ⟨q, hq, rfl⟩ := h1 hn
      exact ⟨p * q, (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul p q).trans (add_le_add
        ((mem_restrictTotalDegree _ _ _).1 hp) ((mem_restrictTotalDegree _ _ _).1 hq))), map_mul (aeval t) p q⟩
  obtain ⟨p, hp, e⟩ := h2 D h
  exact ⟨p, (mem_restrictTotalDegree _ _ _).1 hp, e⟩

def bounded_ideal_expression (W : IteratedIdealBounds) (Q : ℕ) (f : ℂ) : Prop := ∃ G : Polynomial ℂ, G ≠ 0 ∧ G.natDegree ≤ Q ∧ (∀ m, G.coeff m ∈ W) ∧ G.eval f = 0
theorem theta_eq_iff_mem_orbit {κ : Type} (t : κ → ℂ) (Q : ℕ) (f : ℂ) : ArithmeticProjectorData Q t f ↔ bounded_ideal_expression (V t ^ Q) Q f := by
  constructor
  · rintro ⟨R, h0, h1, h2, h3⟩
    exact ⟨R.map (eval t), h0, Polynomial.natDegree_map_le.trans h1,
      fun m => by rw [Polynomial.coeff_map]; exact normalized_relation_descent t Q _ (h2 m).1 (h2 m).2, by rw [Polynomial.eval_map, h3]⟩
  · rintro ⟨G, h0, h1, h2, h3⟩
    choose p hp he using fun m => weight_parity_of_finite_steps t Q _ (h2 m)
    let R : Polynomial (MvPolynomial κ ℂ) := ∑ m ∈ Finset.range (Q + 1), Polynomial.monomial m (map Alg_100.subtype (p m))
    have hc : ∀ m, R.coeff m = if m ∈ Finset.range (Q + 1) then map Alg_100.subtype (p m) else 0 := fun m => by
      simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
    have hR : R.map (eval t) = G := Polynomial.ext fun m => by
      rw [Polynomial.coeff_map, hc]
      split_ifs with h
      · rw [eval_map]; exact he m
      · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega)]
    refine ⟨R, hR ▸ h0, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m hm => by rw [hc, if_neg (by simp; omega)],
      fun m => ?_, by rw [← Polynomial.eval_map, hR, h3]⟩
    rw [hc]
    split_ifs
    · exact ⟨(Finset.sup_mono (support_map_subset _ _)).trans (hp m), fun μ => by rw [coeff_map]; exact (_ : Alg_100).2⟩
    · exact ⟨by simp, fun μ => by simp⟩

theorem con_101 {W : IteratedIdealBounds} {Q : ℕ} {f : ℂ} (h : bounded_ideal_expression W Q f) : ∃ (l : ℂ) (s : Finset ℂ), l ≠ 0 ∧ l ∈ W ∧ s.card ≤ Q ∧ 1 ∈ s ∧
    map_aeval_eq_zero_of_ker_le (l * f) * Submodule.span Alg_100 (s : Set ℂ) ≤ W * Submodule.span Alg_100 (s : Set ℂ) := by
  classical
  obtain ⟨G, h0, h1, h2, h3⟩ := h
  have hn : 0 < G.natDegree := Polynomial.natDegree_pos_of_eval₂_root h0 (RingHom.id ℂ) h3 fun _ h => h
  have hm : ∀ j < G.natDegree, f ^ j ∈ Submodule.span Alg_100 (((Finset.range G.natDegree).image (f ^ ·) : Finset ℂ) : Set ℂ) :=
    fun j hj => Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩))
  refine ⟨G.leadingCoeff, (Finset.range G.natDegree).image (f ^ ·), Polynomial.leadingCoeff_ne_zero.2 h0, h2 _,
    Finset.card_image_le.trans (by simpa using h1), Finset.mem_image.2 ⟨0, Finset.mem_range.2 hn, pow_zero f⟩, ?_⟩
  rw [map_aeval_eq_zero_of_ker_le, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, rfl, u, hu, rfl⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
  have hj' := Finset.mem_range.1 hj
  show G.leadingCoeff * f * f ^ j ∈ _
  rw [mul_assoc, ← pow_succ']
  by_cases h : j + 1 < G.natDegree
  · exact Submodule.mul_mem_mul (h2 _) (hm _ h)
  · rw [show j + 1 = G.natDegree by omega]
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at h3
    rw [Polynomial.leadingCoeff, eq_neg_of_add_eq_zero_right h3]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun m hm' => Submodule.mul_mem_mul (h2 _) (hm _ (Finset.mem_range.1 hm')))

theorem homogeneous_mem_span_of_degree_gt {W : IteratedIdealBounds} {Q : ℕ} {ι : Type} (x : ι → ℂ) (h : ∀ i, bounded_ideal_expression W Q (x i)) (T : Finset ι) :
    ∃ (l : ℂ) (s : Finset ℂ), l ≠ 0 ∧ l ∈ W ^ T.card ∧ s.card ≤ Q ^ T.card ∧ 1 ∈ s ∧ ∀ i ∈ T,
    map_aeval_eq_zero_of_ker_le (l * x i) * Submodule.span Alg_100 (s : Set ℂ) ≤ W ^ T.card * Submodule.span Alg_100 (s : Set ℂ) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, {1}, one_ne_zero, by simpa using Submodule.one_le.1 (le_refl (1 : IteratedIdealBounds)), by simp, by simp, by simp⟩
  | insert i T hi ih =>
    obtain ⟨l, s, a0, a1, a2, a3, le_one_sub_inv_mul⟩ := ih
    obtain ⟨l', s', exi_122, evr_100, blm_100, def_100, par_102⟩ := con_101 (h i)
    rw [Finset.card_insert_of_notMem hi, pow_succ, pow_succ]
    refine ⟨l * l', s * s', mul_ne_zero a0 exi_122, Submodule.mul_mem_mul a1 evr_100, Finset.card_mul_le.trans (Nat.mul_le_mul a2 blm_100),
      by simpa using Finset.mul_mem_mul a3 def_100, fun j hj => ?_⟩
    rw [Finset.coe_mul, ← Submodule.span_mul_span, mul_mul_mul_comm (W ^ _)]
    rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [mul_assoc l, span_theta_mul_le, mul_mul_mul_comm]
      exact mul_le_mul' (mul_le_mul' (chart_bound_le_of_column_choice.2 a1) le_rfl) par_102
    · rw [mul_right_comm l, span_theta_mul_le, mul_mul_mul_comm]
      exact mul_le_mul' (le_one_sub_inv_mul j hj) (mul_le_mul' (chart_bound_le_of_column_choice.2 evr_100) le_rfl)

theorem iterated_finite_family_bound {A W U : IteratedIdealBounds} (h : A * U ≤ W * U) (n : ℕ) : A ^ n * U ≤ W ^ n * U := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc A ^ (n + 1) * U = A * (A ^ n * U) := by ring
      _ ≤ A * (W ^ n * U) := mul_le_mul' le_rfl ih
      _ = W ^ n * (A * U) := by ring
      _ ≤ W ^ n * (W * U) := mul_le_mul' le_rfl h
      _ = _ := by ring

theorem exists_approx_of_decomposition_invariant (W : IteratedIdealBounds) (s : Finset ℂ) (z : ℂ) (h : z ∈ W * Submodule.span Alg_100 (s : Set ℂ)) :
    ∃ c : ℂ → ℂ, (∀ u, c u ∈ W) ∧ z = ∑ u ∈ s, c u * u := by
  refine Submodule.mul_induction_on (C := fun z => ∃ c : ℂ → ℂ, (∀ u, c u ∈ W) ∧ z = ∑ u ∈ s, c u * u) h ?_ ?_
  · intro m hm n hn
    obtain ⟨g, -, rfl⟩ := Submodule.mem_span_finset.1 hn
    exact ⟨fun u => g u • m, fun u => W.smul_mem _ hm, by simp [Finset.mul_sum]⟩
  · rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    exact ⟨c + c', fun u => W.add_mem (hc u) (hc' u), by simp [add_mul, Finset.sum_add_distrib]⟩

theorem fin {W : IteratedIdealBounds} (h1 : 1 ∈ W) (l f : ℂ) (s : Finset ℂ) (analytic_at_of_local_condition : l ≠ 0) (s1 : 1 ∈ s)
    (ha : map_aeval_eq_zero_of_ker_le l * Submodule.span Alg_100 (s : Set ℂ) ≤ W * Submodule.span Alg_100 (s : Set ℂ))
    (hb : map_aeval_eq_zero_of_ker_le (l * f) * Submodule.span Alg_100 (s : Set ℂ) ≤ W * Submodule.span Alg_100 (s : Set ℂ)) :
    bounded_ideal_expression (W ^ (s.card * s.card)) s.card f := by
  classical
  have hm : ∀ m : Fin (s.card + 1), l ^ s.card * f ^ (m : ℕ) ∈ W ^ s.card * Submodule.span Alg_100 (s : Set ℂ) := fun m => by
    refine iterated_finite_family_bound (A := map_aeval_eq_zero_of_ker_le l ⊔ map_aeval_eq_zero_of_ker_le (l * f)) (by rw [Submodule.sup_mul]; exact sup_le ha hb) _ ?_
    rw [← mul_one (l ^ _ * _)]
    refine Submodule.mul_mem_mul ?_ (Submodule.subset_span s1)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 m.2)
    generalize (m : ℕ) = j at hd
    rw [hd, pow_add, pow_add, mul_right_comm, ← mul_pow]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (chart_bound_le_of_column_choice.1 le_sup_right) _) (Submodule.pow_mem_pow _ (chart_bound_le_of_column_choice.1 le_sup_left) _)
  choose c hc he using fun m => exists_approx_of_decomposition_invariant _ _ _ (hm m)
  let a : s → Fin (s.card + 1) → ℂ := fun u m => c m u
  obtain ⟨r, I, hr, hk⟩ := IntegralLinearIndependence.idempotent_lift_bound a
  have hr' : r ≤ s.card := hr.trans ((finrank_range_le_card a).trans (by simp))
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (Matrix.of a).mulVecLin) (by simp))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 x0
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := IntegralLinearIndependence.exists_independent_subfamily_span_eq (hk x fun u => congrFun hx u) hj
  have homogeneous_eval_ne_zero_and_place : ∀ m, v m ∈ W ^ (s.card * s.card) := fun m => by
    rcases v2 m with e | ⟨J, q, e⟩ <;> rw [e]
    · exact zero_mem _
    · have : IntegralLinearIndependence.exi_136 a I J ∈ W ^ (s.card * s.card) := by
        rw [IntegralLinearIndependence.exi_136, det_apply]
        refine Submodule.sum_mem _ fun σ _ => ?_
        rw [Units.smul_def]
        refine zsmul_mem (exists_uniform_valuation_bound_of_is_algebraic h1 ?_ (prod_mem_both_filtrations W _ _ (fun _ => s.card) fun i _ => hc _ _)) _
        simpa using Nat.mul_le_mul_right _ hr'
      rcases neg_one_pow_eq_or ℂ q with h | h <;> simpa [h] using this
  have co : ∀ m : Fin (s.card + 1), (Polynomial.ofFn (s.card + 1) v).coeff m = v m := fun m =>
    Polynomial.ofFn_coeff_eq_val_of_lt v m.2
  refine ⟨Polynomial.ofFn (s.card + 1) v, fun h => v0 (by rw [← co, h]; rfl),
    Nat.lt_succ_iff.1 (Polynomial.ofFn_natDegree_lt (by omega) v), fun m => ?_, ?_⟩
  · by_cases h : m < s.card + 1
    · exact (co ⟨m, h⟩).symm ▸ homogeneous_eval_ne_zero_and_place _
    · rw [Polynomial.ofFn_coeff_eq_zero_of_ge v (not_lt.1 h)]; exact zero_mem _
  · rw [Polynomial.eval_eq_sum_range' (Polynomial.ofFn_natDegree_lt (by omega) v), Finset.sum_range]
    refine mul_left_cancel₀ (pow_ne_zero s.card analytic_at_of_local_condition) ?_
    simp only [co, Finset.mul_sum, mul_left_comm (l ^ _), he, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u hu => ?_
    have := congrArg (· * u) (v1 ⟨u, hu⟩)
    simp only [dotProduct, Finset.sum_mul, zero_mul, a] at this
    exact Eq.trans (Finset.sum_congr rfl fun m _ => by ring) this

theorem finite_index_polynomial_principle : arithmetic_projector_data_comp_bound := by
  classical
  refine fun e => ⟨3 * e + 4, fun κ t x Q f hx hf => ?_⟩
  obtain ⟨l, s, a0, a1, a2, a3, le_one_sub_inv_mul⟩ := homogeneous_mem_span_of_degree_gt x (fun i => (theta_eq_iff_mem_orbit t Q _).1 (hx i)) Finset.univ
  obtain ⟨l', s', exi_122, evr_100, blm_100, def_100, par_102⟩ := con_101 ((theta_eq_iff_mem_orbit x Q f).1 hf)
  rw [Finset.card_univ, Fintype.card_fin] at a1 a2 le_one_sub_inv_mul
  have h1 : map_aeval_eq_zero_of_ker_le l * V x * Submodule.span Alg_100 (s : Set ℂ) ≤ (V t ^ Q) ^ e * Submodule.span Alg_100 (s : Set ℂ) := by
    rw [← Submodule.le_div_iff_mul_le, map_aeval_eq_zero_of_ker_le, V, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, rfl, u, rfl | ⟨i, rfl⟩, rfl⟩ <;> refine chart_bound_le_of_column_choice.1 (Submodule.le_div_iff_mul_le.2 ?_)
    · exact mul_le_mul' (chart_bound_le_of_column_choice.2 (by simpa using a1)) le_rfl
    · exact le_one_sub_inv_mul i (Finset.mem_univ _)
  have h2 : ∀ z, map_aeval_eq_zero_of_ker_le z * Submodule.span Alg_100 (s' : Set ℂ) ≤ V x ^ Q * Submodule.span Alg_100 (s' : Set ℂ) →
      map_aeval_eq_zero_of_ker_le (l ^ Q * z) * Submodule.span Alg_100 ((s * s' : Finset ℂ) : Set ℂ) ≤
        ((V t ^ Q) ^ e) ^ Q * Submodule.span Alg_100 ((s * s' : Finset ℂ) : Set ℂ) := fun z hz => by
    rw [Finset.coe_mul, ← Submodule.span_mul_span, span_theta_mul_le, pow_le_span_theta_addition, mul_mul_mul_comm, ← mul_assoc (_ ^ Q)]
    refine (mul_le_mul' le_rfl hz).trans ?_
    rw [← mul_assoc, mul_right_comm (map_aeval_eq_zero_of_ker_le l ^ Q), ← mul_pow]
    exact mul_le_mul' (iterated_finite_family_bound h1 Q) le_rfl
  have def_101 : (1 : ℂ) ∈ ((V t ^ Q) ^ e) ^ Q := by
    rw [← pow_mul, ← pow_mul]; simpa using Submodule.pow_mem_pow _ (exists_unit_scalar_local_factorization t) (Q * (e * Q))
  obtain ⟨G, symmetric_shear_conjugation, g1, g2, lift_compatibility_of_intertwining⟩ := fin def_101 (l ^ Q * l') f (s * s') (mul_ne_zero (pow_ne_zero _ a0) exi_122)
    (by simpa using Finset.mul_mem_mul a3 def_100) (h2 _ (mul_le_mul' (chart_bound_le_of_column_choice.2 evr_100) le_rfl)) (by rw [mul_assoc]; exact h2 _ par_102)
  have n1 : (s * s').card ≤ (Q + 2) ^ (e + 1) := Finset.card_mul_le.trans (by
    rw [pow_succ]; exact Nat.mul_le_mul (a2.trans (Nat.pow_le_pow_left (by omega) _)) (by omega))
  have power_growth_estimate_of_le_pow : e ≤ (Q + 2) ^ e := (Nat.lt_pow_self (by omega)).le
  refine (theta_eq_iff_mem_orbit t _ f).2 ⟨G, symmetric_shear_conjugation, g1.trans (n1.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun m => ?_, lift_compatibility_of_intertwining⟩
  have level_subgroup_of_matrix_and_polynomial := g2 m
  rw [← pow_mul, ← pow_mul, ← pow_mul] at level_subgroup_of_matrix_and_polynomial
  refine exists_uniform_valuation_bound_of_is_algebraic (exists_unit_scalar_local_factorization t) ?_ level_subgroup_of_matrix_and_polynomial
  calc _ ≤ (Q + 2) * ((Q + 2) ^ e * ((Q + 2) * ((Q + 2) ^ (e + 1) * (Q + 2) ^ (e + 1)))) := by gcongr <;> omega
    _ = _ := by ring

end finite_scale_index.W.PolynomialDifferentiation_2
