module
public import P.AuxiliaryCondition_M10469

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc.basic_hypothesis_3
open Polynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V.SeparatingFormFamily

section integral_solution_of_inverse_matrices
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem pow_mem_witt_evaluation_submodule (special_linear : polynomial_elimination_condition_70) {x : η → WittVector p S} {s : S} {d : ℝ} (h : s ∈ witt_evaluation_submodule p K n x d) (e : ℕ) :
    s ^ e ∈ witt_evaluation_submodule p K n x (e * d) := by
  induction e with
  | zero => simpa using (special_linear p K n η S x).2.1
  | succ e ih => simpa [pow_succ, add_mul] using (special_linear p K n η S x).2.2.1 _ _ _ _ ih h

theorem prod_mem_both_filtrations (special_linear : polynomial_elimination_condition_70) {x : η → WittVector p S} {V : Type} (s : Finset V) (f : V → S) (d : V → ℝ)
    (h : ∀ v ∈ s, f v ∈ witt_evaluation_submodule p K n x (d v)) : ∏ v ∈ s, f v ∈ witt_evaluation_submodule p K n x (∑ v ∈ s, d v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (special_linear p K n η S x).2.1
  | insert v s wed_100 ih =>
    rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
    exact (special_linear p K n η S x).2.2.1 _ _ _ _ (h v (Finset.mem_insert_self v s))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

theorem mem_filtration_of_le (special_linear : polynomial_elimination_condition_70) {x : η → WittVector p S} {s : S} {d d' : ℝ} (h : s ∈ witt_evaluation_submodule p K n x d)
    (hd : d ≤ d') : s ∈ witt_evaluation_submodule p K n x d' := (special_linear p K n η S x).1 hd h

theorem boa_100 (special_linear : polynomial_elimination_condition_70) {x : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : bounded_adjoin_representation p K n x c a) (hc : c ≤ c') : bounded_adjoin_representation p K n x c' a := fun j hj =>
  mem_filtration_of_le special_linear (h j hj) (by gcongr)

theorem bounded_adjoin_zero (special_linear : polynomial_elimination_condition_70) (x : η → WittVector p S) (c : ℕ) : bounded_adjoin_representation p K n x c 0 :=
  boa_100 special_linear (by simpa using (special_linear p K n η S x).2.2.2.2.1 0) (Nat.cast_nonneg c)

theorem bounded_adjoin_sum (special_linear : polynomial_elimination_condition_70) (x : η → WittVector p S) (c : ℕ) {V : Type} (s : Finset V)
    (f : V → WittVector p S) (h : ∀ v ∈ s, bounded_adjoin_representation p K n x c (f v)) : bounded_adjoin_representation p K n x c (∑ v ∈ s, f v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_adjoin_zero special_linear x c
  | insert v s wed_100 ih =>
    rw [Finset.sum_insert wed_100]
    exact ((special_linear p K n η S x).2.2.2.2.2.1 c _ _ (h v (Finset.mem_insert_self v s))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).1

theorem bounded_adjoin_representation_pow (special_linear : polynomial_elimination_condition_70) (x : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (h : bounded_adjoin_representation p K n x c a) (e : ℕ) : bounded_adjoin_representation p K n x (e * c : ℕ) (a ^ e) := by
  induction e with
  | zero => simpa using (special_linear p K n η S x).2.2.2.2.1 1
  | succ e ih => simpa [pow_succ, add_mul] using (special_linear p K n η S x).2.2.2.2.2.2.1 _ _ _ _ ih h

theorem bounded_adjoin_polynomial_eval (special_linear : polynomial_elimination_condition_70) (x : η → WittVector p S) {c c₁ G : ℕ} (P : (WittVector p S)[X])
    (hP : P.natDegree ≤ G) (hc : ∀ k, bounded_adjoin_representation p K n x c (P.coeff k)) {θ : WittVector p S}
    (hθ : bounded_adjoin_representation p K n x c₁ θ) : bounded_adjoin_representation p K n x (c + G * c₁ : ℕ) (P.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine bounded_adjoin_sum special_linear x _ _ _ fun k hk => ?_
  have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  exact boa_100 special_linear ((special_linear p K n η S x).2.2.2.2.2.2.1 _ _ _ _ (hc k) (bounded_adjoin_representation_pow special_linear x hθ k))
    (by push_cast; gcongr)

omit [CharP K p] in
theorem bounded_adjoin_teichmuller_constant {x : η → WittVector p S} {c : ℝ} {a : WittVector p S}
    (h : bounded_adjoin_representation p K n x c a) : bounded_adjoin_representation p K n x c (WittVector.teichmuller p (a.coeff 0)) := fun j hj => by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simpa using h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hj0]; exact Submodule.zero_mem _

end integral_solution_of_inverse_matrices


section products_of_length_le
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S]

omit [Fact p.Prime] in
theorem witt_lift_coeff_indicator (F : WittCoordinateLift p ι S) (m : Mat_100 dep) (c : K) :
    ev K dep F (MvPolynomial.monomial m c) = c • ∏ v ∈ m.support, (F v.1.1).coeff v.1.2 ^ m v := by
  rw [ev, MvPolynomial.aeval_monomial, Algebra.smul_def, Finsupp.prod]

omit [Fact p.Prime] in
theorem weight_eq_support_sum_1 (ω : ι → ℝ) (m : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p ω m = ∑ v ∈ m.support, (m v : ℝ) * (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

end products_of_length_le

section clear
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

theorem witt_elimination_of_bounded_adjoin (special_linear : polynomial_elimination_condition_70) (h_loc_8987 : polynomial_parametrization_condition_1) {ι η ζ S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (x : ι → WittVector p S) (v u : S) (hvu : v * u = 1) (wed_100 : bounded_adjoin_representation p K n x 1 (WittVector.teichmuller p v))
    (Y : η → WittVector p S) (hY : ∀ j, bounded_adjoin_representation p K n x 1 (Y j)) (Z : ζ → WittVector p S) (c : ℕ)
    (int_109 : ∀ i, bounded_adjoin_representation p K n (fun o : Option ι => o.elim (WittVector.teichmuller p u) x) c (Z i))
    (R : Pol_101 K fun _ : η ⊕ ζ => n) (k infinite_place_bounds_1 : ℕ) (hk : R ∈ weight_filtration_1 p _ K 1 k) (hκ : R ∈ weight_filtration_1 p _ K (Sum.elim 0 1) infinite_place_bounds_1) :
    v ^ (c * infinite_place_bounds_1 * p ^ (n - 1)) * ev K _ (Sum.elim Y Z) R ∈ witt_evaluation_submodule p K n x (k + 2 * (c * infinite_place_bounds_1) : ℕ) := by
  classical
  rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [witt_lift_coeff_indicator, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun w => w.1.1.isLeft)]
  have hL : ∏ w ∈ m.support with w.1.1.isLeft, (Sum.elim Y Z w.1.1).coeff w.1.2 ^ m w ∈
      witt_evaluation_submodule p K n x (∑ w ∈ m.support with w.1.1.isLeft, (m w : ℝ) * exists_monic_division_degree_bound p w) := by
    refine prod_mem_both_filtrations special_linear _ _ _ fun w hw => ?_
    rcases w with ⟨⟨j | i, l⟩, hl⟩
    · exact pow_mem_witt_evaluation_submodule special_linear (by simpa [exists_monic_division_degree_bound] using hY j l hl) _
    · cases (Finset.mem_filter.1 hw).2
  have hR : ∏ w ∈ m.support with ¬ w.1.1.isLeft, (Sum.elim Y Z w.1.1).coeff w.1.2 ^ m w ∈
      witt_evaluation_submodule p K n (fun o : Option ι => o.elim (WittVector.teichmuller p u) x)
        (∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * (c * exists_monic_division_degree_bound p w)) := by
    refine prod_mem_both_filtrations special_linear _ _ _ fun w hw => ?_
    rcases w with ⟨⟨j | i, l⟩, hl⟩
    · exact ((Finset.mem_filter.1 hw).2 rfl).elim
    · exact pow_mem_witt_evaluation_submodule special_linear (by simpa [exists_monic_division_degree_bound, mul_div_assoc] using int_109 i l hl) _
  have hsum := mem_iff_support_weight_le.1 hk m hm
  have h_loc_21448 := mem_iff_support_weight_le.1 hκ m hm
  rw [weight_eq_support_sum_1, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft)] at hsum
  rw [weight_eq_support_sum_1, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft)] at h_loc_21448
  have e1 : ∑ w ∈ m.support with w.1.1.isLeft, (m w : ℝ) * (Sum.elim (0 : η → ℝ) 1 w.1.1 * exists_monic_division_degree_bound p w) = 0 :=
    Finset.sum_eq_zero fun w hw => by
      rcases w with ⟨⟨j | i, l⟩, hl⟩
      · simp
      · cases (Finset.mem_filter.1 hw).2
  have e2 : ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * (Sum.elim (0 : η → ℝ) 1 w.1.1 * exists_monic_division_degree_bound p w) =
      ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * exists_monic_division_degree_bound p w :=
    Finset.sum_congr rfl fun w hw => by
      rcases w with ⟨⟨j | i, l⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw).2 rfl).elim
      · simp
  simp only [Pi.one_apply, one_mul] at hsum
  rw [e1, e2, zero_add] at h_loc_21448
  have hnn : 0 ≤ ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * exists_monic_division_degree_bound p w :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (monic_division_degree_bound_pos w).le
  have hR' := h_loc_8987 p K n ι S x v u 1 (c * infinite_place_bounds_1) hn hvu (by simpa using wed_100) _ (mem_filtration_of_le special_linear hR (by
    simp only [mul_left_comm _ (c : ℝ), ← Finset.mul_sum]; push_cast; gcongr))
  have hmul := (special_linear p K n ι S x).2.2.1 _ _ _ _ hL hR'
  refine mem_filtration_of_le special_linear (by rw [mul_left_comm]; exact hmul) ?_
  push_cast; linarith

end clear

section trace
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {Ω : Type} [Field Ω] [Algebra K Ω]
  {η' J A : Type} [Fintype J] [Fintype A] [DecidableEq J]

def theta_coordinate_products (r : η' → WittVector p Ω) (t : J → A → Ω) : η' ⊕ J → WittVector p (A → Ω) :=
  Sum.elim (fun l => WittVector.map (Pi.constRingHom A Ω) (r l)) fun j => WittVector.teichmuller p (t j)

theorem lifted_derivative_eq (hn : 0 < n) {ι : Type} (w : RelationTerm fun _ : ι => n) : exists_monic_division_degree_bound p w = (p : ℝ) ^ w.1.2 / (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [exists_monic_division_degree_bound, Nat.add_sub_cancel, pow_succ]
  field_simp

theorem witt_character_coeff_bound (special_linear : polynomial_elimination_condition_70) (h_loc_17789 : scaled_value_mem_witt_evaluation_submodule) [CharP K p] (hn : 0 < n) (r : η' → WittVector p Ω)
    (t : J → A → Ω) (e : A → Ω) (j₀ : J) (ht : ∀ a, t j₀ a = 1)
    (hchar : ∀ j k, (∏ a, (X - C (e a * t j a))).coeff k ∈ witt_evaluation_submodule p K n r (1 / (p : ℝ) ^ (n - 1)))
    (trace_bound_of_entry_bounds : ∀ μ : J → ℕ, (∀ j, μ j < Fintype.card A) →
      ∑ a, ∏ j, (e a * t j a) ^ μ j ∈ witt_evaluation_submodule p K n r (1 / (p : ℝ) ^ (n - 1)))
    (Q : Pol_101 K fun _ : η' ⊕ J => n) (D : ℕ) (hQ : Q ∈ weight_filtration_1 p _ K 1 D) :
    ∑ a, e a ^ (p ^ (n - 1) * D) * ev K _ (theta_coordinate_products r t) Q a ∈ witt_evaluation_submodule p K n r (2 * D + 1 : ℕ) := by
  classical
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hι : (1 : ℝ) ≤ (p : ℝ) ^ (n - 1) := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have h_loc_22390 : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by linarith
  set N := p ^ (n - 1) * D with hN
  let ProductCoordinateModel : ℕ → Submodule K Ω := fun d => witt_evaluation_submodule p K n r (d / (p : ℝ) ^ (n - 1))
  have weight_le : Monotone ProductCoordinateModel := fun a b h => (special_linear p K n η' Ω r).1 (by gcongr)
  have hB1 : (1 : Ω) ∈ ProductCoordinateModel 0 := by simpa [ProductCoordinateModel] using (special_linear p K n η' Ω r).2.1
  have h_le_8604 : ∀ a b, ProductCoordinateModel a * ProductCoordinateModel b ≤ ProductCoordinateModel (a + b) := fun a b => Submodule.mul_le.2 fun y hy z hz => by
    simpa [ProductCoordinateModel, add_div] using (special_linear p K n η' Ω r).2.2.1 _ _ y z hy hz
  rw [Q.as_sum, map_sum]
  simp_rw [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Submodule.sum_mem _ fun m hm => ?_
  have exists_weighted_homogeneous_monic_relation := mem_iff_support_weight_le.1 hQ m hm
  simp_rw [witt_lift_coeff_indicator, Pi.smul_apply, Finset.prod_apply, Pi.pow_apply, mul_smul_comm, ← Finset.smul_sum]
  refine Submodule.smul_mem _ _ ?_
  by_cases hz : ∃ w ∈ m.support, w.1.1.isRight ∧ w.1.2 ≠ 0
  · obtain ⟨⟨⟨l | j, lv⟩, hl⟩, hw, h1, h2⟩ := hz
    · cases h1
    have h0 : ∀ a, ((theta_coordinate_products r t (Sum.inr j)).coeff lv a) ^ m ⟨(Sum.inr j, lv), hl⟩ = 0 := fun a => by
      simp [theta_coordinate_products, WittVector.teichmuller_coeff_pos p _ lv (Nat.pos_of_ne_zero h2),
        zero_pow (Finsupp.mem_support_iff.1 hw)]
    rw [Finset.sum_eq_zero fun a _ => by rw [Finset.prod_eq_zero hw (h0 a), mul_zero]]
    exact Submodule.zero_mem _
  push Not at hz
  set witt_pullback := m.support.filter fun w => w.1.1.isLeft
  set projective_family_weight_2 := m.support.filter fun w => ¬ w.1.1.isLeft
  let g : (RelationTerm fun _ : η' ⊕ J => n) → J := fun w => w.1.1.elim (fun _ => j₀) id
  let μ₀ : J → ℕ := fun j => ∑ w ∈ projective_family_weight_2 with g w = j, m w
  let analytic_growth_bound_of_local_estimates : ℕ := ∑ w ∈ witt_pullback, m w * p ^ w.1.2
  let B : Ω := ∏ w ∈ witt_pullback, (w.1.1.elim (fun l => (r l).coeff w.1.2) fun _ => 0) ^ m w
  have hμ₀ : ∑ j, μ₀ j = ∑ w ∈ projective_family_weight_2, m w := Finset.sum_fiberwise projective_family_weight_2 g _
  have h_le_2070 : ((analytic_growth_bound_of_local_estimates + ∑ j, μ₀ j : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ D := by
    refine le_trans (le_of_eq ?_) exists_weighted_homogeneous_monic_relation
    rw [weight_eq_support_sum_1, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft), hμ₀]
    simp only [analytic_growth_bound_of_local_estimates, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Pi.one_apply, one_mul, lifted_derivative_eq hn]; ring
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [Pi.one_apply, one_mul, lifted_derivative_eq hn]
      rcases w with ⟨⟨l | j, lv⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw).2 rfl).elim
      · rw [hz _ (Finset.mem_filter.1 hw).1 rfl]; simp [div_eq_mul_inv]
  have h_loc_21313 : analytic_growth_bound_of_local_estimates + ∑ j, μ₀ j ≤ N := by
    have := (div_le_iff₀ h_loc_22390).1 h_le_2070
    rw [hN]; exact_mod_cast (by linarith : ((analytic_growth_bound_of_local_estimates + ∑ j, μ₀ j : ℕ) : ℝ) ≤ (p : ℝ) ^ (n - 1) * D)
  let μ : J → ℕ := fun j => μ₀ j + if j = j₀ then N - ∑ j, μ₀ j else 0
  have hμ : ∑ j, μ j = N := by
    simp only [μ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  have hB : B ∈ ProductCoordinateModel analytic_growth_bound_of_local_estimates := by
    have := prod_mem_both_filtrations (K := K) (n := n) special_linear (x := r) witt_pullback
      (fun w => (w.1.1.elim (fun l => (r l).coeff w.1.2) fun _ => 0) ^ m w) (fun w => (m w : ℝ) * exists_monic_division_degree_bound p w) fun w hw => by
      rcases w with ⟨⟨l | j, lv⟩, hl⟩
      · have h := (special_linear p K n η' Ω r).2.2.2.1 l lv hl
        rw [one_mul] at h
        exact pow_mem_witt_evaluation_submodule special_linear h _
      · cases (Finset.mem_filter.1 hw).2
    refine mem_filtration_of_le special_linear this (le_of_eq ?_)
    simp only [analytic_growth_bound_of_local_estimates, lifted_derivative_eq hn]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  have key := h_loc_17789 K Ω ProductCoordinateModel J A (fun j a => e a * t j a) weight_le hB1 h_le_8604
    (fun j k => by simpa [ProductCoordinateModel] using hchar j k) (fun μ hμ => by simpa [ProductCoordinateModel] using trace_bound_of_entry_bounds μ hμ) B analytic_growth_bound_of_local_estimates μ hB
  rw [hμ] at key
  have hsum : ∑ a, e a ^ N * ∏ w ∈ m.support, (theta_coordinate_products r t w.1.1).coeff w.1.2 a ^ m w =
      ∑ a, B * ∏ j, (e a * t j a) ^ μ j := Finset.sum_congr rfl fun a _ => by
    rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun w => w.1.1.isLeft)]
    have hL : ∏ w ∈ witt_pullback, ((theta_coordinate_products r t w.1.1).coeff w.1.2 a) ^ m w = B :=
      Finset.prod_congr rfl fun w hw => by
        rcases w with ⟨⟨l | j, lv⟩, hl⟩
        · simp [theta_coordinate_products, WittVector.map_coeff]
        · cases (Finset.mem_filter.1 hw).2
    have hR : ∏ w ∈ projective_family_weight_2, ((theta_coordinate_products r t w.1.1).coeff w.1.2 a) ^ m w = ∏ j, t j a ^ μ₀ j := by
      rw [← Finset.prod_fiberwise projective_family_weight_2 g]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun w hw => ?_
      obtain ⟨hw1, exists_norm_reduction⟩ := Finset.mem_filter.1 hw
      rcases w with ⟨⟨l | j', lv⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw1).2 rfl).elim
      · obtain rfl : lv = 0 := hz _ (Finset.mem_filter.1 hw1).1 rfl
        obtain rfl : j' = j := exists_norm_reduction
        simp [theta_coordinate_products]
    rw [hL, hR]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hμ]
    rw [mul_left_comm]
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = j₀
    · subst hj; simp [ht]
    · simp [μ, hj]
  rw [hsum]
  refine mem_filtration_of_le special_linear key ?_
  rw [div_le_iff₀ h_loc_22390]
  have h1 : ((analytic_growth_bound_of_local_estimates : ℕ) : ℝ) ≤ N := by exact_mod_cast le_trans (Nat.le_add_right _ _) h_loc_21313
  have h2 : (N : ℝ) = (p : ℝ) ^ (n - 1) * D := by rw [hN]; push_cast; ring
  push_cast
  nlinarith

end trace

section polynomial_family_2
variable {p : ℕ} [Fact p.Prime] {Ω A : Type} [CommRing Ω]

def witt_vector_of_family (w : A → WittVector p Ω) : WittVector p (A → Ω) := WittVector.mk p fun j a => (w a).coeff j

def proj (a : A) : WittVector p (A → Ω) →+* WittVector p Ω := WittVector.map (Pi.evalRingHom (fun _ : A => Ω) a)

theorem project_witt_family (w : A → WittVector p Ω) (a : A) : proj a (witt_vector_of_family w) = w a := by
  ext j; simp [proj, witt_vector_of_family, WittVector.map_coeff]

theorem projection_apply_1 (a : A) : (proj (p := p) a).comp (WittVector.map (Pi.constRingHom A Ω)) = RingHom.id _ :=
  RingHom.ext fun w => by ext j; simp [proj, WittVector.map_coeff]

theorem proj_teichmuller (a : A) (f : A → Ω) : proj a (WittVector.teichmuller p f) = WittVector.teichmuller p (f a) :=
  WittVector.map_teichmuller _ _ _

theorem witt_coeff_apply (w : WittVector p (A → Ω)) (j : ℕ) (a : A) : w.coeff j a = (proj a w).coeff j := by
  simp [proj, WittVector.map_coeff]

theorem witt_ext_of_proj_eq {w w' : WittVector p (A → Ω)} (h : ∀ a, proj a w = proj a w') : w = w' :=
  WittVector.ext fun j => funext fun a => by rw [witt_coeff_apply, witt_coeff_apply, h]

theorem proj_eval_witt (a : A) (P : (WittVector p Ω)[X]) (w : WittVector p (A → Ω)) :
    proj a ((P.map (WittVector.map (Pi.constRingHom A Ω))).eval w) = P.eval (proj a w) := by
  rw [← eval_map_apply, Polynomial.map_map, projection_apply_1, Polynomial.map_id]

theorem ev_apply_eq_ev_proj {K : Type} [Field K] [Algebra K Ω] {ι : Type} {dep : ι → ℕ} (F : WittCoordinateLift p ι (A → Ω)) (Q : Pol_101 K dep)
    (a : A) : ev K dep F Q a = ev K dep (fun l => proj a (F l)) Q := by
  have : (Pi.evalAlgHom K (fun _ : A => Ω) a).comp (ev K dep F) = ev K dep (fun l => proj a (F l)) :=
    MvPolynomial.algHom_ext fun v => by simp [ev, witt_coeff_apply]
  exact DFunLike.congr_fun this Q

end polynomial_family_2

theorem pow_coeff_zero {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (w : WittVector p R) (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := map_pow WittVector.constantCoeff w m

theorem witt_coeff_zero_mem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
    (hn : 0 < n) {x : η → WittVector p S} {w : WittVector p S} (h : bounded_adjoin_representation p K n x 1 w) :
    w.coeff 0 ∈ witt_evaluation_submodule p K n x (1 / (p : ℝ) ^ (n - 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have := h 0 hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (1 : ℝ) * p ^ (0 + 1) / p ^ (m + 1) = 1 / p ^ (m + 1 - 1) := by
    rw [Nat.add_sub_cancel, pow_succ]; field_simp; ring
  rw [e] at this; exact this

theorem prime_pow_mul_reciprocal {p : ℕ} [Fact p.Prime] (n : ℕ) : ((p ^ (n - 1) : ℕ) : ℝ) * (1 / (p : ℝ) ^ (n - 1)) = 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  push_cast; field_simp

theorem nat_degree_interpolation_sum_le_card {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (θ a : ι → R) :
    (∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (θ σ'))).natDegree ≤ Fintype.card ι :=
  natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans <| (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans <| by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_erase_le).trans (Finset.card_univ (α := ι)).le

theorem nat_degree_prod_linear_le_card {R ι : Type} [CommRing R] [Fintype ι] (θ : ι → R) :
    (∏ σ, (X - C (θ σ))).natDegree ≤ Fintype.card ι :=
  (natDegree_prod_le _ _).trans <| (Finset.sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans <| by simp

end w_arith.exists_symplectic_action_with_shift.Loc.basic_hypothesis_3

namespace w_arith.exists_symplectic_action_with_shift.Loc
open Polynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V.SeparatingFormFamily w_arith.exists_symplectic_action_with_shift.Loc.basic_hypothesis_3

theorem basic_polynomial_hypothesis : basic_hypothesis_3 := by
  intro special_linear h_loc_20370 h_loc_8987 h_arg_2797 h_loc_17789 δ n
  obtain ⟨c₁, hc₁⟩ := h_loc_20370 δ 2 n
  obtain ⟨c₂, hc₂⟩ := h_loc_20370 1 (3 + δ * c₁) n
  refine ⟨c₂ + 1, ?_⟩
  intro p _ K Ω _ _ _ _ infinite_place_bounds_1 k η ζ A η' E _ _ _ _ _ _ T r c₀ R hn hE h_loc_852 hvp h_loc_17562 h_loc_23653 h_le_5038 hc₀
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set q := p ^ (n - 1) with hq
  set h_loc_3001 := T.vp.coeff 0 with h_ne_zero_997
  set k₂ := mul_106 (c₂ + 1) infinite_place_bounds_1 k with hk₂
  let st : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → WittVector p Ω := fun j a =>
    j.elim ![1, T.vp, T.le_pow_of_exponent_le a] (Sum.elim (T.y · a) fun v => ![T.exists_rational_intertwiner_of_weight_vanishing v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
  let t : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → Ω := fun j a => (st j a).coeff 0
  let x := theta_coordinate_products r t
  let u : A → Ω := fun _ => h_loc_3001⁻¹
  let x' : Option (η' ⊕ (Fin 3 ⊕ η ⊕ Fin 3 × ζ)) → WittVector p (A → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u) x
  have hx : ∀ l, bounded_adjoin_representation p K n x 1 (x l) := (special_linear p K n _ _ x).2.2.2.1
  have hx' : ∀ o, bounded_adjoin_representation p K n x' 1 (x' o) := (special_linear p K n _ _ x').2.2.2.1
  have hmul' : ∀ (c c' : ℕ) a b, bounded_adjoin_representation p K n x' c a → bounded_adjoin_representation p K n x' c' b →
      bounded_adjoin_representation p K n x' (c + c' : ℕ) (a * b) := (special_linear p K n _ _ x').2.2.2.2.2.2.1
  have hconst : ∀ l, bounded_adjoin_representation p K n x' (1 : ℕ) (WittVector.map (Pi.constRingHom A Ω) (r l)) := fun l => by
    rw [Nat.cast_one]; exact hx' (some (.inl l))
  have h_loc_6084 : ∀ j, bounded_adjoin_representation p K n x' (1 : ℕ) (WittVector.teichmuller p (t j)) := fun j => by
    rw [Nat.cast_one]; exact hx' (some (.inr j))
  have hu : bounded_adjoin_representation p K n x' (1 : ℕ) (WittVector.teichmuller p u) := by rw [Nat.cast_one]; exact hx' none
  have hinv : ∀ j, bounded_adjoin_representation p K n x' (2 : ℕ) (WittVector.teichmuller p fun a => t j a * h_loc_3001⁻¹) := fun j => by
    have := hmul' 1 1 _ _ (h_loc_6084 j) hu
    rw [← map_mul] at this
    exact this
  let Θ : ζ → WittVector p (A → Ω) := fun i => witt_vector_of_family fun a => T.exists_rational_intertwiner_of_weight_vanishing i (T.s i a)
  have h_loc_14612 : ∀ i a, proj a (Θ i) = T.exists_rational_intertwiner_of_weight_vanishing i (T.s i a) := fun i a => project_witt_family _ a
  have has_deriv_at_radial_eval : ∀ i τ, (derivative (∏ σ, (X - C (T.exists_rational_intertwiner_of_weight_vanishing i σ)))).eval (T.exists_rational_intertwiner_of_weight_vanishing i τ) = T.g' i τ := fun i τ => by
    have := h_arg_2797 _ _ (T.exists_rational_intertwiner_of_weight_vanishing i) 1 τ
    simp only [Pi.one_apply, map_one, one_mul] at this
    rw [derivative_prod_finset, RootEnumerationCertificate.g', ← this]
    simp
  have hΘ : ∀ i, bounded_adjoin_representation p K n x' c₁ (Θ i) := fun i => by
    refine hc₁ p K _ (A → Ω) x' ((∏ σ, (X - C (T.exists_rational_intertwiner_of_weight_vanishing i σ))).map (WittVector.map (Pi.constRingHom A Ω))) (Θ i)
      (fun a => t (.inr (.inr (1, i))) a * h_loc_3001⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
    · exact natDegree_map_le.trans ((nat_degree_prod_linear_le_card _).trans (hE i))
    · intro m
      obtain ⟨l, hl⟩ := h_loc_17562 (Or.inr (Or.inl ⟨i, m, Or.inl rfl⟩))
      rw [coeff_map, ← hl]
      exact boa_100 special_linear (hconst l) (by norm_num)
    · refine witt_ext_of_proj_eq fun a => ?_
      rw [proj_eval_witt, map_zero, h_loc_14612, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (T.s i a)) (by simp)
    · funext a
      have h := congrArg (fun w => w.coeff 0) (h_loc_852.1 i a).1
      simp only [WittVector.mul_coeff_zero] at h
      rw [Pi.mul_apply, Pi.one_apply, witt_coeff_apply, derivative_map, proj_eval_witt, h_loc_14612, has_deriv_at_radial_eval]
      show (T.ia i a).coeff 0 * h_loc_3001⁻¹ * (T.g' i (T.s i a)).coeff 0 = 1
      rw [mul_right_comm, h, mul_inv_cancel₀ hvp]
    · exact boa_100 special_linear (h_loc_6084 (.inr (.inr (0, i)))) (by norm_num)
    · exact hinv _
  let h_loc_13803 : ∀ i, (E i → WittVector p Ω) → (WittVector p (A → Ω))[X] :=
    fun i b => (T.polynomial_growth_and_local_extension i b).map (WittVector.map (Pi.constRingHom A Ω))
  let L' : ζ → WittVector p (A → Ω) := fun i => (h_loc_13803 i (T.ep' i)).eval (Θ i)
  let L : ζ → WittVector p (A → Ω) := fun i => (h_loc_13803 i (T.ep' i * T.z i)).eval (Θ i)
  let Z : ζ → WittVector p (A → Ω) := fun i => witt_vector_of_family fun a => T.z i (T.s i a)
  have h_loc_22801 : ∀ i a, proj a (Z i) = T.z i (T.s i a) := fun i a => project_witt_family _ a
  have h_loc_23360 : ∀ i a, proj a (L' i) = T.ep' i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [proj_eval_witt, h_loc_14612]; exact h_arg_2797 _ _ (T.exists_rational_intertwiner_of_weight_vanishing i) (T.ep' i) (T.s i a)
  have hpL : ∀ i a, proj a (L i) = T.ep' i (T.s i a) * T.z i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [proj_eval_witt, h_loc_14612]; exact h_arg_2797 _ _ (T.exists_rational_intertwiner_of_weight_vanishing i) (T.ep' i * T.z i) (T.s i a)
  have hL' : ∀ i, bounded_adjoin_representation p K n x' (1 + δ * c₁ : ℕ) (L' i) := fun i =>
    bounded_adjoin_polynomial_eval special_linear x' _ (natDegree_map_le.trans ((nat_degree_interpolation_sum_le_card _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := h_loc_17562 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inl rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hL : ∀ i, bounded_adjoin_representation p K n x' (1 + δ * c₁ : ℕ) (L i) := fun i =>
    bounded_adjoin_polynomial_eval special_linear x' _ (natDegree_map_le.trans ((nat_degree_interpolation_sum_le_card _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := h_loc_17562 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inr rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have int_109 : ∀ i, bounded_adjoin_representation p K n x' c₂ (Z i) := fun i => by
    have hb : ∀ a, (T.ib i a).coeff 0 * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = h_loc_3001 := by
      intro a
      have h := congrArg (fun w => w.coeff 0) (h_loc_852.1 i a).2
      simpa only [WittVector.mul_coeff_zero] using h
    refine hc₂ p K _ (A → Ω) x' (C (L' i) * X + C (-L i)) (Z i)
      (fun a => t (.inr (.inr (2, i))) a * h_loc_3001⁻¹) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [add_zero]; exact boa_100 special_linear (hL' i) (by push_cast; linarith)
      · rw [zero_add]
        exact boa_100 special_linear (((special_linear p K n _ _ x').2.2.2.2.2.1 _ _ _ (hL i) (hL i)).2) (by push_cast; linarith)
      · rw [add_zero]; exact boa_100 special_linear (bounded_adjoin_zero special_linear x' 0) (by push_cast; positivity)
    · refine witt_ext_of_proj_eq fun a => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg, map_add, map_mul, map_neg, map_zero, h_loc_23360, hpL, h_loc_22801]
      ring
    · funext a
      simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [Pi.mul_apply, Pi.one_apply, witt_coeff_apply, h_loc_23360, WittVector.mul_coeff_zero]
      show (T.ib i a).coeff 0 * h_loc_3001⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = 1
      rw [mul_right_comm, hb, mul_inv_cancel₀ hvp]
    · have he : (Z i).coeff 0 = (fun a => t (.inr (.inr (2, i))) a * h_loc_3001⁻¹) * (L i).coeff 0 := by
        funext a
        rw [Pi.mul_apply, witt_coeff_apply (L i), hpL, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero]
        show (T.z i (T.s i a)).coeff 0 = (T.ib i a).coeff 0 * h_loc_3001⁻¹ *
          ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)
        rw [show (T.ib i a).coeff 0 * h_loc_3001⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 *
          (T.g' i (T.s i a)).coeff 0) = (T.z i (T.s i a)).coeff 0 * ((T.ib i a).coeff 0 *
          ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)) * h_loc_3001⁻¹ by ring, hb, mul_assoc,
          mul_inv_cancel₀ hvp, mul_one]
      rw [he, map_mul]
      exact boa_100 special_linear (hmul' _ _ _ _ (hinv _) (bounded_adjoin_teichmuller_constant (hL i))) (by push_cast; linarith)
    · exact boa_100 special_linear (hinv _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (δ * c₁)])
  let Y : η → WittVector p (A → Ω) := fun j => x (.inr (.inr (.inl j)))
  have wed_100 : bounded_adjoin_representation p K n x 1 (WittVector.teichmuller p fun _ : A => h_loc_3001) := hx (.inr (.inl 1))
  have h_loc_20170 := witt_elimination_of_bounded_adjoin special_linear h_loc_8987 hn x (fun _ => h_loc_3001) u (funext fun _ => mul_inv_cancel₀ hvp) wed_100 Y (fun j => hx _)
    Z c₂ int_109 R k infinite_place_bounds_1 h_loc_23653 h_le_5038
  have h_loc_10071 := pow_mem_witt_evaluation_submodule special_linear (witt_coeff_zero_mem hn (hx (.inr (.inl 2)))) q
  have h_loc_23247 := pow_mem_witt_evaluation_submodule special_linear (witt_coeff_zero_mem hn wed_100) (infinite_place_bounds_1 * q)
  rw [prime_pow_mul_reciprocal] at h_loc_10071
  rw [Nat.cast_mul, mul_assoc, prime_pow_mul_reciprocal, mul_one] at h_loc_23247
  have hW := (special_linear p K n _ _ x).2.2.1 _ _ _ _ ((special_linear p K n _ _ x).2.2.1 _ _ _ _ h_loc_10071 h_loc_23247) h_loc_20170
  obtain ⟨ValuationRestriction_13, hQW, h_loc_15393⟩ := Submodule.mem_map.1 (mem_filtration_of_le special_linear hW (show _ ≤ ((k₂ : ℕ) : ℝ) by
    simp only [hk₂, mul_106]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) infinite_place_bounds_1,
      Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) (c₂ * infinite_place_bounds_1)]))
  have h_analytic_53 : ∀ a, ev K _ x ValuationRestriction_13 a = (T.le_pow_of_exponent_le a).coeff 0 ^ q * h_loc_3001 ^ (infinite_place_bounds_1 * q) * (h_loc_3001 ^ (c₂ * infinite_place_bounds_1 * q) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) := by
    intro a
    have h := congrFun h_loc_15393 a
    rw [AlgHom.toLinearMap_apply] at h
    rw [h, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, ev_apply_eq_ev_proj]
    congr 3
    refine congrArg _ (funext fun l => ?_)
    rcases l with j | i
    · simp [Y, x, theta_coordinate_products, proj_teichmuller, t, st]
    · exact h_loc_22801 i a
  have htrace := witt_character_coeff_bound special_linear h_loc_17789 hn r t (fun a => (T.f670928 a).coeff 0) (.inl 0)
    (fun a => WittVector.one_coeff_zero p Ω) (fun j m => by
      obtain ⟨l, hl⟩ := h_loc_17562 (Or.inr (Or.inr (Or.inl ⟨j, m, rfl⟩)))
      have is_unit_of_matrix_base_change : (∏ a, (X - C (T.analytic_jet_coordinates j a))).map WittVector.constantCoeff =
          ∏ a, (X - C ((T.f670928 a).coeff 0 * t j a)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.map_sub, map_X, map_C]
        exact congrArg (fun c => X - C c) (WittVector.mul_coeff_zero _ _)
      rw [← is_unit_of_matrix_base_change, coeff_map, ← hl]
      exact witt_coeff_zero_mem hn ((special_linear p K n _ _ r).2.2.2.1 l)) (fun μ hμ => by
      obtain ⟨l, hl⟩ := h_loc_17562 (Or.inr (Or.inr (Or.inr ⟨μ, hμ, rfl⟩)))
      have h : ∑ a, ∏ j, ((T.f670928 a).coeff 0 * t j a) ^ μ j =
          WittVector.constantCoeff (∑ a, ∏ j, T.analytic_jet_coordinates j a ^ μ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        exact congrArg (· ^ μ j) (WittVector.mul_coeff_zero _ _).symm
      rw [h, ← hl]
      exact witt_coeff_zero_mem hn ((special_linear p K n _ _ r).2.2.2.1 l)) ValuationRestriction_13 k₂ hQW
  obtain ⟨l₀, hl₀⟩ := h_loc_17562 (Or.inl rfl)
  have h_loc_21909 := pow_mem_witt_evaluation_submodule special_linear (witt_coeff_zero_mem hn ((special_linear p K n _ _ r).2.2.2.1 l₀)) q
  rw [prime_pow_mul_reciprocal, hl₀] at h_loc_21909
  refine ⟨T.integral_field_realization_norm_of_coords.coeff 0 ^ q * ∑ a, (T.f670928 a).coeff 0 ^ (q * k₂) * ev K _ x ValuationRestriction_13 a,
    mem_filtration_of_le special_linear ((special_linear p K n _ _ r).2.2.1 _ _ _ _ h_loc_21909 htrace) (by push_cast; linarith), ?_⟩
  have hbe : ∀ a, (T.be a).coeff 0 = (T.le_pow_of_exponent_le a).coeff 0 * T.β.coeff 0 * h_loc_3001 ^ ((c₂ + 1) * infinite_place_bounds_1 + 1) := fun a => by
    rw [← (h_loc_852.2.1 a), WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, pow_coeff_zero]
  have h_loc_290 : h_loc_3001 = T.integral_field_realization_norm_of_coords.coeff 0 * ∑ a, (T.f670928 a).coeff 0 ^ k₂ := by
    have h := congrArg WittVector.constantCoeff h_loc_852.2.2
    simp only [map_mul, map_sum, map_pow] at h
    exact h.symm
  have key : ∀ a, c₀ = T.β.coeff 0 ^ q * h_loc_3001 ^ q * ev K _ x ValuationRestriction_13 a := fun a => by
    rw [h_analytic_53 a, hc₀ a, hbe a]
    ring
  have h_loc_15541 : (∑ a, (T.f670928 a).coeff 0 ^ k₂) ^ q = ∑ a, (T.f670928 a).coeff 0 ^ (q * k₂) := by
    rw [hq, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  apply mul_right_cancel₀ (pow_ne_zero q hvp)
  rw [show c₀ * h_loc_3001 ^ q = c₀ * (T.integral_field_realization_norm_of_coords.coeff 0 ^ q * ∑ a, (T.f670928 a).coeff 0 ^ (q * k₂)) by
    rw [h_loc_290, mul_pow, h_loc_15541]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [key a]
  ring

end w_arith.exists_symplectic_action_with_shift.Loc
