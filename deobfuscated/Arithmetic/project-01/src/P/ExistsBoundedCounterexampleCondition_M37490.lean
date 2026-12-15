module
public import P.MemBinaryPadicWeightFiltrationOfLe_M54820

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

namespace MultivariatePolynomials_2

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι)

def weight_sublevel_set (γ : ℝ) : Set (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) :=
  {F | ∃ B : V.dependent → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2),
    (∀ i, B i ∈ weight_filtration_1 p _ _ 1 γ) ∧ F = ∑ i, B i * (V.witt_constraint_polynomials p i).coeff 1}

omit [Fintype ι] in
theorem zero_mem_weight_space (γ : ℝ) : 0 ∈ weight_sublevel_set p V γ :=
  ⟨0, fun _ => Submodule.zero_mem _, by simp⟩

omit [Fintype ι] in
theorem weight_filtration_add_mem {γ : ℝ} {F G : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)}
    (hF : F ∈ weight_sublevel_set p V γ) (hG : G ∈ weight_sublevel_set p V γ) :
    F + G ∈ weight_sublevel_set p V γ := by
  obtain ⟨B, hB, rfl⟩ := hF
  obtain ⟨B', hB', rfl⟩ := hG
  exact ⟨B + B', fun i => Submodule.add_mem _ (hB i) (hB' i),
    by simp [add_mul, Finset.sum_add_distrib]⟩

omit [Fintype ι] in
theorem mem_polynomial_space_of_change {γ γ' : ℝ} (h : γ ≤ γ') {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)}
    (hF : F ∈ weight_sublevel_set p V γ) : F ∈ weight_sublevel_set p V γ' := by
  obtain ⟨B, hB, rfl⟩ := hF
  exact ⟨B, fun i => mem_binary_padic_weight_filtration_of_le (hB i) h, rfl⟩

omit [Fintype ι] in
theorem weighted_piece_mul_mem {γ γ' : ℝ} {G F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)}
    (hG : G ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ') (hF : F ∈ weight_sublevel_set p V γ) :
    G * F ∈ weight_sublevel_set p V (γ' + γ) := by
  obtain ⟨B, hB, rfl⟩ := hF
  exact ⟨fun i => G * B i, fun i => mul_mem_weight_filtration_add_2 hG (hB i), by simp [Finset.mul_sum, mul_assoc]⟩

def local_value_condition (s N : ℕ) (Q : MvPolynomial ι (MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p))) : Prop :=
  ∀ m ∈ Q.support, (∀ j ∈ V.dependent, m j = 0) ∧ m.degree ≤ s ∧ (Q.coeff m).totalDegree ≤ N

omit [Fintype ι] in
theorem local_value_condition.mono {s s' N N' : ℕ}
    {Q : MvPolynomial ι (MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p))}
    (h : local_value_condition p V s N Q) (hs : s ≤ s') (hN : N ≤ N') : local_value_condition p V s' N' Q :=
  fun m hm => ⟨(h m hm).1, (h m hm).2.1.trans hs, (h m hm).2.2.trans hN⟩

omit [Fintype ι] in
theorem local_value_condition.add {s N : ℕ} {Q Q' : MvPolynomial ι (MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p))}
    (h : local_value_condition p V s N Q) (h' : local_value_condition p V s N Q') : local_value_condition p V s N (Q + Q') := by
  intro m hm
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rcases Finset.mem_union.1 (support_add hm) with hm | hm
  · by_cases hm' : m ∈ Q'.support
    · exact ⟨(h m hm).1, (h m hm).2.1,
        (totalDegree_add _ _).trans (max_le (h m hm).2.2 (h' m hm').2.2)⟩
    · rw [notMem_support_iff.1 hm', add_zero]
      exact h m hm
  · by_cases hm' : m ∈ Q.support
    · exact ⟨(h' m hm).1, (h' m hm).2.1,
        (totalDegree_add _ _).trans (max_le (h m hm').2.2 (h' m hm).2.2)⟩
    · rw [notMem_support_iff.1 hm', zero_add]
      exact h' m hm

omit [Fintype ι] in
theorem local_value_condition.mul {s s' N N' : ℕ}
    {Q Q' : MvPolynomial ι (MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p))}
    (h : local_value_condition p V s N Q) (h' : local_value_condition p V s' N' Q') :
    local_value_condition p V (s + s') (N + N') (Q * Q') := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul Q Q' hm)
  refine ⟨fun j hj => by simp [(h a ha).1 j hj, (h' b hb).1 j hj], ?_, ?_⟩
  · rw [map_add]
    exact Nat.add_le_add (h a ha).2.1 (h' b hb).2.1
  · rw [coeff_mul]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
    by_cases hx1 : x.1 ∈ Q.support
    · by_cases hx2 : x.2 ∈ Q'.support
      · exact (totalDegree_mul _ _).trans (Nat.add_le_add (h _ hx1).2.2 (h' _ hx2).2.2)
      · rw [notMem_support_iff.1 hx2, mul_zero, totalDegree_zero]
        exact Nat.zero_le _
    · rw [notMem_support_iff.1 hx1, zero_mul, totalDegree_zero]
      exact Nat.zero_le _

omit [Fintype ι] in
theorem local_value_condition_constant (g : MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    local_value_condition p V 0 g.totalDegree (C g) := by
  intro m hm
  obtain rfl : m = 0 := by
    by_contra eva_108
    exact mem_support_iff.1 hm (by simp [coeff_C, Ne.symm eva_108])
  exact ⟨fun _ _ => rfl, by simp, by simp [coeff_C]⟩

omit [Fintype ι] in
theorem local_value_variable_of_independent {l : ι} (hl : l ∉ V.dependent) :
    local_value_condition p V 1 0 (X l : MvPolynomial ι (MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p))) := by
  intro m hm
  rw [support_X, Finset.mem_singleton] at hm
  subst hm
  refine ⟨fun j hj => ?_, by simp, ?_⟩
  · have hlj : l ≠ j := fun h => hl (h ▸ hj)
    simp [hlj]
  · simp

omit [Fintype ι] in
theorem mem_filtration_of_weight_bound {s N : ℕ} {Q : MvPolynomial ι (MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p))}
    (h : local_value_condition p V s N Q) :
    nested_polynomial_hom _ Q ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((N : ℝ) / p + s) := by
  rw [quadratic_map_eq_coeff_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  refine mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (quadratic_map_mem_filtration p _ _) (monomial_mem_degree_filtration p _ m)) ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ((Q.coeff m).totalDegree : ℝ) ≤ N := by exact_mod_cast (h m hm).2.2
  have h2 : ((m.degree : ℕ) : ℝ) ≤ s := by exact_mod_cast (h m hm).2.1
  have h3 : ((Q.coeff m).totalDegree : ℝ) / p ≤ N / p := div_le_div_of_nonneg_right h1 hp0.le
  linarith

def quadratic_atlas_bound (s N : ℕ) (κ : ℝ) (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) : Prop :=
  ∃ Q, local_value_condition p V s N Q ∧ V.quadratic_polynomial_atlas p ^ s * F - nested_polynomial_hom _ Q ∈ weight_sublevel_set p V κ

omit [Fintype ι] in
theorem quadratic_atlas_bound.hei_100 {s N N' : ℕ} {κ κ' : ℝ} {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)}
    (h : quadratic_atlas_bound p V s N κ F) (hN : N ≤ N') (hκ : κ ≤ κ') : quadratic_atlas_bound p V s N' κ' F := by
  obtain ⟨Q, hQ, hF⟩ := h
  exact ⟨Q, local_value_condition.mono p V hQ le_rfl hN, mem_polynomial_space_of_change p V hκ hF⟩

omit [Fintype ι] in
theorem quadratic_bound_one : quadratic_atlas_bound p V 0 0 0 1 := by
  refine ⟨C 1, local_value_condition.mono p V (local_value_condition_constant p V 1) le_rfl (by simp), ?_⟩
  simpa [nested_polynomial_hom] using zero_mem_weight_space p V 0

omit [Fintype ι] [DecidableEq ι] in
theorem nested_polynomial_hom_const (K : Type) [CommRing K] (g : MvPolynomial ι K) :
    nested_polynomial_hom K (C g) = quadratic_coordinate_map K g := by
  simp [nested_polynomial_hom]

omit [Fintype ι] [DecidableEq ι] in
theorem quadratic_mem_filtration_inv_prime (l : ι) :
    (X (coordinate_relation_term_3 l) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) ∈
      weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (1 / p) := by
  have h := quadratic_map_mem_filtration p (PrimeLocalAnalysis.padic_matrix_set_transform p) (X l)
  simpa [quadratic_coordinate_map] using h

omit [Fintype ι] [DecidableEq ι] in
theorem quadratic_mem_filtration_one (l : ι) :
    (X (binary_relation_term_2 l) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) ∈
      weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := by
  have h := monomial_mem_degree_filtration p (PrimeLocalAnalysis.padic_matrix_set_transform p) (Finsupp.single l 1)
  simpa [quadratic_monomial, Finsupp.prod_single_index] using h

omit [Fintype ι] in
theorem quadratic_atlas_mem_weight_filtration :
    V.quadratic_polynomial_atlas p ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 V.Δ.totalDegree := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [quadratic_atlas_eq_frobenius]
  refine mem_binary_padic_weight_filtration_of_le (pow_mem_weight_filtration_4 (quadratic_map_mem_filtration p _ _) p) ?_
  have : (((map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) V.Δ).totalDegree : ℕ) : ℝ) ≤
      V.Δ.totalDegree := by exact_mod_cast bivariate_total_degree_map_le _ _
  rw [mul_div_assoc', div_le_iff₀ hp0]
  nlinarith

omit [Fintype ι] in
theorem quadratic_atlas_bound.quadratic_bound_mul_var {s N : ℕ} {κ : ℝ} {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)}
    (h : quadratic_atlas_bound p V s N κ F) (l : ι) :
    quadratic_atlas_bound p V s (N + 1) (κ + 1 / p) (X (coordinate_relation_term_3 l) * F) := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨C (X l) * Q,
    local_value_condition.mono p V (local_value_condition.mul p V (local_value_condition_constant p V (X l)) hQ) (by omega) (by simp; omega),
    ?_⟩
  have e : V.quadratic_polynomial_atlas p ^ s * (X (coordinate_relation_term_3 l) * F) - nested_polynomial_hom _ (C (X l) * Q) =
      X (coordinate_relation_term_3 l) * (V.quadratic_polynomial_atlas p ^ s * F - nested_polynomial_hom _ Q) := by
    rw [map_mul, nested_polynomial_hom_const]
    simp only [quadratic_coordinate_map, aeval_X]
    ring
  rw [e, add_comm κ]
  exact weighted_piece_mul_mem p V (quadratic_mem_filtration_inv_prime p l) hF

omit [Fintype ι] in
theorem quadratic_atlas_bound.quadratic_bound_of_linear_relation {s N M : ℕ} {κ infinite_place_bounds_1 R : ℝ}
    {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)} (h : quadratic_atlas_bound p V s N κ F) (hκ : 0 ≤ κ)
    (h_ne_zero_697 : 0 ≤ infinite_place_bounds_1) (l : ι) (L : MvPolynomial ι (MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (hL : local_value_condition p V 1 M L)
    (hI : V.quadratic_polynomial_atlas p * X (binary_relation_term_2 l) - nested_polynomial_hom _ L ∈ weight_sublevel_set p V infinite_place_bounds_1)
    (hR : (N : ℝ) / p + s ≤ R) :
    quadratic_atlas_bound p V (s + 1) (M + N) (κ + (infinite_place_bounds_1 + V.Δ.totalDegree + 1 + R))
      (X (binary_relation_term_2 l) * F) := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨L * Q, local_value_condition.mono p V (local_value_condition.mul p V hL hQ) (by omega) le_rfl, ?_⟩
  have e : V.quadratic_polynomial_atlas p ^ (s + 1) * (X (binary_relation_term_2 l) * F) - nested_polynomial_hom _ (L * Q) =
      (V.quadratic_polynomial_atlas p * X (binary_relation_term_2 l)) * (V.quadratic_polynomial_atlas p ^ s * F - nested_polynomial_hom _ Q) +
        nested_polynomial_hom _ Q * (V.quadratic_polynomial_atlas p * X (binary_relation_term_2 l) - nested_polynomial_hom _ L) := by
    rw [map_mul]
    ring
  rw [e]
  have h_ne_zero_829 : (0 : ℝ) ≤ V.Δ.totalDegree := by positivity
  have hlo_118 : (0 : ℝ) ≤ R := le_trans (by positivity) hR
  refine weight_filtration_add_mem p V (mem_polynomial_space_of_change p V ?_
    (weighted_piece_mul_mem p V (mul_mem_weight_filtration_add_2 (quadratic_atlas_mem_weight_filtration p V) (quadratic_mem_filtration_one p l)) hF))
    (mem_polynomial_space_of_change p V ?_ (weighted_piece_mul_mem p V (mem_filtration_of_weight_bound p V hQ) hI))
  · linarith
  · linarith

omit [Fintype ι] in
theorem quadratic_atlas_bound.scale_data_of_finite_set {s N : ℕ} {κ : ℝ} {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)}
    (h : quadratic_atlas_bound p V s N κ F) :
    quadratic_atlas_bound p V (s + 1) (p * V.Δ.totalDegree + N) (V.Δ.totalDegree + κ) F := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨C (map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) V.Δ ^ p) * Q,
    local_value_condition.mono p V (local_value_condition.mul p V (local_value_condition_constant p V _) hQ) (by omega) ?_, ?_⟩
  · refine Nat.add_le_add_right ((totalDegree_pow _ _).trans ?_) _
    exact Nat.mul_le_mul_left _ (bivariate_total_degree_map_le _ _)
  · have e : V.quadratic_polynomial_atlas p ^ (s + 1) * F -
        nested_polynomial_hom _ (C (map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) V.Δ ^ p) * Q) =
        V.quadratic_polynomial_atlas p * (V.quadratic_polynomial_atlas p ^ s * F - nested_polynomial_hom _ Q) := by
      rw [map_mul, nested_polynomial_hom_const, map_pow, ← quadratic_atlas_eq_frobenius]
      ring
    rw [e]
    exact weighted_piece_mul_mem p V (quadratic_atlas_mem_weight_filtration p V) hF

omit [Fintype ι] in
theorem local_value_condition.exi_106 {s N : ℕ} {Q : MvPolynomial ι (MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p))}
    (h : local_value_condition p V s N Q) : local_value_condition p V s N (-Q) := by
  intro m hm
  rw [support_neg] at hm
  rw [coeff_neg, totalDegree_neg]
  exact h m hm

omit [Fintype ι] in
theorem local_value_condition.pol_100 {s N : ℕ} {α : Type} (t : Finset α)
    (f : α → MvPolynomial ι (MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (h : ∀ a ∈ t, local_value_condition p V s N (f a)) : local_value_condition p V s N (∑ a ∈ t, f a) :=
  Finset.sum_induction f (local_value_condition p V s N) (fun _ _ => local_value_condition.add p V)
    (fun m hm => by simp at hm) h

omit [Fintype ι] in
theorem quadratic_atlas_bound.quadratic_bound_mul_coordinate_pow {s N : ℕ} {κ : ℝ} {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)}
    (h : quadratic_atlas_bound p V s N κ F) (l : ι) (e : ℕ) :
    quadratic_atlas_bound p V s (N + e) (κ + e / p) (X (coordinate_relation_term_3 l) ^ e * F) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have h1 := quadratic_atlas_bound.quadratic_bound_mul_var p V ih l
    rw [pow_succ', mul_assoc]
    refine quadratic_atlas_bound.hei_100 p V h1 (by omega) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem quadratic_atlas_bound.quadratic_bound_linear_substitution {s N M : ℕ} {κ infinite_place_bounds_1 R : ℝ}
    {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)} (h : quadratic_atlas_bound p V s N κ F) (hκ : 0 ≤ κ)
    (h_ne_zero_697 : 0 ≤ infinite_place_bounds_1) (l : ι) (L : MvPolynomial ι (MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (hL : local_value_condition p V 1 M L)
    (hI : V.quadratic_polynomial_atlas p * X (binary_relation_term_2 l) - nested_polynomial_hom _ L ∈ weight_sublevel_set p V infinite_place_bounds_1) (e : ℕ)
    (hR : ((N + e * M : ℕ) : ℝ) / p + (s + e) ≤ R) :
    quadratic_atlas_bound p V (s + e) (N + e * M) (κ + e * (infinite_place_bounds_1 + V.Δ.totalDegree + 1 + R))
      (X (binary_relation_term_2 l) ^ e * F) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlo_118 : 0 ≤ R := le_trans (by positivity) hR
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have hR' : ((N + e * M : ℕ) : ℝ) / p + (s + e) ≤ R := by
      refine le_trans ?_ hR
      have : ((N + e * M : ℕ) : ℝ) ≤ ((N + (e + 1) * M : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith : N + e * M ≤ N + (e + 1) * M)
      have := div_le_div_of_nonneg_right this hp0.le
      push_cast at this ⊢
      linarith
    have hκ' : 0 ≤ κ + e * (infinite_place_bounds_1 + V.Δ.totalDegree + 1 + R) := by positivity
    have h1 := quadratic_atlas_bound.quadratic_bound_of_linear_relation (R := R) p V (ih hR') hκ' h_ne_zero_697 l L hL hI
      (by push_cast at hR' ⊢; linarith)
    rw [pow_succ', mul_assoc, show s + (e + 1) = s + e + 1 by omega]
    refine quadratic_atlas_bound.hei_100 p V h1 (by nlinarith) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem quadratic_atlas_bound.quadratic_bound_weaken {s N : ℕ} {κ : ℝ} {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)}
    (h : quadratic_atlas_bound p V s N κ F) (t : ℕ) :
    quadratic_atlas_bound p V (s + t) (N + t * (p * V.Δ.totalDegree)) (κ + t * V.Δ.totalDegree) F := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have h1 := quadratic_atlas_bound.scale_data_of_finite_set p V ih
    rw [show s + (t + 1) = s + t + 1 by omega]
    refine quadratic_atlas_bound.hei_100 p V h1 (by nlinarith) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem quadratic_bound_zero (s N : ℕ) (κ : ℝ) : quadratic_atlas_bound p V s N κ 0 := by
  refine ⟨0, fun m hm => by simp at hm, ?_⟩
  simpa using zero_mem_weight_space p V κ

omit [Fintype ι] in
theorem quadratic_atlas_bound.add {s N : ℕ} {κ : ℝ} {F G : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)}
    (hF : quadratic_atlas_bound p V s N κ F) (hG : quadratic_atlas_bound p V s N κ G) : quadratic_atlas_bound p V s N κ (F + G) := by
  obtain ⟨Q, hQ, h1⟩ := hF
  obtain ⟨Q', hQ', h2⟩ := hG
  refine ⟨Q + Q', local_value_condition.add p V hQ hQ', ?_⟩
  have e : V.quadratic_polynomial_atlas p ^ s * (F + G) - nested_polynomial_hom _ (Q + Q') =
      (V.quadratic_polynomial_atlas p ^ s * F - nested_polynomial_hom _ Q) + (V.quadratic_polynomial_atlas p ^ s * G - nested_polynomial_hom _ Q') := by
    rw [map_add]
    ring
  rw [e]
  exact weight_filtration_add_mem p V h1 h2

omit [Fintype ι] in
theorem quadratic_atlas_bound.bound_const_mul {s N : ℕ} {κ : ℝ} {F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)}
    (hF : quadratic_atlas_bound p V s N κ F) (c : PrimeLocalAnalysis.padic_matrix_set_transform p) : quadratic_atlas_bound p V s N κ (C c * F) := by
  obtain ⟨Q, hQ, h1⟩ := hF
  refine ⟨C (C c) * Q, local_value_condition.mono p V (local_value_condition.mul p V (local_value_condition_constant p V (C c)) hQ)
    (by omega) (by simp), ?_⟩
  have e : V.quadratic_polynomial_atlas p ^ s * (C c * F) - nested_polynomial_hom _ (C (C c) * Q) =
      C c * (V.quadratic_polynomial_atlas p ^ s * F - nested_polynomial_hom _ Q) := by
    rw [map_mul, nested_polynomial_hom_const]
    simp only [quadratic_coordinate_map, aeval_C, algebraMap_eq]
    ring
  rw [e]
  have hc : (C c : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) ∈
      weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 0 := by
    have h2 := quadratic_map_mem_filtration (ι := ι) p (PrimeLocalAnalysis.padic_matrix_set_transform p) (C c)
    simpa [quadratic_coordinate_map] using h2
  simpa using weighted_piece_mul_mem p V hc h1

def adjoint_degree (a : Mat_100 (fun _ : ι => 2)) : ℕ :=
  Finsupp.weight (fun v : RelationTerm (fun _ : ι => 2) => v.1.2) a

def binary_weight (a : Mat_100 (fun _ : ι => 2)) : ℕ :=
  Finsupp.weight (fun v : RelationTerm (fun _ : ι => 2) => 1 - v.1.2) a

omit [Fintype ι] [DecidableEq ι] in
theorem weight_one_eq_binary_div_add_degree (a : Mat_100 (fun _ : ι => 2)) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = (binary_weight a : ℝ) / p + adjoint_degree a := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction with
  | zero => simp [finrank_adjoin_le_card_of_galois_labels, binary_weight, adjoint_degree]
  | single_add v e a _ _ ih =>
    have h1 : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v e + a) = finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v e) + finrank_adjoin_le_card_of_galois_labels p 1 a :=
      map_add _ _ _
    have e1 : adjoint_degree (Finsupp.single v e + a) = e * v.1.2 + adjoint_degree a := by
      rw [adjoint_degree, adjoint_degree, map_add, Finsupp.weight_single, smul_eq_mul]
    have e2 : binary_weight (Finsupp.single v e + a) = e * (1 - v.1.2) + binary_weight a := by
      rw [binary_weight, binary_weight, map_add, Finsupp.weight_single, smul_eq_mul]
    have spe_100 : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v e) = e * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ 2) := by
      rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]
      simp [exists_monic_division_degree_bound]
    rw [h1, ih, e1, e2, spe_100]
    obtain ⟨⟨l, j⟩, hj⟩ := v
    have hj' : j < 2 := hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    · push_cast
      field_simp
      ring

omit [Fintype ι] [DecidableEq ι] in
theorem frobenius_map_eq_pow (g : MvPolynomial ι ℤ) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) g) =
      quadratic_coordinate_map (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) g ^ p) := by
  induction g using MvPolynomial.induction_on with
  | C n =>
    have hn : ((n : MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p))) ^ p = n := by
      rw [← frobenius_def, map_intCast]
    simp [quadratic_coordinate_map, hn]
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, add_pow_char, map_add]
  | mul_X f l hf =>
    rw [map_mul, map_mul, hf, mul_pow, map_mul]
    congr 1
    simp [disjoint_average_norm_dist_bounds, exists_universal_support_polynomial, quadratic_coordinate_map, coordinate_relation_term_3]

end MultivariatePolynomials_2

end w_arith.AbelianHeights_1
