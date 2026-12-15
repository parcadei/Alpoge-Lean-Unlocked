import P.TruncationIdeal_M62238

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval wronskian_bounds_of_group_data)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

namespace positive_char_specialization

private def witt_graded_submodule (p : ℕ) (m : ℕ) (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (w : η → WittVector p S) (n : ℤ) : Submodule K S :=
  witt_evaluation_submodule p K (m + 1) w ((n : ℝ) / p ^ m)

private def relation_coefficient (p m D : ℕ) {κ : Type} (v : RelationTerm fun _ : κ => m + 1) : ℤ :=
  (p : ℤ) ^ v.1.2 * (D - 2 * v.1.2)

private theorem witt_graded_submodule_filtration (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) {p : ℕ} [Fact p.Prime] {m : ℕ} {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S) :
    Monotone (witt_graded_submodule p m K w) ∧ (1 : S) ∈ witt_graded_submodule p m K w 0 ∧
      ∀ a b, witt_graded_submodule p m K w a * witt_graded_submodule p m K w b ≤ witt_graded_submodule p m K w (a + b) := by
  obtain ⟨hmono, h1, hmul, -⟩ := special_linear p K (m + 1) η S w
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine ⟨fun a b hab => hmono ?_, by simpa [witt_graded_submodule] using h1, fun a b => ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hab) hp.le
  · refine Submodule.mul_le.2 fun y hy z hz => ?_
    have := hmul _ _ y z hy hz
    simp only [witt_graded_submodule, Int.cast_add] at this ⊢
    rwa [add_div]

private def GradedWittAction (p : ℕ) (m D : ℕ) (K : Type) [Field K] {S η κ : Type}
    [CommRing S] [Algebra K S] (w : η → WittVector p S) (γ : ℤ)
    (a : WittVector p (Pol_101 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    witt_graded_submodule p m K w (Finsupp.weight (relation_coefficient p m D) I - p ^ j * (γ - 2 * j))

section Graded
variable {p : ℕ} [Fact p.Prime] {m D : ℕ} {K S η κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem GradedWittAction.mono (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) {γ γ' : ℤ} (h : γ' ≤ γ)
    {a : WittVector p (Pol_101 S fun _ : κ => m + 1)} (ha : GradedWittAction p m D K w γ a) :
    GradedWittAction p m D K w γ' a := by
  intro j hj I
  refine (witt_graded_submodule_filtration special_linear w).1 ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [CharP K p] in
private theorem witt_zero_bound (γ : ℤ) :
    GradedWittAction p m D K w γ (0 : WittVector p (Pol_101 S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

private theorem bounded_witt_action_one (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) :
    GradedWittAction p m D K w 0 (1 : WittVector p (Pol_101 S fun _ : κ => m + 1)) := by
  classical
  intro j _ I
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero, coeff_one]
    split_ifs with hI
    · subst hI
      simpa [witt_graded_submodule] using (special_linear p K (m + 1) η S w).2.1
    · exact Submodule.zero_mem _
  · simp [WittVector.one_coeff_eq_of_pos _ _ j hj]

private theorem graded_witt_action_map_const (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) {e : ℕ} {s : WittVector p S}
    (hs : bounded_adjoin_representation p K (m + 1) w (e : ℝ) s) :
    GradedWittAction p m D K w (-(e : ℤ)) (WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with hI
  · subst hI
    refine (SetLike.le_def.1 ((special_linear p K (m + 1) η S w).1 ?_)) (hs j (Nat.lt_succ_of_le hj))
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    simp only [map_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_sub, Int.cast_ofNat]
    have e1 : (e : ℝ) * p ^ (j + 1) / p ^ (m + 1) = e * p ^ j / p ^ m := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ projection_intertwines_matrix.le
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : (0 : ℝ) ≤ (p : ℝ) ^ j := pow_nonneg hp.le j
    nlinarith
  · exact Submodule.zero_mem _

private theorem universal_support_graded_action (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (a : κ) :
    GradedWittAction p m D K w (D : ℤ) (exists_universal_support_polynomial p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : RelationTerm fun _ : κ => m + 1,
        Finsupp.weight (relation_coefficient p m D) (Finsupp.single v 1) = relation_coefficient p m D v := fun v => by
      simp [Finsupp.weight_apply]
    erw [hw]
    simp only [relation_coefficient, sub_self]
    simpa [witt_graded_submodule] using (special_linear p K (m + 1) η S w).2.1
  · exact Submodule.zero_mem _
end Graded

section AnalyticLocalSection
variable (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (hSub : CharacteristicPhaseAction) {p : ℕ} [Fact p.Prime] {m D : ℕ}
  {K S η κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] {w : η → WittVector p S}
include special_linear hSub

private theorem graded_witt_action_reduction :
    (∀ γ (a b : WittVector p (Pol_101 S fun _ : κ => m + 1)), GradedWittAction p m D K w γ a →
      GradedWittAction p m D K w γ b → GradedWittAction p m D K w γ (a + b)) ∧
    ∀ γ γ' (a b : WittVector p (Pol_101 S fun _ : κ => m + 1)), GradedWittAction p m D K w γ a →
      GradedWittAction p m D K w γ' b → GradedWittAction p m D K w (γ + γ') (a * b) := by
  obtain ⟨hmono, h1, hmul⟩ := witt_graded_submodule_filtration (p := p) (m := m) (K := K) special_linear w
  obtain ⟨log_height_add_le_of_finrank_le, height_bound_prod, -⟩ := hSub p m K S κ (witt_graded_submodule p m K w) (relation_coefficient p m D) hmono h1 hmul
  exact ⟨fun γ a b ha hb => (log_height_add_le_of_finrank_le γ a b ha hb).1, height_bound_prod⟩

private theorem graded_witt_action_sum_1 {α : Type} (γ : ℤ) (f : α → WittVector p (Pol_101 S fun _ : κ => m + 1))
    (s : Finset α) (hf : ∀ i ∈ s, GradedWittAction p m D K w γ (f i)) :
    GradedWittAction p m D K w γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_zero_bound (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (graded_witt_action_reduction special_linear hSub).1 _ _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem witt_support_power_bound (a : κ) (n : ℕ) :
    GradedWittAction p m D K w ((D : ℤ) * n) (exists_universal_support_polynomial p (fun _ : κ => m + 1) S a ^ n) := by
  induction n with
  | zero => simpa using bounded_witt_action_one (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) special_linear
  | succ n ih =>
    rw [pow_succ]
    refine GradedWittAction.mono special_linear (le_of_eq ?_)
      ((graded_witt_action_reduction special_linear hSub).2 _ _ _ _ ih (universal_support_graded_action (D := D) (K := K) (w := w) special_linear a))
    push_cast
    ring

private theorem witt_support_product_bound (e : κ →₀ ℕ) (s : Finset κ) :
    GradedWittAction p m D K w ((D : ℤ) * ((∑ i ∈ s, e i : ℕ) : ℤ))
      (∏ i ∈ s, exists_universal_support_polynomial p (fun _ : κ => m + 1) S i ^ e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_witt_action_one (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) special_linear
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine GradedWittAction.mono special_linear (le_of_eq ?_)
      ((graded_witt_action_reduction special_linear hSub).2 _ _ _ _ (witt_support_power_bound special_linear hSub a (e a)) ih)
    rw [Finset.sum_insert ha]
    push_cast
    ring

private theorem witt_support_evaluation_bound [Finite κ] (f : MvPolynomial κ (WittVector p S))
    (hf : ∀ a, bounded_adjoin_representation p K (m + 1) w ((D * a.degree : ℕ) : ℝ) (f.coeff a)) :
    GradedWittAction p m D K w 0 (eval₂Hom (WittVector.map C) (exists_universal_support_polynomial p (fun _ : κ => m + 1) S) f) := by
  classical
  cases nonempty_fintype κ
  rw [coe_eval₂Hom, eval₂_eq']
  refine graded_witt_action_sum_1 special_linear hSub _ _ _ fun a _ => ?_
  refine GradedWittAction.mono special_linear (le_of_eq ?_)
    ((graded_witt_action_reduction special_linear hSub).2 _ _ _ _ (graded_witt_action_map_const special_linear (hf a))
      (witt_support_product_bound special_linear hSub a Finset.univ))
  rw [Finsupp.degree_eq_sum]
  push_cast
  ring
end AnalyticLocalSection

private theorem witt_coordinate_lift_of_elimination (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (hSub : CharacteristicPhaseAction) {p : ℕ}
    [Fact p.Prime] {m c D : ℕ} {K S σ ν η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    [Finite σ] [Finite ν] {w : η → WittVector p S} (x : WittCoordinateLift p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (hx : ∀ l, bounded_adjoin_representation p K (m + 1) w c (x l))
    (hg : ∀ l a, bounded_adjoin_representation p K (m + 1) w ((D * a.degree : ℕ) : ℝ) ((g l).coeff a)) (l : σ ⊕ ν) :
    GradedWittAction p m D K w (-(c : ℤ)) (lift_witt_polynomial_coordinates p m x g l) := by
  have h := (graded_witt_action_reduction special_linear hSub).1 _ _ _ (graded_witt_action_map_const (D := D) special_linear (hx l))
    (GradedWittAction.mono special_linear (by omega) (witt_support_evaluation_bound special_linear hSub (g l) (hg l)))
  exact h

private theorem weighted_index_cast_bound {p m D : ℕ} {κ : Type} (I : Mat_100 fun _ : κ => m + 1) :
    Finsupp.weight (relation_coefficient p m D) I ≤
      (D : ℤ) * ((Finsupp.weight (fun v : RelationTerm fun _ : κ => m + 1 => p ^ v.1.2) I : ℕ) : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, relation_coefficient]
  refine Finset.sum_le_sum fun v _ => ?_
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : (0 : ℤ) ≤ (v.1.2 : ℤ) := Int.natCast_nonneg _
  nlinarith [mul_nonneg h0 h1, mul_nonneg (mul_nonneg h0 h1) h2]

private theorem relation_term_weight_lower_bound {p m : ℕ} {ι : Type} (c : ℕ) (I : Mat_100 fun _ : ι => m + 1) :
    -((c + 2 * m : ℕ) : ℤ) * Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤
      Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((fun _ : ι => -(c : ℤ)) v.1.1 - 2 * v.1.2)) I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : ((v.1.2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
  push_cast
  nlinarith [mul_nonneg h0 h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 h1)]

private theorem weight_le_mul_prime_pow {p : ℕ} [Fact p.Prime] {m k : ℕ} {ι : Type}
    (I : Mat_100 fun _ : ι => m + 1) (h : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ k) :
    Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤ k * p ^ m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have e : (Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) =
      finrank_adjoin_le_card_of_galois_labels p 1 I * p ^ m := by
    simp only [finrank_adjoin_le_card_of_galois_labels, exists_monic_division_degree_bound, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow, nsmul_eq_mul, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_succ, pow_succ]
    field_simp
  have : (Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) ≤
      (k : ℝ) * p ^ m := by
    rw [e]
    exact mul_le_mul_of_nonneg_right h projection_intertwines_matrix.le
  exact_mod_cast this

private theorem twice_weight_le_index_1 {p : ℕ} {m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : Mat_100 fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : RelationTerm fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

private theorem polynomial_growth_le_mul_fifth_pow {c k m : ℕ} (hm : 2 * m ≤ k) :
    ((c + k + 2) ^ 4 + (c + 2 * m)) * k ≤ (c + k + 2) ^ 5 := by
  set s := c + k + 2 with hs
  have h1 : c + 2 * m ≤ s := by omega
  have h2 : k + 2 ≤ s := by omega
  have h3 : 1 ≤ s := by omega
  have h4 : s ^ 2 ≤ s ^ 4 := Nat.pow_le_pow_right h3 (by norm_num)
  calc (s ^ 4 + (c + 2 * m)) * k ≤ s ^ 4 * k + s * s := by
        rw [add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul h1 (by omega)) _
    _ ≤ s ^ 4 * k + 2 * s ^ 4 := by nlinarith
    _ = s ^ 4 * (k + 2) := by ring
    _ ≤ s ^ 4 * s := Nat.mul_le_mul_left _ h2
    _ = s ^ 5 := by ring

end positive_char_specialization

open positive_char_specialization in
theorem positive_characteristic_specialization : positive_char_specialization := by
  intro special_linear hSub p _ m Γ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x g w B I hΓ hk hT hx hg hB hI
  classical
  obtain ⟨hmono, h1, hmul⟩ := witt_graded_submodule_filtration (p := p) (m := m) (K := K) special_linear w
  obtain ⟨-, -, h_monic_17⟩ := hSub p m K S (σ ⊕ ν) (witt_graded_submodule p m K w)
    (relation_coefficient p m ((c + k + 2) ^ 4)) hmono h1 hmul
  have exists_ad_nilpotent_eigenvector_of_row_pairings := fun l => witt_coordinate_lift_of_elimination special_linear hSub x g hx (fun l a => (hg l).2.1 a) l
  have hm := h_monic_17 (σ ⊕ ν) (fun _ => -(c : ℤ)) _ exists_ad_nilpotent_eigenvector_of_row_pairings
  have h_loc_17559 : Finsupp.weight (fun v : RelationTerm fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I ≤ k * p ^ m := by
    have := (twice_weight_le_index_1 (p := p) hΓ I).trans (hI.trans hT)
    rw [mul_assoc] at this
    omega
  have h_loc_3970 : Finsupp.weight (relation_coefficient p m ((c + k + 2) ^ 4)) I ≤
      (((c + k + 2) ^ 4 : ℕ) : ℤ) * ((k * p ^ m : ℕ) : ℤ) :=
    (weighted_index_cast_bound I).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h_loc_17559) (by positivity))
  have global_bound_of_local_estimates_1 : 2 * m ≤ k := by omega
  have hbound : ((((c + k + 2) ^ 4 + (c + 2 * m)) * k * p ^ m : ℕ) : ℤ) ≤
      (((c + k + 2) ^ 5 * p ^ m : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right _ (polynomial_growth_le_mul_fifth_pow global_bound_of_local_estimates_1)
  have hfin : witt_graded_submodule p m K w (((c + k + 2) ^ 5 * p ^ m : ℕ) : ℤ) =
      witt_evaluation_submodule p K (m + 1) w (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    simp only [witt_graded_submodule]
    congr 1
    push_cast
    field_simp
  rw [B.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun I' hI' => ?_
  rw [show monomial I' (B.coeff I') = B.coeff I' • monomial I' (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [← hfin]
  refine hmono ?_ (hm I' I)
  have h_loc_13308 := weight_le_mul_prime_pow (p := p) (m := m) (k := k) I' (hB hI')
  have hn := relation_term_weight_lower_bound (p := p) c I'
  have hA : (0 : ℤ) ≤ ((c + 2 * m : ℕ) : ℤ) := Int.natCast_nonneg _
  have hB' := mul_le_mul_of_nonneg_left h_loc_13308 hA
  push_cast at hbound h_loc_3970 hB' hn ⊢
  nlinarith

end w_arith.FixedDegree_1
