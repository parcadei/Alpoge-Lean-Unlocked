import P.SmoothDiscriminantChart_M72512
import P.WittInverseCoeffClearingCondition_M62833
import P.MatrixMeasureMulLe_M23272
import P.WeightSingleOne_M66072
import P.BoundedAdjoinMono_M03458
import P.TendstoOfFlatValuationTransfer_M75001
import P.BoundedAdjoinMono_M26124
import P.GradedWittAction_M34490
import P.TotalDegreePderivLeOfLeSucc_M93271
import P.BoundedAdjoinMono_M99769
import P.TruncateEqIffCoeffEq_M05947
import P.ExistsChartForParameterFiber_M12801

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

private def witt_coefficient_filtration (p : ℕ) (m c : ℕ) (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (w : η → WittVector p S) (n : ℤ) : Submodule K S :=
  witt_evaluation_submodule p K (m + 1) w (c * n / p ^ m)

private def power_mul_truncated_linear_weight (p m Γ : ℕ) {κ : Type} (v : RelationTerm fun _ : κ => m + 1) : ℤ :=
  (p : ℤ) ^ v.1.2 * (Γ - 2 * v.1.2)

private theorem witt_elimination_of_special_linear (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) {p : ℕ} [Fact p.Prime] {m c : ℕ} {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S) :
    Monotone (witt_coefficient_filtration p m c K w) ∧ (1 : S) ∈ witt_coefficient_filtration p m c K w 0 ∧
      ∀ a b, witt_coefficient_filtration p m c K w a * witt_coefficient_filtration p m c K w b ≤ witt_coefficient_filtration p m c K w (a + b) := by
  obtain ⟨hmono, h1, hmul, -⟩ := special_linear p K (m + 1) η S w
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine ⟨fun a b hab => hmono ?_, by simpa [witt_coefficient_filtration] using h1, fun a b => ?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (Nat.cast_nonneg c)) hp.le
  · refine Submodule.mul_le.2 fun y hy z hz => ?_
    have := hmul _ _ y z hy hz
    simp only [witt_coefficient_filtration, Int.cast_add] at this ⊢
    convert this using 2
    ring

private def GradedWittAction (p : ℕ) (m Γ c : ℕ) (K : Type) [Field K] {S η κ : Type}
    [CommRing S] [Algebra K S] (w : η → WittVector p S) (γ : ℤ)
    (a : WittVector p (Pol_101 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    witt_coefficient_filtration p m c K w (Finsupp.weight (power_mul_truncated_linear_weight p m Γ) I - p ^ j * (γ - 2 * j))

section Graded
variable {p : ℕ} [Fact p.Prime] {m Γ c : ℕ} {K S η κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem GradedWittAction.mono (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) {γ γ' : ℤ} (h : γ' ≤ γ)
    {a : WittVector p (Pol_101 S fun _ : κ => m + 1)} (ha : GradedWittAction p m Γ c K w γ a) :
    GradedWittAction p m Γ c K w γ' a := by
  intro j hj I
  refine (witt_elimination_of_special_linear special_linear w).1 ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [CharP K p] in
private theorem witt_zero_bound (γ : ℤ) :
    GradedWittAction p m Γ c K w γ (0 : WittVector p (Pol_101 S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

private theorem graded_witt_action_map_const (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) {n : ℕ} {D : ℝ} (hD : D ≤ c * n)
    {s : WittVector p S} (hs : bounded_adjoin_representation p K (m + 1) w D s) :
    GradedWittAction p m Γ c K w (-(n : ℤ)) (WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with hI
  · subst hI
    refine (SetLike.le_def.1 ((special_linear p K (m + 1) η S w).1 ?_)) (hs j (Nat.lt_succ_of_le hj))
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    simp only [map_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Int.cast_sub, Int.cast_ofNat]
    have e : D * p ^ (j + 1) / p ^ (m + 1) = D * p ^ j / p ^ m := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ projection_intertwines_matrix.le
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := pow_nonneg hp.le j
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    nlinarith [mul_le_mul_of_nonneg_right hD hpj, mul_nonneg (mul_nonneg hc hpj) hj0]
  · exact Submodule.zero_mem _

private theorem bounded_witt_action_one (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) :
    GradedWittAction p m Γ c K w 0 (1 : WittVector p (Pol_101 S fun _ : κ => m + 1)) := by
  have h := graded_witt_action_map_const (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) (κ := κ) (n := 0)
    (D := 0) special_linear (by simp) (s := ((1 : ℤ) : WittVector p S)) ((special_linear p K (m + 1) η S w).2.2.2.2.1 1)
  simpa using h

private theorem graded_witt_action_sum_1 (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (hSub : CharacteristicPhaseAction) {ι : Type} (s : Finset ι)
    (γ : ℤ) (f : ι → WittVector p (Pol_101 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, GradedWittAction p m Γ c K w γ (f i)) : GradedWittAction p m Γ c K w γ (∑ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := witt_elimination_of_special_linear (p := p) (m := m) (c := c) (K := K) special_linear w
  obtain ⟨log_height_add_le_of_finrank_le, -, -⟩ := hSub p m K S κ (witt_coefficient_filtration p m c K w) (power_mul_truncated_linear_weight p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using witt_zero_bound (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (log_height_add_le_of_finrank_le _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

private theorem graded_witt_action_sum (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (hSub : CharacteristicPhaseAction) {ι : Type} (s : Finset ι)
    (γ : ι → ℤ) (f : ι → WittVector p (Pol_101 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, GradedWittAction p m Γ c K w (γ i) (f i)) :
    GradedWittAction p m Γ c K w (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := witt_elimination_of_special_linear (p := p) (m := m) (c := c) (K := K) special_linear w
  obtain ⟨-, height_bound_prod, -⟩ := hSub p m K S κ (witt_coefficient_filtration p m c K w) (power_mul_truncated_linear_weight p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using bounded_witt_action_one (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) special_linear
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact height_bound_prod _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem graded_witt_action_bound (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (hSub : CharacteristicPhaseAction) {γ : ℤ}
    {a : WittVector p (Pol_101 S fun _ : κ => m + 1)} (ha : GradedWittAction p m Γ c K w γ a) (e : ℕ) :
    GradedWittAction p m Γ c K w (e * γ) (a ^ e) := by
  have h := graded_witt_action_sum (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) special_linear hSub
    (Finset.range e) (fun _ => γ) (fun _ => a) (fun _ _ => ha)
  simpa using h

private theorem universal_support_graded_action (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (a : κ) :
    GradedWittAction p m Γ c K w (Γ : ℤ) (exists_universal_support_polynomial p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : RelationTerm fun _ : κ => m + 1,
        Finsupp.weight (power_mul_truncated_linear_weight p m Γ) (Finsupp.single v 1) = power_mul_truncated_linear_weight p m Γ v := fun v => by
      simp [Finsupp.weight_apply]
    erw [hw]
    simp only [power_mul_truncated_linear_weight, sub_self]
    simpa [witt_coefficient_filtration] using (special_linear p K (m + 1) η S w).2.1
  · exact Submodule.zero_mem _
private theorem graded_witt_action_monomial (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (hSub : CharacteristicPhaseAction) (d : κ →₀ ℕ) :
    GradedWittAction p m Γ c K w (Γ * d.degree : ℤ)
      (∏ i ∈ d.support, exists_universal_support_polynomial p (fun _ : κ => m + 1) S i ^ d i) := by
  have h := graded_witt_action_sum (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) special_linear hSub d.support
    (fun i => (d i : ℤ) * Γ) _ fun i _ => graded_witt_action_bound special_linear hSub (universal_support_graded_action special_linear i) (d i)
  convert h using 1
  rw [Finsupp.degree_apply, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
end Graded

private theorem witt_coordinate_lift_of_elimination (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (hSub : CharacteristicPhaseAction) {p : ℕ}
    [Fact p.Prime] {m Γ c c' : ℕ} {K S ι η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (hΓ : 1 ≤ Γ) (hc : c' ≤ c) (x : WittCoordinateLift p ι S)
    (g : ι → MvPolynomial ι (WittVector p S)) (hx : ∀ l, bounded_adjoin_representation p K (m + 1) w c' (x l))
    (hg : ∀ l, (g l).coeff 0 = 0 ∧ ∀ a, bounded_adjoin_representation p K (m + 1) w (c * a.degree : ℕ) ((g l).coeff a))
    (l : ι) :
    GradedWittAction p m Γ c K w (-1) (WittVector.map C (x l) +
      eval₂Hom (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι => m + 1) S) (g l)) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := witt_elimination_of_special_linear (p := p) (m := m) (c := c) (K := K) special_linear w
  obtain ⟨log_height_add_le_of_finrank_le, height_bound_prod, -⟩ := hSub p m K S ι (witt_coefficient_filtration p m c K w) (power_mul_truncated_linear_weight p m Γ) hmono h1 hmul
  have hxl : GradedWittAction p m Γ c K w (-1) (WittVector.map (C : S →+* Pol_101 S fun _ : ι => m + 1) (x l)) := by
    simpa using graded_witt_action_map_const (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := 1)
      (D := c') special_linear (by simpa using (Nat.cast_le.2 hc : (c' : ℝ) ≤ c)) (hx l)
  refine (log_height_add_le_of_finrank_le _ _ _ hxl ?_).1
  rw [coe_eval₂Hom, eval₂_eq]
  refine graded_witt_action_sum_1 special_linear hSub _ _ _ fun a ha => ?_
  have ha0 : a ≠ 0 := fun h => (mem_support_iff.1 ha) (h ▸ (hg l).1)
  have exists_weighted_homogeneous_monic_relation : 1 ≤ a.degree :=
    Nat.one_le_iff_ne_zero.2 fun h => ha0 ((Finsupp.degree_eq_zero_iff a).1 h)
  have h_loc_16179 := graded_witt_action_map_const (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := a.degree)
    (D := ((c * a.degree : ℕ) : ℝ)) special_linear (by push_cast; rfl) ((hg l).2 a)
  refine GradedWittAction.mono special_linear ?_ (height_bound_prod _ _ _ _ h_loc_16179 (graded_witt_action_monomial special_linear hSub a))
  have h_loc_21736 : (1 : ℤ) ≤ a.degree := by exact_mod_cast exists_weighted_homogeneous_monic_relation
  have h_loc_25132 : (1 : ℤ) ≤ Γ := by exact_mod_cast hΓ
  nlinarith

private theorem weight_le_mul_prime_pow {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} {k : ℝ}
    (I : Mat_100 fun _ : ι => m + 1) (h : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ k) :
    (Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) ≤ k * p ^ m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have e : (Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) =
      finrank_adjoin_le_card_of_galois_labels p 1 I * p ^ m := by
    simp only [finrank_adjoin_le_card_of_galois_labels, exists_monic_division_degree_bound, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      nsmul_eq_mul, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_succ, pow_succ]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h projection_intertwines_matrix.le

private theorem relation_term_weight_lower_bound {p m : ℕ} {ι : Type} (I : Mat_100 fun _ : ι => m + 1) :
    -((2 * m + 1 : ℕ) : ℤ) * Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤
      Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((fun _ : ι => (-1 : ℤ)) v.1.1 - 2 * v.1.2)) I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : ((v.1.2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
  push_cast
  nlinarith [mul_nonneg h0 h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 h1)]

private theorem graded_witt_action_eval (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (hSub : CharacteristicPhaseAction) {p : ℕ}
    [Fact p.Prime] {m Γ c k : ℕ} {K S ι κ η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (y : WittCoordinateLift p ι (Pol_101 S fun _ : κ => m + 1))
    (hy : ∀ l, GradedWittAction p m Γ c K w (-1) (y l)) (Q : AnalyticCoordinateData K (m + 1) ι) (hQ : Q ∈ weight_filtration_1 p _ K 1 k)
    (I : Mat_100 fun _ : κ => m + 1) :
    (ev K _ y Q).coeff I ∈ witt_coefficient_filtration p m c K w
      (Finsupp.weight (power_mul_truncated_linear_weight p m Γ) I + (2 * m + 1 : ℕ) * k * p ^ m) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := witt_elimination_of_special_linear (p := p) (m := m) (c := c) (K := K) special_linear w
  obtain ⟨-, -, h_monic_17⟩ := hSub p m K S κ (witt_coefficient_filtration p m c K w) (power_mul_truncated_linear_weight p m Γ) hmono h1 hmul
  have hm := h_monic_17 ι (fun _ => -1) _ hy
  rw [Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun I' hI' => ?_
  rw [show monomial I' (Q.coeff I') = Q.coeff I' • monomial I' (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul]
  refine Submodule.smul_mem _ _ (hmono ?_ (hm I' I))
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 I' ≤ k := hQ hI'
  have hw := weight_le_mul_prime_pow I' exists_weighted_homogeneous_monic_relation
  have hw' : Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I' ≤ k * p ^ m := by
    exact_mod_cast hw
  have hn := relation_term_weight_lower_bound (p := p) I'
  have : (0 : ℤ) ≤ ((2 * m + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
  nlinarith

private theorem index_eq_weight {p : ℕ} {m Γ : ℕ} {κ : Type} (hΓ : 2 * m ≤ Γ)
    (I : Mat_100 fun _ : κ => m + 1) :
    (index p m Γ I : ℤ) = Finsupp.weight (power_mul_truncated_linear_weight p m Γ) I := by
  simp only [index, power_mul_truncated_linear_weight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul,
    Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem polynomial_elimination_condition_holds_4 : witt_atlas_coeff_mem_of_phase_action := by
  intro special_linear hSub p _ m Γ θ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I' hΓ hk hQ hx hg hI
  classical
  have h_loc_19548 : c ≤ (c + k + 2) ^ 4 :=
    le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
  have exists_ad_nilpotent_eigenvector_of_row_pairings := witt_coordinate_lift_of_elimination (Γ := Γ) (c := (c + k + 2) ^ 4) special_linear hSub (by omega) h_loc_19548 x g hx
    (fun l => ⟨(hg l).1, (hg l).2.1⟩)
  have hmem := graded_witt_action_eval special_linear hSub _ exists_ad_nilpotent_eigenvector_of_row_pairings Q hQ I'
  unfold witt_coefficient_filtration at hmem
  refine (special_linear p K (m + 1) η S w).1 ?_ hmem
  have hw : (Finsupp.weight (power_mul_truncated_linear_weight p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m ≤
      ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℤ) * p ^ m := by
    rw [← index_eq_weight (by omega)]
    have h : (index p m Γ I' : ℤ) ≤ ((θ + k + 1) * p ^ m : ℕ) := by exact_mod_cast hI
    push_cast at h ⊢
    nlinarith
  have hnum : θ + k + 1 + (2 * m + 1) * k ≤ (c + k + 2) ^ 2 := by nlinarith
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have h_loc_11357 : (((Finsupp.weight (power_mul_truncated_linear_weight p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m : ℤ) : ℝ) ≤
      ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℝ) * p ^ m := by exact_mod_cast hw
  have h_loc_4039 : ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℝ) ≤ ((c + k + 2) ^ 2 : ℕ) := by
    exact_mod_cast hnum
  rw [div_le_iff₀ hp]
  have hC : (0 : ℝ) ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (((c + k + 2) ^ 4 : ℕ) : ℝ) *
        (((Finsupp.weight (power_mul_truncated_linear_weight p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m : ℤ) : ℝ)
      ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) * (((c + k + 2) ^ 2 : ℕ) * p ^ m) :=
        mul_le_mul_of_nonneg_left (h_loc_11357.trans (mul_le_mul_of_nonneg_right h_loc_4039 hp.le)) hC
    _ = (((c + k + 2) ^ 6 : ℕ) : ℝ) * p ^ m := by push_cast; ring

end w_arith.FixedDegree_1

end

namespace w_arith.FixedDegree_1

theorem polynomial_reduction_condition_holds_2 : polynomial_weight_of_phase_action := fun span sub _ inverse =>
  polynomial_estimate_of_auxiliary_bounds (reduce_invariant_family span inverse) (phase_invariance_transfer span sub)
    (phase_reduction_of_specialization polynomial_factorization_spec prime_finite_family_bound
        positive_characteristic_specialization
      polynomial_change_of_variables_1 span sub)
    (polynomial_specialization_condition_holds_11 span (polynomial_elimination_condition_holds_4 span sub)
        (phase_polynomial_transfer_holds span sub)
      (polynomial_system_property_holds span sub))
    multivariate_polynomial_condition_holds_3

end w_arith.FixedDegree_1

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private lemma witt_submodule_add_le (hS : SeparatingFormFamily.polynomial_elimination_condition_70) (a b : ℝ) :
    witt_evaluation_submodule p K n x a * witt_evaluation_submodule p K n x b ≤ witt_evaluation_submodule p K n x (a + b) :=
  Submodule.mul_le.mpr fun _ hy _ hz => (hS p K n η S x).2.2.1 a b _ _ hy hz

private lemma witt_evaluation_mul_mem (hS : SeparatingFormFamily.polynomial_elimination_condition_70) {T : Submodule K S} {y z : S} {a b d : ℝ}
    (hy : y ∈ T * witt_evaluation_submodule p K n x a) (hz : z ∈ witt_evaluation_submodule p K n x b) (hd : a + b ≤ d) :
    y * z ∈ T * witt_evaluation_submodule p K n x d := by
  have h := Submodule.mul_mem_mul hy hz
  rw [mul_assoc] at h
  exact mul_le_mul_right ((witt_submodule_add_le hS a b).trans ((hS p K n η S x).1 hd)) T h
end Lemmas

private lemma power_add_power_le_tenth {X a b : ℕ} (hX : 2 ≤ X) (ha : a ≤ 9) (hb : b ≤ 9) :
    X ^ a + X ^ b ≤ X ^ 10 := by
  have h0 : 0 < X := by omega
  have h1 := Nat.pow_le_pow_right h0 ha
  have h2 := Nat.pow_le_pow_right h0 hb
  have h3 : 2 * X ^ 9 ≤ X ^ 10 := by
    rw [pow_succ X 9, mul_comm (X ^ 9) X]
    exact Nat.mul_le_mul_right _ hX
  omega

theorem prime_matrix_condition_of_elimination : SeparatingFormFamily.polynomial_elimination_condition_70 → witt_matrix_entry_filtration_bounds → polynomial_weight_condition_4 →
    polynomial_degree_condition_93 → polynomial_homogeneity_condition := by
  intro hS h_loc_8922 hBe h_loc_3358 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u y v w 𝔅 I hΓ hk
      hQ h_mem_1883 hδ
    ht hx wed_100 hu hxs uniform_points_of_torsion_orbit_sum h_le_2504 hI
  obtain ⟨u₁, hu₁, -⟩ := hu.2
  have h_loc_4613 : witt_matrix_lift p m Γ θ D k c ε N δ Q e x u' t u y v w :=
    ⟨hΓ, hk, hQ, h_mem_1883, hδ, ht, hx, wed_100, hu, hxs, uniform_points_of_torsion_orbit_sum⟩
  obtain ⟨M, hsum, hidx, hw, h_loc_15676⟩ := h_loc_8922 p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w
      h_loc_4613 hu₁
  have hei_109 := hBe p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 h_loc_4613 hu₁ h_le_2504
  have h_loc_20120 := h_loc_3358 p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 h_loc_4613 hu₁ hei_109
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have h_loc_15795 : N + δ ≤ k + 1 := by omega
  have h_mem_156 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have h_loc_6197 : ((c + k + 2) ^ 5 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    power_add_power_le_tenth (by omega) (by norm_num) (by norm_num)
  have h_loc_16206 : ((c + k + 2) ^ 6 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    power_add_power_le_tenth (by omega) (by norm_num) (by norm_num)
  have h_le_6741 : ((k + 2) ^ 5 : ℕ) + ((k + 2) ^ 5 : ℕ) ≤ ((k + 2) ^ 10 : ℕ) :=
    power_add_power_le_tenth (by omega) (by norm_num) (by norm_num)
  rw [hsum I hI, Finset.mul_sum]
  refine Submodule.sum_mem _ fun J _ => ?_
  by_cases hM : M J I = 0
  · simp [hM]
  have hJI := hidx J I hM
  by_cases blo_104 : index p m Γ J < θ * p ^ m
  · apply Submodule.mem_sup_right
    have h1 := hei_109 J blo_104
    have h2 := hw J I (N + δ) h_loc_15795
    rw [mul_left_comm]
    exact witt_evaluation_mul_mem hS h1 h2 (by exact_mod_cast h_loc_6197)
  · push_neg at blo_104
    have h1 := h_loc_20120 J (lt_of_le_of_lt hJI hI)
    have h2 := h_loc_15676 J I (by omega)
    have h3 := hw J I δ (by omega)
    have hsplit : u.coeff 0 ^ ((N + δ) * p ^ m) *
        ((witt_lift_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) =
        (u.coeff 0 ^ (N * p ^ m) * (witt_lift_polynomial p m Q x u₁ e δ
            ((θ + 1) * p ^ m + 1)).coeff J) *
          (u.coeff 0 ^ (δ * p ^ m) * M J I) := by
      rw [add_mul, pow_add]; ring
    rw [hsplit]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    rw [← hab, add_mul]
    exact Submodule.add_mem_sup (witt_evaluation_mul_mem hS ha h2 (by exact_mod_cast h_le_6741))
      (witt_evaluation_mul_mem hS hb h3 (by exact_mod_cast h_loc_16206))

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

namespace parameter_fiber_polynomial_representation

lemma not_dvd_of_nat_abs_lt {p : ℕ} {a : ℤ} (ha : a ≠ 0) (hlt : a.natAbs < p) : ¬ (p : ℤ) ∣ a := by
  intro h
  have h' : p ∣ a.natAbs := Int.natCast_dvd.mp h
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h'
  omega

lemma exponent_bound_of_rank_one (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (κ : ValuativeRankOneBounds ι) (D W : ℕ)
    (P₀ : Prop)
    (hL : κ.valuation_weight_bound W) (hp : W < p) (h₀ : κ.kind ≠ 1 → P₀) :
    ∃ N δ : ℕ, N + δ = κ.coordinate_pow_mem_of_homogeneous_system D W ∧ exponent_vector_bound p D W κ.e (if κ.kind = 2 then 1 else 0) N ∧
      (δ = 1 ∧ (if κ.kind = 2 then 1 else 0) = 0 ∨ δ = 0 ∧ P₀) ∧
      N ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
  obtain ⟨hW, he, hi⟩ := hL
  have hk : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hk κ.kind with h | h | h
  · refine ⟨0, 0, ?_, Or.inl ⟨he h, by simp [h], rfl⟩,
        Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [ValuativeRankOneBounds.coordinate_pow_mem_of_homogeneous_system, h]
  · refine ⟨D + 2 * ∑ l, (κ.e l).natAbs, 1, ?_, Or.inr (Or.inl ⟨⟨κ.i₀, ?_⟩, by simp [h], rfl⟩),
      Or.inl ⟨rfl, by simp [h]⟩, by omega⟩
    · simp [ValuativeRankOneBounds.coordinate_pow_mem_of_homogeneous_system, h]
    · exact not_dvd_of_nat_abs_lt (hi h) (lt_of_le_of_lt (hW κ.i₀) hp)
  · refine ⟨W + ∑ l, (κ.e l).natAbs, 0, ?_, Or.inr (Or.inr ⟨by simp [h], rfl⟩),
      Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [ValuativeRankOneBounds.coordinate_pow_mem_of_homogeneous_system, h]

end parameter_fiber_polynomial_representation

open parameter_fiber_polynomial_representation in
theorem polynomial_representation_1 : parameter_fiber_polynomial_representation := by
  intro hL hW hM hD p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f I hC hΓ
      hk h_le_2504 hI
  obtain ⟨hxu, -, differentiable_matrix_germ⟩ := hC.val_111.2 f
  obtain ⟨hy0, -, -, -⟩ := differentiable_matrix_germ j
  have hsize := hC.size
  have h_loc_10976 := hC.degree_lt
  have h_loc_17433 := hC.deg_101.2.2.2.1 f
  obtain ⟨N, δ, h_le_1458, h_loc_20196, hδ, hN⟩ := exponent_bound_of_rank_one p (P.shape f) D W _ h_loc_17433
      (by have := hC.g_lt_prime; omega) hy0
  have hsum : ∑ l, ((P.shape f).e l).natAbs ≤ (s + r) * W := by
    calc ∑ l, ((P.shape f).e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W :=
          Finset.sum_le_sum fun l _ => h_loc_17433.1 l
      _ = (s + r) * W := by simp
  have h_loc_21665 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have h_le_3980 : (s + r) * (D + 1) ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have h_loc_14487 : (g + 1) ^ 3 = g * (g * g) + 3 * (g * g) + 3 * g + 1 := by ring
  have hgg : 2 * g ≤ g * (g * g) + 3 := by
    rcases Nat.lt_or_ge g 2 with h | h
    · interval_cases g <;> simp
    · nlinarith [Nat.mul_le_mul h h]
  rw [h_loc_14487] at hk
  have hQ : Q ∈ weight_filtration_1 p _ K 1 k := by
    refine hD p m K _ Q k fun b hb => ?_
    calc ∑ l, exists_ring_maps_with_nilpotent_images p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.witt_auxiliary_polynomial_of_char_p.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have h_mem_1883 := hM p m K _ Q D _ k (P.shape f).e _ N (by omega) (hC.witt_auxiliary_polynomial_of_char_p.2.2.2 _ _ N h_loc_20196)
  have hu := (hC.units.2.1 (P.shape f).real).1
  have hinv : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 := by
    obtain ⟨a', ha', -⟩ := hu.2
    exact Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ ha')
  have h_loc_84 : ∀ l a, z.u (P.shape f).real * P.exists_chart_for_parameter_fiber z j f l a = z.x l *
      (z.u (P.shape f).real * z.y j f (some l, a) + ((P.shape f).e l : WittVector p S) * z.y j f
          (none, a)) := by
    intro l a
    simp only [SplitIndexSystem.exists_chart_for_parameter_fiber]
    linear_combination (z.x l * ((P.shape f).e l : WittVector p S) * z.y j f (none, a)) * hinv
  have h_mem_156 := hW p m Γ θ' D k g _ N δ K S (Fin s ⊕ Fin r) (Fin (s + r)) η Q (P.shape f).e z.x
      (z.u' f) (z.t f)
    (z.u (P.shape f).real) (z.y j f) (P.exists_chart_for_parameter_fiber z j f) w 𝔅 I hΓ
        (by simp only [Fintype.card_sum, Fintype.card_fin]; split_ifs <;> omega) hQ h_mem_1883 hδ
    (fun l => (hxu l).2) (fun l => (hxu l).1) h_loc_84 hu (fun l => hC.units.1 l)
    (fun i => hC.elements.2.2 (some j) f (Sum.inl (Sum.inr i))) h_le_2504 hI
  rw [h_le_1458] at h_mem_156
  refine SetLike.le_def.mp (sup_le_sup_right (mul_le_mul_right ?_ _) _) h_mem_156
  have hsub := (hL p K (m + 1) _ S (P.eval2_pderiv_sum_smul_map z (some j) f)).2.2.2.2.2.2.2 _
    (Sum.elim (Sum.elim (fun o : Option (Fin s ⊕ Fin r) => o.elim (z.u (P.shape f).real) (z.u' f))
        (z.t f))
      (z.y j f)) 1 ((k + 2) ^ 10 : ℕ) fun l => by
        rw [Nat.cast_one]; exact (hL p K (m + 1) _ S (P.eval2_pderiv_sum_smul_map z (some j) f)).2.2.2.1 (Sum.inl l)
  simpa using hsub

end w_arith.FixedDegree_1

end
