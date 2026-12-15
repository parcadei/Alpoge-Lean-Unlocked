import P.WittCoefficientConditionOfVariables_M76233

noncomputable section

namespace ExplicitBounds_1.PolynomialDifferential_3
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section graded_piece
variable (S : Type) [CommRing S]

private def graded_piece : MultivariatePolynomial_2.Mri_100 S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]
        exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]
      exact zero_mem _

variable {S}

private theorem mem_trivial_filtration_iff {x : ℤ} {a : S} : a ∈ (graded_piece S).F x ↔ 0 ≤ x ∨ a = 0 := by
  change a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]

private theorem monotone_graded_piece : Monotone (graded_piece S).F := fun _ _ h _ ha =>
  mem_trivial_filtration_iff.2 ((mem_trivial_filtration_iff.1 ha).imp_left h.trans')

private theorem witt_coefficient_condition_zero {p m : ℕ} (a : WittVector p S) : MultivariatePolynomial_2.witt_coefficient_condition (graded_piece S) 0 m a :=
  fun _ _ => mem_trivial_filtration_iff.2 (Or.inl (by simp))

end graded_piece

section complex_base_fiber_tuple_term
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : MultivariatePolynomial_2.Mri_100 R} {m : ℕ}

private theorem witt_coefficient_condition_prod_pow (z : σ → WittVector p R) (γ : σ → ℤ)
    (hz : ∀ v, MultivariatePolynomial_2.witt_coefficient_condition F (γ v) m (z v)) (d : σ →₀ ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer : MultivariatePolynomial_2.witt_coefficient_condition F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul]
    exact ((hz v).pow k).mul ih

private theorem witt_condition_sub_pow {z z' : WittVector p R} {γ δ : ℤ} (hz : MultivariatePolynomial_2.witt_coefficient_condition F γ m z)
    (hz' : MultivariatePolynomial_2.witt_coefficient_condition F γ m z') (hd : MultivariatePolynomial_2.witt_coefficient_condition F (δ + γ) m (z - z')) (k : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simpa using (MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion : MultivariatePolynomial_2.witt_coefficient_condition F δ m (0 : WittVector p R))
  rw [← geom_sum₂_mul]
  refine ((MultivariatePolynomial_2.witt_coefficient_condition.pol_100 (γ := k * γ) fun i hi => ?_).mul hd).ideal_morphism_transport (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).ideal_morphism_transport ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]
  ring

private theorem witt_condition_monomial_difference (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, MultivariatePolynomial_2.witt_coefficient_condition F (γ v) m (z v)) (hz' : ∀ v, MultivariatePolynomial_2.witt_coefficient_condition F (γ v) m (z' v))
    (hd : ∀ v, MultivariatePolynomial_2.witt_coefficient_condition F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition F (δ + Finsupp.weight γ d) m
      ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion : MultivariatePolynomial_2.witt_coefficient_condition F δ m (0 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun v e => z' v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul,
      show ∀ a a' c c' : WittVector p R, a * c - a' * c' = a * (c - c') + (a - a') * c' from
        fun _ _ _ _ => by ring]
    exact ((((hz v).pow k).mul ih).ideal_morphism_transport (by ring)).add
      (((witt_condition_sub_pow (hz v) (hz' v) (hd v) k).mul (witt_coefficient_condition_prod_pow z' γ hz' b)).ideal_morphism_transport (by ring))

end complex_base_fiber_tuple_term

section weights

private theorem scaled_weight_eq_finsupp_weight {p : ℕ} [Fact p.Prime] {κ : Type} {m : ℕ}
    (J : Mat_100 fun _ : κ => m + 1) :
    finrank_adjoin_le_card_of_galois_labels p 1 J * (p : ℝ) ^ m = Finsupp.weight (relation_term_weight_2 p) J := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine mul_left_cancel₀ hp ?_
  rw [← scaled_weight_eq_weights (m + 1) J]
  ring

private theorem weighted_degree_sum_type {ν κ : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]

private theorem one_le_sum_of_ne_zero {ι : Type} [Fintype ι] {f : ι → ℕ} {i : ι} (h : f i ≠ 0) :
    1 ≤ ∑ i, (f i : ℤ) := by
  have := Finset.single_le_sum (fun j _ => Int.natCast_nonneg (f j)) (Finset.mem_univ i)
  omega

end weights

section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

variable (p) in
private abbrev weighted_polynomial_filtration_3 {ι : Type} {dep : ι → ℕ} (Φ : MultivariatePolynomial_2.Mri_100 S) (k : ℤ) :
    MultivariatePolynomial_2.Mri_100 (Pol_101 S dep) :=
  ring_filtration_of_submodules Φ (k • Finsupp.weight (relation_term_weight_2 p))

private theorem witt_coefficient_condition_map_const {σ : Type} {Φ : MultivariatePolynomial_2.Mri_100 S} (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ}
    {a : WittVector p S} (ha : MultivariatePolynomial_2.witt_coefficient_condition Φ γ m a) :
    MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := fun j hj => by
  rw [WittVector.map_coeff]
  exact constant_mem_filtration w (ha j hj)

private theorem witt_condition_of_prime_power_weights {ι : Type} {dep : ι → ℕ} (Φ : MultivariatePolynomial_2.Mri_100 S) (k : ℤ) (m : ℕ) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_filtration_3 p Φ k) (-k) m (exists_universal_support_polynomial p dep S l) :=
  witt_coefficient_condition_of_variables _ l m fun v _ => variable_mem_weight_filtration_of_add_eq_zero v (by simp [Finsupp.weight_single, relation_term_weight_2])

end points

section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S] [Fintype ν] [Finite κ] {m : ℕ}
  {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}

private theorem witt_polynomial_filtration_bound {Φ : MultivariatePolynomial_2.Mri_100 S} (hΦ : Monotone Φ.F) {c : ℕ}
    (hN : ∀ i a, MultivariatePolynomial_2.witt_coefficient_condition Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : WittCoordinateLift p ν (Pol_101 S fun _ : κ => m + 1)}
    (hc : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_filtration_3 p Φ (2 * c)) (-c) m (η i))
    (h1 : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_filtration_3 p (graded_piece S) 1) (-1) m (η i)) (i : ν) :
    MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_filtration_3 p Φ (2 * c)) (-c) m
        (eval₂ (WittVector.map C) (Sum.elim η (exists_universal_support_polynomial p _ S)) (N i)) ∧
      MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_filtration_3 p (graded_piece S) 1) (-1) m
        (eval₂ (WittVector.map C) (Sum.elim η (exists_universal_support_polynomial p _ S)) (N i)) := by
  have := Fintype.ofFinite κ
  have key (d : ν ⊕ κ →₀ ℕ) (hd : d ∈ (N i).support) :
      2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
        1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
    have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := by positivity
    have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := by positivity
    rcases hsupp i d hd with ⟨k, hk⟩ | h
    · constructor <;> linarith [one_le_sum_of_ne_zero (f := fun k => d (.inr k)) hk]
    · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
      constructor <;> linarith
  rw [eval₂_eq]
  constructor <;> refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun d hd => ?_
  · have hz (v : ν ⊕ κ) : MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_filtration_3 p Φ (2 * c))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m
        (Sum.elim η (exists_universal_support_polynomial p _ S) v) := by
      rcases v with l | l
      · exact hc l
      · exact witt_condition_of_prime_power_weights Φ _ m l
    refine ((witt_coefficient_condition_map_const _ (hN i d)).mul (witt_coefficient_condition_prod_pow _ _ hz d)).mono (weighted_filtration_monotone_1 hΦ _) ?_
    rw [weighted_degree_sum_type]
    nlinarith [mul_le_mul_of_nonneg_left (key d hd).1 (Int.natCast_nonneg c)]
  · have hz (v : ν ⊕ κ) : MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_filtration_3 p (graded_piece S) 1)
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (exists_universal_support_polynomial p _ S) v) := by
      rcases v with l | l
      · exact h1 l
      · exact witt_condition_of_prime_power_weights (graded_piece S) 1 m l
    refine ((witt_coefficient_condition_map_const _ (witt_coefficient_condition_zero ((N i).coeff d))).mul (witt_coefficient_condition_prod_pow _ _ hz d)).mono
      (weighted_filtration_monotone_1 monotone_graded_piece _) ?_
    rw [weighted_degree_sum_type]
    linarith [(key d hd).2]

private theorem witt_coefficient_bound_of_perturbation
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : WittCoordinateLift p ν (Pol_101 S fun _ : κ => m + 1)} {r : ℤ}
    (hη : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_filtration_3 p (graded_piece S) 1) (-1) m (η i))
    (complex_coordinates : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_filtration_3 p (graded_piece S) 1) (-1) m (η' i))
    (hd : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_filtration_3 p (graded_piece S) 1) (-r - 1) m (η i - η' i)) (i : ν) :
    MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_filtration_3 p (graded_piece S) 1) (-r - 2) m
      (eval₂ (WittVector.map C) (Sum.elim η (exists_universal_support_polynomial p _ S)) (N i) -
        eval₂ (WittVector.map C) (Sum.elim η' (exists_universal_support_polynomial p _ S)) (N i)) := by
  have := Fintype.ofFinite κ
  rw [eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun d hd' => ?_
  rw [← mul_sub]
  by_cases hA : ∀ l, d (.inl l) = 0
  · have he : (∏ v ∈ d.support, Sum.elim η (exists_universal_support_polynomial p _ S) v ^ d v) =
        ∏ v ∈ d.support, Sum.elim η' (exists_universal_support_polynomial p _ S) v ^ d v := by
      refine Finset.prod_congr rfl fun v wed_100 => ?_
      rcases v with l | l
      · exact absurd (hA l) (Finsupp.mem_support_iff.mp wed_100)
      · rfl
    rw [he, sub_self, mul_zero]
    exact MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
  push Not at hA
  obtain ⟨l, hl⟩ := hA
  have hz (ζ : WittCoordinateLift p ν (Pol_101 S fun _ : κ => m + 1))
      (hζ : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_filtration_3 p (graded_piece S) 1) (-1) m (ζ i)) (v : ν ⊕ κ) :
      MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_filtration_3 p (graded_piece S) 1) (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim ζ (exists_universal_support_polynomial p _ S) v) := by
    rcases v with l | l
    · exact hζ l
    · exact witt_condition_of_prime_power_weights (graded_piece S) 1 m l
  have h_loc_17015 (v : ν ⊕ κ) : MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_filtration_3 p (graded_piece S) 1)
      (-r + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
      (Sum.elim η (exists_universal_support_polynomial p _ S) v - Sum.elim η' (exists_universal_support_polynomial p _ S) v) := by
    rcases v with l | l
    · exact (hd l).ideal_morphism_transport (by simp only [Sum.elim_inl]; ring)
    · simp only [Sum.elim_inr, sub_self]
      exact MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
  refine ((witt_coefficient_condition_map_const _ (witt_coefficient_condition_zero ((N i).coeff d))).mul (witt_condition_monomial_difference _ _
      _ _ (hz η hη) (hz η' complex_coordinates) h_loc_17015 d)).mono (weighted_filtration_monotone_1 monotone_graded_piece _) ?_
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := by positivity
  have h1 := one_le_sum_of_ne_zero (f := fun l => d (.inl l)) hl
  rw [weighted_degree_sum_type]
  rcases hsupp i d hd' with ⟨k, hk⟩ | h
  · linarith [one_le_sum_of_ne_zero (f := fun k => d (.inr k)) hk]
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith

end iteration

theorem weighted_polynomial_condition_10 : polynomial_filtration_condition_7 := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  obtain ⟨η, hlt_103, hη⟩ : ∃ η : ℕ → WittCoordinateLift p ν (Pol_101 S fun _ : κ => m + 1), η 0 = 0 ∧
      ∀ r i, η (r + 1) i = eval₂ (WittVector.map C) (Sum.elim (η r) (exists_universal_support_polynomial p _ S)) (N i) :=
    ⟨fun r => (fun η i => eval₂ (WittVector.map C) (Sum.elim η (exists_universal_support_polynomial p _ S)) (N i))^[r] 0, rfl,
      fun r i => congrFun (Function.iterate_succ_apply' _ _ _) i⟩
  have good (r : ℕ) (i : ν) :
      MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_filtration_3 p Φ (2 * c)) (-c) m (η r i) ∧
        MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_filtration_3 p (graded_piece S) 1) (-1) m (η r i) := by
    induction r generalizing i with
    | zero => simpa [hlt_103] using ⟨MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion, MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion⟩
    | succ r ih =>
      rw [hη]
      exact witt_polynomial_filtration_bound hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff (r : ℕ) (i : ν) :
      MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_filtration_3 p (graded_piece S) 1) (-r - 1) m (η (r + 1) i - η r i) := by
    induction r generalizing i with
    | zero => simpa [hlt_103] using (good 1 i).2
    | succ r ih =>
      rw [hη (r + 1) i, hη r i]
      exact (witt_coefficient_bound_of_perturbation hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i).ideal_morphism_transport
        (by push_cast; ring)
  have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨η (t * p ^ m), fun i j hj => ⟨?_, fun J => ?_, ?_⟩⟩
  · rw [weighted_polynomial_submodule_1, mem_restrictSupport_iff]
    intro J blo_104
    rcases mem_trivial_filtration_iff.1 (mem_weighted_polynomials_iff.1 ((good _ i).2 j hj) J) with h0 | h0
    · rw [Set.mem_ofPred_eq, div_le_iff₀ projection_intertwines_matrix, scaled_weight_eq_finsupp_weight]
      have h1 : (p : ℤ) ^ j ≤ Finsupp.weight (relation_term_weight_2 p) J := by simpa using h0
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp blo_104)
  · refine hΦ ?_ (mem_weighted_polynomials_iff.1 ((good _ i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, weight_eq_sum_partial_degrees]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e : eval₂ (WittVector.map C) (Sum.elim (η (t * p ^ m)) (exists_universal_support_polynomial p _ S)) (N i) =
        η (t * p ^ m + 1) i := by
      rw [hη]
    rw [e, ← neg_sub, weighted_polynomial_submodule_1, mem_restrictSupport_iff]
    intro J blo_104
    rcases mem_trivial_filtration_iff.1 (mem_weighted_polynomials_iff.1 ((diff (t * p ^ m) i).exi_106 j hj) J) with h0 | h0
    · rw [Set.mem_ofPred_eq, ← mul_le_mul_iff_of_pos_right projection_intertwines_matrix, scaled_weight_eq_finsupp_weight]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j :=
        one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ Finsupp.weight (relation_term_weight_2 p) J := by
        simp only [one_smul] at h0
        linarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp blo_104)

end ExplicitBounds_1.PolynomialDifferential_3
