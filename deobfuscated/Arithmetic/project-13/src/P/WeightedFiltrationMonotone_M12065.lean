import P.ContDiffClmApplyOfContDiff_M10357

section

noncomputable section
namespace w_arith.V.local_taylor_congruence
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section h_arg_1607
variable {σ S : Type} [CommRing S]

def ring_filtration_of_submodules (Φ : MultivariatePolynomial_2.Mri_100 S) (w : (σ →₀ ℕ) →+ ℤ) : MultivariatePolynomial_2.Mri_100 (MvPolynomial σ S) where
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}
      add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    show (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    show (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2)

theorem mem_weighted_polynomials_iff {Φ : MultivariatePolynomial_2.Mri_100 S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (ring_filtration_of_submodules Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl

theorem weighted_filtration_monotone_1 {Φ : MultivariatePolynomial_2.Mri_100 S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (ring_filtration_of_submodules Φ w).F := fun x y h P hP J =>
  hΦ (by linarith) ((mem_weighted_polynomials_iff.1 hP) J)

variable (S) in
def graded_piece : MultivariatePolynomial_2.Mri_100 S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]; exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]; exact zero_mem _

theorem mem_trivial_filtration_iff {x : ℤ} {a : S} : a ∈ (graded_piece S).F x ↔ 0 ≤ x ∨ a = 0 := by
  show a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]

theorem monotone_graded_piece : Monotone (graded_piece S).F := fun x y h a ha => by
  rw [mem_trivial_filtration_iff] at ha ⊢
  rcases ha with ha | ha
  · exact Or.inl (ha.trans h)
  · exact Or.inr ha

end h_arg_1607

section complex_base_fiber_tuple_term
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : MultivariatePolynomial_2.Mri_100 R} {m : ℕ}

theorem witt_coefficient_condition_prod_pow (z : σ → WittVector p R) (γ : σ → ℤ) (hz : ∀ v, MultivariatePolynomial_2.witt_coefficient_condition F (γ v) m (z v))
    (d : σ →₀ ℕ) : MultivariatePolynomial_2.witt_coefficient_condition F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer : MultivariatePolynomial_2.witt_coefficient_condition F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add,
          Finsupp.weight_single,
      nsmul_eq_mul]
    exact ((hz v).pow k).mul ih

theorem witt_condition_sub_pow {z z' : WittVector p R} {γ δ : ℤ} (hz : MultivariatePolynomial_2.witt_coefficient_condition F γ m z)
    (hz' : MultivariatePolynomial_2.witt_coefficient_condition F γ m z') (hd : MultivariatePolynomial_2.witt_coefficient_condition F (δ + γ) m (z - z')) (k : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simp only [pow_zero, sub_self]; exact MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
  rw [← geom_sum₂_mul]
  refine ((MultivariatePolynomial_2.witt_coefficient_condition.pol_100 (γ := k * γ) fun i hi => ?_).mul hd).ideal_morphism_transport (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).ideal_morphism_transport ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]; ring

theorem witt_condition_monomial_difference (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, MultivariatePolynomial_2.witt_coefficient_condition F (γ v) m (z v)) (hz' : ∀ v, MultivariatePolynomial_2.witt_coefficient_condition F (γ v) m (z' v))
    (hd : ∀ v, MultivariatePolynomial_2.witt_coefficient_condition F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition F (δ + Finsupp.weight γ d) m
        ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simp only [Finsupp.prod_zero_index, sub_self]; exact MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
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
variable {κ : Type} {dep : κ → ℕ}

def relation_term_weight_2 (p : ℕ) (dep : κ → ℕ) : Mat_100 dep →+ ℤ :=
  Finsupp.weight fun v : RelationTerm dep => (p : ℤ) ^ v.1.2

theorem multi_index_weight_eq_sum_1 (p : ℕ) [Fintype κ] [DecidableEq κ] (J : Mat_100 dep) :
    relation_term_weight_2 p dep J = ∑ l, (exists_ring_maps_with_nilpotent_images p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [exists_ring_maps_with_nilpotent_images]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [exists_ring_maps_with_nilpotent_images, map_add, Nat.cast_add]
  | single v k =>
    rw [relation_term_weight_2, Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [exists_ring_maps_with_nilpotent_images, Finsupp.weight_single]
    · intro l _ hl
      simp [exists_ring_maps_with_nilpotent_images, Finsupp.weight_single, Ne.symm hl]
    · simp

theorem normalized_weight_eq_div_prime_pow {p : ℕ} [Fact p.Prime] [Fintype κ] [DecidableEq κ] {m : ℕ}
    (J : Mat_100 fun _ : κ => m + 1) : finrank_adjoin_le_card_of_galois_labels p 1 J = (relation_term_weight_2 p _ J : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [adjoint_weight_one_eq_sum, multi_index_weight_eq_sum_1]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.one_apply, one_mul]
  rw [pow_succ, mul_div_mul_right _ _ hp]

theorem weighted_degree_sum_type {ν : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]

end weights

section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem witt_coefficient_condition_map_const {σ : Type} (Φ : MultivariatePolynomial_2.Mri_100 S) (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ}
    {a : WittVector p S}
    (ha : MultivariatePolynomial_2.witt_coefficient_condition Φ γ m a) :
    MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := by
  classical
  intro j hj
  rw [WittVector.map_coeff, mem_weighted_polynomials_iff]
  intro J
  rw [coeff_C]
  split_ifs with blo_104
  · subst blo_104; simpa using ha j hj
  · exact zero_mem _

omit [Fact p.Prime] in
theorem witt_coefficient_condition_zero {m : ℕ} (a : WittVector p S) : MultivariatePolynomial_2.witt_coefficient_condition (graded_piece S) 0 m a := fun j _ => by
  rw [mem_trivial_filtration_iff]; left; simp

omit [Fact p.Prime] in
theorem variable_mem_weight_filtration_of_add_eq_zero {σ : Type} {Φ : MultivariatePolynomial_2.Mri_100 S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (ring_filtration_of_submodules Φ w).F x := by
  classical
  rw [mem_weighted_polynomials_iff]
  intro J
  rw [coeff_X]
  split_ifs with blo_104
  · subst blo_104; rw [h1]; exact Φ.one
  · exact zero_mem _

omit [Fact p.Prime] in
theorem weighted_filtration_mem {κ : Type} {dep : κ → ℕ} (Φ : MultivariatePolynomial_2.Mri_100 S) (k : ℤ) (v : RelationTerm dep) :
    (X v : Pol_101 S dep) ∈ (ring_filtration_of_submodules Φ (k • relation_term_weight_2 p dep)).F (-k * (p : ℤ) ^ v.1.2) :=
  variable_mem_weight_filtration_of_add_eq_zero v (by simp [relation_term_weight_2, Finsupp.weight_single])

omit [Fact p.Prime] in
theorem witt_condition_of_prime_power_weights {κ : Type} {dep : κ → ℕ} (Φ : MultivariatePolynomial_2.Mri_100 S) (k : ℤ) (m : ℕ) (l : κ) :
    MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules Φ (k • relation_term_weight_2 p dep)) (-k) m (exists_universal_support_polynomial p dep S l) := by
  intro j _
  show (if h : j < dep l then (X (⟨(l, j), h⟩ : RelationTerm dep) : MvPolynomial (RelationTerm dep) S) else 0) ∈
    (ring_filtration_of_submodules Φ (k • relation_term_weight_2 p dep)).F (-k * (p : ℤ) ^ j)
  split_ifs with h
  · exact weighted_filtration_mem Φ k ⟨(l, j), h⟩
  · exact zero_mem _

end points

section h_arg_14105
variable {ν κ : Type} [Fintype ν] [Fintype κ]

theorem support_weight_bounds {d : ν ⊕ κ →₀ ℕ} (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l)) :
    2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
      1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rcases h with ⟨k, hk⟩ | h
  · have h1 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h2 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    constructor <;> linarith
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    constructor <;> linarith

theorem two_le_sum_degrees {d : ν ⊕ κ →₀ ℕ}
    (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l))
    (hl : ∃ l, d (.inl l) ≠ 0) : 2 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  obtain ⟨l, hl⟩ := hl
  have h1 : (1 : ℤ) ≤ d (.inl l) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
  have h2 : (d (.inl l) : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) :=
    Finset.single_le_sum (f := fun l => (d (.inl l) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ l)
  rcases h with ⟨k, hk⟩ | h
  · have h3 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h4 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    linarith
  · have h3 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith

end h_arg_14105

section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S]

def witt_equation_value (m : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S))
    (η : WittCoordinateLift p ν (Pol_101 S fun _ : κ => m + 1)) (i : ν) : WittVector p (Pol_101 S fun _ : κ => m + 1) :=
  eval₂ (WittVector.map C) (Sum.elim η (exists_universal_support_polynomial p _ S)) (N i)

theorem coefficient_condition_of_support [Fintype ν] [Fintype κ] {Φ : MultivariatePolynomial_2.Mri_100 S} (hΦ : Monotone Φ.F) {m c : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)} (hN : ∀ i a, MultivariatePolynomial_2.witt_coefficient_condition Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : WittCoordinateLift p ν (Pol_101 S fun _ : κ => m + 1)}
    (hΨ : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules Φ ((2 * c : ℤ) • relation_term_weight_2 p fun _ : κ => m + 1)) (-c) m (η i))
    (hΓ : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules (graded_piece S) (relation_term_weight_2 p fun _ : κ => m + 1)) (-1) m (η i))
    (i : ν) :
    MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules Φ ((2 * c : ℤ) • relation_term_weight_2 p fun _ : κ => m + 1)) (-c) m
        (witt_equation_value m N η i) ∧
      MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules (graded_piece S) (relation_term_weight_2 p fun _ : κ => m + 1)) (-1) m
          (witt_equation_value m N η i) := by
  rw [witt_equation_value, eval₂_eq]
  constructor
  · have hz : ∀ v, MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules Φ ((2 * c : ℤ) • relation_term_weight_2 p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m
            (Sum.elim η (exists_universal_support_polynomial p _ S) v) := by
      rintro (l | l)
      · exact hΨ l
      · exact witt_condition_of_prime_power_weights Φ (2 * c) m l
    refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun d hd => ?_
    refine ((witt_coefficient_condition_map_const Φ _ (hN i d)).mul (witt_coefficient_condition_prod_pow _ _ hz d)).mono (weighted_filtration_monotone_1 hΦ _) ?_
    rw [weighted_degree_sum_type]
    have h2 := (support_weight_bounds (hsupp i d hd)).1
    nlinarith [mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg c)]
  · have hz : ∀ v, MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules (graded_piece S) (relation_term_weight_2 p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (exists_universal_support_polynomial p _ S) v) := by
      rintro (l | l)
      · exact hΓ l
      · simpa using witt_condition_of_prime_power_weights (graded_piece S) 1 m l
    refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun d hd => ?_
    refine ((witt_coefficient_condition_map_const (graded_piece S) _ (witt_coefficient_condition_zero (m := m) ((N i).coeff d))).mul
      (witt_coefficient_condition_prod_pow _ _ hz d)).mono (weighted_filtration_monotone_1 monotone_graded_piece _) ?_
    rw [weighted_degree_sum_type]
    have h1 := (support_weight_bounds (hsupp i d hd)).2
    linarith

theorem witt_coordinate_bound_1 [Fintype ν] [Fintype κ] {m : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : WittCoordinateLift p ν (Pol_101 S fun _ : κ => m + 1)} {r : ℕ}
    (hη : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules (graded_piece S) (relation_term_weight_2 p fun _ : κ => m + 1)) (-1) m (η i))
    (complex_coordinates : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules (graded_piece S) (relation_term_weight_2 p fun _ : κ => m + 1)) (-1) m (η' i))
    (hd : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules (graded_piece S) (relation_term_weight_2 p fun _ : κ => m + 1)) (-(r : ℤ) - 1) m
      (η i - η' i)) (i : ν) :
    MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules (graded_piece S) (relation_term_weight_2 p fun _ : κ => m + 1)) (-(r : ℤ) - 2) m
      (witt_equation_value m N η i - witt_equation_value m N η' i) := by
  rw [witt_equation_value, witt_equation_value, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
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
  · push Not at hA
    have hz : ∀ ζ : WittCoordinateLift p ν (Pol_101 S fun _ : κ => m + 1),
        (∀ i, MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules (graded_piece S) (relation_term_weight_2 p fun _ : κ => m + 1)) (-1) m (ζ i)) →
        ∀ v, MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules (graded_piece S) (relation_term_weight_2 p fun _ : κ => m + 1))
          (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim ζ (exists_universal_support_polynomial p _ S) v) := by
      intro ζ hζ v
      rcases v with l | l
      · exact hζ l
      · simpa using witt_condition_of_prime_power_weights (graded_piece S) 1 m l
    have h_loc_17015 : ∀ v, MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules (graded_piece S) (relation_term_weight_2 p fun _ : κ => m + 1))
        (-(r : ℤ) + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim η (exists_universal_support_polynomial p _ S) v - Sum.elim η' (exists_universal_support_polynomial p _ S) v) := by
      rintro (l | l)
      · exact (hd l).ideal_morphism_transport (by simp only [Sum.elim_inl]; ring)
      · simp only [Sum.elim_inr, sub_self]
        exact MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
    refine ((witt_coefficient_condition_map_const (graded_piece S) _ (witt_coefficient_condition_zero (m := m) ((N i).coeff d))).mul
      (witt_condition_monomial_difference _ _ _ _ (hz η hη) (hz η' complex_coordinates) h_loc_17015 d)).mono (weighted_filtration_monotone_1 monotone_graded_piece _) ?_
    rw [weighted_degree_sum_type]
    have h2 := two_le_sum_degrees (hsupp i d hd') hA
    linarith

end iteration

theorem support_coefficient_filtration_holds : support_coeff_mem_filtration := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  have e : ∀ n, (witt_equation_value m N)^[n + 1] 0 = witt_equation_value m N ((witt_equation_value m N)^[n] 0) :=
    fun n => Function.iterate_succ_apply' _ _ _
  have good : ∀ r i,
      MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules Φ ((2 * c : ℤ) • relation_term_weight_2 p fun _ : κ => m + 1)) (-c) m
        ((witt_equation_value m N)^[r] 0 i) ∧
      MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules (graded_piece S) (relation_term_weight_2 p fun _ : κ => m + 1)) (-1) m
        ((witt_equation_value m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; exact ⟨MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion, MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion⟩
    | succ r ih =>
      intro i
      rw [e r]
      exact coefficient_condition_of_support hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff : ∀ r : ℕ, ∀ i, MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules (graded_piece S) (relation_term_weight_2 p fun _ : κ => m + 1))
      (-(r : ℤ) - 1) m
      ((witt_equation_value m N)^[r + 1] 0 i - (witt_equation_value m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; simpa using (good 1 i).2
    | succ r ih =>
      intro i
      have h := witt_coordinate_bound_1 hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i
      rw [← e (r + 1), ← e r] at h
      exact h.ideal_morphism_transport (by push_cast; ring)
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨(witt_equation_value m N)^[t * p ^ m] 0, fun i j hj => ⟨?_, ?_, ?_⟩⟩
  · have h := mem_weighted_polynomials_iff.1 ((good (t * p ^ m) i).2 j hj)
    rw [weighted_polynomial_submodule_1, mem_restrictSupport_iff]
    intro J blo_104
    rcases mem_trivial_filtration_iff.1 (h J) with h0 | h0
    · show (p : ℝ) ^ j / (p : ℝ) ^ m ≤ finrank_adjoin_le_card_of_galois_labels p 1 J
      rw [normalized_weight_eq_div_prime_pow, div_le_div_iff_of_pos_right projection_intertwines_matrix]
      have h1 : (p : ℤ) ^ j ≤ relation_term_weight_2 p (fun _ : κ => m + 1) J := by linarith
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp blo_104)
  · intro J
    refine hΦ ?_ (mem_weighted_polynomials_iff.1 ((good (t * p ^ m) i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, multi_index_weight_eq_sum_1]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e' : eval₂ (WittVector.map C) (Sum.elim ((witt_equation_value m N)^[t * p ^ m] 0)
        (exists_universal_support_polynomial p (fun _ : κ => m + 1) S)) (N i) = (witt_equation_value m N)^[t * p ^ m + 1] 0 i := by
      rw [e]; rfl
    rw [e', ← neg_sub]
    have h := mem_weighted_polynomials_iff.1 ((diff (t * p ^ m) i).exi_106 j hj)
    rw [weighted_polynomial_submodule_1, mem_restrictSupport_iff]
    intro J blo_104
    rcases mem_trivial_filtration_iff.1 (h J) with h0 | h0
    · show (t : ℝ) ≤ finrank_adjoin_le_card_of_galois_labels p 1 J
      rw [normalized_weight_eq_div_prime_pow, le_div_iff₀ projection_intertwines_matrix]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ hp1
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ relation_term_weight_2 p (fun _ : κ => m + 1) J := by nlinarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp blo_104)

end w_arith.V.local_taylor_congruence
