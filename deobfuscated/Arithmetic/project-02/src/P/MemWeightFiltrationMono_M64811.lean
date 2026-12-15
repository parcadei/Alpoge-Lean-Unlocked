module
public import P.RelationTermWeight_M43982

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

namespace weighted_filtration_membership

section augmented_atlas_filtration
variable {σ K : Type} [CommRing K]

def weighted_degree_filtration (w : σ → ℕ) : MultivariatePolynomial_2.Mri_100 (MvPolynomial σ K) where
  F γ :=
    { carrier := {b | ∀ d ∈ b.support, (Finsupp.weight w d : ℤ) = γ}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb d hd => by
        classical
        exact (Finset.mem_union.1 (support_add hd)).elim (ha d) (hb d)
      neg_mem' := fun {a} ha d hd => ha d (by rwa [support_neg] at hd) }
  one := by
    intro d hd
    rw [← C_1, C_apply] at hd
    rw [Finset.mem_singleton.1 (support_monomial_subset hd)]; simp
  mul := by
    classical
    intro x y a b ha hb d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.1 (support_mul a b hd)
    rw [map_add, Nat.cast_add, ha d₁ hd₁, hb d₂ hd₂]

end augmented_atlas_filtration

theorem filtration_pow_mem {S : Type} [CommRing S] (Φ : MultivariatePolynomial_2.Mri_100 S) {a : S} {γ : ℤ} (ha : a ∈ Φ.F γ) (n : ℕ) :
    a ^ n ∈ Φ.F (n * γ) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [pow_succ, h]; exact Φ.mul ih ha


theorem prod_mem_filtration_sum_1 {S τ : Type} [CommRing S] (Φ : MultivariatePolynomial_2.Mri_100 S) (s : Finset τ) (f : τ → S) (g : τ → ℤ)
    (h : ∀ t ∈ s, f t ∈ Φ.F (g t)) : ∏ t ∈ s, f t ∈ Φ.F (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact Φ.mul (h t (Finset.mem_insert_self t s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

section degrees
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {h_loc_2562 : κ → ℕ} {K : Type} [CommRing K]

theorem one_mem_weight_filtration_zero_1 (ω : ι → ℝ) : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  intro _ ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  show Finsupp.weight _ 0 ≤ 0
  simp

theorem mem_weight_filtration_mono_2 {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : Pol_101 K dep} (h : Q ∈ weight_filtration_1 p dep K ω γ) :
    Q ∈ weight_filtration_1 p dep K ω γ' :=
  fun _ ha => le_trans (h ha) hγ

variable [Fact p.Prime]

theorem prod_mem_weight_filtration_sum {τ : Type} {ω : ι → ℝ} (s : Finset τ) (f : τ → Pol_101 K dep) (γ : τ → ℝ)
    (h : ∀ t ∈ s, f t ∈ weight_filtration_1 p dep K ω (γ t)) : ∏ t ∈ s, f t ∈ weight_filtration_1 p dep K ω (∑ t ∈ s, γ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weight_filtration_zero_1 ω
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact mul_mem_weight_filtration_add_2 (h t (Finset.mem_insert_self t s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem weight_eq_support_sum_1 {m : ℕ} (h_linIndep_45 : ∀ l, dep l = m + 1) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [exists_monic_division_degree_bound, h_linIndep_45, pow_succ, pow_succ]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]


theorem weight_filtration_of_coordinate_bounds {m : ℕ} (h_linIndep_45 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ : ℝ} (x : WittCoordinateLift p ι (Pol_101 K h_loc_2562))
    (hx : ∀ v : RelationTerm dep, (x v.1.1).coeff v.1.2 ∈ weight_filtration_1 p h_loc_2562 K ω' (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    (a : Mat_100 dep) : ev K dep x (monomial a 1) ∈ weight_filtration_1 p h_loc_2562 K ω' (Λ * finrank_adjoin_le_card_of_galois_labels p 1 a) := by
  have h : ev K dep x (monomial a 1) = ∏ v ∈ a.support, (x v.1.1).coeff v.1.2 ^ a v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rw [h, weight_eq_support_sum_1 h_linIndep_45, Finset.mul_sum]
  refine prod_mem_weight_filtration_sum _ _ _ fun v _ => ?_
  convert pow_mem_weight_filtration_4 (hx v) (a v) using 2
  ring

theorem witt_coefficient_weight_bound {m : ℕ} (h_linIndep_45 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ γ : ℝ} (hΛ : 0 ≤ Λ) (x : WittCoordinateLift p ι (Pol_101 K h_loc_2562))
    (hx : ∀ v : RelationTerm dep, (x v.1.1).coeff v.1.2 ∈ weight_filtration_1 p h_loc_2562 K ω' (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K 1 γ) : ev K dep x Q ∈ weight_filtration_1 p h_loc_2562 K ω' (Λ * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (mem_weight_filtration_mono_2 (mul_le_mul_of_nonneg_left (hQ ha) hΛ) (weight_filtration_of_coordinate_bounds h_linIndep_45 x hx a))

end degrees

section exists_universal_chart_overlap
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

abbrev weight_filtration_index_type_1 : Type := RelationTerm (fun _ : Fin 5 => m + 1) ⊕ Fin (m + 1)

def weighted_polynomial_index : weight_filtration_index_type_1 m → ℕ := Sum.elim (fun v => p ^ v.1.2) fun _ => 0

def polynomial_index_weight_3 : weight_filtration_index_type_1 m → ℕ := Sum.elim (fun _ => 0) fun j => p ^ (j : ℕ)

def indexed_witt_vector (j₀ : Fin 5) : WittVector p (MvPolynomial (weight_filtration_index_type_1 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inl ⟨(j₀, j), h⟩) else 0

def mv_polynomial_witt_vector : WittVector p (MvPolynomial (weight_filtration_index_type_1 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inr ⟨j, h⟩) else 0

def witt_coordinate_pair_1 (c' : WittVector p K) (j₀ : Fin 5) : WittCoordinateLift p (Fin 2) (MvPolynomial (weight_filtration_index_type_1 m) K) :=
  ![0, WittVector.map C c' * indexed_witt_vector p K m j₀ * mv_polynomial_witt_vector p K m]

def exi_118 (r : ℕ) (ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)) (w : WittVector p (Pol_101 K (block_index r m))) :
    MvPolynomial (weight_filtration_index_type_1 m) K →ₐ[K] Pol_101 K (block_index r m) :=
  aeval (Sum.elim (fun v => (witt_lift_of_constraints p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

variable {p K m}

theorem constant_mem_weighted_space_1 {σ : Type} (w : σ → ℕ) (c : K) : C c ∈ (weighted_degree_filtration (K := K) w).F 0 := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp

theorem variable_mem_weighted_filtration {σ : Type} (w : σ → ℕ) (s : σ) : X s ∈ (weighted_degree_filtration (K := K) w).F (w s) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single s 1) (1 : K)).support := hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd'), Finsupp.weight_single, smul_eq_mul, one_mul]

theorem right_exponent_eq_prime_power {w : weight_filtration_index_type_1 m → ℕ} (a b : ℤ) (hab : a + b = 1)
    (hrel : ∀ (j₀ : Fin 5) (j : ℕ) (h : j < m + 1), (w (Sum.inl ⟨(j₀, j), h⟩) : ℤ) = a * (p : ℤ) ^ j)
    (h_loc_11972 : ∀ (j : ℕ) (h : j < m + 1), (w (Sum.inr ⟨j, h⟩) : ℤ) = b * (p : ℤ) ^ j)
    (c' : WittVector p K) (j₀ : Fin 5) (l : Fin 2) : MultivariatePolynomial_2.witt_coefficient_condition (weighted_degree_filtration w) 1 m (witt_coordinate_pair_1 p K m c' j₀ l) := by
  have hc : MultivariatePolynomial_2.witt_coefficient_condition (weighted_degree_filtration (K := K) w) 0 m (WittVector.map C c') := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]; exact constant_mem_weighted_space_1 w _
  have hr : MultivariatePolynomial_2.witt_coefficient_condition (weighted_degree_filtration (K := K) w) a m (indexed_witt_vector p K m j₀) := fun j hj => by
    simp only [indexed_witt_vector, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hrel j₀ j]
    exact variable_mem_weighted_filtration w _
  have hw : MultivariatePolynomial_2.witt_coefficient_condition (weighted_degree_filtration (K := K) w) b m (mv_polynomial_witt_vector p K m) := fun j hj => by
    simp only [mv_polynomial_witt_vector, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← h_loc_11972 j]
    exact variable_mem_weighted_filtration w _
  fin_cases l
  · exact MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
  · exact ((hc.mul hr).mul hw).ideal_morphism_transport (by rw [zero_add, hab])

end exists_universal_chart_overlap

section exi_118
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)}
  {w : WittVector p (Pol_101 K (block_index r m))} {c' : WittVector p K} {j₀ : Fin 5}

theorem truncate_witt_pair (l : Fin 2) :
    WittVector.truncate (m + 1)
        (WittCoordinateLift.map (exi_118 p K m r ρ w : MvPolynomial (weight_filtration_index_type_1 m) K →+* Pol_101 K (block_index r m)) (witt_coordinate_pair_1 p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w] : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m))) l) := by
  fin_cases l
  · simp [WittCoordinateLift.map, witt_coordinate_pair_1]
  · show WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C c' * indexed_witt_vector p K m j₀ * mv_polynomial_witt_vector p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.2 fun j hj => ?_
    · simp [exi_118]
    · simp only [indexed_witt_vector, exi_118, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [mv_polynomial_witt_vector, exi_118, hj]

theorem specialize_monomial_eq (I : Mat_100 (exponent_vector 2 (m + 1))) :
    ev K (exponent_vector 2 (m + 1)) (![0, WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w] : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m)))
        (monomial I 1) =
      exi_118 p K m r ρ w (ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m c' j₀) (monomial I 1)) := by
  rw [map_coordinate_eval, ev_eq_of_truncate_eq (fun l => (truncate_witt_pair l).symm)]

theorem witt_coefficient_bound {w' : weight_filtration_index_type_1 m → ℕ} (h_loc_1503 : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (weighted_degree_filtration (K := K) w') 1 m (witt_coordinate_pair_1 p K m c' j₀ l))
    (I : Mat_100 (exponent_vector 2 (m + 1))) :
    ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m c' j₀) (monomial I 1) ∈
      (weighted_degree_filtration w').F (∑ v ∈ I.support, (I v : ℤ) * (1 * (p : ℤ) ^ v.1.2)) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact prod_mem_filtration_sum_1 _ _ _ _ fun v _ => filtration_pow_mem _ (h_loc_1503 v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (I v)

theorem cast_weight_eq_pow_mul {w' : weight_filtration_index_type_1 m → ℕ} (h_loc_1503 : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (weighted_degree_filtration (K := K) w') 1 m (witt_coordinate_pair_1 p K m c' j₀ l))
    (I : Mat_100 (exponent_vector 2 (m + 1))) {d : weight_filtration_index_type_1 m →₀ ℕ}
    (hd : d ∈ (ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m c' j₀) (monomial I 1)).support) :
    (Finsupp.weight w' d : ℝ) / (p : ℝ) ^ m = finrank_adjoin_le_card_of_galois_labels p 1 I := by
  have h := congrArg (Int.cast : ℤ → ℝ) (witt_coefficient_bound h_loc_1503 I d hd)
  push_cast at h
  rw [h, weight_eq_support_sum_1 (fun _ => rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end exi_118

section valuation_monomial_lt_comparison
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)}
  {w : WittVector p (Pol_101 K (block_index r m))} {c' : WittVector p K} {j₀ : Fin 5}

def monomial_exponent_array (d : weight_filtration_index_type_1 m →₀ ℕ) : Mat_100 (fun _ : Fin 5 => m + 1) := Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)

theorem eval_monomial_eq_coeff_prod (d : weight_filtration_index_type_1 m →₀ ℕ) :
    exi_118 p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (witt_lift_of_constraints p K r m ρ) (monomial (monomial_exponent_array d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [exi_118, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [monomial_exponent_array]

theorem weight_monomial_exponent (d : weight_filtration_index_type_1 m →₀ ℕ) :
    finrank_adjoin_le_card_of_galois_labels p 1 (monomial_exponent_array d) = (Finsupp.weight (weighted_polynomial_index p m) d : ℝ) / (p : ℝ) ^ m := by
  rw [weight_eq_support_sum_1 (fun _ => rfl), Finset.sum_subset (Finset.subset_univ _)
    (fun v _ wed_100 => by rw [Finsupp.notMem_support_iff.1 wed_100, Nat.cast_zero, zero_mul]),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [monomial_exponent_array, weighted_polynomial_index, Finset.sum_div, mul_div_assoc]

theorem coeff_prod_mem_weight_filtration {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ weight_filtration_1 p (block_index r m) K 1 (Γ * p ^ j / p ^ m))
    (d : weight_filtration_index_type_1 m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      weight_filtration_1 p (block_index r m) K 1 (Γ * ((Finsupp.weight (polynomial_index_weight_3 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine mem_weight_filtration_mono_2 (le_of_eq ?_)
    (prod_mem_weight_filtration_sum Finset.univ _ _ fun j _ => pow_mem_weight_filtration_4 (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [polynomial_index_weight_3, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end valuation_monomial_lt_comparison

section holomorphic_family_compact_estimate
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)} {w : WittVector p (Pol_101 K (block_index r m))} {c' : WittVector p K}
  {j₀ : Fin 5}

theorem monomial_mem_witt_relation_span {d : weight_filtration_index_type_1 m →₀ ℕ} (h1 : 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 (monomial_exponent_array d)) (hk : finrank_adjoin_le_card_of_galois_labels p 1 (monomial_exponent_array d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (witt_lift_of_constraints p K r m ρ) (monomial (monomial_exponent_array d) 1) ∈ witt_relation_span p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem weight_bound_of_coeff_filtration {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ weight_filtration_1 p (block_index r m) K 1 (Γ * p ^ j / p ^ m)) (I : Mat_100 (exponent_vector 2 (m + 1)))
    (h1 : 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I) (hID : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ D') (hD' : D' ≤ k) {Q : Pol_101 K (block_index r m)}
    (hQ : Q ∈ weight_filtration_1 p (block_index r m) K 1 (Λ * (D' - finrank_adjoin_le_card_of_galois_labels p 1 I))) :
    Q * ev K (exponent_vector 2 (m + 1))
        (![0, WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w] : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m))) (monomial I 1) ∈
      witt_relation_span p K r m k ρ * weight_filtration_1 p (block_index r m) K 1 ((Λ + Γ) * D') := by
  have hrel := right_exponent_eq_prime_power (K := K) (w := weighted_polynomial_index p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have h_loc_11972 := right_exponent_eq_prime_power (K := K) (w := polynomial_index_weight_3 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [specialize_monomial_eq, (ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m c' j₀) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m c' j₀) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 (monomial_exponent_array d) = finrank_adjoin_le_card_of_galois_labels p 1 I := by rw [weight_monomial_exponent, cast_weight_eq_pow_mul hrel I hd]
  have h_loc_16860 := coeff_prod_mem_weight_filtration hw d
  rw [cast_weight_eq_pow_mul h_loc_11972 I hd] at h_loc_16860
  rw [hm, map_smul, eval_monomial_eq_coeff_prod, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (witt_lift_of_constraints p K r m ρ) (monomial (monomial_exponent_array d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (witt_lift_of_constraints p K r m ρ) (monomial (monomial_exponent_array d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul (monomial_mem_witt_relation_span (exists_weighted_homogeneous_monic_relation ▸ h1) (exists_weighted_homogeneous_monic_relation ▸ hID.trans hD'))
    (mem_weight_filtration_mono_2 ?_ (mul_mem_weight_filtration_add_2 h_loc_16860 hQ)))
  nlinarith [degree_nonneg_of_effective (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end holomorphic_family_compact_estimate

end weighted_filtration_membership

open weighted_filtration_membership in
theorem witt_component : weighted_filtration_membership := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [exists_eval_sub_eq_sum x _ P (subset_refl _), eval_polynomial_on_witt_lifts,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ D'
  · exact weight_bound_of_coeff_filtration hΛ hΓ hw I h1 hID hD'
      (witt_coefficient_weight_bound (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (derivative_mem_weight_filtration_2 I hP))
  · have house_zero_2 : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ D' - finrank_adjoin_le_card_of_galois_labels p 1 I := derivative_mem_weight_filtration_2 I hP ha
      rw [not_le] at hID
      linarith [degree_nonneg_of_effective (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [house_zero_2, map_zero, zero_mul]
    exact zero_mem _

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
