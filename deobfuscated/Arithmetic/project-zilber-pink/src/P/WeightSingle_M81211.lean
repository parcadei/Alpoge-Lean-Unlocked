module
public import P.MemIffSupportWeightLe_M28137

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {h_loc_2562 : κ → ℕ} {K : Type} [CommRing K]

def map_val_1 (φ : κ → ι) (h : ∀ k, h_loc_2562 k = dep (φ k)) (v : RelationTerm h_loc_2562) : RelationTerm dep :=
  ⟨(φ v.1.1, v.1.2), h v.1.1 ▸ v.2⟩

variable {φ : κ → ι} (h : ∀ k, h_loc_2562 k = dep (φ k))

omit [Fact p.Prime] in
theorem eval_universal_eq_rename : ev K h_loc_2562 (fun k => exists_universal_support_polynomial p dep K (φ k)) = rename (map_val_1 φ h) :=
  MvPolynomial.algHom_ext fun v => by rw [ev_variable, rename_X]; exact dite_eq_left (h v.1.1 ▸ v.2)

theorem map_rename_universal_witt (k : κ) :
    WittVector.map (rename (map_val_1 φ h) : Pol_101 K h_loc_2562 →ₐ[K] Pol_101 K dep).toRingHom (exists_universal_support_polynomial p h_loc_2562 K k) =
      exists_universal_support_polynomial p dep K (φ k) := by
  ext1 j
  simp only [WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with h1 h2 h2
  exacts [rename_X _ _, absurd (by rwa [h k] at h1) h2, absurd (by rwa [h k]) h1, map_zero _]

omit [Fact p.Prime] in
theorem weight_rename_of_proportional (ω : ι → ℝ) (a : Mat_100 h_loc_2562) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.mapDomain (map_val_1 φ h) a) = finrank_adjoin_le_card_of_galois_labels p (fun k => ω (φ k)) a := by
  induction a using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, finrank_adjoin_le_card_of_galois_labels, finrank_adjoin_le_card_of_galois_labels, map_zero, map_zero]
  | add a b ha hb => simp only [Finsupp.mapDomain_add, finrank_adjoin_le_card_of_galois_labels, map_add] at ha hb ⊢; rw [ha, hb]
  | single v c =>
    rw [Finsupp.mapDomain_single, finrank_adjoin_le_card_of_galois_labels, finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, Finsupp.weight_single]
    simp only [map_val_1, exists_monic_division_degree_bound, h]

omit [Fact p.Prime] in
theorem rename_mem_weight_filtration {ω : ι → ℝ} {γ : ℝ} {Q : Pol_101 K h_loc_2562} (hQ : Q ∈ weight_filtration_1 p h_loc_2562 K (fun k => ω (φ k)) γ) :
    rename (map_val_1 φ h) Q ∈ weight_filtration_1 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  exact (weight_rename_of_proportional h ω b).trans_le (hQ (mem_support_iff.2 hb))

variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : Pol_101 K dep}

omit [Fact p.Prime] in
theorem weight_single_1 (v : RelationTerm dep) (k : ℕ) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single v k) = k * (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]

theorem weighted_coordinate_mem (v : RelationTerm dep) (k : ℕ) :
    (X v ^ k : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K ω (k * (ω v.1.1 * exists_monic_division_degree_bound p v)) := by
  classical
  rw [mem_weighted_polynomial_subspace_iff, X_pow_eq_monomial]
  exact fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha), weight_single_1]

theorem mem_weight_filtration_of_mem_unit_submodule (hQ : Q ∈ weighted_polynomial_subspace p dep K ω γ) : Q ∈ weight_filtration_1 p dep K ω γ :=
  mem_iff_support_weight_le.2 fun a ha => le_of_eq (mem_weighted_polynomial_subspace_iff.1 hQ a ha)

theorem mem_weighted_space_of_strong_bound (hQ : Q ∈ weighted_polynomial_subspace p dep K ω γ) : Q ∈ weighted_polynomial_submodule_1 p dep K ω γ :=
  mem_filtration_iff_support.2 fun a ha => ge_of_eq (mem_weighted_polynomial_subspace_iff.1 hQ a ha)

theorem mem_filtration_of_lt (hQ : Q ∈ weighted_polynomial_submodule_1 p dep K ω γ) (hγ : γ' < γ) : Q ∈ weighted_polynomial_space p dep K ω γ' :=
  mem_weight_submodule_iff.2 fun a ha => lt_of_lt_of_le hγ (mem_filtration_iff_support.1 hQ a ha)

theorem mem_weight_filtration_of_lt_1 (hQ : Q ∈ weight_filtration_1 p dep K ω γ) (hγ : γ < γ') : Q ∈ weight_filtration p dep K ω γ' :=
  mem_weighted_submodule_iff_support.2 fun a ha => lt_of_le_of_lt (mem_iff_support_weight_le.1 hQ a ha) hγ

theorem weighted_polynomial_space_mul (hω : ∀ l, 0 ≤ ω l) (hQ : Q ∈ weighted_polynomial_space p dep K ω γ) (R : Pol_101 K dep) :
    Q * R ∈ weighted_polynomial_space p dep K ω γ := by
  simpa only [add_zero] using mul_mem_weighted_polynomial_space hQ (R := R) (mem_filtration_iff_support.2 fun a _ => degree_nonneg_of_effective hω a)

theorem mem_weight_filtration_of_mul_pow {v : RelationTerm dep} {k : ℕ} (hQ : X v ^ k * Q ∈ weight_filtration p dep K ω γ) :
    Q ∈ weight_filtration p dep K ω (γ - k * (ω v.1.1 * exists_monic_division_degree_bound p v)) := by
  refine mem_weighted_submodule_iff_support.2 fun a ha => ?_
  have hm : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 ha
  have := mem_weighted_submodule_iff_support.1 hQ _ hm
  rw [support_partial_degree_add, weight_single_1] at this
  linarith

theorem x_pow_dvd_of_support {σ : Type} {A : MvPolynomial σ K} {v : σ} {k : ℕ}
    (hA : ∀ a ∈ A.support, k ≤ a v) : X v ^ k ∣ A := by
  rw [A.as_sum, X_pow_eq_monomial]
  exact Finset.dvd_sum fun a ha =>
    monomial_dvd_monomial.2 ⟨Or.inr (Finsupp.single_le_iff.2 (hA a ha)), one_dvd _⟩

theorem coefficient_bound_nonneg [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T l :=
  ite_nonneg zero_le_one le_rfl

theorem univ_coefficient_eq_one [Fintype ι] [DecidableEq ι] : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset ι) = 1 :=
  funext fun l => ite_eq_left (Finset.mem_univ l)

variable [DecidableEq ι] {n : ℕ} {T : Finset ι}

private theorem prime_cast_pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

private theorem weighted_degree_rescaling (hn : ∀ l, dep l ≤ n) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) a = (Finsupp.weight (weighted_monomial_index p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  rw [eq_div_iff (pow_pos prime_cast_pos n).ne', weight_mul_prime_eq hn]

omit [Fact p.Prime] in
theorem polynomial_filtration_monotone_2 : Monotone (witt_coefficient_filtration p dep K n T).F := MultivariatePolynomial_2.monotone_weight_filtration _

omit [Fact p.Prime] in
theorem algebra_map_mem_witt_filtration_zero (c : K) : algebraMap K (Pol_101 K dep) c ∈ (witt_coefficient_filtration p dep K n T).F 0 :=
  MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c

theorem witt_filtration_monotone_2 (y : WittCoordinateLift p ι K) : Monotone (witt_complexity_filtration dep K n T y).F :=
  fun _ _ hx _ hQ => MultivariatePolynomial_2.monotone_weight_filtration (R := K) (fun v : RelationTerm dep => -(weighted_monomial_index p n T v : ℤ)) hx hQ

theorem algebra_map_mem_witt_filtration_zero_1 (y : WittCoordinateLift p ι K) (c : K) : algebraMap K (Pol_101 K dep) c ∈ (witt_complexity_filtration dep K n T y).F 0 := by
  change trdeg_of_independent_coordinate_polynomials dep K y (algebraMap K (Pol_101 K dep) c) ∈
    (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v : RelationTerm dep => -(weighted_monomial_index p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c

theorem mem_weight_filtration_2 (hn : ∀ l, dep l ≤ n) {x : ℤ} (hQ : Q ∈ (witt_coefficient_filtration p dep K n T).F x) :
    Q ∈ weight_filtration_1 p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (x * p / (p : ℝ) ^ n) := by
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  have h1 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 hQ a ha
  rw [MultivariatePolynomial_2.weight_int_cast] at h1
  rw [weighted_degree_rescaling hn, div_le_div_iff_of_pos_right (pow_pos prime_cast_pos n)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg p)

theorem witt_eval_mem_weighted_submodule (hn : ∀ l, dep l ≤ n) {y : WittCoordinateLift p ι K} {s : ℕ}
    (hQ : Q ∈ (witt_complexity_filtration dep K n T y).F (-s)) :
    trdeg_of_independent_coordinate_polynomials dep K y Q ∈ weighted_polynomial_submodule_1 p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (s * p / (p : ℝ) ^ n) := by
  refine mem_filtration_iff_support.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (weighted_monomial_index p n T) a := MultivariatePolynomial_2.mem_neg_filtration_iff.1 hQ a ha
  rw [weighted_degree_rescaling hn, div_le_div_iff_of_pos_right (pow_pos prime_cast_pos n)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg p)

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}

theorem weight_eq_head_add_sum (a : Mat_100 fun _ : κ => m + 1) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = (∑ l, exists_ring_maps_with_nilpotent_images p a l : ℕ) * p / (p : ℝ) ^ (m + 1) := by
  simp only [adjoint_weight_one_eq_sum, Pi.one_apply, one_mul, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]

theorem witt_coefficient_weight_bound (hn : ∀ l, dep l ≤ m + 1) {c : ℕ} {z : WittCoordinateLift p κ (Pol_101 K dep)}
    (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p dep K (m + 1) Finset.univ) c m (z l)) {A : Pol_101 K fun _ : κ => m + 1}
    (hA : A ∈ weight_filtration_1 p _ K 1 γ) : ev K _ z A ∈ weight_filtration_1 p dep K 1 (c * γ) := by
  have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos prime_cast_pos m
  have key : ∀ a ∈ A.support, ((∑ l, exists_ring_maps_with_nilpotent_images p a l : ℕ) : ℝ) ≤ γ * (p : ℝ) ^ m := fun a ha => by
    have h := mem_iff_support_weight_le.1 hA a ha
    rwa [weight_eq_head_add_sum, pow_succ, mul_div_mul_right _ _ prime_cast_pos.ne', div_le_iff₀ projection_intertwines_matrix] at h
  have h1 := witt_eval_mem_filtration (Q := A) (witt_coefficient_filtration p dep K (m + 1) Finset.univ) polynomial_filtration_monotone_2 algebra_map_mem_witt_filtration_zero (z := z)
    (g := fun _ => (c : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊c * γ * (p : ℝ) ^ m⌋) fun a ha => by
      rw [Int.le_floor]
      push_cast
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast key a ha) (Nat.cast_nonneg c)
  have h2 := mem_weight_filtration_2 hn h1
  rw [univ_coefficient_eq_one] at h2
  refine mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h2 a ha).trans ?_
  rw [pow_succ, mul_div_mul_right _ _ prime_cast_pos.ne', div_le_iff₀ projection_intertwines_matrix]
  exact Int.floor_le _

omit [Fintype ι] in
theorem valuation_bound_monomial_eval (hn : ∀ l, dep l ≤ m + 1) {y : WittCoordinateLift p ι K} {η : WittCoordinateLift p κ (Pol_101 K dep)}
    (hη : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration dep K (m + 1) T y) (-1) m (η l)) (I : Mat_100 fun _ : κ => m + 1) :
    trdeg_of_independent_coordinate_polynomials dep K y (ev K _ η (monomial I 1)) ∈ weighted_polynomial_submodule_1 p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (finrank_adjoin_le_card_of_galois_labels p 1 I) := by
  classical
  rw [weight_eq_head_add_sum]
  refine witt_eval_mem_weighted_submodule hn (witt_eval_mem_filtration _ (witt_filtration_monotone_2 y) (algebra_map_mem_witt_filtration_zero_1 y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  simp

end Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1
