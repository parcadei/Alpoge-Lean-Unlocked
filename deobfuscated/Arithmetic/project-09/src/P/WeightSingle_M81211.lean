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
theorem eval_universal_eq_rename : ev K h_loc_2562 (fun k => exists_universal_support_polynomial p dep K (φ k)) = rename (map_val_1 φ h) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  have wed_100 : v.1.2 < dep (φ v.1.1) := h v.1.1 ▸ v.2
  rw [ev_variable, rename_X, exists_universal_support_polynomial, WittVector.coeff_mk, dite_eq_left wed_100]
  rfl

theorem map_rename_universal_witt (k : κ) :
    WittVector.map (rename (map_val_1 φ h) : Pol_101 K h_loc_2562 →ₐ[K] Pol_101 K dep).toRingHom (exists_universal_support_polynomial p h_loc_2562 K k) = exists_universal_support_polynomial p dep K (φ k) := by
  ext1 j
  rw [WittVector.map_coeff, exists_universal_support_polynomial, exists_universal_support_polynomial, WittVector.coeff_mk, WittVector.coeff_mk]
  by_cases hj : j < h_loc_2562 k
  · rw [dite_eq_left hj, dite_eq_left (h k ▸ hj)]
    exact rename_X _ _
  · rw [dite_eq_right hj, dite_eq_right (h k ▸ hj), map_zero]

omit [Fact p.Prime] in
theorem weight_rename_of_proportional (ω : ι → ℝ) (a : Mat_100 h_loc_2562) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.mapDomain (map_val_1 φ h) a) = finrank_adjoin_le_card_of_galois_labels p (fun k => ω (φ k)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [finrank_adjoin_le_card_of_galois_labels]
  | add a b ha hb => rw [Finsupp.mapDomain_add, finrank_adjoin_le_card_of_galois_labels, finrank_adjoin_le_card_of_galois_labels, map_add, map_add]; exact congrArg₂ _ ha hb
  | single v c =>
    rw [Finsupp.mapDomain_single, finrank_adjoin_le_card_of_galois_labels, finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, Finsupp.weight_single]
    simp only [map_val_1, exists_monic_division_degree_bound, h]

omit [Fact p.Prime] in
theorem rename_mem_weight_filtration {ω : ι → ℝ} {γ : ℝ} {Q : Pol_101 K h_loc_2562} (hQ : Q ∈ weight_filtration_1 p h_loc_2562 K (fun k => ω (φ k)) γ) :
    rename (map_val_1 φ h) Q ∈ weight_filtration_1 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show finrank_adjoin_le_card_of_galois_labels p ω _ ≤ γ
  rw [weight_rename_of_proportional]
  exact hQ (mem_support_iff.2 hb)

variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : Pol_101 K dep}

omit [Fact p.Prime] in
theorem weight_single_1 (v : RelationTerm dep) (k : ℕ) : finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single v k) = k * (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]

theorem weighted_coordinate_mem (v : RelationTerm dep) (k : ℕ) : (X v ^ k : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K ω (k * (ω v.1.1 * exists_monic_division_degree_bound p v)) := by
  classical
  rw [mem_weighted_polynomial_subspace_iff, X_pow_eq_monomial]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), weight_single_1]

theorem mem_weight_filtration_of_mem_unit_submodule (hQ : Q ∈ weighted_polynomial_subspace p dep K ω γ) : Q ∈ weight_filtration_1 p dep K ω γ :=
  mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 hQ a ha).le

theorem mem_weighted_space_of_strong_bound (hQ : Q ∈ weighted_polynomial_subspace p dep K ω γ) : Q ∈ weighted_polynomial_submodule_1 p dep K ω γ :=
  mem_filtration_iff_support.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 hQ a ha).ge

theorem mem_filtration_of_lt (hQ : Q ∈ weighted_polynomial_submodule_1 p dep K ω γ) (hγ : γ' < γ) : Q ∈ weighted_polynomial_space p dep K ω γ' :=
  mem_weight_submodule_iff.2 fun a ha => hγ.trans_le (mem_filtration_iff_support.1 hQ a ha)

theorem mem_weight_filtration_of_lt_1 (hQ : Q ∈ weight_filtration_1 p dep K ω γ) (hγ : γ < γ') : Q ∈ weight_filtration p dep K ω γ' :=
  mem_weighted_submodule_iff_support.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans_lt hγ

theorem weighted_polynomial_space_mul (hω : ∀ l, 0 ≤ ω l) (hQ : Q ∈ weighted_polynomial_space p dep K ω γ) (R : Pol_101 K dep) : Q * R ∈ weighted_polynomial_space p dep K ω γ := by
  simpa using mul_mem_weighted_polynomial_space hQ (mem_filtration_iff_support.2 fun a _ => degree_nonneg_of_effective hω a : R ∈ weighted_polynomial_submodule_1 p dep K ω 0)

theorem mem_weight_filtration_of_mul_pow {v : RelationTerm dep} {k : ℕ} (hQ : X v ^ k * Q ∈ weight_filtration p dep K ω γ) :
    Q ∈ weight_filtration p dep K ω (γ - k * (ω v.1.1 * exists_monic_division_degree_bound p v)) := by
  refine mem_weighted_submodule_iff_support.2 fun a ha => ?_
  have hm : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 ha
  have := mem_weighted_submodule_iff_support.1 hQ _ hm
  rw [support_partial_degree_add, weight_single_1] at this
  linarith

theorem x_pow_dvd_of_support {σ : Type} {A : MvPolynomial σ K} {v : σ} {k : ℕ} (hA : ∀ a ∈ A.support, k ≤ a v) :
    X v ^ k ∣ A := by
  rw [A.as_sum, X_pow_eq_monomial]
  refine Finset.dvd_sum fun a ha => monomial_dvd_monomial.2 ⟨Or.inr ?_, one_dvd _⟩
  exact Finsupp.single_le_iff.2 (hA a ha)

theorem coefficient_bound_nonneg [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T l := by
  unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> norm_num

theorem univ_coefficient_eq_one [Fintype ι] [DecidableEq ι] : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset ι) = 1 := by
  funext l; simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]

variable [DecidableEq ι] {n : ℕ} {T : Finset ι}

omit [Fact p.Prime] in
theorem polynomial_filtration_monotone_2 : Monotone (witt_coefficient_filtration p dep K n T).F := MultivariatePolynomial_2.monotone_weight_filtration _

omit [Fact p.Prime] in
theorem algebra_map_mem_witt_filtration_zero (c : K) : algebraMap K (Pol_101 K dep) c ∈ (witt_coefficient_filtration p dep K n T).F 0 := MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c

theorem witt_filtration_monotone_2 (y : WittCoordinateLift p ι K) : Monotone (witt_complexity_filtration dep K n T y).F :=
  fun _ _ hx _ hQ => MultivariatePolynomial_2.monotone_weight_filtration (R := K) (fun v : RelationTerm dep => -(weighted_monomial_index p n T v : ℤ)) hx hQ

theorem algebra_map_mem_witt_filtration_zero_1 (y : WittCoordinateLift p ι K) (c : K) : algebraMap K (Pol_101 K dep) c ∈ (witt_complexity_filtration dep K n T y).F 0 := by
  show trdeg_of_independent_coordinate_polynomials dep K y (algebraMap K (Pol_101 K dep) c) ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v : RelationTerm dep => -(weighted_monomial_index p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c

theorem mem_weight_filtration_2 (hn : ∀ l, dep l ≤ n) {x : ℤ} (hQ : Q ∈ (witt_coefficient_filtration p dep K n T).F x) :
    Q ∈ weight_filtration_1 p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  have h1 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 hQ a ha
  rw [MultivariatePolynomial_2.weight_int_cast] at h1
  have h2 : ((Finsupp.weight (weighted_monomial_index p n T) a : ℕ) : ℝ) ≤ x := by exact_mod_cast h1
  rw [le_div_iff₀ (by positivity), ← weight_mul_prime_eq hn]
  gcongr

theorem witt_eval_mem_weighted_submodule (hn : ∀ l, dep l ≤ n) {y : WittCoordinateLift p ι K} {s : ℕ} (hQ : Q ∈ (witt_complexity_filtration dep K n T y).F (-s)) :
    trdeg_of_independent_coordinate_polynomials dep K y Q ∈ weighted_polynomial_submodule_1 p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (s * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine mem_filtration_iff_support.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (weighted_monomial_index p n T) a := MultivariatePolynomial_2.mem_neg_filtration_iff.1 hQ a ha
  have h2 : (s : ℝ) ≤ (Finsupp.weight (weighted_monomial_index p n T) a : ℕ) := by exact_mod_cast h1
  rw [div_le_iff₀ (by positivity), ← weight_mul_prime_eq hn]
  gcongr

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}

theorem weight_eq_head_add_sum (a : Mat_100 fun _ : κ => m + 1) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = (∑ l, exists_ring_maps_with_nilpotent_images p a l : ℕ) * p / (p : ℝ) ^ (m + 1) := by
  rw [adjoint_weight_one_eq_sum, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  simp

theorem witt_coefficient_weight_bound (hn : ∀ l, dep l ≤ m + 1) {c : ℕ} {z : WittCoordinateLift p κ (Pol_101 K dep)}
    (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p dep K (m + 1) Finset.univ) c m (z l)) {A : Pol_101 K fun _ : κ => m + 1}
    (hA : A ∈ weight_filtration_1 p _ K 1 γ) : ev K _ z A ∈ weight_filtration_1 p dep K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := witt_eval_mem_filtration (Q := A) (witt_coefficient_filtration p dep K (m + 1) Finset.univ) polynomial_filtration_monotone_2 algebra_map_mem_witt_filtration_zero (z := z)
    (g := fun _ => (c : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊c * γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := mem_iff_support_weight_le.1 hA a ha
      rw [weight_eq_head_add_sum, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp, ← Finset.mul_sum]
      push_cast at h2 ⊢
      rw [mul_assoc, mul_assoc]
      gcongr
  have h3 := mem_weight_filtration_2 hn h1
  rw [univ_coefficient_eq_one] at h3
  refine mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

omit [Fintype ι] in
theorem valuation_bound_monomial_eval (hn : ∀ l, dep l ≤ m + 1) {y : WittCoordinateLift p ι K} {η : WittCoordinateLift p κ (Pol_101 K dep)}
    (hη : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration dep K (m + 1) T y) (-1) m (η l)) (I : Mat_100 fun _ : κ => m + 1) :
    trdeg_of_independent_coordinate_polynomials dep K y (ev K _ η (monomial I 1)) ∈ weighted_polynomial_submodule_1 p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (finrank_adjoin_le_card_of_galois_labels p 1 I) := by
  classical
  rw [weight_eq_head_add_sum]
  refine witt_eval_mem_weighted_submodule hn (witt_eval_mem_filtration _ (witt_filtration_monotone_2 y) (algebra_map_mem_witt_filtration_zero_1 y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp

end Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1
