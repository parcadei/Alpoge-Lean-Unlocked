module
public import P.ExistsMapOfAevalEqZeroIff_M96923

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.Alg_101
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : Pol_101 K dep}

theorem meb_100 (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ weight_filtration_1 p dep K ω' γ) :
    Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => by linarith [adjoint_bound_mono (p := p) hω a, mem_iff_support_weight_le.1 h a ha]

theorem mem_weight_filtration_of_le_of_le (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ weight_filtration p dep K ω' γ) : Q ∈ weight_filtration p dep K ω γ' :=
  mem_weighted_submodule_iff_support.2 fun a ha => ((adjoint_bound_mono hω a).trans_lt (mem_weighted_submodule_iff_support.1 h a ha)).trans_le hγ

theorem mem_relaxed_weight_filtration (h : Q ∈ weight_filtration p dep K ω γ) : Q ∈ weight_filtration_1 p dep K ω γ :=
  mem_iff_support_weight_le.2 fun a ha => (mem_weighted_submodule_iff_support.1 h a ha).le

theorem mem_weight_filtration_of_mem_unit_submodule (h : Q ∈ weighted_polynomial_subspace p dep K ω γ) : Q ∈ weight_filtration_1 p dep K ω γ :=
  mem_iff_support_weight_le.2 fun a ha => le_of_eq (mem_weighted_polynomial_subspace_iff.1 h a ha)

theorem mem_weighted_space_of_strong_bound (h : Q ∈ weighted_polynomial_subspace p dep K ω γ) : Q ∈ weighted_polynomial_submodule_1 p dep K ω γ :=
  mem_filtration_iff_support.2 fun a ha => ge_of_eq (mem_weighted_polynomial_subspace_iff.1 h a ha)

theorem mem_filtration_of_lt (hγ : γ' < γ) (h : Q ∈ weighted_polynomial_submodule_1 p dep K ω γ) : Q ∈ weighted_polynomial_space p dep K ω γ' :=
  mem_weight_submodule_iff.2 fun a ha => lt_of_lt_of_le hγ (mem_filtration_iff_support.1 h a ha)

theorem mem_weighted_submodule_zero (hω : ∀ l, 0 ≤ ω l) (Q : Pol_101 K dep) : Q ∈ weighted_polynomial_submodule_1 p dep K ω 0 :=
  mem_filtration_iff_support.2 fun a _ => degree_nonneg_of_effective hω a

theorem weighted_coordinate_mem_subspace (ω : ι → ℝ) (v : RelationTerm dep) :
    (X v : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K ω (ω v.1.1 * exists_monic_division_degree_bound p v) := mem_weighted_polynomial_subspace_iff.2 fun a ha => by
  classical
  obtain rfl := Finset.mem_singleton.1
    (support_monomial_subset (s := Finsupp.single v 1) (a := (1 : K)) ha)
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, one_smul]

omit [Fact p.Prime] in
theorem constant_label_weight (τ : ℝ) (a : Mat_100 dep) : finrank_adjoin_le_card_of_galois_labels p (fun _ => τ) a = τ * finrank_adjoin_le_card_of_galois_labels p 1 a := by
  induction a using Finsupp.induction_linear with
  | zero => simp only [finrank_adjoin_le_card_of_galois_labels, map_zero, mul_zero]
  | add a b ha hb => simp only [finrank_adjoin_le_card_of_galois_labels, map_add] at ha hb ⊢; rw [ha, hb, mul_add]
  | single v k => simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

variable [DecidableEq ι]

theorem coefficient_bound_nonneg (T : Finset ι) (l : ι) : 0 ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T l := by
  by_cases hl : l ∈ T <;> simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, hl]

theorem coefficient_valuation_le_one (T : Finset ι) (l : ι) : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T l ≤ (1 : ι → ℝ) l := by
  unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> norm_num

theorem univ_coefficient_eq_one [Fintype ι] : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset ι) = 1 :=
  funext fun l => ite_eq_left (Finset.mem_univ l)

omit [Fact p.Prime] [DecidableEq ι] in
private theorem weight_int_cast_and_neg (u : RelationTerm dep → ℕ) (a : Mat_100 dep) :
    Finsupp.weight (fun v => (u v : ℤ)) a = (Finsupp.weight u a : ℤ) ∧
      Finsupp.weight (fun v => -(u v : ℤ)) a = -(Finsupp.weight u a : ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Nat.cast_add, ha.1, ha.2, hb.1, hb.2, neg_add, and_self]
  | single v k => simp [Finsupp.weight_single]

theorem mem_weight_filtration_2 {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {k : ℤ}
    (h : Q ∈ (witt_coefficient_filtration p dep K n T).F k) :
    Q ∈ weight_filtration_1 p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (k * p / (p : ℝ) ^ n) := mem_iff_support_weight_le.2 fun a ha => by
  have h1 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h a ha
  rw [(weight_int_cast_and_neg _ a).1] at h1
  rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n), ← weight_mul_prime_eq hn]
  gcongr; exact_mod_cast h1

theorem witt_eval_mem_weighted_submodule {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {y : WittCoordinateLift p ι K} {k : ℤ}
    (h : Q ∈ (witt_complexity_filtration dep K n T y).F (-k)) :
    trdeg_of_independent_coordinate_polynomials dep K y Q ∈ weighted_polynomial_submodule_1 p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (k * p / (p : ℝ) ^ n) := mem_filtration_iff_support.2 fun a ha => by
  have h1 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h a ha
  rw [(weight_int_cast_and_neg _ a).2, neg_le_neg_iff] at h1
  rw [div_le_iff₀ (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n), ← weight_mul_prime_eq hn]
  gcongr; exact_mod_cast h1

section point
variable {d m : ℕ}

theorem eval_monomial_mem_weight_filtration {S : Type} [CommRing S] [Algebra K S] {Φ : MultivariatePolynomial_2.Mri_100 S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : WittCoordinateLift p (Fin d) S} {g : ℤ}
    (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition Φ g m (z l)) (I : Mat_100 (exponent_vector d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (exists_ring_maps_with_nilpotent_images p I l : ℤ)) := by
  refine witt_eval_mem_filtration Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.le_of_lt_succ hj)) ?_
  intro a ha; obtain rfl := Finset.mem_singleton.1 (by classical exact support_monomial_subset ha)
  exact (Finset.mul_sum _ _ _).ge

private theorem prime_weight_sum_identity (g : ℤ) (I : Mat_100 (exponent_vector d (m + 1))) :
    ((g * ∑ l, (exists_ring_maps_with_nilpotent_images p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * finrank_adjoin_le_card_of_galois_labels p 1 I := by
  rw [adjoint_weight_one_eq_sum, Finset.mul_sum]; push_cast
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by simp only [Pi.one_apply, exponent_vector]; ring

theorem weight_filtration_of_coordinate_bounds (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : WittCoordinateLift p (Fin d) (Pol_101 K dep)}
    {g : ℤ} (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p dep K (m + 1) T) g m (z l)) (I : Mat_100 (exponent_vector d (m + 1)))
    (c : K) : ev K _ z (monomial I c) ∈ weight_filtration_1 p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (g * finrank_adjoin_le_card_of_galois_labels p 1 I) :=
  prime_weight_sum_identity (p := p) g I ▸ mem_weight_filtration_2 hn (eval_monomial_mem_weight_filtration (Φ := witt_coefficient_filtration p dep K (m + 1) T)
    (MultivariatePolynomial_2.monotone_weight_filtration _) (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) hz I c)

theorem witt_coefficient_weight_bound (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : WittCoordinateLift p (Fin d) (Pol_101 K dep)} {g : ℤ}
    (hg : 0 ≤ g) (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p dep K (m + 1) T) g m (z l))
    {A : Pol_101 K (exponent_vector d (m + 1))} (hA : A ∈ weight_filtration_1 p _ K 1 γ) :
    ev K _ z A ∈ weight_filtration_1 p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (g * γ) := by
  rw [A.as_sum, map_sum]
  exact Submodule.sum_mem _ fun a ha => meb_100 (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hA a ha) (by exact_mod_cast hg))
    (weight_filtration_of_coordinate_bounds hn hz a _)

theorem adjoint_span_bound (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : WittCoordinateLift p ι K} {z : WittCoordinateLift p (Fin d) (Pol_101 K dep)}
    (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration dep K (m + 1) T y) (-1) m (z l)) {I : Mat_100 (exponent_vector d (m + 1))} (hI : γ < finrank_adjoin_le_card_of_galois_labels p 1 I) :
    ev K _ z (monomial I 1) ∈ weight_filtration_submodule dep K y (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) γ := by
  have h := eval_monomial_mem_weight_filtration (K := K) (Φ := witt_complexity_filtration dep K (m + 1) T y)
    (fun _ _ hxy _ hP => MultivariatePolynomial_2.monotone_weight_filtration _ hxy hP)
    (fun c => by
      show trdeg_of_independent_coordinate_polynomials dep K y (algebraMap K _ c) ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K _).F 0
      rw [AlgHom.commutes]
      exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) hz I 1
  rw [neg_mul] at h
  have h' := witt_eval_mem_weighted_submodule hn h
  rw [prime_weight_sum_identity, Int.cast_one, one_mul] at h'
  exact mem_filtration_of_lt hI h'
end point

end Ari_102.Pri_101.PolynomialElimination_2.Alg_101
