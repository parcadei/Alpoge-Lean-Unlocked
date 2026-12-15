module
public import P.FunctionalSubLeOfReplacement_M48696

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1
open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial prime_poly_ring
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (prime_poly_ring p k) A] [CharP K p]

namespace LocalReductionData
variable (M : LocalReductionData p k K A) (E : α → A) (P : PadicComplexValuation k K)

omit [CharP K p] in
def valuation_subring_derivation_condition (u : A) : Prop :=
  M.red u ≠ 0 ∧ ∀ φ : M.Lift, M.plane_parametrization_condition E P φ → P.1 (φ.compare_local_measure_profiles u / M.red u ^ p) ≤ WithZero.exp (p : ℤ)

variable {M E P} {u v : A}

private theorem lift_profile_one_eq_zero (φ : M.Lift) : φ.compare_local_measure_profiles 1 = 0 := by
  have h := φ.triangular_witt_pullback 1 1
  rw [mul_one, map_one, one_pow, one_mul] at h
  linear_combination -h

private theorem reduced_measure_profile_add (φ : M.Lift) (hu : M.red u ≠ 0) (wed_100 : M.red v ≠ 0) :
    φ.compare_local_measure_profiles (u * v) / M.red (u * v) ^ p = φ.compare_local_measure_profiles u / M.red u ^ p + φ.compare_local_measure_profiles v / M.red v ^ p := by
  rw [φ.triangular_witt_pullback, map_mul, mul_pow]
  field_simp
  ring

theorem valuation_derivation_condition_one : M.valuation_subring_derivation_condition E P 1 := by
  refine ⟨by simp, fun φ _ => ?_⟩
  simp [lift_profile_one_eq_zero]

theorem valuation_subring_derivation_condition.mul (hu : M.valuation_subring_derivation_condition E P u) (wed_100 : M.valuation_subring_derivation_condition E P v) : M.valuation_subring_derivation_condition E P (u * v) := by
  refine ⟨by rw [map_mul]; exact mul_ne_zero hu.1 wed_100.1, fun φ hφ => ?_⟩
  rw [reduced_measure_profile_add φ hu.1 wed_100.1]
  exact (Valuation.map_add _ _ _).trans (max_le (hu.2 φ hφ) (wed_100.2 φ hφ))

theorem valuation_subring_derivation_condition.pow (hu : M.valuation_subring_derivation_condition E P u) (n : ℕ) : M.valuation_subring_derivation_condition E P (u ^ n) := by
  induction n with
  | zero => simpa using valuation_derivation_condition_one
  | succ n ih => rw [pow_succ]; exact ih.mul hu

theorem valuation_condition_prod {ι : Type} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, M.valuation_subring_derivation_condition E P (f i)) :
    M.valuation_subring_derivation_condition E P (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ ha hb => ha.mul hb) valuation_derivation_condition_one h

theorem valuation_subring_derivation_condition.cancel_nonzero_differentiable_factor (wed_100 : M.valuation_subring_derivation_condition E P v) (h : M.valuation_subring_derivation_condition E P (u * v)) : M.valuation_subring_derivation_condition E P u := by
  have hu : M.red u ≠ 0 := fun h0 => h.1 (by rw [map_mul, h0, zero_mul])
  refine ⟨hu, fun φ hφ => ?_⟩
  have he := reduced_measure_profile_add φ hu wed_100.1
  rw [← sub_eq_iff_eq_add.2 he]
  exact (Valuation.map_sub _ _ _).trans (max_le (h.2 φ hφ) (wed_100.2 φ hφ))

omit [CharP K p] in
theorem valuation_derivation_of_reduction (hu : u ∈ M.valuation_subalgebra E P) (h0 : M.red u ≠ 0) (h1 : P.valuation_pow_degree_le_of_total_degree_le (M.red u) ≤ 1) :
    M.valuation_subring_derivation_condition E P u := by
  refine ⟨h0, fun φ hφ => ?_⟩
  have hle := ((local_profiles_le_one.1 hu) φ hφ).2
  rw [map_div₀, map_pow, PadicComplexValuation.valuation_eq_exp_neg_valuation_exponent P h0, div_le_iff₀ (pow_pos (zero_lt_iff.2 WithZero.exp_ne_zero) _),
    ← WithZero.exp_nsmul, ← WithZero.exp_add]
  refine hle.trans ?_
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  simp only [nsmul_eq_mul]
  have hp : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  nlinarith

theorem valuation_derivation_of_nonzero_reduction {D N Z : A} {e : ℕ} (h : u * D = N * Z ^ e) (hD : D ∈ M.valuation_subalgebra E P)
    (hD1 : P.1 (M.red D) = 1) (hN : N ∈ M.valuation_subalgebra E P) (hN1 : P.1 (M.red N) = 1)
    (int_109 : Z ∈ M.valuation_subalgebra E P) (h_diff : M.red Z ≠ 0) (map_zeta_ratio : P.valuation_pow_degree_le_of_total_degree_le (M.red Z) ≤ 1) : M.valuation_subring_derivation_condition E P u := by
  have unit {w : A} (hw : w ∈ M.valuation_subalgebra E P) (hw1 : P.1 (M.red w) = 1) : M.valuation_subring_derivation_condition E P w :=
    valuation_derivation_of_reduction hw (fun h => by simp [h] at hw1) (by simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, hw1])
  refine (unit hD hD1).cancel_nonzero_differentiable_factor ?_
  rw [h]
  exact (unit hN hN1).mul ((valuation_derivation_of_reduction int_109 h_diff map_zeta_ratio).pow e)

omit [Fact p.Prime] [CharP K p] in
private theorem valuation_aeval_map_le_one {t : K} (ht : P.1 t ≤ 1) (f : k[X]) : P.1 (aeval t f) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hf hg)
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    have ha : P.1 (algebraMap k K a) ≤ 1 := by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · rw [P.2.2 a ha]
    exact mul_le_one' ha (pow_le_one' ht n)

theorem valuation_derivation_aeval_monic {w : A} (huw : u * w = 1) (hw : w ∈ M.valuation_subalgebra E P) (hw1 : P.1 (M.red w) < 1)
    (exh_100 : M.valuation_subring_derivation_condition E P w) {π : (prime_poly_ring p k)[X]} (hπ : π.Monic) : M.valuation_subring_derivation_condition E P (aeval u π) := by
  let : Invertible u := ⟨w, by rw [mul_comm, huw], huw⟩
  have h_loc_12697 : aeval u π * w ^ π.natDegree = aeval w π.reverse := by
    have h := eval₂_reverse_mul_pow (algebraMap (prime_poly_ring p k) A) u π
    rw [← aeval_def, ← aeval_def, show (⅟u : A) = w from rfl] at h
    rw [← h, mul_assoc, ← mul_pow, huw, one_pow, mul_one]
  obtain ⟨q, hq⟩ := X_dvd_sub_C (p := π.reverse)
  rw [coeff_zero_reverse, hπ.leadingCoeff, sub_eq_iff_eq_add] at hq
  have hR : aeval w π.reverse = 1 + w * aeval w q := by
    rw [hq, map_add, map_mul, aeval_X, map_one, map_one, add_comm]
  have hmem : aeval w π.reverse ∈ M.valuation_subalgebra E P :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hw) (aeval_mem_adjoin_singleton _ _)
  have hv1 : P.1 (M.red (aeval w π.reverse)) = 1 := by
    rw [hR, map_add, map_one, map_mul]
    refine Valuation.map_one_add_of_lt _ ?_
    rw [map_mul, residue_aeval_eq_aeval_map]
    calc P.1 (M.red w) * P.1 (aeval (M.red w) (q.map prime_polynomial_eval)) ≤ P.1 (M.red w) * 1 :=
          mul_le_mul_right (valuation_aeval_map_le_one hw1.le _) _
      _ < 1 := by rwa [mul_one]
  have h_loc_15062 : M.valuation_subring_derivation_condition E P (aeval w π.reverse) :=
    valuation_derivation_of_reduction hmem (fun h => by simp [h] at hv1) (by simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, hv1])
  exact (exh_100.pow _).cancel_nonzero_differentiable_factor (h_loc_12697 ▸ h_loc_15062)

theorem valuation_subring_derivation_condition.plane_parametrization_of_vanishing [IsAlgClosed k] [Mie_100 k K] (hx : valuation_tuple_condition k M.exists_valuation_adapted_coordinates) (hu : M.valuation_subring_derivation_condition E P u)
    (h_loc_11950 : ((P.valuation_pow_degree_le_of_total_degree_le (M.red u) : ℤ) : k) ≠ 0) (hex : ∃ φ : M.Lift, M.plane_parametrization_condition E P φ) {ψ : M.Lift}
    (hψ : ψ.compare_local_measure_profiles u = 0) : M.plane_parametrization_condition E P ψ := by
  obtain ⟨φ, hφ⟩ := hex
  have hd := valuation_derivation_eq_mul_exp hx P h_loc_11950
  have height_cons_one_le_sum : P.1 (M.red u) ≠ 0 := by simpa using hu.1
  refine hφ.plane_parametrization_of_profile_zero hx (u := u) (fun h => ?_) ?_ hψ
  · rw [h, map_zero, eq_comm, mul_eq_zero] at hd
    exact hd.elim height_cons_one_le_sum WithZero.exp_ne_zero
  · have hl := hu.2 φ hφ
    rw [map_div₀, map_pow, div_le_iff₀ (pow_pos (zero_lt_iff.2 height_cons_one_le_sum) _)] at hl
    refine hl.trans (le_of_eq ?_)
    rw [hd, mul_pow, mul_comm (WithZero.exp (p : ℤ)), mul_assoc, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    congr 2
    simp only [nsmul_eq_mul]
    ring

end LocalReductionData
end w_arith.scalar_extension_condition_1
