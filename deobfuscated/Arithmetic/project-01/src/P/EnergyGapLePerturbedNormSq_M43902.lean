import P.DisjointIndexBlocks_M18618
import P.IntegralBlockFormInjective_M84051
import P.MatrixFamilyPairingComm_M10674
import P.DistNormalizeLeOfZero_M88122

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100

namespace local_factor_prime_norm_bound
section Weights
variable {n : ℕ} (j : Fin n)
theorem coordinate_weight_false (l : ℕ) : norm_kronecker_eq_mul (fun i => signed_coordinate_weight_1 j (false, i)) l = if l ≤ j then 1 else 0 := by
  rw [norm_kronecker_eq_mul, Finset.sum_eq_single j (fun i _ h => by simp [signed_coordinate_weight_1, h]) (by simp)]
  simp [signed_coordinate_weight_1]
theorem sum_ite_succ_eq {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = j then f i else 0) = if 0 < (j : ℕ) then f (j - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n) (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp; omega))) (by simp),
      if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
theorem coordinate_weight_true (l : ℕ) : norm_kronecker_eq_mul (fun i => signed_coordinate_weight_1 j (true, i)) l = if l + 1 ≤ j then 1 else 0 := by
  rw [norm_kronecker_eq_mul, Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 = j then (if l ≤ (i : ℕ) then 1 else 0) else 0)
    fun i _ => by simp only [signed_coordinate_weight_1, if_true]; split_ifs <;> rfl, sum_ite_succ_eq j fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
theorem successive_measure_bounds : weight_vector_condition (fun i => signed_coordinate_weight_1 j (false, i)) fun i => signed_coordinate_weight_1 j (true, i) := fun l => by
  simp only [coordinate_weight_false, coordinate_weight_true]
  refine ⟨?_, ?_, le_rfl⟩ <;> split_ifs <;> first | omega | simp
theorem paired_diagonal_sub_eq (κ : ℝ) :
    number_field_zeta_condition.paired_integrals_eq_diagonal n κ (fun i => signed_coordinate_weight_1 j (false, i)) - number_field_zeta_condition.paired_integrals_eq_diagonal n κ (fun i => signed_coordinate_weight_1 j (true, i)) = κ := by
  rw [number_field_zeta_condition.paired_integrals_eq_diagonal, number_field_zeta_condition.paired_integrals_eq_diagonal, Finset.sum_eq_single j (fun i _ h => by simp [signed_coordinate_weight_1, h]) (by simp),
    Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 = j then (((i : ℕ) : ℝ) + 1) * κ else 0)
      fun i _ => by simp only [signed_coordinate_weight_1, if_true]; split_ifs <;> simp, sum_ite_succ_eq j fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp [signed_coordinate_weight_1]
    ring
  · simp [signed_coordinate_weight_1, Nat.eq_zero_of_not_pos h]
theorem signed_weight_sq_le {A : MaskedCoefficientBounds} (S : SubobjectIntervalQuotient A n) :
    S.κ ≤ g_of_lefschetz_and_symmetric_operators S (signed_coordinate_weight_1 j) 0 ^ 2 ∧ g_of_lefschetz_and_symmetric_operators S (signed_coordinate_weight_1 j) 0 ^ 2 ≤ n * S.κ * (∑ q, (signed_coordinate_weight_1 j q : ℝ)) ^ 2 := by
  have com_109 := S.parameter_nonneg_4
  have symmetric_shear_conjugation : ∀ x y, 0 ≤ sum_100 Bool n S.κ x y := fun x y => by unfold sum_100; split_ifs <;> positivity
  have g1 : ∀ x y, sum_100 Bool n S.κ x y ≤ n * S.κ := fun x y => by
    unfold sum_100
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ com_109
      exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by have := x.2.2; omega)
    · positivity
  have t0 : ∀ x y, 0 ≤ (signed_coordinate_weight_1 j x : ℝ) * sum_100 Bool n S.κ x y * signed_coordinate_weight_1 j y := fun x y =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (symmetric_shear_conjugation x y)) (NNReal.coe_nonneg _)
  simp only [g_of_lefschetz_and_symmetric_operators, map_111, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y)]
  constructor
  · refine le_trans ?_ ((Finset.single_le_sum (fun y _ => t0 (false, j) y) (Finset.mem_univ (false, j))).trans
      (Finset.single_le_sum (f := fun x => ∑ y, (signed_coordinate_weight_1 j x : ℝ) * sum_100 Bool n S.κ x y * signed_coordinate_weight_1 j y)
        (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ (false, j))))
    simp only [signed_coordinate_weight_1, sum_100, Bool.false_eq_true, if_false, if_true, NNReal.coe_one, one_mul, mul_one, min_self]
    exact le_mul_of_one_le_left com_109 (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (g1 x y) (mul_nonneg (signed_coordinate_weight_1 j x).coe_nonneg (signed_coordinate_weight_1 j y).coe_nonneg)
    linarith
end Weights

def energy_gap_le_perturbed_norm_sq {R 𝒜 : Type} [CommRing R] (w : 𝒜 → R) (s : R) : Bool → 𝒜 ⊕ 𝒜 → R :=
  fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => s * w l)
def shift {𝒜 : Type} (N : ℤ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 ⊕ 𝒜 → ℤ := Sum.elim (fun α => N * v (.inr α)) 0
def equivariant_prime_family_bound {K : ℕ} (v : Fin (K + 2)) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 2⁻¹

theorem augmented_weight_shift {R 𝒜 : Type} [CommRing R] [Fintype 𝒜] (w : 𝒜 → R) (N : ℤ) :
    weight_map_compatible (fun v => v + shift N v) (energy_gap_le_perturbed_norm_sq w 0) (energy_gap_le_perturbed_norm_sq w N) := by
  refine ⟨⟨fun v v' => funext fun x => ?_, fun v => ⟨v + shift (-N) v, funext fun x => ?_⟩⟩, fun b v => ?_⟩
  · cases x <;> simp [shift]
    ring
  · cases x <;> simp [shift]
  · cases b <;> simp [gram_form_eq_quadratic_of_sum, energy_gap_le_perturbed_norm_sq, shift, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib, mul_left_comm, mul_assoc]
theorem masked_coefficient_matrix_identity {A : MaskedCoefficientBounds} {𝒜 : Type} (P : A.IntegralFieldRealization) (w : 𝒜 → A.Pol_101) (s : A.Pol_101) :
    (Matrix.of fun α l => P.2 (energy_gap_le_perturbed_norm_sq w s α l)) =
      paired_row_transform (fun _ : Unit => false) (fun _ => true) (P.2 s) (Matrix.of fun α l => P.2 (energy_gap_le_perturbed_norm_sq w 0 α l)) := by
  ext b l : 1
  cases b <;> cases l <;> simp [energy_gap_le_perturbed_norm_sq, paired_row_transform]
theorem sum_first_two_constant {K : ℕ} (a b : ℝ) : ∑ v : Fin (K + 2), (if (v : ℕ) < 2 then a else b) = 2 * a + K * b := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => if_neg (by simp)]
  simp
  ring
theorem sum_min_shift_div_pow (K : ℕ) : ∑ v : Fin (K + 2), (equivariant_prime_family_bound v : ℝ) = 2 + K / 2 := by
  rw [Finset.sum_congr rfl (g := fun v : Fin (K + 2) => if (v : ℕ) < 2 then (1 : ℝ) else 2⁻¹)
    fun v _ => by unfold equivariant_prime_family_bound; split_ifs <;> simp, sum_first_two_constant]
  ring
theorem hadamard_cone_matrix_estimate (mat_110 : dist_half_smul_le_of_dist_le) {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {K : ℕ} {u y z : Fin (K + 2) → X}
    {r ρ e : ℝ} (tendsto_inv_pow_at_top_zero : 0 < r) (he : 2 * e ≤ r) (hz : ∀ v, isi_100 (z v) = r) (hy : ∀ v, isi_100 (y v) = ρ)
    (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (equivariant_prime_family_bound v • y v) ≤ 2) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e) - K * e ^ 2 ≤ ∑ v, r * (r - dist (u v) (z v)) := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun v : Fin (K + 2) =>
    if (v : ℕ) < 2 then r * (ρ - 2 * e - 2) else r * (ρ / 2 - e ^ 2 / r - 2)) fun v _ => ?_)
  · rw [sum_first_two_constant]
    field_simp
    ring
  · have exi_200 := dist_triangle (u v) (equivariant_prime_family_bound v • y v) (z v)
    have hu := hu v
    unfold equivariant_prime_family_bound at exi_200 hu
    split_ifs at exi_200 hu ⊢
    · have : ρ ≤ e + r := hy v ▸ (dist_triangle (y v) (z v) 0).trans (add_le_add (hd v) (hz v).le)
      rw [one_smul] at exi_200 hu
      exact mul_le_mul_of_nonneg_left (by linarith [hd v]) tendsto_inv_pow_at_top_zero.le
    · have := mat_110 (y v) (z v) r e (hz v) (hd v) tendsto_inv_pow_at_top_zero he
      rw [hy v] at this
      exact mul_le_mul_of_nonneg_left (by linarith) tendsto_inv_pow_at_top_zero.le
theorem quadratic_estimate_of_gap {h S k r e G lam κ₁ : ℝ} (h0 : 0 ≤ h) (com_109 : 0 ≤ k) (e0 : 0 ≤ e) (exists_add_hom_ne_zero_on_family : 0 < lam) (hr : lam / 2 ≤ r)
    (hh : h ≤ k * (r + e)) (hG : (S - h) * r ≤ G) (period_function_space : 0 ≤ G) (extend_with_witnesses : G ≤ lam ^ 2 / 2) (hκ : G + e * lam ≤ κ₁) :
    h * (S - h) ≤ k * κ₁ := by
  rcases le_total (S - h) 0 with d | d
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 d).trans (mul_nonneg com_109 (le_trans (by positivity) hκ))
  · have h₁ : S - h ≤ lam := le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hr d]) (half_pos exists_add_hom_ne_zero_on_family)
    have h₂ := mul_le_mul_of_nonneg_left h₁ e0
    calc h * (S - h) ≤ k * (r + e) * (S - h) := mul_le_mul_of_nonneg_right hh d
      _ = k * ((S - h) * r + e * (S - h)) := by ring
      _ ≤ k * κ₁ := mul_le_mul_of_nonneg_left (by linarith) com_109
end local_factor_prime_norm_bound

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
