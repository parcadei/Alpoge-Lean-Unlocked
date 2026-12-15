import P.ExistsRationalShiftDiagonal_M83051
import P.CoeffAlgHomSmul_M89367

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

namespace FiniteArithmetic.NatFinsetCard

open FiniteArithmetic.RationalSums

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place_1 k F)

noncomputable def laurent_coeff_linear_map (φ : F →ₐ[k] LaurentSeries k) (i : ℤ) : F →ₗ[k] k where
  toFun x := (φ x).coeff i
  map_add' x y := by rw [map_add, HahnSeries.coeff_add]
  map_smul' c x := by
    rw [coeff_alg_hom_smul, RingHom.id_apply, smul_eq_mul]

noncomputable def truncated_coefficient_matrix (φ : F →ₐ[k] LaurentSeries k) (z : F) (n : ℕ) : F →ₗ[k] F :=
  LinearMap.id - ∑ j ∈ Finset.range n, (laurent_coeff_linear_map φ (-((j : ℤ) + 1))).smulRight (z ^ (-((j : ℤ) + 1)))

private theorem principal_part_remainder_eq (φ : F →ₐ[k] LaurentSeries k) (z : F) (n : ℕ)
    (x : F) : truncated_coefficient_matrix φ z n x =
      x - ∑ j ∈ Finset.range n, (φ x).coeff (-((j : ℤ) + 1)) • z ^ (-((j : ℤ) + 1)) := by
  simp [truncated_coefficient_matrix, laurent_coeff_linear_map, LinearMap.sum_apply]

private theorem coeff_sub_principal_part (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (n : ℕ) (x : F) (i : ℤ) :
    (φ (truncated_coefficient_matrix φ z n x)).coeff i = (φ x).coeff i -
      ∑ j ∈ Finset.range n, if i = -((j : ℤ) + 1) then (φ x).coeff (-((j : ℤ) + 1)) else 0 := by
  rw [principal_part_remainder_eq, map_sub, HahnSeries.coeff_sub, map_sum, HahnSeries.coeff_sum]
  simp only [coeff_alg_hom_smul, coeff_uniformizer_zpow φ hz, mul_ite, mul_one, mul_zero]

private theorem truncation_coeff_nonneg (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (n : ℕ) (x : F) {i : ℤ} (hi : 0 ≤ i) :
    (φ (truncated_coefficient_matrix φ z n x)).coeff i = (φ x).coeff i := by
  rw [coeff_sub_principal_part φ hz, Finset.sum_eq_zero (fun j _ => ite_eq_right_iff.2 (fun _ => by omega)), sub_zero]

theorem truncated_coeff_mem (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (n : ℕ) {x : F} (hx : ∀ i < -(n : ℤ), (φ x).coeff i = 0) : truncated_coefficient_matrix φ z n x ∈ P.R := by
  rw [hR]
  intro i hi
  rw [coeff_sub_principal_part φ hz]
  by_cases combine_arithmetic_bounds : i < -(n : ℤ)
  · rw [hx i combine_arithmetic_bounds, Finset.sum_eq_zero (fun j hj => ite_eq_right_iff.2 (fun _ => by simp at hj; omega)), sub_zero]
  · have hmem : (-i - 1).toNat ∈ Finset.range n := Finset.mem_range.2 (by omega)
    rw [Finset.sum_eq_single_of_mem _ hmem (fun b _ hb => ite_eq_right_iff.2 (fun _ => by omega)), ite_eq_left_iff.2 (fun h => absurd (by omega) h)]
    have : -(((-i - 1).toNat : ℤ) + 1) = i := by omega
    rw [this, sub_self]

theorem truncation_eq_self_of_regular (φ : F →ₐ[k] LaurentSeries k) (z : F)
    (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (n : ℕ) {x : F} (hx : x ∈ P.R) : truncated_coefficient_matrix φ z n x = x := by
  rw [principal_part_remainder_eq, Finset.sum_eq_zero (fun j _ => by rw [(hR x).1 hx _ (by omega), zero_smul]),
    sub_zero]

private theorem coeff_mul_truncation (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (n : ℕ) (a y : F) (i : ℤ) :
    (φ (a * truncated_coefficient_matrix φ z n y)).coeff i = (φ (a * y)).coeff i -
      ∑ j ∈ Finset.range n, (φ y).coeff (-((j : ℤ) + 1)) * (φ a).coeff (i + ((j : ℤ) + 1)) := by
  rw [principal_part_remainder_eq, mul_sub, Finset.mul_sum, map_sub, HahnSeries.coeff_sub, map_sum,
    HahnSeries.coeff_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, coeff_alg_hom_smul, coeff_mul_zpow φ hz, sub_neg_eq_add]

private theorem sum_triangular_eq_weighted_sum (H : ℕ → k) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n - i), H (i + j + 1) =
      ∑ t ∈ Finset.range n, ((t : k) + 1) * H (t + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∀ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i), H (i + j + 1) =
        ∑ j ∈ Finset.range (n - i), H (i + j + 1) + H (n + 1) := by
      intro i hi
      have hi' : i ≤ n := by simp at hi; omega
      rw [show n + 1 - i = (n - i) + 1 by omega, Finset.sum_range_succ,
        show i + (n - i) + 1 = n + 1 by omega]
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range (n - i), H (i + j + 1)), Nat.sub_self,
      Finset.sum_range_zero, add_zero, ih, Finset.sum_const, Finset.card_range,
      Finset.sum_range_succ, nsmul_eq_mul]
    push_cast
    ring

private theorem sum_antidiagonal_eq_weighted_sum (H : ℕ → k) (n : ℕ) (hH : ∀ t, n < t → H t = 0) :
    ∑ i ∈ Finset.range (2 * n), ∑ j ∈ Finset.range n, H (i + j + 1) =
      ∑ t ∈ Finset.range n, ((t : k) + 1) * H (t + 1) := by
  rw [two_mul, Finset.sum_range_add, ← sum_triangular_eq_weighted_sum H n]
  rw [Finset.sum_eq_zero (s := Finset.range n) (f := fun x => ∑ j ∈ Finset.range n, H (n + x + j + 1))
    (fun x _ => Finset.sum_eq_zero fun j _ => hH _ (by omega)), add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  conv_lhs => rw [show n = (n - i) + i by omega]
  rw [Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range i, H (i + (n - i + x) + 1) = 0 :=
    Finset.sum_eq_zero fun j _ => hH _ (by omega)
  rw [h0, add_zero]

theorem laurent_product_coeff_sum (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (n : ℕ) {f g : F} (hf : z ^ n * f ∈ P.R) (hg : z ^ n * g ∈ P.R) :
    ∑ i ∈ Finset.range (2 * n), (φ ((truncated_coefficient_matrix φ z n ∘ₗ LinearMap.mulLeft k f ∘ₗ
      truncated_coefficient_matrix φ z n ∘ₗ LinearMap.mulLeft k g - truncated_coefficient_matrix φ z n ∘ₗ LinearMap.mulLeft k g ∘ₗ
      truncated_coefficient_matrix φ z n ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
    ∑ t ∈ Finset.range n, ((t : k) + 1) * ((φ f).coeff (-((t : ℤ) + 1)) * (φ g).coeff ((t : ℤ) + 1) -
      (φ g).coeff (-((t : ℤ) + 1)) * (φ f).coeff ((t : ℤ) + 1)) := by
  have h_mem_816 : ∀ {h : F}, z ^ n * h ∈ P.R → ∀ m : ℤ, m < -(n : ℤ) → (φ h).coeff m = 0 := by
    intro h hh m hm
    have := (hR _).1 hh (m + n) (by omega)
    rwa [coeff_pow_mul φ hz, add_sub_cancel_right] at this
  set H : ℕ → k := fun t => (φ f).coeff (-(t : ℤ)) * (φ g).coeff (t : ℤ) -
    (φ g).coeff (-(t : ℤ)) * (φ f).coeff (t : ℤ) with h_arg_11003
  have hH : ∀ t, n < t → H t = 0 := by
    intro t ht
    simp only [h_arg_11003, h_mem_816 hf (-(t : ℤ)) (by omega), h_mem_816 hg (-(t : ℤ)) (by omega), zero_mul, sub_zero]
  have h_loc_5629 : ∀ i : ℕ, (φ ((truncated_coefficient_matrix φ z n ∘ₗ LinearMap.mulLeft k f ∘ₗ
      truncated_coefficient_matrix φ z n ∘ₗ LinearMap.mulLeft k g - truncated_coefficient_matrix φ z n ∘ₗ LinearMap.mulLeft k g ∘ₗ
      truncated_coefficient_matrix φ z n ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
      ∑ j ∈ Finset.range n, H (i + j + 1) := by
    intro i
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, map_sub,
      HahnSeries.coeff_sub]
    rw [truncation_coeff_nonneg φ hz _ _ (by omega), truncation_coeff_nonneg φ hz _ _ (by omega),
      coeff_mul_truncation φ hz, coeff_mul_truncation φ hz,
      show f * (g * z ^ i) = g * (f * z ^ i) by ring, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h_arg_11003, ← zpow_natCast, coeff_mul_zpow φ hz]
    push_cast
    rw [show -((j : ℤ) + 1) - i = -((i : ℤ) + j + 1) by ring,
      show (i : ℤ) + ((j : ℤ) + 1) = (i : ℤ) + j + 1 by ring]
  rw [Finset.sum_congr rfl fun i _ => h_loc_5629 i, sum_antidiagonal_eq_weighted_sum H n hH]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [h_arg_11003]
  push_cast
  ring

end FiniteArithmetic.NatFinsetCard

end w_arith.IntermediateFieldIndependence_2
