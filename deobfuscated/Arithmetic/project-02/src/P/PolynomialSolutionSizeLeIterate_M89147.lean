module
public import P.ValuationLeIffInvMulMemComap_M19231
public import P.SizeResultantLeIterate_M86919
public import P.LocalFactorCongruence_M33268

@[expose] public section

noncomputable section

open NumberField Polynomial
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ}
include hG

theorem polynomial_transform_size_le {p : F[X]} {r : ℕ} (hr : r ≤ G^[i] b) (hp : (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b) :
    (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size (indexed_polynomial_transform r p) ≤ G^[i + 8] b := by
  unfold indexed_polynomial_transform
  have hc : (field_weight_filtration F J).size p.leadingCoeff⁻¹ ≤ G^[i + 1] b := by
    rw [filtration_size_inv]
    exact (field_weight_filtration F J).exp_bound_of_scale_separation hG hp _
  have h1 : (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size (p * C p.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.mat_101 hG (hG.up hp (by omega)) ((field_weight_filtration F J).size_const_le_iterate hG hc)
  have h2 : (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size ((X : F[X]) ^ (r - p.natDegree)) ≤ G^[i + 2] b :=
    (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.pow_le_span_bounded_monomials hG ((field_weight_filtration F J).cubic_coordinate_le hG)
      (hG.up ((Nat.sub_le _ _).trans hr) (by omega))
  exact hG.up ((field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.mat_101 hG h2 h1) (by omega)

theorem polynomial_solution_size_le_iterate {p q D : F[X]} (hD : D ≠ 0) (h : q * D = p)
    (hp : (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b) (hD' : (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size D ≤ G^[i] b) :
    (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size q ≤ G^[i + 16] b := by
  have h_monic_17 := monic_mul_leadingCoeff_inv hD
  have hq : q = (p * C D.leadingCoeff⁻¹) /ₘ (D * C D.leadingCoeff⁻¹) := by
    rw [← h, mul_assoc, mul_comm q, mul_divByMonic_cancel_left q h_monic_17]
  have hc : (field_weight_filtration F J).size D.leadingCoeff⁻¹ ≤ G^[i + 1] b := by
    rw [filtration_size_inv]
    exact (field_weight_filtration F J).exp_bound_of_scale_separation hG hD' _
  have h1 : (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size (p * C D.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.mat_101 hG (hG.up hp (by omega)) ((field_weight_filtration F J).size_const_le_iterate hG hc)
  have h2 : (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size (D * C D.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.mat_101 hG (hG.up hD' (by omega)) ((field_weight_filtration F J).size_const_le_iterate hG hc)
  rw [hq]
  exact hG.up ((field_weight_filtration F J).monic_quotient_size_le_iterate hG h1 h2) (by omega)

theorem filtration_solution_size_le {m n a : F[X]} (hm : m.Monic) (exists_weighted_homogeneous_monic_relation : a.degree < m.degree) (h : m ∣ 1 - a * n)
    (hm' : (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size m ≤ G^[i] b) (hn : (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size n ≤ G^[i] b) :
    (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size a ≤ G^[i + 16] b := by
  by_cases hd : m.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hm hd, degree_one] at exists_weighted_homogeneous_monic_relation
    have ha : a = 0 := by
      by_contra ha
      exact absurd (zero_le_degree_iff.mpr ha) (not_le.mpr exists_weighted_homogeneous_monic_relation)
    rw [ha]
    exact (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.nonneg_of_filtration_level hG
  obtain ⟨k, hk⟩ := h
  have hcop : IsCoprime m n := ⟨k, a, by linear_combination -hk⟩
  obtain ⟨u, v, -, wed_100, huv, -, hvs⟩ := (field_weight_filtration F J).exists_polynomials_of_degree_lt hG hm' hn
    ((field_weight_filtration F J).minpoly_nat_degree_le_of_size hG hm') ((field_weight_filtration F J).minpoly_nat_degree_le_of_size hG hn) le_rfl le_rfl (Or.inl hd)
  have hres : resultant m n m.natDegree n.natDegree ≠ 0 := resultant_ne_zero m n hcop
  set r := resultant m n m.natDegree n.natDegree with hr
  have h_loc_5812 : C r⁻¹ * C r = 1 := by rw [← C_mul, inv_mul_cancel₀ hres, C_1]
  have hw : m ∣ (a - C r⁻¹ * v) * n :=
    ⟨-k + C r⁻¹ * u, by linear_combination -hk - C r⁻¹ * huv - h_loc_5812⟩
  have h_loc_24226 : (a - C r⁻¹ * v).degree < m.degree := by
    refine (degree_sub_le _ _).trans_lt (max_lt exists_weighted_homogeneous_monic_relation ?_)
    rw [degree_C_mul (inv_ne_zero hres), degree_eq_natDegree hm.ne_zero]
    exact wed_100
  have ha : a = C r⁻¹ * v :=
    sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt (hcop.dvd_of_dvd_mul_right hw) h_loc_24226)
  have hrs : (field_weight_filtration F J).size r⁻¹ ≤ G^[i + 9] b := by
    rw [filtration_size_inv]
    exact hG.up ((field_weight_filtration F J).size_resultant_le_iterate hG hm' hn ((field_weight_filtration F J).minpoly_nat_degree_le_of_size hG hm')
      ((field_weight_filtration F J).minpoly_nat_degree_le_of_size hG hn)) (by omega)
  rw [ha]
  exact hG.up ((field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.mat_101 hG ((field_weight_filtration F J).size_const_le_iterate hG hrs) hvs) (by omega)

end w_arith.scalar_extension_condition_1
