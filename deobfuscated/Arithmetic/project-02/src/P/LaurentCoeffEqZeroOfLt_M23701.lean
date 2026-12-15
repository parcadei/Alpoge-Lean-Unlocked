import P.ExistsRationalShiftDiagonal_M83051
import P.CoeffAlgHomSmul_M89367
import P.ValuationBaseChangeOfOrderOne_M89875
import P.SmulMemOfProjectorData_M78290
import P.CoeffSubPrincipalPart_M29164
import P.LaurentDerivationCoefficientComparison_M03830

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical





open FiniteArithmetic.RationalSums FiniteArithmetic.MatrixSubmodule FiniteArithmetic.NatFinsetCard
  FiniteArithmetic.IntFinset FiniteArithmetic.IntegerInterval

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place_1 k F)

private theorem laurent_coeff_eq_zero_of_lt (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    {n : ℕ} {h : F} (hh : z ^ n * h ∈ P.R) (j : ℕ) {l : ℤ} (hl : l < -(n : ℤ) + j) :
    (φ (h * z ^ j)).coeff l = 0 := by
  rw [mul_comm, coeff_pow_mul φ hz]
  have := (hR _).1 hh (l - j + n) (by omega)
  rwa [coeff_pow_mul φ hz, show l - j + n - n = l - j by ring] at this

private theorem exists_regular_projection_approximation (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (h_mem_1236 : z ∈ P.R) (π : F →ₗ[k] F) (h_mem_2443 : ∀ v, π v ∈ P.R) (hπ : ∀ v ∈ P.R, π v = v)
    (n : ℕ) {f g : F} (hf : z ^ n * f ∈ P.R) (hg : z ^ n * g ∈ P.R) :
    ∑ i ∈ Finset.range (2 * n), (φ ((π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
    ∑ i ∈ Finset.range (2 * n), (φ ((truncated_coefficient_matrix φ z n ∘ₗ LinearMap.mulLeft k f ∘ₗ
      truncated_coefficient_matrix φ z n ∘ₗ LinearMap.mulLeft k g - truncated_coefficient_matrix φ z n ∘ₗ LinearMap.mulLeft k g ∘ₗ
      truncated_coefficient_matrix φ z n ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i := by
  set T := truncated_coefficient_matrix φ z n
  have hme_111 : ∀ m : ℕ, z ^ m ∈ P.R := fun m => pow_mem h_mem_1236 m
  have hB : ∀ h, z ^ n * h ∈ P.R → ∀ j : ℕ, (T ∘ₗ LinearMap.mulLeft k h) (z ^ j) ∈ P.R :=
    fun h hh j => truncated_coeff_mem P φ hz hR n fun i hi =>
      laurent_coeff_eq_zero_of_lt P φ hz hR hh j (by omega)
  have hE : ∀ h, z ^ n * h ∈ P.R → ∀ j : ℕ,
      (π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ j) ∈ P.R :=
    fun h hh j => sub_mem (h_mem_2443 _) (hB h hh j)
  have h_loc_1940 : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R,
      (π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ n * r) = 0 := by
    intro h hh r hr
    have hx : h * (z ^ n * r) ∈ P.R := by
      rw [← mul_assoc, mul_comm h]
      exact mul_mem hh hr
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hπ _ hx, truncation_eq_self_of_regular P φ z hR n hx, sub_self]
  have double_block_equiv_1 : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R, ∀ i : ℕ, i < n →
      (φ ((π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ (2 * n) * r))).coeff i
        = 0 := by
    intro h hh r hr i _
    rw [show z ^ (2 * n) * r = z ^ n * (z ^ n * r) by ring, h_loc_1940 h hh _ (mul_mem (hme_111 n) hr),
      map_zero, HahnSeries.coeff_zero]
  have submodule_independence : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R, ∀ i : ℕ, i < n →
      (φ ((T ∘ₗ LinearMap.mulLeft k h) (z ^ (2 * n) * r))).coeff i = 0 := by
    intro h hh r hr i hi
    have hx : h * (z ^ (2 * n) * r) = z ^ n * ((z ^ n * h) * r) := by ring
    have hy : (z ^ n * h) * r ∈ P.R := mul_mem hh hr
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hx, truncation_eq_self_of_regular P φ z hR n (mul_mem (hme_111 n) hy), coeff_pow_mul φ hz]
    exact (hR _).1 hy _ (by omega)
  have h1 := local_linear_map_coefficient_bound P φ hz hR (T ∘ₗ LinearMap.mulLeft k f)
    (π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) n (2 * n) (by omega)
    (hB f hf) (hE g hg) (h_loc_1940 g hg) (submodule_independence f hf)
  have h2 := local_linear_map_coefficient_bound P φ hz hR (T ∘ₗ LinearMap.mulLeft k g)
    (π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f) n (2 * n) (by omega)
    (hB g hg) (hE f hf) (h_loc_1940 f hf) (submodule_independence g hg)
  have h3 := local_linear_map_coefficient_bound P φ hz hR
    (π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
    (π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) n (2 * n) (by omega)
    (hE f hf) (hE g hg) (h_loc_1940 g hg) (double_block_equiv_1 f hf)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ i : ℕ,
      (φ ((π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
        π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
      (φ ((T ∘ₗ LinearMap.mulLeft k f ∘ₗ T ∘ₗ LinearMap.mulLeft k g -
        T ∘ₗ LinearMap.mulLeft k g ∘ₗ T ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i +
      ((φ ((T ∘ₗ LinearMap.mulLeft k f) ((π ∘ₗ LinearMap.mulLeft k g -
          T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g)
          ((T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i) -
      ((φ ((T ∘ₗ LinearMap.mulLeft k g) ((π ∘ₗ LinearMap.mulLeft k f -
          T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
          ((T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i) +
      ((φ ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
          ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g)
          ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i) := by
    intro i
    simp only [← HahnSeries.coeff_sub, ← HahnSeries.coeff_add, ← map_sub, ← map_add]
    congr 2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    abel
  rw [Finset.sum_congr rfl fun i _ => exists_ad_nilpotent_eigenvector_of_row_pairings i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3]
  abel

theorem finite_valuation_bound_1 : intermediate_field_valuation_condition_29 := by
  intro hT hH hO hU hD h_ne_79 hM hA hC h_loc_3178 hV hP k F _ _ _ _ Φ P f g π h_mem_2443 hπ
  have coordinate_height_bound_one : P.valuation_pow_degree_le_of_total_degree_le P.exists_bounded_homogeneous_reduction = 1 := P.rec_101 hP
  obtain ⟨φ, hφ, h_loc_21117⟩ := hH k F P P.exists_bounded_homogeneous_reduction coordinate_height_bound_one
  have hR := valuation_base_change_of_order_one P hO h_loc_3178 coordinate_height_bound_one φ hφ
  obtain ⟨δ, h_loc_873, h_le_8008, hδ⟩ := exists_normalized_derivation P hD coordinate_height_bound_one φ hφ Φ
  have h_mem_1236 : P.exists_bounded_homogeneous_reduction ∈ P.R := (h_loc_3178 k F P _).2 (Or.inr (by rw [coordinate_height_bound_one]; norm_num))
  have ten_101 : ∀ (x : F) (m : ℕ), (-(P.valuation_pow_degree_le_of_total_degree_le x)).toNat ≤ m → P.exists_bounded_homogeneous_reduction ^ m * x ∈ P.R := by
    intro x m hm
    rw [h_loc_3178 k F P]
    have h1 : P.finrank_le_sum_local_contributions (m : ℤ) (P.exists_bounded_homogeneous_reduction ^ m) :=
      Or.inr (by rw [P.valuation_exponent_pow hM (P.homogeneous_reduction_ne_zero hP), coordinate_height_bound_one]; simp)
    exact P.place_order_antitone (by omega) (P.place_bound_const_mul hM h1 (Or.inr le_rfl : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le x) x))
  set n := (-(P.valuation_pow_degree_le_of_total_degree_le f)).toNat ⊔ (-(P.valuation_pow_degree_le_of_total_degree_le g)).toNat
  have hf : P.exists_bounded_homogeneous_reduction ^ n * f ∈ P.R := ten_101 f n le_sup_left
  have hg : P.exists_bounded_homogeneous_reduction ^ n * g ∈ P.R := ten_101 g n le_sup_right
  have exists_det_difference_representation : ∀ r ∈ P.R, (π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (P.exists_bounded_homogeneous_reduction ^ (2 * n) * r) = 0 := by
    intro r hr
    have hgr : g * (P.exists_bounded_homogeneous_reduction ^ (2 * n) * r) ∈ P.R := by
      rw [show g * (P.exists_bounded_homogeneous_reduction ^ (2 * n) * r) = (P.exists_bounded_homogeneous_reduction ^ n * g) * (P.exists_bounded_homogeneous_reduction ^ n * r) by ring]
      exact mul_mem hg (mul_mem (pow_mem h_mem_1236 n) hr)
    have hfr : f * (P.exists_bounded_homogeneous_reduction ^ (2 * n) * r) ∈ P.R := by
      rw [show f * (P.exists_bounded_homogeneous_reduction ^ (2 * n) * r) = (P.exists_bounded_homogeneous_reduction ^ n * f) * (P.exists_bounded_homogeneous_reduction ^ n * r) by ring]
      exact mul_mem hf (mul_mem (pow_mem h_mem_1236 n) hr)
    have h_mem_1594 : f * (g * (P.exists_bounded_homogeneous_reduction ^ (2 * n) * r)) ∈ P.R := by
      rw [show f * (g * (P.exists_bounded_homogeneous_reduction ^ (2 * n) * r)) =
        (P.exists_bounded_homogeneous_reduction ^ n * f) * (P.exists_bounded_homogeneous_reduction ^ n * g) * r by ring]
      exact mul_mem (mul_mem hf hg) hr
    have h_mem_211 : g * (f * (P.exists_bounded_homogeneous_reduction ^ (2 * n) * r)) ∈ P.R := by
      rw [show g * (f * (P.exists_bounded_homogeneous_reduction ^ (2 * n) * r)) = f * (g * (P.exists_bounded_homogeneous_reduction ^ (2 * n) * r)) by ring]
      exact h_mem_1594
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hπ _ hgr, hπ _ h_mem_1594, hπ _ hfr, hπ _ h_mem_211, mul_left_comm, sub_self]
  obtain ⟨hfin, trace_bound_of_entry_bounds⟩ := det_difference_of_integral_linear_map P hT φ h_loc_21117 hR _ (2 * n)
    (fun v => sub_mem (h_mem_2443 _) (h_mem_2443 _)) exists_det_difference_representation
  refine ⟨hfin, ?_⟩
  have hres : Φ.exists_residue_specialization P (f * Φ.D g) = (φ (f * δ g)).coeff (-1) := by
    unfold Frame.exists_residue_specialization
    rw [coeff_laurent_expansion P φ hφ, mul_div_assoc, hδ]
  unfold projected_endomorphism_scalar
  rw [trace_bound_of_entry_bounds, hres, laurent_derivation_coefficient_comparison P φ h_loc_21117 hR δ h_loc_873 h_le_8008 n hf hg,
    ← laurent_product_coeff_sum P φ h_loc_21117 hR n hf hg]
  exact exists_regular_projection_approximation P φ h_loc_21117 hR h_mem_1236 π h_mem_2443 hπ n hf hg

end w_arith.IntermediateFieldIndependence_2
