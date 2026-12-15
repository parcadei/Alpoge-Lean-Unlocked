module
public import P.ExistsHomogeneousDotProduct_M92768
public import P.SumPullbackEqOfBilinearFormEq_M67817
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 Matrix Fintype
open scoped Nat

theorem total_degree_map_int_le {Λ σ : Type} [CommRing Λ] (p : MvPolynomial σ ℤ) :
    (map_int_coefficients Λ p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem prime_power_factorial_bound {G : ℕ → ℕ} (hG : Num_100 G) {g n a b β : ℕ} (hn : n ≤ g) (ha : a ≤ g) (hb
    : b ≤ g)
    (hβ : β ≤ G g) :
    n + b + b * (β + 1) ^ n ≤ G^[6] g ∧
      (b * (β + 1) ^ n + 1)! * (a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^ (b * (β + 1) ^ n + 1)
          ≤ G^[9] g ∧
      (b * (β + 1) ^ n + 1)! * (a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^ (b * (β + 1) ^ n + 1)
          + n * β +
        (β + 1) ^ n ≤ G^[11] g := by
  have g1 : g ≤ G^[1] g := hG.le_iterate_of_growth 1 g
  have h_le_6287 : β ≤ G^[1] g := by simpa using hβ
  have map_one_intertwine_iff : 1 ≤ G^[1] g := by have := hG.weight_lt_of_boundary_bound g; simp only [Function.iterate_one]; omega
  have s2 : β + g ≤ G^[2] g := hG.lev_100 h_le_6287 g1
  have h_le_977 : β + 1 ≤ G^[2] g := hG.lev_100 h_le_6287 map_one_intertwine_iff
  have mul_vec_eq_zero_of_det_ne_zero : β + g + 1 ≤ G^[3] g := hG.lev_100 s2 (hG.up map_one_intertwine_iff (by norm_num))
  have transpose_mul_form_eq_form_mul : (β + g + 1) ^ n ≤ G^[4] g := hG.pow_le_span_bounded_monomials mul_vec_eq_zero_of_det_ne_zero (hG.up (hn.trans g1) (by norm_num))
  have definable_exists_finite_coefficient_data : (β + 1) ^ n ≤ G^[4] g := hG.pow_le_span_bounded_monomials (hG.up h_le_977 (by norm_num)) (hG.up (hn.trans g1) (by
      norm_num))
  have residue_comparison_index_condition : a * (β + g + 1) ^ n ≤ G^[5] g := hG.mat_101 (hG.up (ha.trans g1) (by norm_num)) transpose_mul_form_eq_form_mul
  have curve_point_bound_3 : b * (β + 1) ^ n ≤ G^[5] g := hG.mat_101 (hG.up (hb.trans g1) (by norm_num)) definable_exists_finite_coefficient_data
  have t2 : 2 ^ g ≤ G^[2] g := hG.two_pow_succ_le_of_scale_separation g1
  have matrix_submodule_bound_combined : 2 ^ g * 2 ^ g ≤ G^[3] g := hG.mat_101 t2 t2
  have indexed_polynomial_parameter_condition : a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) ≤ G^[6] g := hG.mat_101 residue_comparison_index_condition (hG.up matrix_submodule_bound_combined (by norm_num))
  have complex_tuple_integrality_condition : a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1 ≤ G^[7] g := hG.lev_100 indexed_polynomial_parameter_condition (hG.up map_one_intertwine_iff (by
      norm_num))
  have degree_bound_of_mem_box_1 : b * (β + 1) ^ n + 1 ≤ G^[6] g := hG.lev_100 curve_point_bound_3 (hG.up map_one_intertwine_iff (by norm_num))
  have PolynomialMatrices_5 : (b * (β + 1) ^ n + 1)! ≤ G^[7] g := hG.factorial_mul_exp_pow_le degree_bound_of_mem_box_1
  have num_106 := hG.pow_le_span_bounded_monomials complex_tuple_integrality_condition (hG.up degree_bound_of_mem_box_1 (by norm_num : 6 ≤ 7))
  have scalar_condition_2 := hG.mat_101 (hG.up PolynomialMatrices_5 (by norm_num : 7 ≤ 8)) num_106
  have nβ : n * β ≤ G^[2] g := hG.mat_101 (hn.trans g1) h_le_6287
  have scalar_condition := hG.lev_100 scalar_condition_2 (hG.up nβ (by norm_num : 2 ≤ 9))
  have h_loc_583 := hG.lev_100 scalar_condition (hG.up definable_exists_finite_coefficient_data (by norm_num : 4 ≤ 10))
  have N2 : n + b ≤ G^[2] g := hG.lev_100 (hn.trans g1) (hb.trans g1)
  exact ⟨hG.lev_100 (hG.up N2 (by norm_num)) curve_point_bound_3, scalar_condition_2, h_loc_583⟩

theorem field_property_2 : polynomial_family_condition_25 := by
  intro hH G G' hL hD g σ μ ι _ _ _ A hA
  classical
  obtain ⟨hcard, h_loc_23078⟩ := hA
  have hG := hL.1
  set n := card σ with hn
  set β := degreeBound_1 n g with h_arg_7427
  have hβ : β ≤ G g := hD n g (by omega)
  have exists_weighted_homogeneous_monic_relation : ∀ m i, (A m i).totalDegree ≤ g := fun m i => (h_loc_23078 m i).1
  obtain ⟨d, v, has_matrix_derivative_at_ratio, h_le_4336, h_le_1850, h_lt_1271, hlo_136⟩ :=
    MatrixAbsoluteValue.exists_integral_kernel_generators (mv_polynomial_integrality_condition.truncated_coefficient_matrix A β (β + g)) (H := 2 ^ g)
      (fun p q => mv_polynomial_integrality_condition.abs_truncated_entry_le h_loc_23078 p q)
  obtain ⟨hS1, hS2, root_relations⟩ := prime_power_factorial_bound hG (n := n) (a := card μ) (b := card ι) (by omega)
      (by omega)
    (by omega) hβ
  set K := (card ι * (β + 1) ^ n + 1)! * (card μ * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^
    (card ι * (β + 1) ^ n + 1) with hK
  have hbound : MatrixAbsoluteValue.bound (μ × mv_polynomial_integrality_condition.bounded_multiindices σ (β + g)) (ι × mv_polynomial_integrality_condition.bounded_multiindices σ β) (2 ^
      g) = (K : ℤ) := by
    simp only [MatrixAbsoluteValue.bound, Fintype.card_prod, Fintype.card_coe, mv_polynomial_integrality_condition.card_bounded_multiindices, hK]
    push_cast
    ring
  rw [hbound] at h_le_4336 h_le_1850
  have h_loc_2970 : ∀ j c, (v j c).natAbs ≤ 2 ^ K := by
    intro j c
    have h1 : ((v j c).natAbs : ℤ) ≤ K := by rw [← Int.abs_eq_natAbs]; exact h_le_1850 j c
    have h2 : K < 2 ^ K := Nat.lt_two_pow_self
    omega
  set e := Fintype.equivFin (ι × mv_polynomial_integrality_condition.bounded_multiindices σ β)
  refine ⟨card (ι × mv_polynomial_integrality_condition.bounded_multiindices σ β), Matrix.of fun i k => mv_polynomial_integrality_condition.exists_homogeneous_dot_product β (v (e.symm k)) i,
      ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, mv_polynomial_integrality_condition.card_bounded_multiindices]
    exact hL.le hS1 (by norm_num)
  · intro i k
    exact (bombieri_lang_height_conjecture_holds_1 σ σ _ _ _ 0).1 (hL.le root_relations (by norm_num)) (mv_polynomial_integrality_condition.bounded_homogeneous_dot_product _ (h_loc_2970 _) i)
  · refine Matrix.ext fun m k => ?_
    have := congrFun (mv_polynomial_integrality_condition.mul_vec_eq_zero_of_truncated exists_weighted_homogeneous_monic_relation (h_lt_1271 (e.symm k))) m
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  · intro Λ _ hF hu x hx
    have h_le_3399 : d.natAbs ≤ G' g := by
      have h1 : (d.natAbs : ℤ) ≤ K := by rw [← Int.abs_eq_natAbs]; exact h_le_4336
      have h2 : K ≤ G' g := hL.le hS2 (by norm_num)
      omega
    have h_loc_22964 : IsUnit ((d : ℤ) : Λ) := by
      have hdvd : d ∣ ((G' g)! : ℤ) :=
        Int.natAbs_dvd.mp (by exact_mod_cast Nat.dvd_factorial (Int.natAbs_pos.mpr has_matrix_derivative_at_ratio) h_le_3399)
      obtain ⟨c, hc⟩ := hdvd
      have hc' : ((G' g)! : Λ) = (d : Λ) * (c : Λ) := by
        exact_mod_cast congrArg (Int.cast : ℤ → Λ) hc
      rw [hc'] at hu
      exact isUnit_of_mul_isUnit_left hu
    let _ : Field Λ := hF.toField
    have hme_100 := hH g Λ σ μ ι (A.map (map_int_coefficients Λ)) (by omega)
      (fun m i => (total_degree_map_int_le (A m i)).trans (exists_weighted_homogeneous_monic_relation m i))
    have hx' := hme_100.1 x hx
    set B : Matrix ι (Fin (card (ι × mv_polynomial_integrality_condition.bounded_multiindices σ β))) (MvPolynomial σ ℤ) :=
      Matrix.of fun i k => mv_polynomial_integrality_condition.exists_homogeneous_dot_product β (v (e.symm k)) i with hB
    have hcols : Submodule.span (MvPolynomial σ Λ)
        {y | A.map (map_int_coefficients Λ) *ᵥ y = 0 ∧ ∀ i, (y i).totalDegree ≤ degreeBound_1 (card σ) g} ≤
        LinearMap.range (B.map (map_int_coefficients Λ)).mulVecLin := by
      rw [Submodule.span_le]
      rintro y ⟨hy0, h_loc_14963⟩
      obtain ⟨a, ha⟩ := hlo_136 Λ h_loc_22964 (mv_polynomial_integrality_condition.indexed_coefficients β y)
        (by simpa using mv_polynomial_integrality_condition.truncated_kernel_of_coefficient_kernel h_loc_14963 hy0 (β + g))
      have h_loc_19086 : y = ∑ j, (C (a j) : MvPolynomial σ Λ) • mv_polynomial_integrality_condition.exists_homogeneous_dot_product β (fun q => (v j q : Λ)) :=
          by
        rw [← mv_polynomial_integrality_condition.homogeneous_dot_product_sum_smul, ← ha, mv_polynomial_integrality_condition.reconstruct_from_indexed_coefficients h_loc_14963]
      rw [SetLike.mem_coe, h_loc_19086]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ⟨Pi.single (e j) 1, ?_⟩
      funext i
      simp [hB, mv_polynomial_integrality_condition.map_homogeneous_dot_product]
    obtain ⟨z, hz⟩ := hcols hx'
    exact ⟨z, hz⟩

end w_arith.number_field_absolute_value_condition_33
