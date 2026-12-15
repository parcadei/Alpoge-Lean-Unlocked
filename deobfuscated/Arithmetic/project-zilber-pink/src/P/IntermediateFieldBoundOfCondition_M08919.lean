import P.MemWtIffAdMulVec_M76645
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix
section h_arg_6750
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K]
section str
variable {X Y : transform_compatible n K} {u0 u1 mem_subfield_of_algebraic_sequence : complex_coordinate_condition n K}
end str
section exi_200
variable {x E F : complex_coordinate_condition n K} (int_109 : IntegralMatrixRealization L 2 x) (hE : E ∈ wt L x 2) (hF : F ∈ wt L x (-2))
  (hEF : ad L K E *ᵥ F = x)
end exi_200
end h_arg_6750
theorem intermediate_field_bound_of_condition [PolynomialMethods.T.Sc] (quadratic_form_le_of_weight_bound : finite_scale_index.finitary_prime_condition.T.polynomial_methods_intermediate_field_condition) : finite_scale_index.finitary_prime_condition.T.polynomial_scalar_condition := by
  intro c
  obtain ⟨C, hC⟩ := quadratic_form_le_of_weight_bound c
  refine ⟨0, fun _ _ => ⟨0, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB
  obtain ⟨h_loc_17460, -, hex⟩ := hC n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) (l ^ β) d.ok.1
  have ty := d.ty.1
  obtain ⟨-, double_block_equiv_1, dimension_eq_1, hEF, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, h_loc_13119, h_loc_577⟩ := ty.conjugate_matrix_action_bound
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨μ, h_arg_11858⟩ : ∃ μ : ℚ_[l], μ = (l : ℚ_[l]) ^ a := ⟨_, rfl⟩
  have hμ : μ ≠ 0 := by rw [h_arg_11858]; exact pow_ne_zero _ hl
  have indexed_polynomial_row := ad_raising_cube_eq_zero hZ2 double_block_equiv_1
  have binary_cubic_value_1 := ad_lowering_cube_eq_zero hZ2 dimension_eq_1
  have pow_mul_pow_mem : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = scalar_matrix_transform (ad L ℚ_[l] d.E) c ∧ determinant_product_equations L (c • d.E) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.E)) := ⟨3, by rw [finite_scale_index.L.ad_smul_of_comm_ring, smul_pow, indexed_polynomial_row, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, finite_scale_index.L.ad_smul_of_comm_ring, exp_smul_of_cube_eq_zero indexed_polynomial_row], hg⟩
  have pol_113 : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = scalar_matrix_transform (ad L ℚ_[l] d.F) c ∧ determinant_product_equations L (c • d.F) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.F)) := ⟨3, by rw [finite_scale_index.L.ad_smul_of_comm_ring, smul_pow, binary_cubic_value_1, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, finite_scale_index.L.ad_smul_of_comm_ring, exp_smul_of_cube_eq_zero binary_cubic_value_1], hg⟩
  choose h_loc_12546 h_loc_5158 using pow_mul_pow_mem
  choose h_loc_10867 h_arg_2485 using pol_113
  have prime_power_residue_family : ∀ c, (h_loc_12546 c).1 = scalar_matrix_transform (ad L ℚ_[l] d.E) c := fun c => (h_loc_5158 c).1
  have weighted_residue_average : ∀ c, (h_loc_10867 c).1 = scalar_matrix_transform (ad L ℚ_[l] d.F) c := fun c => (h_arg_2485 c).1
  have analytic_condition_on_extension : ∀ c, h_loc_12546 c ∈ arithmetic_matrix_subgroup L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (h_loc_5158 c).2⟩
  have mF : ∀ c, h_loc_10867 c ∈ arithmetic_matrix_subgroup L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (h_arg_2485 c).2⟩
  have hT : d.t₀ = h_loc_12546 μ * h_loc_10867 (-μ⁻¹) * h_loc_12546 μ * h_loc_12546 (-1) * h_loc_10867 1 * h_loc_12546 (-1) := by
    refine Units.ext ?_
    simp only [Units.val_mul, prime_power_residue_family, weighted_residue_average]
    refine matrix_ext_of_weight_spaces hZ2 fun i hi y hy => ?_
    rw [d.tt.2.2 i y hy]
    change _ = matrix_pencil (ad L _ d.E) (ad L _ d.F) μ *ᵥ y
    rw [torus_mul_vec_of_weight_1 hZ2 double_block_equiv_1 dimension_eq_1 hEF hμ hi hy, h_arg_11858, ← _root_.zpow_natCast, ← _root_.zpow_mul]
  have h_mem_1957 : t ∈ arithmetic_matrix_subgroup L ℚ_[l] := by
    rw [d.tt.2.1 hB, hT]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (analytic_condition_on_extension _) (mF _)) (analytic_condition_on_extension _)) (analytic_condition_on_extension _)) (mF _)) (analytic_condition_on_extension _)
  obtain ⟨s, hs⟩ : ∃ s, s = h_loc_12546 1 * h_loc_10867 (-1) * h_loc_12546 1 := ⟨_, rfl⟩
  have hsG : s ∈ G L ℚ_[l] := h_loc_17460 (by rw [hs]; exact mul_mem (mul_mem (analytic_condition_on_extension _) (mF _)) (analytic_condition_on_extension _))
  have h_loc_5189 : s.1 = scalar_matrix_transform (ad L ℚ_[l] d.E) 1 * scalar_matrix_transform (ad L ℚ_[l] d.F) (-1) * scalar_matrix_transform (ad L ℚ_[l] d.E) 1 := by
    rw [hs]; simp only [Units.val_mul, prime_power_residue_family, weighted_residue_average]
  have h_loc_12542 : ad L ℚ_[l] d.E *ᵥ d.x = -((2 : ℚ_[l]) • d.E) := by
    rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, mem_wt_iff_ad_mul_vec.1 double_block_equiv_1]; norm_num
  have hXE : ad L ℚ_[l] d.E *ᵥ d.E = 0 := finite_scale_index.L.ad_mul_vec_self_1 _
  have h_loc_2708 : ad L ℚ_[l] d.F *ᵥ d.x = (2 : ℚ_[l]) • d.F := by
    rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, mem_wt_iff_ad_mul_vec.1 dimension_eq_1]; norm_num
  have hYE : ad L ℚ_[l] d.F *ᵥ d.E = -d.x := by rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, hEF]
  have h_loc_23447 : ad L ℚ_[l] d.F *ᵥ d.F = 0 := finite_scale_index.L.ad_mul_vec_self_1 _
  have hsx : s.1 *ᵥ d.x = -d.x := by
    have s1 : scalar_matrix_transform (ad L ℚ_[l] d.E) 1 *ᵥ d.x = d.x - (2 : ℚ_[l]) • d.E := by
      rw [quadratic_exponential_mul_vec]; simp only [h_loc_12542, hXE, mulVec_neg, mulVec_smul, smul_zero, neg_zero]; module
    have s2 : scalar_matrix_transform (ad L ℚ_[l] d.F) (-1) *ᵥ (d.x - (2 : ℚ_[l]) • d.E) = -d.x - (2 : ℚ_[l]) • d.E := by
      rw [quadratic_exponential_mul_vec]; simp only [mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, h_loc_2708, hYE, h_loc_23447, smul_zero]; module
    have mul_vec_eq_zero_of_det_ne_zero : scalar_matrix_transform (ad L ℚ_[l] d.E) 1 *ᵥ (-d.x - (2 : ℚ_[l]) • d.E) = -d.x := by
      rw [quadratic_exponential_mul_vec]; simp only [mulVec_sub, mulVec_neg, mulVec_smul, h_loc_12542, hXE, smul_zero, neg_zero, sub_zero]; module
    rw [h_loc_5189, ← mulVec_mulVec, ← mulVec_mulVec, s1, s2, mul_vec_eq_zero_of_det_ne_zero]
  have hHs : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L s.1 := hsG.1.1
  have hlo_119 : ∀ {i : ℤ} {y : complex_coordinate_condition n ℚ_[l]}, y ∈ wt L d.x i → s.1 *ᵥ y ∈ wt L d.x (-i) := fun {i y} hy => by
    have e := congrArg (· *ᵥ y) (hHs d.x)
    simp only [← mulVec_mulVec, hsx, finite_scale_index.L.ad_neg_2, neg_mulVec, mem_wt_iff_ad_mul_vec.1 hy, mulVec_smul] at e
    rw [mem_wt_iff_ad_mul_vec, Int.cast_neg, neg_smul, e, neg_neg]
  have h_loc_10002 : ad L ℚ_[l] d.E *ᵥ d.h = 0 := by rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, mem_wt_iff_ad_mul_vec.1 h_loc_13119]; simp
  have h_le_4025 : ad L ℚ_[l] d.F *ᵥ d.h = 0 := by rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, mem_wt_iff_ad_mul_vec.1 h_loc_577]; simp
  have h_loc_20222 : s.1 *ᵥ d.h = d.h := by
    rw [h_loc_5189, ← mulVec_mulVec, ← mulVec_mulVec, scalar_matrix_transform_fixes_kernel h_loc_10002, scalar_matrix_transform_fixes_kernel h_le_4025, scalar_matrix_transform_fixes_kernel h_loc_10002]
  have h_mem_1526 : s ∈ projection_sum_smul_eq_self d.h := ⟨h_loc_20222, by
    change (s⁻¹).1 *ᵥ d.h = d.h
    conv_lhs => rw [← h_loc_20222]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]⟩
  have h_loc_22580 : d.e₁ *ᵥ d.E = d.E := by
    rw [← ty.mem.2.1, mulVec_mulVec, d.cut.2.2.1]
  have h_loc_6301 : d.e₁ *ᵥ d.F = d.F := by
    rw [← ty.mem.2.2.1, mulVec_mulVec, d.cut.2.2.1]
  have hXe : ad L ℚ_[l] d.E * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, ad_mul_eq_of_fixed_vec d.cut.1 h_loc_22580, sub_self]
  have h_diff_28 : ad L ℚ_[l] d.F * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, ad_mul_eq_of_fixed_vec d.cut.1 h_loc_6301, sub_self]
  have h_loc_5369 : s.1 * (1 - d.e₁) = 1 - d.e₁ := by
    rw [h_loc_5189, mul_assoc, mul_assoc, scalar_transform_mul_of_mul_zero hXe, scalar_transform_mul_of_mul_zero h_diff_28, scalar_transform_mul_of_mul_zero hXe]
  have hsδ : s ∈ smooth_mollifier_commutator_deriv_bound {δ.1} := (d.ww.2.2 s hsG).1 h_loc_5369 h_mem_1526
  have h_loc_4279 : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L w.1 := d.ww.1.1.1
  have h_le_923 : w.1 *ᵥ d.E = d.E := by rw [← ty.mem.2.1, mulVec_mulVec, d.ww.2.1]
  have h_loc_15996 : w.1 *ᵥ d.F = d.F := by rw [← ty.mem.2.2.1, mulVec_mulVec, d.ww.2.1]
  have h_mem_432 : Commute w.1 (ad L ℚ_[l] d.E) := by
    show w.1 * ad L ℚ_[l] d.E = ad L ℚ_[l] d.E * w.1
    rw [h_loc_4279 d.E, h_le_923]
  have h_loc_9693 : Commute w.1 (ad L ℚ_[l] d.F) := by
    show w.1 * ad L ℚ_[l] d.F = ad L ℚ_[l] d.F * w.1
    rw [h_loc_4279 d.F, h_loc_15996]
  have hws : Commute w.1 s.1 := by
    rw [h_loc_5189]; exact ((commute_scalar_matrix_transform h_mem_432 1).mul_right (commute_scalar_matrix_transform h_loc_9693 (-1))).mul_right (commute_scalar_matrix_transform h_mem_432 1)
  have h_mem_409 : s ∈ smooth_mollifier_commutator_deriv_bound {δ.1, w.1} := by
    obtain ⟨h1, h2⟩ := hsδ
    have h_loc_21736 : (s : transform_compatible n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h1
    have h2' : ((s⁻¹ : GL (Fin n) ℚ_[l]) : transform_compatible n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h2
    refine ⟨show (s : transform_compatible n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_,
      show ((s⁻¹ : GL (Fin n) ℚ_[l]) : transform_compatible n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_⟩
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h_loc_21736 _ (Set.mem_singleton _)
      · exact hws.eq
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h2' _ (Set.mem_singleton _)
      · exact hws.units_inv_right.eq
  refine ⟨h_mem_1957, s, ⟨hsG, h_mem_409⟩, ?_⟩
  rw [d.tt.2.1 hB, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine Units.ext ?_
  simp only [Units.val_mul]
  refine matrix_ext_of_weight_spaces hZ2 fun i _ y hy => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, d.tt.2.2 i y hy, mulVec_smul, mulVec_smul, d.tt.2.2 (-i) _ (hlo_119 hy),
    smul_smul, ← _root_.zpow_add₀ hl, show (a : ℤ) * i + a * -i = 0 by ring, _root_.zpow_zero, one_smul]
end finite_scale_index.finitary_prime_condition
