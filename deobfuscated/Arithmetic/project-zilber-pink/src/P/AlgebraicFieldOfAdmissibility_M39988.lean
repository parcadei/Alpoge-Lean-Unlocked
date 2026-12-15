import P.GermDerivationRealSpanCondition_M89277
import P.ProjectiveFieldBoundsForMatrixSubgroup_M10278
import P.MemBoundedMatrixFinsetIff_M68563
import P.MapSymplecticMatrix_M20686
import P.KroneckerOneMul_M20590
import P.DvdOfMemIntegerSpan_M21238
import P.UniformLevelBound_M53159
import P.OrthogonalTripotentDecomposition_M19053
set_option autoImplicit false
noncomputable section
section
namespace is_admissible_matrix.compatible_transform_monoid
open Matrix is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
theorem algebraic_field_of_admissibility (hC : is_admissible_matrix.bounded_rational_solution_of_real_solution) : intermediate_field_condition_18 := by
  intro m n _ _ R₀ hR₀ hd₀
  classical
  obtain ⟨e₁, k₁, he₁⟩ := hC (m × n) R₀ hR₀ (by rwa [Fintype.card_prod])
  set d := Fintype.card m * Fintype.card n with hd
  refine ⟨e₁ + 2 * d * d + 1, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 10) k₁)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 10 hd₀)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 10) hR₀ ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun N => ⟨?_, ?_⟩⟩
  · refine ⟨(Fintype.piFinset fun _ : Fin d => bounded_integer_matrices (m := m) (n := n) N).image
      (fun f => Submodule.span ℚ (Set.range fun k => (f k).map (Int.cast : ℤ → ℚ))), ?_, ?_⟩
    · calc _ ≤ (Fintype.piFinset fun _ : Fin d => bounded_integer_matrices (m := m) (n := n) N).card := Finset.card_image_le
        _ = (bounded_integer_matrices (m := m) (n := n) N).card ^ d := by simp [Fintype.card_piFinset]
        _ ≤ ((N + 2) ^ (2 * d)) ^ d := by gcongr; exact matrix_finset_bound N
        _ = (N + 2) ^ (2 * d * d) := by rw [← pow_mul]
        _ ≤ (N + 2) ^ (e₁ + 2 * d * d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    · intro U hU
      let F := (bounded_integer_matrices (m := m) (n := n) N).filter (fun B => B.map (Int.cast : ℤ → ℚ) ∈ U)
      let v : F → Matrix m n ℚ := fun B => B.1.map (Int.cast : ℤ → ℚ)
      have h_loc_6472 : U = Submodule.span ℚ (Set.range v) := by
        apply le_antisymm
        · refine hU.trans (Submodule.span_mono ?_)
          rintro A ⟨hA, B, hB, rfl⟩
          exact ⟨⟨B, Finset.mem_filter.2 ⟨mem_bounded_matrix_finset_iff.2 hB, hA⟩⟩, rfl⟩
        · rw [Submodule.span_le]; rintro _ ⟨B, rfl⟩; exact (Finset.mem_filter.1 B.2).2
      obtain ⟨b, hbv, hbs, pri_105⟩ := exists_linearIndependent ℚ (Set.range v)
      have h_finite_27 : b.Finite := (Set.finite_range v).subset hbv
      letI : Fintype b := h_finite_27.fintype
      let bs := b.toFinset
      have hfr : Module.finrank ℚ (Matrix m n ℚ) = d := by
        first
          | simp [hd, Module.finrank_matrix]
          | simp [hd, Module.finrank_pi, Module.finrank_fintype_fun_eq_card]
      have hcard : bs.card ≤ d := by
        rw [← hfr]
        first
          | exact (finrank_span_set_eq_card pri_105).symm.le.trans (Submodule.finrank_le _)
          | exact (finrank_span_set_eq_card (s := b) pri_105).symm.le.trans (Submodule.finrank_le _)
      let l := bs.toList
      have hl : l.length = bs.card := Finset.length_toList bs
      let lift : Matrix m n ℚ → Matrix m n ℤ := fun A => if h : ∃ B : F, v B = A then (Classical.choose h).1 else 0
      have h_mem_1154 : ∀ A, lift A ∈ bounded_integer_matrices (m := m) (n := n) N := by
        intro A; simp only [lift]; split_ifs with h
        · exact (Finset.mem_filter.1 (Classical.choose h).2).1
        · exact mem_bounded_matrix_finset_iff.2 (by simp)
      have h_mem_2481 : ∀ A ∈ b, (lift A).map (Int.cast : ℤ → ℚ) = A := by
        intro A hA
        have h : ∃ B : F, v B = A := hbv hA
        simp only [lift, dif_pos h]; exact Classical.choose_spec h
      let f : Fin d → Matrix m n ℤ := fun k => if h : k.val < l.length then lift (l[k.val]'h) else 0
      have h_mem_2002 : ∀ k, f k ∈ bounded_integer_matrices (m := m) (n := n) N := by
        intro k; simp only [f]; split_ifs
        · exact h_mem_1154 _
        · exact mem_bounded_matrix_finset_iff.2 (by simp)
      have hrange : ∀ k, (f k).map (Int.cast : ℤ → ℚ) = 0 ∨ (f k).map (Int.cast : ℤ → ℚ) ∈ b := by
        intro k; simp only [f]; split_ifs with h
        · right
          have hm : l[k.val]'h ∈ b := by
            have : l[k.val]'h ∈ bs := (Finset.mem_toList).1 (List.getElem_mem h)
            exact Set.mem_toFinset.1 this
          rw [h_mem_2481 _ hm]; exact hm
        · left; simp
      have hsurj : ∀ A ∈ b, ∃ k, (f k).map (Int.cast : ℤ → ℚ) = A := by
        intro A hA
        have h_loc_3500 : A ∈ l := Finset.mem_toList.2 (Set.mem_toFinset.2 hA)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h_loc_3500
        refine ⟨⟨i, by omega⟩, ?_⟩
        simp only [f, dif_pos hi]
        exact h_mem_2481 _ hA
      refine Finset.mem_image.2 ⟨f, Fintype.mem_piFinset.2 h_mem_2002, ?_⟩
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        show (f k).map (Int.cast : ℤ → ℚ) ∈ U
        rcases hrange k with h0 | hb
        · rw [h0]; exact U.zero_mem
        · rw [h_loc_6472, ← hbs]; exact Submodule.subset_span hb
      · rw [h_loc_6472, ← hbs]; apply Submodule.span_mono
        intro A hA; obtain ⟨k, hk⟩ := hsurj A hA; exact ⟨k, hk⟩
  · intro U x hU hx
    let ι := {B : Matrix m n ℤ // B ∈ bounded_integer_matrices (m := m) (n := n) N ∧ B.map (Int.cast : ℤ → ℚ) ∈ U}
    let A : ι → m × n → ℤ := fun B k => B.1 k.1 k.2
    obtain ⟨exists_det_difference_representation, -⟩ := he₁ ι N A (fun _ => 0) (fun i => ⟨by simp, fun k => (mem_bounded_matrix_finset_iff.1 i.2.1) k.1 k.2⟩)
    have hq : U.mkQ x ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]; exact hx
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ (Matrix m n ℚ ⧸ U), φ (U.mkQ x) ≠ 0 := by
      by_contra h; push_neg at h; exact hq ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
    let f : Module.Dual ℚ (Matrix m n ℚ) := φ.comp U.mkQ
    have hfU : ∀ y ∈ U, f y = 0 := by
      intro y hy
      simp only [f, LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).2 hy, map_zero]
    let integer_constraint_entry : m × n → ℚ := fun k => f (single k.1 k.2 1)
    have hyk : ∀ i, ∑ k, (A i k : ℚ) * integer_constraint_entry k = 0 := by
      intro i
      have h := dual_matrix_eq_sum_entries f (i.1.map (Int.cast : ℤ → ℚ))
      simp only [Matrix.map_apply] at h
      rw [Fintype.sum_prod_type]
      simp only [A, integer_constraint_entry]
      rw [← h]; exact hfU _ i.2.2
    have hlo_136 := exists_det_difference_representation integer_constraint_entry hyk
    by_contra hno
    push_neg at hno
    have h_mem_816 : ∀ y ∈ Submodule.span ℚ {y | ∃ z : m × n → ℤ, (∀ k, |z k| ≤ ((N : ℤ) + 2) ^ e₁) ∧
        (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}, ∑ k, y k * x k.1 k.2 = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨z, hzb, integral_linear_independence, rfl⟩ := hy
        let l : Matrix m n ℤ := fun a b => z (a, b)
        have h_le_2249 : SiegelGeometry.weighted_degree_sequence_condition.has_normalized_inverse_data (((N : ℝ) + 2) ^ (e₁ + 2 * d * d + 1)) l := by
          intro a b
          have h1 : (|z (a, b)| : ℝ) ≤ ((N : ℝ) + 2) ^ e₁ := by exact_mod_cast hzb (a, b)
          have h2 : ((N : ℝ) + 2) ^ e₁ ≤ ((N : ℝ) + 2) ^ (e₁ + 2 * d * d + 1) :=
            pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (by omega)
          simp only [l, Int.norm_eq_abs]; push_cast; linarith
        have h_mem_1658 : ∀ y ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧
            B.map (Int.cast : ℤ → ℚ) = A}, thi_100 l y = 0 := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨hyU, B, hB, rfl⟩ := hy
            have h0 := integral_linear_independence ⟨B, mem_bounded_matrix_finset_iff.2 hB, hyU⟩
            simp only [A] at h0
            have : thi_100 l (B.map (Int.cast : ℤ → ℚ)) = ((∑ k, B k.1 k.2 * z k : ℤ) : ℚ) := by
              simp [thi_100, l, Fintype.sum_prod_type, mul_comm]
            rw [this, h0]; simp
          | zero => simp [thi_100]
          | add y₁ y₂ _ _ h₁ h₂ => rw [frame_matrix_add, h₁, h₂, add_zero]
          | smul c y _ h => rw [frame_pairing_smul, h, mul_zero]
        have hpx : thi_100 l x = 0 := by
          by_contra eva_108
          obtain ⟨y, hy, hy'⟩ := hno l h_le_2249 eva_108
          exact hy' (h_mem_1658 y (hU hy))
        have hsum : ∑ k, (z k : ℚ) * x k.1 k.2 = thi_100 l x := by simp [thi_100, l, Fintype.sum_prod_type]
        show ∑ k, (z k : ℚ) * x k.1 k.2 = 0
        rw [hsum]; exact hpx
      | zero => simp
      | add y₁ y₂ _ _ h₁ h₂ =>
        rw [show ∑ k, (y₁ + y₂) k * x k.1 k.2 = ∑ k, y₁ k * x k.1 k.2 + ∑ k, y₂ k * x k.1 k.2 by
          simp [add_mul, Finset.sum_add_distrib], h₁, h₂, add_zero]
      | smul c y _ h =>
        rw [show ∑ k, (c • y) k * x k.1 k.2 = c * ∑ k, y k * x k.1 k.2 by
          simp [Finset.mul_sum, mul_assoc], h, mul_zero]
    have h1 := h_mem_816 integer_constraint_entry hlo_136
    have hfx : f x = ∑ k, integer_constraint_entry k * x k.1 k.2 := by
      rw [dual_matrix_eq_sum_entries f x, Fintype.sum_prod_type]; simp only [integer_constraint_entry]; simp [mul_comm]
    apply hφ
    change f x = 0
    rw [hfx]; exact h1
end is_admissible_matrix.compatible_transform_monoid
end
section
namespace is_admissible_matrix.compatible_transform_monoid
open Matrix is_admissible_matrix SiegelGeometry
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem uniform_correspondence_bound (h1 : is_admissible_matrix.block_coordinate_linearity_and_recovery) (h2 : is_admissible_matrix.matrix_translation_half_bound) : is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3.analytic_evaluation_property_1 := by
  intro g r R₀ hF₀
  have h_loc_13421 := (h1 g r).1 ℚ
  have uniform_intermediate_valuation_condition_1 := (h1 g r).2.2.2
  obtain ⟨-, h_arg_7285, h_arg_375⟩ := (h2 g r).1 ℚ
  have block_matrix_identity_1 : bounded_aeval_of_common_denominator (0 : ℚ) (0 : upper_half_plane_relation g ℚ) (0 : is_projective_tensor_power g r ℚ) 0 = 0 := by
    have := (h_loc_13421 0 0 1 0 0 0 0 0 0).1; simpa using this
  have smul_bounded_aeval : ∀ (t c : ℚ) (a : upper_half_plane_relation g ℚ) (v : is_projective_tensor_power g r ℚ) (S : IteratedIdealBounds r ℚ), t • bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator (t * c) (t • a) (t • v) (t • S) := by
    intro t c a v S
    have := (h_loc_13421 0 c t 0 a 0 v 0 S).1; rw [block_matrix_identity_1, zero_add] at this; simpa using this
  have block_matrix_add : ∀ (c c' : ℚ) (a a' : upper_half_plane_relation g ℚ) (v v' : is_projective_tensor_power g r ℚ) (S S' : IteratedIdealBounds r ℚ), bounded_aeval_of_common_denominator c a v S + bounded_aeval_of_common_denominator c' a' v' S' = bounded_aeval_of_common_denominator (c + c') (a + a') (v + v') (S + S') := by
    intro c c' a a' v v' S S'
    have := (h_loc_13421 c c' 1 a a' v v' S S').1; simpa using this
  set C := 2 * (g + r) + 2 with hC
  refine ⟨(C + 1) * 8, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 hF₀.s)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hF₀.exi_138 ?_)
    rw [hC]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), ?_, ?_⟩
  ·
    intro N q V₀ S₀ 𝔥 pair_indexed_matrix L 𝔮 hG
    obtain ⟨tan_101, h_loc_10654, -, h_ne_zero_1096, h_loc_5334, h_loc_1905, h_mem_803, h_mem_1809, weight_le, hL⟩ := hG
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have lie_103 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have finite_group_eq : (2 : ℤ) ≤ C := by simp [hC]; omega
    have h_mem_1528 : 0 ≤ Y := by positivity
    have h_le_6454 : 1 ≤ Y := by nlinarith
    have h_le_5311 : 2 ≤ Y := by nlinarith
    have h_loc_9699 : (N : ℤ) ≤ Y := by nlinarith
    have h_le_6392 : (q : ℤ) ≤ N := by exact_mod_cast h_loc_10654
    have h_ne_zero_449 : (0 : ℤ) < q := by exact_mod_cast tan_101
    have h_loc_7281 : 2 * (N : ℤ) ≤ Y := by nlinarith
    have h_loc_2516 : (2 * g + 1 : ℤ) ≤ Y := by simp only [hY, hC]; push_cast; nlinarith
    have hcard : (Fintype.card (power_series_order_ideal g) : ℤ) ≤ Y := by
      simp only [power_series_order_ideal, Fintype.card_sum, Fintype.card_fin]; simp only [hY, hC]; push_cast; nlinarith
    have blo_104 : integer_matrix_bound_1 (Y ^ 0) (J (Fin g) ℤ) := by rw [pow_zero]; exact integer_matrix_bound_symplectic
    have h_loc_13414 : integer_matrix_bound_1 (Y ^ 1) V₀ := fun i j => by rw [pow_one]; exact (h_ne_zero_1096 i j).trans h_loc_9699
    have h_loc_11650 : integer_matrix_bound_1 (Y ^ 1) S₀ := fun i j => by rw [pow_one]; exact (h_loc_5334 i j).trans h_loc_9699
    have h_loc_1783 : (q : ℚ) ≠ 0 := by exact_mod_cast tan_101.ne'
    set b : is_projective_tensor_power g r ℚ := is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3.projective_realization_bound q V₀ with hb
    set c : IteratedIdealBounds r ℚ := is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3.projective_realization_bound q S₀ with hc
    have h_le_2148 : V₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • b := by
      rw [hb, is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3.projective_realization_bound, smul_smul, mul_inv_cancel₀ h_loc_1783, one_smul]
    have hSc : S₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • c := by
      rw [hc, is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3.projective_realization_bound, smul_smul, mul_inv_cancel₀ h_loc_1783, one_smul]
    obtain ⟨-, height_bound_prod, hconj⟩ := h_arg_375 1 (one_mem _) b c
    have h_loc_5862 : rel_index_bound_and_finite_cover 1 b c * rel_index_bound_and_finite_cover 1 (-b) (-c) = 1 := by
      rw [height_bound_prod]; simp [bilinear_operation_bound, h_arg_7285]
    have h_loc_20844 : rel_index_bound_and_finite_cover 1 (-b) (-c) * rel_index_bound_and_finite_cover 1 b c = 1 := by
      obtain ⟨-, h_loc_17436, -⟩ := h_arg_375 1 (one_mem _) (-b) (-c)
      rw [h_loc_17436]; simp [bilinear_operation_bound, h_arg_7285]
    have hinv : (rel_index_bound_and_finite_cover 1 b c)⁻¹ = rel_index_bound_and_finite_cover 1 (-b) (-c) := Matrix.inv_eq_right_inv h_loc_5862
    have hφ : ∀ (t : ℚ) (a : upper_half_plane_relation g ℚ) (v : is_projective_tensor_power g r ℚ) (S : IteratedIdealBounds r ℚ), PlaceSpecialization a → rel_index_bound_and_finite_cover 1 b c * bounded_aeval_of_common_denominator t a v S * (rel_index_bound_and_finite_cover 1 b c)⁻¹ =
        bounded_aeval_of_common_denominator t a (v - a * b + t • b) (S + bilinear_operation_bound b v - (2 : ℚ)⁻¹ • bilinear_operation_bound b (a * b) + (2 * t) • c) := by
      intro t a v S ha
      rw [hconj t a v S ha, Matrix.mul_assoc, hinv, h_loc_5862, Matrix.mul_one]
      simp
    have h_loc_22301 := (uniform_intermediate_valuation_condition_1 true 𝔥 pair_indexed_matrix L h_loc_1905).1
    have h_loc_19619 : ∀ (t : ℚ) (a : upper_half_plane_relation g ℚ) (v : is_projective_tensor_power g r ℚ) (S : IteratedIdealBounds r ℚ), a ∈ 𝔥 → v ∈ pair_indexed_matrix → S ∈ L →
        rel_index_bound_and_finite_cover 1 b c * bounded_aeval_of_common_denominator t a v S * (rel_index_bound_and_finite_cover 1 b c)⁻¹ ∈ 𝔮.toSubmodule := by
      intro t a v S ha wed_100 hS
      exact (h_mem_803 _).1 ((h_loc_22301 _).2 ⟨t, by simp, a, ha, v, wed_100, S, hS, rfl⟩)
    have noe_100 : ∀ {k : ℕ} (M : upper_half_plane_relation (g + r) ℤ), k ≤ 8 → integer_matrix_bound_1 (Y ^ k) M →
        ∀ i j, |M i j| ≤ (((N + 2) ^ ((C + 1) * 8) : ℕ) : ℤ) :=
      fun M hk h i j => (h i j).trans (power_le_dimension_bound g r N hk)
    have h_loc_168 : ∀ P Q : upper_half_plane_relation (g + r) ℚ, rel_index_bound_and_finite_cover 1 b c * (P + Q) * (rel_index_bound_and_finite_cover 1 b c)⁻¹ =
        rel_index_bound_and_finite_cover 1 b c * P * (rel_index_bound_and_finite_cover 1 b c)⁻¹ + rel_index_bound_and_finite_cover 1 b c * Q * (rel_index_bound_and_finite_cover 1 b c)⁻¹ := by
      intro P Q; simp [Matrix.mul_add, Matrix.add_mul]
    have conj_smul : ∀ (t : ℚ) (P : upper_half_plane_relation (g + r) ℚ), rel_index_bound_and_finite_cover 1 b c * (t • P) * (rel_index_bound_and_finite_cover 1 b c)⁻¹ =
        t • (rel_index_bound_and_finite_cover 1 b c * P * (rel_index_bound_and_finite_cover 1 b c)⁻¹) := by
      intro t P; simp [Matrix.mul_smul, Matrix.smul_mul]
    have conj_zero : rel_index_bound_and_finite_cover 1 b c * (0 : upper_half_plane_relation (g + r) ℚ) * (rel_index_bound_and_finite_cover 1 b c)⁻¹ = 0 := by simp
    intro A hA
    have h_loc_12507 : rel_index_bound_and_finite_cover 1 b c * (rel_index_bound_and_finite_cover 1 (-b) (-c) * A * rel_index_bound_and_finite_cover 1 b c) * (rel_index_bound_and_finite_cover 1 b c)⁻¹ = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_loc_5862, Matrix.one_mul, Matrix.mul_assoc, h_loc_5862, Matrix.mul_one]
    have h_le_8709 : rel_index_bound_and_finite_cover 1 (-b) (-c) * A * rel_index_bound_and_finite_cover 1 b c ∈ mk true 𝔥 pair_indexed_matrix L := (h_mem_803 _).2 (by rw [h_loc_12507]; exact hA)
    obtain ⟨t, -, a, ha, v, wed_100, S, hS, hXe⟩ := (h_loc_22301 _).1 h_le_8709
    have h_mem_1416 : bounded_aeval_of_common_denominator t a v S = t • bounded_aeval_of_common_denominator 1 0 0 0 + bounded_aeval_of_common_denominator 0 a 0 0 + bounded_aeval_of_common_denominator 0 0 v 0 + bounded_aeval_of_common_denominator 0 0 0 S := by
      rw [smul_bounded_aeval, block_matrix_add, block_matrix_add, block_matrix_add]; simp
    rw [← h_loc_12507, hXe, h_mem_1416, h_loc_168, h_loc_168, h_loc_168, conj_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_) ?_) ?_
    ·
      refine mem_span_of_bounded_multiple (q : ℚ) h_loc_1783 (h_loc_19619 1 0 0 0 𝔥.zero_mem pair_indexed_matrix.zero_mem L.zero_mem) (integral_period_block_matrix q 0 V₀ ((2 : ℤ) • S₀)) ?_ ?_
      · have h_le_950 : integer_matrix_bound_1 (Y ^ 2) ((2 : ℤ) • S₀) := integer_matrix_bound_smul h_mem_1528 2 (by rw [pow_one]; norm_num; linarith) h_loc_11650
        refine noe_100 _ (show 3 ≤ 8 by norm_num) (integer_block_matrix_bound h_mem_1528 h_loc_2516 ?_ (integer_matrix_bound_zero (pow_nonneg h_mem_1528 2)) (integer_matrix_bound_pow_mono h_le_6454 h_loc_13414 (by norm_num)) h_le_950)
        rw [abs_of_pos h_ne_zero_449]; nlinarith
      · rw [map_block_expression_rat, hφ 1 0 0 0 place_specialization_zero_1, smul_bounded_aeval, h_le_2148, map_int_smul_rat, hSc]
        congr 1 <;> simp [bilinear_operation_bound] <;> module
    ·
      refine linear_map_span_bound _ (fun a => rel_index_bound_and_finite_cover 1 b c * bounded_aeval_of_common_denominator 0 a 0 0 * (rel_index_bound_and_finite_cover 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ a (h_mem_1809 ha)
      · beta_reduce; rw [block_matrix_identity_1]; exact conj_zero
      · intro x y; beta_reduce; rw [← h_loc_168, block_matrix_add]; simp
      · intro s x; beta_reduce; rw [← conj_smul, smul_bounded_aeval]; simp
      rintro a₀ ⟨ha₀, A₀, hA₀, rfl⟩
      have h_loc_21507 : integer_matrix_bound_1 (Y ^ 1) A₀ := fun i j => by rw [pow_one]; exact (hA₀ i j).trans h_loc_9699
      refine mem_span_of_bounded_multiple (2 * (q : ℚ) ^ 2) (by positivity) (h_loc_19619 0 _ 0 0 ha₀ pair_indexed_matrix.zero_mem L.zero_mem)
        (integral_period_block_matrix 0 ((2 * (q : ℤ) ^ 2) • A₀) (-((2 * (q : ℤ)) • (A₀ * V₀))) (-integral_tensor_pairing V₀ (A₀ * V₀))) ?_ ?_
      · have h_loc_752 : integer_matrix_bound_1 (Y ^ 3) (A₀ * V₀) := integer_matrix_bound_mul_1 h_mem_1528 hcard h_loc_21507 h_loc_13414
        have h_loc_21736 : integer_matrix_bound_1 (Y ^ 7) ((2 * (q : ℤ) ^ 2) • A₀) := integer_matrix_bound_pow_mono h_le_6454 (integer_matrix_bound_smul h_mem_1528 _ (by
          rw [abs_of_pos (by positivity)]; nlinarith) h_loc_21507 : integer_matrix_bound_1 (Y ^ (2 + 1)) _) (by norm_num)
        have h2' : integer_matrix_bound_1 (Y ^ 7) (-((2 * (q : ℤ)) • (A₀ * V₀))) := integer_matrix_bound_neg (integer_matrix_bound_pow_mono h_le_6454 (integer_matrix_bound_smul h_mem_1528 _ (by
          rw [pow_one, abs_of_pos (by positivity)]; nlinarith) h_loc_752 : integer_matrix_bound_1 (Y ^ (1 + 3)) _) (by norm_num))
        have h_loc_24959 : integer_matrix_bound_1 (Y ^ 6) ((A₀ * V₀)ᵀ * J (Fin g) ℤ * V₀) :=
          integer_matrix_bound_mul_1 h_mem_1528 hcard (integer_matrix_bound_mul_1 h_mem_1528 hcard (integer_matrix_bound_transpose h_loc_752) blo_104) h_loc_13414
        have h_loc_3832 : integer_matrix_bound_1 (Y ^ 6) (V₀ᵀ * J (Fin g) ℤ * (A₀ * V₀)) :=
          integer_matrix_bound_mul_1 h_mem_1528 hcard (integer_matrix_bound_mul_1 h_mem_1528 hcard (integer_matrix_bound_transpose h_loc_13414) blo_104) h_loc_752
        have h_loc_24669 : integer_matrix_bound_1 (Y ^ 7) (-integral_tensor_pairing V₀ (A₀ * V₀)) := integer_matrix_bound_neg (integer_matrix_bound_sub h_le_5311 h_loc_24959 h_loc_3832)
        exact noe_100 _ (show 8 ≤ 8 by norm_num) (integer_block_matrix_bound h_mem_1528 h_loc_2516 (by simp; positivity) h_loc_21736 h2' h_loc_24669)
      · rw [map_block_expression_rat, hφ 0 _ 0 0 (h_loc_1905.1 _ ha₀), smul_bounded_aeval, map_int_smul_rat, cast_matrix_neg_1, map_int_smul_rat, cast_matrix_mul, cast_matrix_neg_1,
          cast_bilinear_operation, cast_matrix_mul, h_le_2148]
        congr 1
        · simp
        · push_cast; rfl
        · erw [Matrix.mul_smul]; push_cast; module
        · erw [Matrix.mul_smul]; rw [bilinear_operation_smul_smul, pairing_eq_zero_of_orthogonal]; push_cast; module
    ·
      refine linear_map_span_bound _ (fun v => rel_index_bound_and_finite_cover 1 b c * bounded_aeval_of_common_denominator 0 0 v 0 * (rel_index_bound_and_finite_cover 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ v (weight_le wed_100)
      · beta_reduce; rw [block_matrix_identity_1]; exact conj_zero
      · intro x y; beta_reduce; rw [← h_loc_168, block_matrix_add]; simp
      · intro s x; beta_reduce; rw [← conj_smul, smul_bounded_aeval]; simp
      rintro v₁ ⟨hv₁, V₁, hV₁, rfl⟩
      have h_loc_9899 : integer_matrix_bound_1 (Y ^ 1) V₁ := fun i j => by rw [pow_one]; exact (hV₁ i j).trans h_loc_9699
      refine mem_span_of_bounded_multiple (q : ℚ) h_loc_1783 (h_loc_19619 0 0 _ 0 𝔥.zero_mem hv₁ L.zero_mem) (integral_period_block_matrix 0 0 ((q : ℤ) • V₁) (integral_tensor_pairing V₀ V₁)) ?_ ?_
      · have h_loc_21736 : integer_matrix_bound_1 (Y ^ 5) ((q : ℤ) • V₁) := integer_matrix_bound_pow_mono h_le_6454 (integer_matrix_bound_smul h_mem_1528 _ (by
          rw [pow_one, abs_of_pos h_ne_zero_449]; linarith) h_loc_9899 : integer_matrix_bound_1 (Y ^ (1 + 1)) _) (by norm_num)
        have h_loc_24959 : integer_matrix_bound_1 (Y ^ 4) (V₁ᵀ * J (Fin g) ℤ * V₀) := integer_matrix_bound_mul_1 h_mem_1528 hcard (integer_matrix_bound_mul_1 h_mem_1528 hcard (integer_matrix_bound_transpose h_loc_9899) blo_104) h_loc_13414
        have h_loc_3832 : integer_matrix_bound_1 (Y ^ 4) (V₀ᵀ * J (Fin g) ℤ * V₁) := integer_matrix_bound_mul_1 h_mem_1528 hcard (integer_matrix_bound_mul_1 h_mem_1528 hcard (integer_matrix_bound_transpose h_loc_13414) blo_104) h_loc_9899
        exact noe_100 _ (show 6 ≤ 8 by norm_num) (integer_block_matrix_bound h_mem_1528 h_loc_2516 (by simp; positivity) (integer_matrix_bound_zero (pow_nonneg h_mem_1528 5)) h_loc_21736
          (integer_matrix_bound_sub h_le_5311 h_loc_24959 h_loc_3832))
      · rw [map_block_expression_rat, hφ 0 0 _ 0 place_specialization_zero_1, smul_bounded_aeval, map_int_smul_rat, cast_bilinear_operation, h_le_2148]
        congr 1
        · simp
        · simp
        · simp
        · rw [← one_smul ℚ (V₁.map (Int.cast : ℤ → ℚ)), bilinear_operation_smul_smul]; simp [bilinear_operation_bound]
    ·
      refine linear_map_span_bound _ (fun S => rel_index_bound_and_finite_cover 1 b c * bounded_aeval_of_common_denominator 0 0 0 S * (rel_index_bound_and_finite_cover 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ S (hL hS)
      · beta_reduce; rw [block_matrix_identity_1]; exact conj_zero
      · intro x y; beta_reduce; rw [← h_loc_168, block_matrix_add]; simp
      · intro s x; beta_reduce; rw [← conj_smul, smul_bounded_aeval]; simp
      rintro S₁ ⟨hS₁, S₂, hS₂, rfl⟩
      have h_loc_22386 : integer_matrix_bound_1 (Y ^ 1) S₂ := fun i j => by rw [pow_one]; exact (hS₂ i j).trans h_loc_9699
      refine mem_span_of_bounded_multiple 1 one_ne_zero (h_loc_19619 0 0 0 _ 𝔥.zero_mem pair_indexed_matrix.zero_mem hS₁) (integral_period_block_matrix 0 0 0 S₂) ?_ ?_
      · exact noe_100 _ (show 2 ≤ 8 by norm_num) (integer_block_matrix_bound h_mem_1528 h_loc_2516 (by rw [abs_zero]; exact pow_nonneg h_mem_1528 _) (integer_matrix_bound_zero (pow_nonneg h_mem_1528 1))
          (integer_matrix_bound_zero (pow_nonneg h_mem_1528 1)) h_loc_22386)
      · rw [map_block_expression_rat, hφ 0 0 0 _ place_specialization_zero_1, one_smul]; simp [bilinear_operation_bound]
  ·
    intro N γ 𝔮 h_arg_4013 hγ h_loc_4694 h_mem_803 hS'
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have lie_103 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have finite_group_eq : (2 : ℤ) ≤ C := by simp [hC]; omega
    have h_mem_1528 : 0 ≤ Y := by positivity
    have h_loc_9699 : (N : ℤ) ≤ Y := by nlinarith
    have hcard : (Fintype.card (power_series_order_ideal (g + r)) : ℤ) ≤ Y := by
      simp only [power_series_order_ideal, Fintype.card_sum, Fintype.card_fin]; push_cast; simp only [hC] at hY ⊢; push_cast at hY ⊢; nlinarith
    have h_loc_19645 : integer_matrix_bound_1 (Y ^ 1) γ.1 := fun i j => by
      have := hγ i j; rw [Int.norm_eq_abs] at this
      have : |γ.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans h_loc_9699
    have h_loc_20543 : integer_matrix_bound_1 (Y ^ 1) γ⁻¹.1 := fun i j => by
      have := h_loc_4694 i j; rw [Int.norm_eq_abs] at this
      have : |γ⁻¹.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans h_loc_9699
    have int_109 : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have h_loc_7205 : exists_derivation_over_algebraic_extension γ⁻¹.1 * exists_derivation_over_algebraic_extension γ.1 = 1 := by
      rw [show exists_derivation_over_algebraic_extension γ⁻¹.1 * exists_derivation_over_algebraic_extension γ.1 = (γ⁻¹.1 * γ.1).map (Int.cast : ℤ → ℚ) from (cast_matrix_mul _ _).symm, int_109]
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hZ' : γ.1 * γ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have h_loc_3294 : exists_derivation_over_algebraic_extension γ.1 * exists_derivation_over_algebraic_extension γ⁻¹.1 = 1 := by
      rw [show exists_derivation_over_algebraic_extension γ.1 * exists_derivation_over_algebraic_extension γ⁻¹.1 = (γ.1 * γ⁻¹.1).map (Int.cast : ℤ → ℚ) from (cast_matrix_mul _ _).symm, hZ']
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hinv : (exists_derivation_over_algebraic_extension γ.1)⁻¹ = exists_derivation_over_algebraic_extension γ⁻¹.1 := Matrix.inv_eq_left_inv h_loc_7205
    intro A hA
    have hA' : exists_derivation_over_algebraic_extension γ.1 * A * (exists_derivation_over_algebraic_extension γ.1)⁻¹ ∈ h_arg_4013.toSubmodule := (h_mem_803 A).1 hA
    have hlo_120 : exists_derivation_over_algebraic_extension γ⁻¹.1 * (exists_derivation_over_algebraic_extension γ.1 * A * (exists_derivation_over_algebraic_extension γ.1)⁻¹) * exists_derivation_over_algebraic_extension γ.1 = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_loc_7205, Matrix.one_mul, Matrix.mul_assoc, h_loc_7205, Matrix.mul_one]
    rw [← hlo_120]
    refine linear_map_span_bound _ (fun X => exists_derivation_over_algebraic_extension γ⁻¹.1 * X * exists_derivation_over_algebraic_extension γ.1) _
      (by simp) (fun x y => by simp [Matrix.mul_add, Matrix.add_mul])
      (fun t x => by simp [Matrix.mul_smul, Matrix.smul_mul]) ?_ _ (hS' hA')
    · rintro X ⟨hX, B, hB, rfl⟩
      have scale_eq : integer_matrix_bound_1 (Y ^ 1) B := fun i j => by rw [pow_one]; exact (hB i j).trans h_loc_9699
      refine mem_span_of_bounded_multiple 1 one_ne_zero ?_ (γ⁻¹.1 * B * γ.1) ?_ ?_
      · show _ ∈ 𝔮
        refine (h_mem_803 _).2 ?_
        rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_loc_3294, Matrix.one_mul, Matrix.mul_assoc, h_loc_3294, Matrix.mul_one]
        exact hX
      · intro i j
        have hb := integer_matrix_bound_mul_1 h_mem_1528 hcard (integer_matrix_bound_mul_1 h_mem_1528 hcard h_loc_20543 scale_eq) h_loc_19645 i j
        exact hb.trans (power_le_dimension_bound g r N (by norm_num))
      · rw [one_smul, cast_matrix_mul, cast_matrix_mul]; rfl
end is_admissible_matrix.compatible_transform_monoid
end
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix SiegelGeometry
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data)
open is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3 (exists_ball_eventually_regular matrix_derivative_condition_1 valuation_extension_hypothesis_5)
open is_admissible_matrix.galois_equivariant_correspondence_growth.G (arithmetic_analytic_parametrization_base_change map_mem_matrix_span map_scalar_extension_mem mem_of_matrix_base_change_mem matrix_condition_base_change_mul matrix_base_change_injective base_change_symplectic_form)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem uniform_transform_of_matrix_bound (l1 : coefficientNorm_1) (e1 : MatrixSubmoduleGeometry.exists_bounded_rational_period_projection) : uniform_transform_bound_3.bounded_commuting_projection := by
  intro g r R₀ hF₀
  obtain ⟨c, k₁, e1⟩ := e1 (power_series_order_ideal g × Fin r) R₀ hF₀.exi_138 (by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  refine ⟨2 * c, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 1) k₁)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 1) hF₀.exi_138 ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun 𝔥 B τ X hX h_mem_1809 hb hB => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := (l1 g).1 τ h_mem_1809.1
  have block_sum_equiv : ∀ (R : Type) [CommRing R], J (Fin g) R ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * J (Fin g) R ⊗ₖ 1 = -1 :=
    fun R _ => by rw [kronecker_one_mul_1, J_squared, neg_kronecker_one, one_kronecker_one]
  have AffineLieEmbedding : (J (Fin g) ℤ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℤ)).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ ⊗ₖ 1 :=
    (cast_integer_kernel_generators (Int.castRingHom ℝ) _).trans (congrArg (· ⊗ₖ 1) (map_J _ (Int.castRingHom ℝ)))
  have characteristic_locus_compatibility : ∀ (A : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℝ) x y,
      MatrixSubmoduleGeometry.exists_integral_adjoint_separator (J (Fin g) ℤ ⊗ₖ 1) (A *ᵥ x) y = x ⬝ᵥ (Aᵀ * J (Fin g) ℝ ⊗ₖ 1) *ᵥ y := fun A x y => by
    rw [MatrixSubmoduleGeometry.exists_integral_adjoint_separator, AffineLieEmbedding, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have bracket_quadratic_form_le : (complex_of_rooted_direction_system τ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = finite_type_of_open_fiber_point τ ⊗ₖ 1 := by
    rw [transpose_kronecker_one, kronecker_one_mul_1, eq_neg_of_add_eq_zero_left a2]; rfl
  have definable_formula_exists_arrays := a3.kronecker (PosDef.one (n := Fin r) (R := ℝ))
  have keep : ∀ Y ∈ derivation_residue_set 𝔥, ∀ y ∈ extend_matrix_subspace ℝ B, Y * y ∈ extend_matrix_subspace ℝ B := fun Y hY y hy =>
    SiegelGeometry.CompatibleRealComplexCoordinates.span_scalar_tower (⟨⟨(· * y), fun _ _ => Matrix.add_mul _ _ _⟩, fun _ _ => Matrix.smul_mul _ _ _⟩ : upper_half_plane_relation g ℝ →ₗ[ℝ] _) hY (by
      rintro _ ⟨A, hA, rfl⟩
      exact map_scalar_extension_mem ⟨⟨(arithmetic_analytic_parametrization_base_change ℝ A * ·), fun _ _ => Matrix.mul_add _ _ _⟩, fun _ _ => Matrix.mul_smul _ _ _⟩ _
        (fun b hb => (matrix_condition_base_change_mul (K := ℝ) A b).subst (motive := (· ∈ extend_matrix_subspace ℝ B)) (map_mem_matrix_span (hB A hA b hb))) y hy)
  have h_loc_24923 : ∀ Y ∈ derivation_residue_set 𝔥, ∀ x ∈ (extend_matrix_subspace ℝ B).comap (tensor_coordinate_equiv g r ℝ).toLinearMap,
      (Y ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ x ∈ (extend_matrix_subspace ℝ B).comap (tensor_coordinate_equiv g r ℝ).toLinearMap := fun Y hY x hx => by
    show tensor_coordinate_equiv g r ℝ _ ∈ extend_matrix_subspace ℝ B
    rw [tensor_coordinate_mul_vec]; exact keep Y hY _ hx
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, -, closed_pair_orbit_bound⟩ := e1 (J (Fin g) ℤ ⊗ₖ 1) (complex_of_rooted_direction_system τ ⊗ₖ 1) ((extend_matrix_subspace ℝ B).comap (tensor_coordinate_equiv g r ℝ).toLinearMap) X
    ⟨by rw [transpose_kronecker_one, J_transpose, neg_kronecker_one], isUnit_det_of_left_inverse (B := -(J (Fin g) ℤ ⊗ₖ 1)) (by rw [neg_mul, block_sum_equiv, neg_neg]),
      by rw [kronecker_one_mul_1, a1, neg_kronecker_one, one_kronecker_one], fun x y => by
        rw [characteristic_locus_compatibility, characteristic_locus_compatibility, bracket_quadratic_form_le, dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.1 definable_formula_exists_arrays.1).eq, dotProduct_comm],
      fun x hx => by rw [MatrixSubmoduleGeometry.exists_bounded_radical_certificate, characteristic_locus_compatibility, bracket_quadratic_form_le]; simpa using definable_formula_exists_arrays.dotProduct_mulVec_pos hx⟩
    ⟨block_sum_equiv ℤ, by rintro ⟨p | p, j⟩ ⟨q | q, k⟩ <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp⟩
    (fun a b => by
      simp only [kroneckerMap_apply, Matrix.one_apply]
      split_ifs
      · rw [mul_one]; exact hb _ _
      · rw [mul_zero, abs_zero]; linarith)
    (fun x hx => map_scalar_extension_mem (tensor_coordinate_equiv g r ℝ).symm.toLinearMap _ (fun b hb => by
      obtain ⟨F, hF, z, hz⟩ := scaled_corrections_mem_valuation_subring.exists_common_matrix_denominator fun p : power_series_order_ideal g × Fin r => b p.1 p.2
      have e : MatrixSubmoduleGeometry.mixed_monomial_coordinate z = (F : ℝ) • (tensor_coordinate_equiv g r ℝ).symm (arithmetic_analytic_parametrization_base_change ℝ b) := funext fun p => by
        show (z p : ℝ) = F * (b p.1 p.2 : ℝ)
        exact_mod_cast (hz p).symm
      refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hF.ne' : (F : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨?_, z, e.symm⟩)
      exact Submodule.smul_mem _ _ (map_mem_matrix_span (K := ℝ) hb)) _ hx) (h_loc_24923 _ h_mem_1809.2.2)
  have cast : ∀ x : is_admissible_matrix.is_projective_tensor_power g r ℚ, arithmetic_analytic_parametrization_base_change ℝ (exists_ball_eventually_regular (fun j k => of fun p q => P (p, j) (q, k)) x) =
      tensor_coordinate_equiv g r ℝ (MatrixSubmoduleGeometry.exists_positive_trace_ratio P *ᵥ (tensor_coordinate_equiv g r ℝ).symm (arithmetic_analytic_parametrization_base_change ℝ x)) := fun x => by
    rw [show x = tensor_coordinate_equiv g r ℚ ((tensor_coordinate_equiv g r ℚ).symm x) from rfl, tensor_coordinate_mul_vec_1]
    ext p j
    exact RingHom.map_mulVec (Rat.castHom ℝ) P _ (p, j)
  refine ⟨fun j k => of fun p q => P (p, j) (q, k), fun x => mem_of_matrix_base_change_mem (K := ℝ) (by rw [cast]; exact p1 _),
    fun x hx => matrix_base_change_injective (K := ℝ) ?_, fun j k => ⟨fun p q => ?_, fun A hA => ?_⟩⟩
  · rw [cast, p2 _ (map_mem_matrix_span (K := ℝ) hx)]; rfl
  · rw [← Rat.norm_cast_real, pow_mul]
    exact (closed_pair_orbit_bound _ _).trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c)
  have s1 : (MatrixSubmoduleGeometry.exists_positive_trace_ratio P)ᵀ * J (Fin g) ℝ ⊗ₖ 1 = J (Fin g) ℝ ⊗ₖ 1 * MatrixSubmoduleGeometry.exists_positive_trace_ratio P := ext_iff_mulVec.2 fun y =>
    dotProduct_eq _ _ fun x => by
      rw [dotProduct_comm, ← characteristic_locus_compatibility, projection_eq_of_bracket_eq_zero, MatrixSubmoduleGeometry.exists_integral_adjoint_separator, AffineLieEmbedding, mulVec_mulVec, dotProduct_comm]
  have s2 : (arithmetic_analytic_parametrization_base_change ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = -(J (Fin g) ℝ ⊗ₖ 1 * arithmetic_analytic_parametrization_base_change ℝ A ⊗ₖ 1) := by
    have := congrArg (arithmetic_analytic_parametrization_base_change ℝ) (eq_neg_of_add_eq_zero_left (h_mem_1809.2.1 A hA))
    rw [← neg_mul, matrix_condition_base_change_mul, matrix_condition_base_change_mul, ← J_transpose, arithmetic_analytic_parametrization_base_change, arithmetic_analytic_parametrization_base_change, arithmetic_analytic_parametrization_base_change, transpose_map, transpose_map] at this
    rw [transpose_kronecker_one, kronecker_one_mul_1, kronecker_one_mul_1, ← neg_kronecker_one, ← neg_mul, ← J_transpose, ← base_change_symplectic_form (K := ℝ)]
    exact congrArg (· ⊗ₖ 1) this
  have mul_vec_eq_zero_of_det_ne_zero : MatrixSubmoduleGeometry.exists_positive_trace_ratio P * (arithmetic_analytic_parametrization_base_change ℝ A ⊗ₖ 1 * MatrixSubmoduleGeometry.exists_positive_trace_ratio P) = arithmetic_analytic_parametrization_base_change ℝ A ⊗ₖ 1 * MatrixSubmoduleGeometry.exists_positive_trace_ratio P := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact p2 _ (h_loc_24923 _ (Submodule.subset_span ⟨A, hA, rfl⟩) _ (p1 x))
  have determinant_product_equations_of_pos := congrArg transpose mul_vec_eq_zero_of_det_ne_zero
  have det_102 := block_sum_equiv ℝ
  simp only [transpose_mul] at determinant_product_equations_of_pos
  have dominates_ackermann_of_graded_generators : arithmetic_analytic_parametrization_base_change ℝ A ⊗ₖ 1 * MatrixSubmoduleGeometry.exists_positive_trace_ratio P = MatrixSubmoduleGeometry.exists_positive_trace_ratio P * arithmetic_analytic_parametrization_base_change ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
    generalize arithmetic_analytic_parametrization_base_change ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = a at *
    generalize J (Fin g) ℝ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = E at *
    generalize MatrixSubmoduleGeometry.exists_positive_trace_ratio P = p at *
    have t1 : E * (p * (a * p)) = E * (p * a) := by
      linear_combination (norm := noncomm_ring) -(determinant_product_equations_of_pos * E) + pᵀ * aᵀ * s1 + pᵀ * s2 * p - s1 * (a * p) - pᵀ * s2 + s1 * a
    rw [mul_vec_eq_zero_of_det_ne_zero] at t1
    linear_combination (norm := noncomm_ring) -(E * t1) + det_102 * (a * p) - det_102 * (p * a)
  refine matrix_base_change_injective (K := ℝ) ?_
  rw [matrix_condition_base_change_mul, matrix_condition_base_change_mul]
  ext p q
  simpa [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := power_series_order_ideal g), Matrix.one_apply, MatrixSubmoduleGeometry.exists_positive_trace_ratio, -Fintype.sum_sum_type] using
    congrFun (congrFun dominates_ackermann_of_graded_generators (p, j)) (q, k)
end is_admissible_matrix.galois_equivariant_correspondence_growth
end
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open SiegelGeometry SiegelGeometry.weighted_degree_sequence_condition
theorem prime_bound_of_gram_independence (pos : signed_level_modular_matrix_condition) (gram : polynomial_model_condition) : exceptional_modulus_for_linear_form_congruences := by
  classical
  intro p _ R₀ hR₀ hd₀
  obtain ⟨c₀, k₁, hc₀⟩ := gram p R₀ hR₀ hd₀
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 1) k₁)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 hd₀)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 1) hR₀ ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun G _ y A K B hA hy hB hb => ?_⟩
  obtain ⟨w, hw, hs⟩ := pos G p _ A K hA hy
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => y (w j)) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    exact hb _ _ (hw j) a)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (nested_power_bound K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  refine or_iff_not_imp_left.2 fun hφ => ?_
  have ex : ∃ j : ℕ, ¬ ∀ γ, (l : ℤ) ^ (j + 1) ∣ φ (y γ) := by
    obtain ⟨γ, hγ⟩ := not_forall.1 hφ
    refine ⟨(φ (y γ)).natAbs, fun h => hγ (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h γ) ?_)⟩
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.lt_succ_self _).trans (Nat.lt_pow_self hl.one_lt)
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ : ∃ j : ℕ, (¬ ∀ γ, (l : ℤ) ^ (j + 1) ∣ φ (y γ)) ∧ ∀ γ, (l : ℤ) ^ j ∣ φ (y γ) := by
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    rcases h : Nat.find ex with _ | j
    · simp
    · exact not_not.1 (Nat.find_min ex (m := j) (by omega))
  refine ⟨j, w, fun γ => le_trans ?_ (Nat.le_add_left _ _)⟩
  by_contra hγ
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  have eventually_distance_bound_of_rationality : ∀ (k : ℕ) (x : ℤ), (l : ℤ) ^ k ∣ Δ s * x → (l : ℤ) ^ k ∣ x := fun k x =>
    (Nat.prime_iff_prime_int.1 hl).pow_dvd_of_dvd_mul_left k fun h => hN ((Int.natCast_dvd_natCast.1 h).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)))
  have sp : ∀ ε, cartier_operator_of_perfect_field (y ε) ∈ Submodule.span ℚ (cartier_operator_of_perfect_field '' ((fun j => y (w j)) '' s)) := fun ε => by
    rw [Set.image_image]; exact hs s hcard.ge _
  obtain ⟨M, hM⟩ := hy γ
  let ψ : (p → ℤ) →+ ℤ := φ.comp (AddMonoidHom.id _ + 4 • M)
  have hψ : ∀ ε, ψ (y ε) = φ (y (γ * ε)) := fun ε => by
    rw [hM]
    rfl
  refine derivation_coordinate_eq_sum fun δ => eventually_distance_bound_of_rationality _ _ ?_
  have h4 := dvd_of_mem_integer_span ψ (m := (l : ℤ) ^ (j + 1)) ?_ (hΔ s _ (sp (γ⁻¹ * δ)))
  · rwa [map_zsmul, hψ, mul_inv_cancel_left, smul_eq_mul] at h4
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨γ', t, a1, a2⟩ := Set.mem_toFinset.1 (hsub hi)
  choose z hz using a1
  have e1 : y (γ * w i) = t • y γ' + (l : ℤ) • z := funext fun a => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hz a]
  have e2 : cartier_operator_of_perfect_field z = (l : ℚ)⁻¹ • (cartier_operator_of_perfect_field (y (γ * w i)) - (t : ℚ) • cartier_operator_of_perfect_field (y γ')) := funext fun a => by
    have : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
    simp only [cartier_operator_of_perfect_field, e1, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have a3 := dvd_of_mem_integer_span φ (m := (l : ℤ) ^ j) (by rintro _ ⟨i, -, rfl⟩; exact deriv_eq_sub_base_value _)
    (hΔ s z (e2 ▸ Submodule.smul_mem _ _ (sub_mem (sp _) (Submodule.smul_mem _ _ (sp _)))))
  rw [map_zsmul, smul_eq_mul] at a3
  rw [hψ, e1, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, pow_succ']
  exact dvd_add (pow_succ' (l : ℤ) j ▸ a2.mul_left t) (mul_dvd_mul_left _ (eventually_distance_bound_of_rationality _ _ a3))
end is_admissible_matrix.galois_equivariant_correspondence_growth
end
