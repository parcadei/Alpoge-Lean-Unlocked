import P.CoordinateDerivationData_M72587
import P.IntegerInvariantNonneg_M28699
import P.InfinitePlaceApplyLeHouse_M98542

open scoped BigOperators
noncomputable section
namespace w_arith.Flat
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module

namespace mv_polynomial_relation_condition_3

variable {F : Type} [Field F] [NumberField F]

theorem log_discriminant_nonneg : 0 ≤ log_discriminant F := by
  unfold log_discriminant
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem two_not_unit_integers : ¬ IsUnit ((2 : ℤ) : 𝓞 F) := by
  intro hu
  have h := hu.map (Algebra.norm ℤ (S := 𝓞 F))
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) 2, Algebra.norm_algebraMap] at h
  have hr : 0 < Module.finrank ℤ (𝓞 F) := Module.finrank_pos
  rw [isUnit_pow_iff hr.ne', Int.isUnit_iff] at h
  omega

theorem house_add_nat_mul_le (z w : 𝓞 F) (j : ℕ) :
    house (((z + (j : 𝓞 F) * w : 𝓞 F)) : F) ≤ house (z : F) + j * house (w : F) := by
  have e : (((z + (j : 𝓞 F) * w : 𝓞 F)) : F) = (z : F) + j • (w : F) := by
    push_cast
    rw [nsmul_eq_mul]
  rw [e]
  unfold house
  rw [map_add, map_nsmul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl norm_nsmul_le)

end mv_polynomial_relation_condition_3

open mv_polynomial_relation_condition_3 compatible_extension_domain_condition in
theorem polynomial_relation_bound_8 : mv_polynomial_relation_condition_3 := by
  intro h_loc_8418 h_arg_3723 h_loc_5159 h_loc_22129 F _ _ ι κ Φ Ψ _ n k c H x hn hk hΦ hx
  classical
  obtain ⟨hw, pairing_sub_left, hinf, hnorm⟩ := hx
  obtain ⟨-, hE, hwl⟩ := c.size
  obtain ⟨h_le_6942, h_le_7638, -, -, -⟩ := H.small
  obtain ⟨h_ne_zero_1092, -, -, hy'⟩ := H.flat
  have h_ne_zero_829 : H.Δ ≠ 0 := H.ne.1
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have has_matrix_derivative_at_ratio : (0 : ℝ) < finrank ℚ F := by linarith
  have h_le_6383 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg exists_normalized_moment_derivative
  have h_loc_13804 : 0 ≤ log_discriminant F := log_discriminant_nonneg
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
  have h_le_8678 : 40 * (1 + Real.log (finrank ℚ F)) ≤ number_field_bound_1 n F := by
    unfold number_field_bound_1
    have h1 : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by nlinarith
    have h2 : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + log_discriminant F := by linarith
    have h3 : (1 + Real.log (finrank ℚ F)) ^ 2 + log_discriminant F ≤
        (n : ℝ) ^ 3 * ((1 + Real.log (finrank ℚ F)) ^ 2 + log_discriminant F) := by
      have := mul_le_mul_of_nonneg_right hn3 (by positivity : (0 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + log_discriminant F)
      linarith
    linarith
  have hθ : 320 * (1 + Real.log (finrank ℚ F)) ≤ c.θ := by linarith
  have h_ne_zero_1249 : 0 ≤ c.θ := by linarith
  have h_le_6128 : 32 * (lie_hom_of_commutator H.Δ + Real.log (3 * degree_exponential_bound F)) ≤ c.θ := by linarith
  have hK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have polynomial_extension : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hK 4
    norm_num at this
    linarith
  have h_loc_19650 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_3049 : 81 * c.θ ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_right polynomial_extension h_ne_zero_1249
  have h_loc_5194 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h_le_4605 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have homogeneous_pred : ∀ f, c.lam f ≤ k ^ 2 := fun f => (c.lead f).1.2.2.2
  have h_le_7185 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_7678 : k ≤ k ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ 3 by norm_num)
    simpa using this
  have h_loc_1938 : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by have := homogeneous_pred f; omega
  have hz : ∀ m : Fin 2, lie_hom_of_commutator (c.z (x m)) ≤ c.θ := fun m => by
    have := (hwl (x m)).2.2.2
    rw [hw m] at this
    simpa using this
  obtain ⟨j, M, hj, first_period_eq, h_loc_19723, hM3, h_ne_41, hst⟩ := h_loc_22129 F (c.z (x 0)) (c.z (x 1)) H.Δ c.θ h_ne_zero_829 (hz 0) (hz 1)
    h_le_6128 (by linarith) hinf hnorm
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, a = c.z (x 0) + (j : 𝓞 F) * c.z (x 1) := ⟨_, rfl⟩
  rw [← ha] at h_ne_41 hst
  have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 := h_ne_41 (InfinitePlace.mk σ)
    have h2 : (InfinitePlace.mk σ) (((0 : 𝓞 F)) : F) = 0 := by simp
    rw [h0, h2, mul_zero] at h1
    linarith [Real.exp_pos (c.θ - 9)]
  have h_loc_4177 : ∀ v : InfinitePlace F, c.θ - 9 - Real.log (finrank ℚ F) ≤ Real.log (v (a : F)) := by
    intro v
    have hpos : 0 < v (a : F) := InfinitePlace.pos_iff.mpr (by exact_mod_cast ha0)
    have h1 := Real.log_le_log (Real.exp_pos _) (h_ne_41 v)
    rw [Real.log_exp, Real.log_mul has_matrix_derivative_at_ratio.ne' hpos.ne'] at h1
    linarith
  have h_le_5243 : c.θ - 9 - Real.log (finrank ℚ F) ≤ log_residue_norm a := by
    have hs := dedekind_integer_condition.finrank_mul_log_residue_norm a ha0
    have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * (c.θ - 9 - Real.log (finrank ℚ F)) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h_loc_4177 w) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, hm, ← hs] at hle
    exact le_of_mul_le_mul_left hle has_matrix_derivative_at_ratio
  have h_loc_2879 : house ((a : 𝓞 F) : F) ≤ (1 + 4 * finrank ℚ F) * Real.exp c.θ := by
    rw [ha]
    refine (house_add_nat_mul_le _ _ j).trans ?_
    have h0 := (house_le_exp_height (c.z (x 0))).trans (Real.exp_le_exp.mpr (hz 0))
    have h1 := (house_le_exp_height (c.z (x 1))).trans (Real.exp_le_exp.mpr (hz 1))
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
      mul_le_mul_of_nonneg_right hj' (Real.exp_pos c.θ).le]
  have h_le_725 : lie_hom_of_commutator a ≤ c.θ + (Real.log 5 + Real.log (finrank ℚ F)) := by
    have hB : (1 : ℝ) ≤ (1 + 4 * finrank ℚ F) * Real.exp c.θ :=
      one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp h_ne_zero_1249)
    refine (log_height_le_of_house_le hB h_loc_2879).trans ?_
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    have : Real.log (1 + 4 * finrank ℚ F) ≤ Real.log 5 + Real.log (finrank ℚ F) := by
      rw [← Real.log_mul (by norm_num) has_matrix_derivative_at_ratio.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    linarith
  have hu0 : ((2 : ℤ) : 𝓞 F) * H.Δ ≠ 0 := mul_ne_zero (by exact_mod_cast (two_ne_zero : (2 : ℤ) ≠ 0)) h_ne_zero_829
  obtain ⟨m, h_le_1699, h_loc_2926⟩ := h_loc_5159 F Φ H.y (((2 : ℤ) : 𝓞 F) * H.Δ) 1 (12 * k ^ 3 * c.θ) hu0 H.mean
  obtain ⟨β, hβ⟩ : ∃ β : 𝓞 F, β = ((1 : ℤ) : 𝓞 F) + m * (((2 : ℤ) : 𝓞 F) * H.Δ) := ⟨_, rfl⟩
  rw [← hβ] at h_le_1699 h_loc_2926
  have h_ne_zero_1056 : β ≠ 0 := by
    intro h0
    apply two_not_unit_integers (F := F)
    refine isUnit_iff_exists_inv.mpr ⟨-(m * H.Δ), ?_⟩
    rw [hβ] at h0
    push_cast at h0 ⊢
    linear_combination -h0
  have h_loc_14357 : lie_hom_of_commutator (((2 : ℤ) : 𝓞 F)) ≤ Real.log 2 := log_height_le_of_house_le (by norm_num) (by
    have e2 : ((((2 : ℤ) : 𝓞 F)) : F) = ((2 : ℤ) : F) := by norm_cast
    rw [e2, house_intCast]
    norm_num)
  have hcard : (Fintype.card Φ : ℝ) * (12 * k ^ 3 * c.θ) ≤ 12 * ((k : ℝ) ^ 4 * c.θ) := by
    have := mul_le_mul_of_nonneg_right (show (Fintype.card Φ : ℝ) ≤ k by exact_mod_cast hΦ)
      (by positivity : (0 : ℝ) ≤ 12 * k ^ 3 * c.θ)
    calc _ ≤ (k : ℝ) * (12 * k ^ 3 * c.θ) := this
      _ = 12 * ((k : ℝ) ^ 4 * c.θ) := by ring
  have h_loc_15676 : lie_hom_of_commutator (((2 : ℤ) : 𝓞 F) * H.Δ) + Fintype.card Φ * (12 * k ^ 3 * c.θ) + Real.log (3 * degree_exponential_bound F) ≤
      Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) := by
    have evr_100 := modular_size_mul_le (((2 : ℤ) : 𝓞 F)) H.Δ
    have blm_100 : lie_hom_of_commutator H.Δ + Real.log (3 * degree_exponential_bound F) ≤ c.θ / 32 := by linarith
    have def_100 : lie_hom_of_commutator (((2 : ℤ) : 𝓞 F) * H.Δ) ≤ Real.log 2 + lie_hom_of_commutator H.Δ := by linarith
    refine le_trans (add_le_add (add_le_add def_100 hcard) le_rfl) ?_
    linarith
  have h_le_3541 : lie_hom_of_commutator β ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) := h_le_1699.trans h_loc_15676
  have h_le_5280 : ∀ f, lie_hom_of_commutator (β * H.y f) ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) :=
    fun f => (h_loc_2926 f).trans h_loc_15676
  have h_loc_15384 : ring_element_condition_1 n β := by
    have hF := h_loc_8418 (𝓞 F) n
    have e1 : β = ((1 : ℤ) : 𝓞 F) + H.Δ * (m * ((2 : ℤ) : 𝓞 F)) := by rw [hβ]; ring
    rw [e1]
    exact (hF.2.1 _ _ (hF.1 1) (h_ne_zero_1092 _)).1
  have h_loc_24337 : ring_element_condition_1 n a := by
    have hF := h_loc_8418 (𝓞 F) n
    have h_loc_8439 := (hwl (x 0)).2.2.1
    have coordinate_height_bound_one := (hwl (x 1)).2.2.1
    have hj1 : ring_element_condition_1 n ((j : ℤ) : 𝓞 F) := hF.1 j
    rw [Int.cast_natCast] at hj1
    rw [ha]
    exact (hF.2.1 _ _ h_loc_8439 (hF.2.1 _ _ hj1 coordinate_height_bound_one).2.2).1
  refine ⟨j, a, M, β, hj, ha0, first_period_eq, h_ne_zero_1056, by linarith, by linarith, by linarith [translated_modular_norm.integer_invariant_nonneg M], by linarith, ?_⟩
  intro q i hq hi1 norm_inv_two_mul_i_le_one mul_vec_mem_kernel
  obtain ⟨Y', e', h_lt_201, hU, h_le_7617, h_mem_1342, h_finite_23, h_arg_8398, h_loc_22248⟩ := h_arg_3723 F ι κ Φ Ψ n k c H q i hk hΦ hq hi1 norm_inv_two_mul_i_le_one mul_vec_mem_kernel
  have h_loc_22717 : ∀ l, Y' (.inl l) = c.z l := fun l => (h_lt_201 l).1
  have h_loc_19476 : ∀ l, e' (.inl l) = c.w l * i := fun l => (h_lt_201 l).2
  set L : ℝ := Real.log q with h_loc_21268
  have tangent_size_one_of_height_axioms : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) tangent_size_one_of_height_axioms
  have h_lt_780 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hL : 0 < L := by linarith
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast mul_vec_mem_kernel
  have h_loc_23611 : L ≤ i * L := by
    have := mul_le_mul_of_nonneg_right hi hL.le; linarith
  have h_mem_679 : c.θ ≤ i * L + L := by linarith
  have h_le_4734 : 81 * L ≤ (k : ℝ) ^ 4 * L := mul_le_mul_of_nonneg_right polynomial_extension hL.le
  have h_loc_17389 : (k : ℝ) ^ 3 * L ≤ (k : ℝ) ^ 4 * L := mul_le_mul_of_nonneg_right h_loc_19650 hL.le
  have h_loc_1070 : (k : ℝ) ^ 4 * c.θ ≤ (k : ℝ) ^ 4 * (i * L) + (k : ℝ) ^ 4 * L := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_mem_679 (by positivity)
  have h_loc_15455 : (k : ℝ) ^ 4 * (i * L) ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
  have h_loc_698 : (i : ℝ) * L ≤ (k : ℝ) ^ 4 * (i * L) := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (k : ℝ) ^ 4 by linarith) (by positivity : (0 : ℝ) ≤ i * L)
    linarith
  have h_le_6793 : 0 ≤ (k : ℝ) ^ 4 * c.θ := by positivity
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = i / 2 := ⟨_, rfl⟩
  have h_le_3732 : 2 * h ≤ i := by rw [hh]; exact Nat.mul_div_le i 2
  have h_loc_110 : i ≤ 2 * h + 1 := by omega
  have hNe : h ≤ 7 * i := by omega
  have h_loc_9957 : 2 * (h : ℝ) ≤ i := by exact_mod_cast h_le_3732
  have h_loc_9021 : (i : ℝ) ≤ 2 * h + 1 := by exact_mod_cast h_loc_110
  have h_loc_11442 : 2 * ((h : ℝ) * L) ≤ i * L := by
    have := mul_le_mul_of_nonneg_right h_loc_9957 hL.le; linarith
  have h_loc_4684 : (i : ℝ) * L ≤ 2 * ((h : ℝ) * L) + L := by
    have := mul_le_mul_of_nonneg_right h_loc_9021 hL.le; linarith
  have h_le_1995 : 0 ≤ (h : ℝ) * L := by positivity
  have hcs : ((7 * i - h : ℕ) : ℝ) = 7 * (i : ℝ) - h := by rw [Nat.cast_sub hNe]; push_cast; ring
  have h_le_5243 : Real.log (((q ^ (7 * i - h) : ℕ)) : ℝ) = (7 * (i : ℝ) - h) * L := by
    rw [Nat.cast_pow, Real.log_pow, hcs]
  have h_le_1119 : (0 : ℝ) < (((q ^ (7 * i - h) : ℕ)) : ℝ) := by
    rw [Nat.cast_pow]; exact pow_pos (by linarith) _
  have size_le_theta_pow : Real.exp (3 * c.θ) ≤ (((q ^ (7 * i - h) : ℕ)) : ℝ) :=
    (Real.exp_le_exp.mpr (by rw [h_le_5243]; linarith)).trans_eq (Real.exp_log h_le_1119)
  obtain ⟨s, t, h_arg_5837, h_loc_7545, hNM, hls, hlt⟩ := hst _ size_le_theta_pow
  rw [h_le_5243] at hls hlt
  obtain ⟨Y, hY⟩ : ∃ Y : combined_index_type ι Φ Ψ → 𝓞 F, Y = Sum.elim Y' (Sum.elim ![a, s, t, M, β] fun f => β * H.y f) :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : combined_index_type ι Φ Ψ → ℕ, e = Sum.elim e' (Sum.elim ![i, 6 * i, 6 * i, h, 13 * k ^ 4 * i]
      fun f => (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i) := ⟨_, rfl⟩
  have exists_witness_of_auxiliary_minor : ∀ l, Y (.inl l) = Y' l := fun l => by rw [hY]; rfl
  have va : Y (.inr (.inl 0)) = a := by rw [hY]; rfl
  have abs_sum_le_of_forall_le : Y (.inr (.inl 1)) = s := by rw [hY]; rfl
  have filtered_prime_power_condition : Y (.inr (.inl 2)) = t := by rw [hY]; rfl
  have h_loc_22997 : Y (.inr (.inl 3)) = M := by rw [hY]; rfl
  have h_loc_9393 : Y (.inr (.inl 4)) = β := by rw [hY]; rfl
  have valuation_bound_of_total_degree : ∀ f, Y (.inr (.inr f)) = β * H.y f := fun f => by rw [hY]; rfl
  have sum_range_double_even_odd : ∀ l, e (.inl l) = e' l := fun l => by rw [he]; rfl
  have complex_linear_part_basis : e (.inr (.inl 0)) = i := by rw [he]; rfl
  have eval_sum_smul_basis : e (.inr (.inl 1)) = 6 * i := by rw [he]; rfl
  have exists_unique_adic_variable_lift : e (.inr (.inl 2)) = 6 * i := by rw [he]; rfl
  have leibniz_defect_le_1 : e (.inr (.inl 3)) = h := by rw [he]; rfl
  have eβ : e (.inr (.inl 4)) = 13 * k ^ 4 * i := by rw [he]; rfl
  have specialize_coefficients : ∀ f, e (.inr (.inr f)) = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i := fun f => by rw [he]; rfl
  have h_loc_7402 : ∀ (X : 𝓞 F) (E' : ℕ), 13 * k ^ 4 * i ≤ E' → E' ≤ 23 * k ^ 4 * i →
      lie_hom_of_commutator X ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) →
      (E' : ℝ) * Real.log q ≤ 200 * k ^ 4 * c.θ ∧
        lie_hom_of_commutator X - E' * Real.log q ≤ 20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F)) := by
    intro X E' h1 h2 hX
    have c1 : (13 : ℝ) * k ^ 4 * i ≤ E' := by exact_mod_cast h1
    have c2 : (E' : ℝ) ≤ 23 * k ^ 4 * i := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right c1 hL.le
    have dot_product_singleton_words := mul_le_mul_of_nonneg_right c2 hL.le
    rw [← h_loc_21268]
    constructor <;> linarith
  have hef : ∀ f, 13 * k ^ 4 * i ≤ (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i ∧
      (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i ≤ 23 * k ^ 4 * i := fun f => by
    have h1 := h_loc_1938 f
    have h3 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    constructor
    · exact Nat.mul_le_mul_right i (by omega)
    · exact Nat.mul_le_mul_right i (by omega)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ f ψ, (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i + c.mu f ψ * i =
      13 * k ^ 4 * i + (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * i := fun f ψ => by
    rw [← add_mul, ← add_mul]
    congr 1
    have := h_loc_1938 f
    omega
  refine ⟨Y, e, fun l => ⟨by rw [exists_witness_of_auxiliary_minor]; exact h_loc_22717 l, by rw [sum_range_double_even_odd]; exact h_loc_19476 l⟩, by rw [exists_witness_of_auxiliary_minor]; exact hU,
    ⟨by rw [exists_witness_of_auxiliary_minor]; exact h_le_7617, by rw [sum_range_double_even_odd]; exact h_mem_1342⟩, fun f ψ => by rw [sum_range_double_even_odd]; exact (h_finite_23 f ψ).1, ⟨va, complex_linear_part_basis⟩,
    ⟨h_loc_22997, by rw [leibniz_defect_le_1, hh]⟩, fun f => ⟨valuation_bound_of_total_degree f, specialize_coefficients f⟩, ?_, ?_⟩
  ·
    intro l
    rcases l with l | r | f
    · rw [exists_witness_of_auxiliary_minor, sum_range_double_even_odd]
      obtain ⟨h1, h2, h3⟩ := h_arg_8398 l
      exact ⟨h1, h2, by linarith⟩
    · obtain rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
        fin_cases r <;> simp
      ·
        rw [va, complex_linear_part_basis]
        refine ⟨h_loc_24337, by linarith, by linarith⟩
      ·
        rw [abs_sum_le_of_forall_le, eval_sum_smul_basis]
        obtain ⟨s', hs'⟩ := h_arg_5837
        refine ⟨by rw [hs']; exact h_ne_zero_1092 s', by push_cast; linarith, by push_cast; linarith⟩
      ·
        rw [filtered_prime_power_condition, exists_unique_adic_variable_lift]
        obtain ⟨t', ht'⟩ := h_loc_7545
        refine ⟨by rw [ht']; exact h_ne_zero_1092 t', by push_cast; linarith, by push_cast; linarith⟩
      ·
        rw [h_loc_22997, leibniz_defect_le_1]
        obtain ⟨M', hM'⟩ := h_loc_19723
        refine ⟨by rw [hM']; exact h_ne_zero_1092 M', by linarith, by linarith⟩
      ·
        rw [h_loc_9393, eβ]
        exact ⟨h_loc_15384, h_loc_7402 β _ le_rfl (Nat.mul_le_mul_right i (by omega)) h_le_3541⟩
    ·
      rw [valuation_bound_of_total_degree, specialize_coefficients]
      obtain ⟨y'', h_loc_10606⟩ := hy' f
      refine ⟨by rw [h_loc_10606, show β * (H.Δ * y'') = H.Δ * (β * y'') by ring]; exact h_ne_zero_1092 _,
        h_loc_7402 _ _ (hef f).1 (hef f).2 (h_le_5280 f)⟩
  ·
    have tan_101 : (q : F) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have dependent_pair_germ_bound : (fun l => (Y l : F) / (q : F) ^ e l) ∘ Sum.inl = fun l => (Y' l : F) / (q : F) ^ e' l := by
      funext l; simp only [Function.comp_apply, exists_witness_of_auxiliary_minor, sum_range_double_even_odd]
    have h_loc_4931 : (fun l => (Y l : F) / (q : F) ^ e l) ∘ (Sum.inl ∘ Sum.inl) =
        fun l => (c.z l : F) / (q : F) ^ (c.w l * i) := by
      funext l; simp only [Function.comp_apply, exists_witness_of_auxiliary_minor, sum_range_double_even_odd, h_loc_22717, h_loc_19476]
    intro r
    rcases r with r | (_ | _) | ⟨f, ψ⟩
    · simp only [universal_coordinate_substitution]
      rw [aeval_rename, dependent_pair_germ_bound]
      exact h_loc_22248 r
    ·
      simp only [universal_coordinate_substitution, map_sub, map_mul, map_natCast, aeval_X]
      simp only [va, complex_linear_part_basis, exists_witness_of_auxiliary_minor, sum_range_double_even_odd, h_loc_22717, h_loc_19476, hw 0, hw 1, one_mul]
      rw [ha]
      push_cast
      ring
    ·
      simp only [universal_coordinate_substitution, map_sub, map_mul, aeval_X]
      simp only [h_loc_22997, leibniz_defect_le_1, abs_sum_le_of_forall_le, eval_sum_smul_basis, va, complex_linear_part_basis, filtered_prime_power_condition, exists_unique_adic_variable_lift, exists_witness_of_auxiliary_minor, sum_range_double_even_odd, h_loc_22717, h_loc_19476, hw 1, one_mul]
      rw [div_pow_mul_div_pow _ _ (show 6 * i + i = 7 * i by ring),
        div_pow_mul_div_pow _ _ (show 6 * i + i = 7 * i by ring)]
      have ten_101 : (q : F) ^ (7 * i) = (q : F) ^ (7 * i - h) * (q : F) ^ h := by
        rw [← pow_add, Nat.sub_add_cancel hNe]
      have hMq : (M : F) / (q : F) ^ h = ((((q ^ (7 * i - h) : ℕ) : 𝓞 F) * M : 𝓞 F) : F) / (q : F) ^ (7 * i) := by
        rw [ten_101]
        push_cast
        rw [mul_div_mul_left _ _ (pow_ne_zero _ tan_101)]
      rw [hMq, ← sub_div, ← sub_div, div_eq_zero_iff]
      left
      rw [hNM]
      push_cast
      ring
    ·
      simp only [universal_coordinate_substitution]
      split_ifs with hψ
      · have hμ := (c.term f ψ hψ).1
        have h_loc_24055 : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, aeval_X, aeval_rename, h_loc_4931, normalized_aeval_mem_chart c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [h_loc_9393, eβ, exists_witness_of_auxiliary_minor, sum_range_double_even_odd, (h_finite_23 f ψ).2 hψ, (h_finite_23 f ψ).1, valuation_bound_of_total_degree, specialize_coefficients, min_eq_left h_loc_24055]
        rw [div_pow_mul_div_pow _ _ rfl, div_pow_mul_div_pow _ _ (parabolic_lie_automorphism_exp_of_nilpotent_ad f ψ)]
        push_cast
        ring
      · simp

end w_arith.Flat
