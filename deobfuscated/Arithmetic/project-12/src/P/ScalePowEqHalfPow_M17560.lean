import P.MultiplierOne_M02490
import P.DyadicStrictPairBound_M74002
import P.WeightEqOfOrderZero_M83519
import P.MulLtMulRightOfNeZero_M26318

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

theorem scale_pow_eq_half_pow (q : ℝ) (n m : ℕ) (h : q * n = m) : arithmetic_function_family_of_intertwining q ^ n = (1 / 2) ^ m := by
  rw [arithmetic_function_family_of_intertwining, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]

theorem complex_norm_estimate_1 : h_arg_14255.valuation_norm_condition_5 := by
  intro K F _ _ _ _ _ _ D a ζ B C X L i h2 hζ hD hC hS hM hB h_arg_12846 hN hR h_le_3895 h_le_350 h_mem_2241 hcyc
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have h_loc_2754 : (algebraMap K F ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have h_loc_24016 : ‖ζ‖ = 1 := by
    have e := congrArg norm hζ
    rw [norm_pow, norm_neg, norm_one] at e
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by norm_num)).1 e
  have z0 : ζ ≠ 0 := fun z => by rw [z, norm_zero] at h_loc_24016; exact zero_ne_one h_loc_24016
  obtain ⟨p, q, ε, p0, q0, ε0, h_le_3543, e0, e1, spe_100⟩ : ∃ (p q : Fin 4) (ε : K), p ≠ 0 ∧ q ≠ 0 ∧ ε ≠ 0 ∧
      ‖ε‖ = 1 ∧ ExtValProp.pro_100 (algebraMap K F ζ) i a 0 = a 0 ∧
      ExtValProp.pro_100 (algebraMap K F ζ) i a 1 = algebraMap K F ε * a p ∧
      ExtValProp.pro_100 (algebraMap K F ζ) i a 3 = algebraMap K F ε * a q := by
    fin_cases i
    · exact ⟨1, 3, 1, by decide, by decide, one_ne_zero, norm_one, rfl, by simp [ExtValProp.pro_100], by simp [ExtValProp.pro_100]⟩
    · exact ⟨2, 3, 1, by decide, by decide, one_ne_zero, norm_one, rfl, by simp [ExtValProp.pro_100], by simp [ExtValProp.pro_100]⟩
    · exact ⟨3, 1, ζ, by decide, by decide, z0, h_loc_24016, rfl, by simp [ExtValProp.pro_100], by simp [ExtValProp.pro_100]⟩
  set b := ExtValProp.pro_100 (algebraMap K F ζ) i a with hb
  have exists_subst_hom_preserving_constant : ExtValProp.Com_101 D b := by
    have h := (h_le_3895 K F D (C.S C.root).wei_121 (C.S C.root).δ0 a (algebraMap K F ζ) (by simpa using (C.S C.root).small)
      (C.S C.root).mul_vec_projection h_loc_2754 hS (i, false)).1
    simpa [ExtValProp.exi_103, ExtValProp.max_101] using h
  have ana_103 : ∀ j, a j ≠ 0 := hS.ne
  have h_ne_zero_1228 : algebraMap K F ε ≠ 0 := (map_ne_zero _).2 ε0
  have h_loc_1301 : b 1 / b 3 = a p * (a q)⁻¹ := by rw [e1, spe_100, mul_div_mul_left _ _ h_ne_zero_1228, div_eq_mul_inv]
  obtain ⟨u, hu, hu0⟩ := ValuationRestriction_3.exists_place_div_lt_one hD (exists_subst_hom_preserving_constant.ne 3) (exists_subst_hom_preserving_constant.mat_109 0 3 (by decide))
  have valuation_eigenvalue_ne_zero : ∀ (v : Valuation F Γ) j, v (a j) ≠ 0 := fun v j => (Valuation.ne_zero_iff v).2 (ana_103 j)
  have h_loc_903 : u (algebraMap K F ε) = 1 := ValuationRestriction_3.ne_zero_and_lt_one_of_order_one hu ε0
  have h_lt_986 : u (a 0) < u (a q) := by
    have h := mul_lt_mul_right_of_ne_zero_2 hu0 ((Valuation.ne_zero_iff u).2 (exists_subst_hom_preserving_constant.ne 3))
    rw [← map_mul, div_mul_cancel₀ _ (exists_subst_hom_preserving_constant.ne 3), one_mul, e0, spe_100, map_mul, h_loc_903, one_mul] at h
    exact h
  have hq : u (a q) = n746359 u a := (max_eq_right h_lt_986.le).symm.trans (hM u hu 0 q q0.symm)
  have hp : u (a p) = n746359 u a := by
    have h := hM u hu 0 p p0.symm
    rcases le_total (u (a 0)) (u (a p)) with z | z
    · rwa [max_eq_right z] at h
    · rw [max_eq_left z] at h; exact absurd (h.trans hq.symm) h_lt_986.ne
  have h_loc_23440 : u (a p * (a q)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, hp, ← hq, mul_inv_cancel₀ (valuation_eigenvalue_ne_zero u q)]
  have h_lt_720 : u (a 0) < u (a p) := hp ▸ hq ▸ h_lt_986
  have h_lt_324 : ∀ j, u (a 0) < u (a j) → 1 < u (a j * (a 0)⁻¹) := fun j h => by
    have := mul_lt_mul_right_of_ne_zero_2 h (inv_ne_zero (valuation_eigenvalue_ne_zero u 0))
    rwa [mul_inv_cancel₀ (valuation_eigenvalue_ne_zero u 0), ← map_inv₀, ← map_mul] at this
  obtain ⟨c, huc⟩ := ValuationRestriction_3.exists_specialization_algebra hC hu (div_ne_zero (exists_subst_hom_preserving_constant.ne 0) (exists_subst_hom_preserving_constant.ne 3)) hu0 h_loc_23440.le
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, h_loc_23440] at huc
    exact lt_irrefl _ huc
  have h_mem_290 : ∀ j, a j ∈ B := fun j => hB ⟨j, j, Or.inl rfl⟩
  obtain ⟨x, d, uniform_intermediate_valuation_condition_1⟩ := h_arg_12846.marks u hu (by
    rcases lt_or_ge (u (a 0)) 1 with z | z
    · exact ⟨a 0, h_mem_290 0, (ValuationRestriction_3.order_pos_of_valuation_lt_one hu (ana_103 0) z).ne'⟩
    · exact ⟨a q, h_mem_290 q, (ValuationRestriction_3.order_neg_of_one_lt_valuation hu (ana_103 q) (z.trans_lt h_lt_986)).ne⟩)
  set w := (C.S x).w d with hw
  have ha : ∀ j, a j ∈ ExtValProp.exists_finite_bihomogeneous_relations D ((C.S x).δ d) a (algebraMap K F ζ) := fun j => by
    first
    | exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨j, rfl⟩)))
    | simp [ExtValProp.exists_finite_bihomogeneous_relations]
  have mem : ∀ j k, a j * (a k)⁻¹ ∈ ExtValProp.valuation_monomial_lt_comparison D ((C.S x).δ d) a (algebraMap K F ζ) := fun j k =>
    ValuationRestriction_3.mul_inv_mem_bounded_indices (by norm_num) (ha j) (ha k)
  have exists_bounded_analytic_order : w (a p * (a q)⁻¹) = w (algebraMap K F c) := (uniform_intermediate_valuation_condition_1.1 _ (mem p q)).2 c c0 huc
  have exists_integral_eigenvalue_bound : ∀ j, u (a 0) < u (a j) → w (a 0) < w (a j) := fun j h => by
    have h1 : 1 < w (a j * (a 0)⁻¹) := lt_of_not_ge fun z => (not_le.2 (h_lt_324 j h)) ((uniform_intermediate_valuation_condition_1.1 _ (mem j 0)).1 z)
    have := mul_lt_mul_right_of_ne_zero_2 h1 (valuation_eigenvalue_ne_zero w 0)
    rwa [one_mul, map_mul, map_inv₀, inv_mul_cancel_right₀ (valuation_eigenvalue_ne_zero w 0)] at this
  have h_loc_972 : w (algebraMap K F ε) = 1 := by
    rw [hw, weight_eq_of_order_zero (C.S x) d ((C.S x).const d ε)]
    refine le_antisymm ?_ ?_
    · simpa using ((hN x) ε 1).2 (by rw [h_le_3543, norm_one])
    · simpa using ((hN x) 1 ε).2 (by rw [h_le_3543, norm_one])
  have hei_103 : w (b 0) < w (b 1) := by rw [e0, e1, map_mul, h_loc_972, one_mul]; exact exists_integral_eigenvalue_bound p h_lt_720
  have h_loc_5483 : w (b 0) < w (b 3) := by rw [e0, spe_100, map_mul, h_loc_972, one_mul]; exact exists_integral_eigenvalue_bound q h_lt_986
  have twm_100 : w 2 = (C.S x).wei_121 2 := by
    rw [hw]; exact weight_eq_of_order_zero (C.S x) d (by have h := (C.S x).const d 2; rwa [map_ofNat] at h)
  have h_le_2238 : w 2 < 1 := by rw [twm_100]; simpa using (C.S x).small
  have int_109 : ExtValProp.value_group_condition D w ((C.S x).δ d) b X := ((h_mem_2241 x).1.2.2.2 d).1
  have hL : w 2 * ExtValProp.derivation_embedding_entry D w b ^ 2 ≤ X := by rw [twm_100, hw, (h_mem_2241 x).2.2.1 d]; exact hcyc x
  obtain ⟨f1, f2⟩ := dyadic_strict_pair_bound h_le_2238 exists_subst_hom_preserving_constant hei_103 h_loc_5483 int_109 hL
  have h_ne_zero_194 : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (exists_subst_hom_preserving_constant.ne 3)
  have h_loc_7906 : w (b 1) = w (algebraMap K F c) * w (b 3) := by
    rw [← exists_bounded_analytic_order, e1, spe_100, map_mul, map_mul, map_mul, h_loc_972, one_mul, one_mul, map_inv₀, inv_mul_cancel_right₀ (valuation_eigenvalue_ne_zero w q)]
  have eventually_small_range_sequence : w (algebraMap K F c) < 1 := lt_of_mul_lt_mul_right_1 (by rw [one_mul, ← h_loc_7906]; exact f1)
  have period_domain_doubling : w 2 ≤ w (algebraMap K F c) ^ 4 := by
    refine le_of_mul_le_mul_left_4 (c := w (b 3) ^ 4) ?_ (pow_ne_zero 4 h_ne_zero_194)
    calc w (b 3) ^ 4 * w 2 = w 2 * w (b 3) ^ 4 := mul_comm _ _
      _ ≤ w (b 1) ^ 4 := f2
      _ = w (b 3) ^ 4 * w (algebraMap K F c) ^ 4 := by rw [h_loc_7906, mul_pow, mul_comm]
  have wι : w (algebraMap K F c) = (C.S x).wei_121 (algebraMap K F c) := by
    rw [hw]; exact weight_eq_of_order_zero (C.S x) d ((C.S x).const d c)
  have h_lt_533 : ‖c‖ < 1 := by
    by_contra z
    push_neg at z
    have := ((hN x) 1 c).2 (by rwa [norm_one])
    simp only [map_one] at this
    rw [← wι] at this
    exact (lt_irrefl _ (eventually_small_range_sequence.trans_le this))
  have h_loc_14916 : ‖(2 : K)‖ ≤ ‖c ^ 4‖ := ((hN x) 2 (c ^ 4)).1 (by
    rw [map_ofNat, ← twm_100, map_pow, map_pow, ← wι]; exact period_domain_doubling)
  rw [h2, norm_pow] at h_loc_14916
  have theta_coefficient_smul : arithmetic_function_family_of_intertwining (1 / 4) ^ 4 = 1 / 2 := by rw [scale_pow_eq_half_pow (1 / 4) 4 1 (by norm_num), pow_one]
  refine ⟨u, c, hu, hu0, by show u (b 1 / b 3 - algebraMap K F c) < 1; rw [h_loc_1301]; exact huc, le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg c) (theta_coefficient_smul ▸ h_loc_14916),
    h_lt_533.le⟩

end w_arith.ValueGroupArithmetic
