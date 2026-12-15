import P.ProjectiveImageCriterion_M41258
import P.LogFieldHeightLeFieldTerm_M65108
import P.HeightMulLe_M51135
import P.PushEqFiberSum_M60444
import P.HypersurfaceOfFiniteTrdeg_M82079
import P.OneLeLogarithmicFieldHeight_M39189
import P.ExplicitConstantsOfJetBound_M21910

noncomputable section
namespace w_arith.IntegralPoints_1.AllDegrees_1
open NumberField Polynomial Module PlaneModel_1
open AllDegreesForm_1 (logarithmic_field_height one_le_logarithmic_field_height)
open D.CommonModulusApproximation_1 (abc_height_nonnegative)

theorem scaled_degree_product_le_pow {δ N B g : ℕ} (hδ : 2 ≤ δ) (hN : N ≤ δ) (hB : B ≤ polynomial_degree_bound_1 (2 * δ * (14 * δ ^ 8)) N ^ g) :
    (30 * (2 * δ * (14 * δ ^ 8)) * N ^ 2) ^ 18 * (B + 1) ≤ δ ^ (379 + 41 * g) := by
  have h1 : 30 * (2 * δ * (14 * δ ^ 8)) * N ^ 2 ≤ δ ^ 21 :=
    calc _ ≤ 30 * (2 * δ * (14 * δ ^ 8)) * δ ^ 2 := by gcongr
      _ = 840 * δ ^ 11 := by ring
      _ ≤ δ ^ 10 * δ ^ 11 := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hδ 10))
      _ = _ := by ring
  have h2 : polynomial_degree_bound_1 (2 * δ * (14 * δ ^ 8)) N ≤ δ ^ 41 :=
    calc _ ≤ 300 * (2 * δ * (14 * δ ^ 8)) ^ 2 * δ ^ 5 := by unfold polynomial_degree_bound_1; gcongr
      _ = 235200 * δ ^ 23 := by ring
      _ ≤ δ ^ 18 * δ ^ 23 := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hδ 18))
      _ = _ := by ring
  have h3 : B + 1 ≤ δ * (δ ^ 41) ^ g := by
    have := hB.trans (Nat.pow_le_pow_left h2 g)
    have : 1 ≤ (δ ^ 41) ^ g := Nat.one_le_pow _ _ (by positivity)
    have := Nat.mul_le_mul_right ((δ ^ 41) ^ g) hδ
    omega
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left h1 18) h3).trans (le_of_eq ?_)
  rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
  congr 1
  omega

theorem degree_exponent_le_two_pow {g g' : ℕ} (h : 14 + g = g') : 2 + (5 * 200 + 5 * 200 + (379 + 41 * 2 ^ g)) ≤ 2 ^ g' := by
  have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  rw [← h, pow_add]
  omega

theorem height_le_scaled_product {c y U T h : ℝ} (hc : 1 ≤ c) (hy : 1 ≤ y) (hU : 0 ≤ U) (hT : T ≤ y * (c * U + 2 * U))
    (hh : h ≤ c * (U + T)) : h ≤ 4 * (c * c * y) * U := by
  have exi_122 : U ≤ c * U := le_mul_of_one_le_left hU hc
  have evr_100 : c * U ≤ y * (c * U) := le_mul_of_one_le_left (by linarith) hy
  have blm_100 : T ≤ y * (3 * (c * U)) := hT.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have def_100 := hh.trans (mul_le_mul_of_nonneg_left (show U + T ≤ 4 * (y * (c * U)) by linarith) (by linarith))
  linarith

open IntegralPoints_1.siegel_of_weighted_submodule_criterion in
theorem arithmetic_parameter_estimate {x H f τ m β B κ l g T Y h Λ : ℝ} {e e' : ℕ} (hx : 2 ≤ x) (hH : 0 ≤ H) (hf : 1 ≤ f) (hτ : f ≤ τ)
    (hm : 0 ≤ m) (hβ : 1 ≤ β) (hB : 0 ≤ B) (hb : β * (B + 1) ≤ x ^ e) (he : 2 + (5 * 200 + 5 * 200 + e) ≤ e')
    (hκ : κ ≤ x) (hl : l ≤ 2 * x ^ 4) (adj_101 : 0 ≤ T) (h_loc_20888 : Λ = (x + 2) ^ 22 * (H + f))
    (hg : g ≤ (14 * x ^ 8 + x + 2) ^ 14 * ((x + 2) ^ 12 * (Λ + 1) + Λ + 1))
    (hY : Y ≤ (2 * x ^ 3 + 1) * ((2 * x ^ 3 + 1) * (Λ + 2 + 2 * x ^ 3 * T)) + 1) (hh : h ≤ Y + Λ + 3 + T + κ)
    (hT : T ≤ Λ + 1 ∨ T ≤ β * (B + 1) * (g + l + f + m) + B * τ) : h ≤ x ^ e' * (H + m + τ) := by
  have h1 : 1 ≤ x := le_trans one_le_two hx
  have h0 : 0 ≤ x := le_trans zero_le_one h1
  have h_le_7456 : 0 ≤ H + f - 1 := by linarith only [hH, hf]
  have h4 : 4 ≤ x ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hx 2)
  have hX : 15 * x ≤ x ^ 5 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hx 4)) h0
  have h_le_3902 : 0 ≤ Λ := by rw [h_loc_20888]; positivity
  have hΛ : Λ ≤ (x ^ 5) ^ 20 * (H + f - 1 + 1) := by
    rw [h_loc_20888, sub_add_cancel, ← pow_mul]
    refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity)
      (show x + 2 ≤ x ^ 2 by nlinarith only [hx]) 22).trans ?_) (by positivity)
    rw [← pow_mul]
    exact pow_le_pow_right₀ h1 (by norm_num)
  have hn3 : 2 * x ^ 3 + 1 ≤ (x ^ 5) ^ 3 := by
    have a1 := pow_le_pow_left₀ (by positivity) hX 3
    have a2 : 1 ≤ x ^ 3 := one_le_pow₀ h1
    rw [mul_pow] at a1
    linarith only [a1, a2]
  have hfin : 4 * ((x ^ 5) ^ 200 * (x ^ 5) ^ 200 * x ^ e) ≤ x ^ e' := by
    refine le_trans ?_ (pow_le_pow_right₀ h1 he)
    rw [pow_add, pow_add, pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hy : 1 ≤ x ^ e := one_le_pow₀ h1
  have hX1 : 1 ≤ x ^ 5 := one_le_pow₀ h1
  have hp := valuation_height_growth_estimate (κ := κ) (h := h) (by linarith only [hX, hx]) (by positivity) hn3 (by linarith only [hX, hκ, hx])
    adj_101 h_le_7456 h_le_3902 hΛ (by linarith only [hh, hY])
  have hS := degree_add_error_le_scaled_height hx hX h_le_7456 h_le_3902 hΛ hg hl
  replace hΛ := hΛ.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 (show 20 ≤ 200 by norm_num))
    (by linarith only [h_le_7456]))
  have hc : 1 ≤ (x ^ 5) ^ 200 := one_le_pow₀ hX1
  clear hg hY hn3 h_loc_20888 hl hX hX1 hh
  generalize (x ^ 5) ^ 200 = c at hp hS hΛ hc hfin
  generalize x ^ e = y at hb hy hfin
  have hU : 0 ≤ H + m + τ := by linarith
  have hcU : c * (1 + (H + f - 1)) ≤ c * (H + m + τ) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_le_4014 : 0 ≤ c * (H + m + τ) := mul_nonneg (by linarith) hU
  refine (height_le_scaled_product (T := T) hc hy hU ?_ (hp.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))).trans
    (mul_le_mul_of_nonneg_right hfin hU)
  rcases hT with hT | hT
  · exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith) hy)
  · have evr_100 : B ≤ y := le_trans (by nlinarith only [hβ, hB]) hb
    have blm_100 := (mul_le_mul_of_nonneg_left (show g + l + f + m ≤ c * (H + m + τ) + (H + m + τ) by linarith)
      (show 0 ≤ β * (B + 1) by positivity)).trans (mul_le_mul_of_nonneg_right hb (by linarith))
    have def_100 := mul_le_mul evr_100 (show τ ≤ H + m + τ by linarith) (by linarith) (by linarith)
    linarith

open IntegralPoints_1.siegel_of_weighted_submodule_criterion in
theorem siegel_of_weighted_submodule (hC : uniform_coordinate_bound) (hSM : intermediate_number_field_condition_2) (hW : weighted_submodule_criterion) : Siegel_1 := by
  intro δ g n K _ _ i G H S exists_weighted_homogeneous_monic_relation h_loc_18247 hgn hH P hP hint j
  classical
  obtain ⟨hirr, Ω, _, _, x, y, hx, hxy, hne_106, h_loc_17065, h_mem_573⟩ := h_loc_18247
  obtain ⟨M, C, κ, a₀, hκ, ha₀, h_analytic_22, h_le_350, hgen, -, h_mem_1423⟩ := hSM δ K i G H Ω x y exists_weighted_homogeneous_monic_relation hH ⟨hirr, hx, hxy, hne_106⟩
  have h_loc_3037 : {v : Place_1 Ω | 1 < v.1 C.t}.encard = n := by
    rw [← h_mem_573]
    refine congrArg _ (Set.ext fun v => ?_)
    have h_loc_15533 : v.1 (κ : Ω) ≤ 1 := natCast_mem v.1.integer κ
    have hmul : v.1 y ≤ 1 → v.1 (κ * y) ≤ 1 := fun h => by rw [map_mul]; exact mul_le_one' h_loc_15533 h
    simp only [Set.mem_setOf_eq, ← not_le, ← not_and_or, not_iff_not]
    refine ⟨fun h => ?_, fun h => h_le_350 ▸ v.1.map_sub_le h.1 (hmul h.2)⟩
    have h1 := valuation_monic_root_le_one i v M.monic hgen.1 h
    rw [map_mul, v.2.2 _ ((map_ne_zero i).2 (by exact_mod_cast ha₀)), one_mul] at h1
    refine ⟨?_, h1⟩
    rw [show x = C.t + κ * y by rw [h_le_350]; ring]
    exact v.1.map_add_le h (hmul h1)
  obtain ⟨A, hAs, h_loc_14159⟩ := (tower_height_condition_of_extension_bounds integral_integer_criterion_1 number_field_extension_condition_holds_9 (intermediate_field_height_of_extension number_field_extension_condition_holds_9) placewise_absolute_value_bound_holds_1 exists_cleared_numerator)
    K δ _ M i Ω C _ hgen
  set f : 𝓞 K →+* Alg_100 := i.comp (algebraMap (𝓞 K) K) with hf
  have hfinj : Function.Injective f := i.injective.comp RingOfIntegers.coe_injective
  have h_ne_zero_665 : M.Δ.map f ≠ 0 := (Polynomial.map_ne_zero_iff hfinj).2 M.ne_zero
  have h_mem_1565 : ∀ v b e, C.Over v b e → 2 ≤ e → b ∈ (M.Δ.map f).roots.toFinset := by
    intro v b e h_loc_8341 he
    have h0 := (placewise_absolute_value_bound_holds_1 K δ _ M i Ω C _ v b e hgen h_loc_8341 he).1
    simp only [value_1, eval₂_C, coe_eval₂RingHom] at h0
    rw [Multiset.mem_toFinset, mem_roots h_ne_zero_665, IsRoot.def, eval_map]
    exact h0
  have h_le_6955 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (M.sized.2.2.1.2 0).1
  have h_le_2444 : (M.Δ.map f).roots.toFinset.card ≤ 2 * δ ^ 3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((natDegree_map_le (f := f)).trans h_le_6955))
  obtain ⟨h_le_3676, l, hl, hnorm⟩ := valuation_bound_of_integrality_1 Ω C g n _ _ h_loc_17065 h_loc_3037 hgn h_loc_14159 h_mem_1565
  have h_le_1458 : C.residue_degree_eq_finrank_of_surjective ≤ δ := hgen.2.2 ▸ M.degree
  have hδ2 : 2 ≤ δ := h_le_3676.trans h_le_1458
  have hl' : l ≤ 2 * δ ^ 4 := hl.trans ((Nat.mul_le_mul h_le_2444 h_le_1458).trans_eq (by ring))
  have hnm : 2 * δ ^ 5 + 1 ≤ 14 * δ ^ 8 := by
    have h1 : δ ^ 5 ≤ δ ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨G', complex_function_pairing, h_le_6588, scaled_root_bound, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := height_bound_or_specialized_root K δ (14 * δ ^ 8) (2 * δ ^ 5 + 1) _ _ M i Ω C _ A hgen hAs hnm h_loc_14159.1
  obtain ⟨hlo_122, h_irred_43, weighted_polynomial_element_1, hat⟩ := power_monomial_condition_holds K i Ω C _ _ l G' (Nat.one_le_iff_ne_zero.2 (by positivity)) h_le_3676 complex_function_pairing
    h_loc_14159.2.1 scaled_root_bound hnorm
  have h_loc_21052 := root_height_le M.monic M.sized.1 (h_mem_1423 P hP)
  have h_loc_18213 := plane_point_coordinate_height_bound ha₀ h_analytic_22 κ P j
  have exists_ad_nilpotent_eigenvector_of_row_pairings := exists_ad_nilpotent_eigenvector_of_row_pairings _ _ (h_mem_1423 P hP)
  have ht₀ : ∀ v ∉ S, v.valuation K (P 0 - κ * P 1) ≤ 1 := fun v wed_100 => by
    refine (v.valuation K).map_sub_le (hint v wed_100 0) ?_
    rw [map_mul]
    exact mul_le_one' (natCast_mem (v.valuation K).integer κ) (hint v wed_100 1)
  obtain ⟨B, hB, h_loc_14243⟩ := hC (polynomial_degree_bound_1 (2 * δ * (14 * δ ^ 8)) C.residue_degree_eq_finrank_of_surjective) (by
    have : 0 < (2 * δ * (14 * δ ^ 8)) ^ 2 * C.residue_degree_eq_finrank_of_surjective ^ 5 := by positivity
    rw [polynomial_degree_bound_1, mul_assoc]
    omega)
  have hfe : 1 ≤ logarithmic_field_height K := one_le_logarithmic_field_height
  have hft := log_field_height_le_field_term K
  have hT := fun s (hs : G'.eval₂ (MvPolynomial.eval ![1, P 0 - κ * P 1]) s = 0) =>
    hW _ _ l B K _ S s _ _ (mul_nonneg (Nat.cast_nonneg B) (by linarith)) (h_loc_14243 K) hlo_122 h_irred_43
      ((hat _ _).symm.trans hs) ht₀
  have hb : exists_valuation_adapted_coordinates (2 * δ * (14 * δ ^ 8)) C.residue_degree_eq_finrank_of_surjective 1 ^ 18 * ((B : ℝ) + 1) ≤ (δ : ℝ) ^ (379 + 41 * 2 ^ 406) := by
    have := (Nat.cast_le (α := ℝ)).2 (scaled_degree_product_le_pow hδ2 h_le_1458 hB)
    generalize 379 + 41 * 2 ^ 406 = e at this ⊢
    generalize 2 * δ * (14 * δ ^ 8) = a at this ⊢
    simpa [exists_valuation_adapted_coordinates] using this
  have hb1 : 1 ≤ exists_valuation_adapted_coordinates (2 * δ * (14 * δ ^ 8)) C.residue_degree_eq_finrank_of_surjective 1 ^ 18 := one_le_pow₀ (by
    have : 1 ≤ 30 * (2 * δ * (14 * δ ^ 8)) * C.residue_degree_eq_finrank_of_surjective ^ 2 * 1 := Nat.one_le_iff_ne_zero.2 (by positivity)
    unfold exists_valuation_adapted_coordinates
    exact_mod_cast this)
  have he : 2 + (5 * 200 + 5 * 200 + (379 + 41 * 2 ^ 406)) ≤ 2 ^ 420 := degree_exponent_le_two_pow rfl
  clear hB
  generalize 379 + 41 * 2 ^ 406 = e at hb he
  generalize 2 ^ 420 = e' at he ⊢
  generalize exists_valuation_adapted_coordinates (2 * δ * (14 * δ ^ 8)) C.residue_degree_eq_finrank_of_surjective 1 ^ 18 = β at hb hb1 hT
  push_cast at h_le_6588 h_loc_21052
  refine arithmetic_parameter_estimate (by exact_mod_cast hδ2) ((abc_height_nonnegative _).trans (hH 0)) hfe hft
    (div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hb1 (Nat.cast_nonneg B)
    hb he (Nat.cast_le.2 hκ) ?_ (abc_height_nonnegative _) rfl (weighted_polynomial_element_1.trans h_le_6588) h_loc_21052 h_loc_18213
    (exists_ad_nilpotent_eigenvector_of_row_pairings.imp_right fun ⟨s, hs⟩ => hT s hs)
  exact (Real.log_le_sub_one_of_pos (Nat.cast_add_one_pos l)).trans
    ((add_sub_cancel_right _ _).trans_le (by exact_mod_cast hl'))

end w_arith.IntegralPoints_1.AllDegrees_1
