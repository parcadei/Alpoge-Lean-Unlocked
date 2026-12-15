import P.ModelLiftingPrinciples_M83199
import P.DiscriminantSmul_M82064
import P.LogNormLeOfBadReduction_M87403
import P.IsUnitIffFinitePlaceEqOne_M57205
import P.LaurentDerivativeCoeff_M11553
import P.PrimePowerWindowAuxBounds_M85319

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
open Genus_1 EtalePolynomialChart FinitePlaceValuation DedekindNumberField











set_option maxHeartbeats 800000 in
theorem discriminant_reduction_1 : discriminant_condition_3 := by
  intro ring_hom_ext_of_surjective_mod exists_lift_of_coeff_mem_range scaled_ball_mean_le_integral gb indexed_polynomial_row_prime_matrix_condition fs inf pointed δ r ε B hδ hε0 congruent_one_pow h_loc_14008 F _ _ hF G x hG hs hx0
  obtain ⟨Δ, hΔ⟩ := scaled_ball_mean_le_integral δ (by omega)
  have hne_106 : G ≠ 0 := by
    rintro rfl
    have := hs F (RingHom.id F) ![1, 0, 0] (by simp) (by simp)
    exact one_ne_zero (congrFun this 0)
  set pol_113 : G.support → F := fun m => G.coeff m with constantH_1
  have h_le_6588 : 0 ≤ Height.logHeight pol_113 := Height.logHeight_nonneg _
  have h_diff_61 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have h_le_1512 : (3 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hsq : (4 : ℝ) ≤ ((δ : ℝ) - 1) ^ 2 := by nlinarith
  have eval2_smul_of_is_homogeneous : (0 : ℝ) ≤ (small (prime_matrix_condition_of_siegel_geometry δ) : ℝ) := Nat.cast_nonneg _
  by_cases hx : x = 0
  · subst hx
    rw [Height.logHeight_zero, mul_zero]
    have : (0 : ℝ) ≤ 3 * ((δ : ℝ) - 1) ^ 2 - 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε := by nlinarith
    have : (0 : ℝ) ≤ 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε := by nlinarith
    have : (0 : ℝ) ≤ max B 0 + r * (2 * (3 * δ) ^ 7 + 2 * small (prime_matrix_condition_of_siegel_geometry δ)) := by positivity
    positivity

  have h_loc_1869 : value_1 Δ G ≠ 0 := discriminant_ne_zero_of_smooth (by omega) hΔ G hG hs
  obtain ⟨X, ρ, h_loc_19016, hpc, hlo_168, h_arg_4585⟩ := pointed δ Δ hδ hΔ F G x hG hs hx0 hx
  have h_loc_22602 : ∀ f : AbsoluteValue F ℝ, ∃ m ∈ G.support, ∀ m', f (G.coeff m') ≤ f (G.coeff m) :=
    fun f => exists_maximal_coefficient f G hne_106
  choose mF definable_is_homogeneous h_arg_5919 using h_loc_22602
  set a : AbsoluteValue F ℝ → F := fun f => (G.coeff (mF f))⁻¹ with ha
  have hcF : ∀ f, G.coeff (mF f) ≠ 0 := fun f => MvPolynomial.mem_support_iff.mp (definable_is_homogeneous f)
  have triple_fst_le_card_mul : ∀ (f : AbsoluteValue F ℝ) m, f (a f * G.coeff m) ≤ 1 := by
    intro f m
    rw [map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (h_arg_5919 f m) (f.nonneg _)
  set N : ℕ := 3 * (δ - 1) ^ 2 with hN
  set D : FinitePlace F → F := fun w => value_1 Δ (C (a w.1) * G) with h_arg_1973
  have hD : ∀ w, D w ≠ 0 := fun w => by
    simp only [h_arg_1973, discriminant_smul_1 hΔ]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hcF _))) h_loc_1869
  have h_le_3096 : ∀ w : FinitePlace F, w (D w) ≤ 1 := fun w =>
    abs_value_le_one_of_integral_coeff w.1 (fun s t => w.add_le s t) Δ _ fun m => by rw [coeff_C_mul]; exact triple_fst_le_card_mul w.1 m
  set g := prime_matrix_condition_of_siegel_geometry δ with hg
  have h_le_2947 : (small g : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  set S1 : Set (FinitePlace F) := {w | w (small g : F) ≠ 1} with h_arg_12066
  set paired_coordinate_locus_1 : Set (FinitePlace F) := {w | w (D w) < 1} with h_arg_12884
  have hS1 : S1.Finite := FinitePlace.hasFiniteMulSupport h_le_2947
  have hS2 : paired_coordinate_locus_1.Finite := by
    have hU : (⋃ m ∈ (G.support : Set (Fin 3 →₀ ℕ)),
        Function.mulSupport fun w : FinitePlace F => w (G.coeff m)).Finite :=
      Set.Finite.biUnion G.support.finite_toSet fun m hm =>
        FinitePlace.hasFiniteMulSupport (MvPolynomial.mem_support_iff.mp (Finset.mem_coe.mp hm))
    refine ((FinitePlace.hasFiniteMulSupport h_loc_1869).union hU).subset ?_
    intro w hw
    by_contra h
    have h1 : w (value_1 Δ G) = 1 := by
      by_contra h'
      exact h (Or.inl h')
    have h2 : ∀ m ∈ G.support, w (G.coeff m) = 1 := fun m hm => by
      by_contra h'
      exact h (Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr hm) h'))
    have harnack_imaginary_part : w (a w.1) = 1 := by
      change w.1 (G.coeff (mF w.1))⁻¹ = 1
      rw [map_inv₀]
      have := h2 _ (definable_is_homogeneous w.1)
      change w.1 _ = 1 at this
      rw [this, inv_one]
    have : w (D w) = 1 := by
      change w.1 (value_1 Δ (C (a w.1) * G)) = 1
      rw [discriminant_smul_1 hΔ, map_mul, map_pow]
      change w (a w.1) ^ _ * w (value_1 Δ G) = 1
      rw [harnack_imaginary_part, h1, one_pow, one_mul]
    exact (ne_of_lt hw) this
  set S := (hS1.union hS2).toFinset with h_loc_17124
  have h_loc_15525 : ∀ w ∉ S, GoodReduction_1 g (exists_lift_of_reduction X) w.1 := by
    intro w hw
    rw [Set.Finite.mem_toFinset, Set.mem_union, not_or] at hw
    refine hlo_168 w (a w.1) (not_not.mp hw.1) (fun m => triple_fst_le_card_mul w.1 m) ?_
    exact le_antisymm (h_le_3096 w) (not_lt.mp hw.2)
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, h_loc_19258, hsum⟩ := h_loc_14008 F hF (exists_lift_of_reduction X) S hpc h_loc_15525

  set φ : F →+* E := algebraMap F E with h_loc_3056
  have hφ : Function.Injective φ := φ.injective
  set h_loc_6950 : Fin 3 → E := φ ∘ x with h_arg_12453
  have hxE : h_loc_6950 ≠ 0 := fun h => hx (funext fun i => hφ ((congrFun h i).trans (map_zero φ).symm))
  set pow_mul_pow_mem : G.support → E := φ ∘ pol_113 with h_arg_1318
  obtain ⟨m0, hm0⟩ := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty] : G.support ≠ ∅)
  have h_loc_2252 : pow_mul_pow_mem ≠ 0 := fun h => (MvPolynomial.mem_support_iff.mp hm0)
    (hφ ((congrFun h ⟨m0, hm0⟩).trans (map_zero φ).symm))
  set family_projection_1 := ρ.coeff 0 with h_arg_14414
  have h_lt_505 : family_projection_1 ≠ 0 := h_loc_19016.2.2.2.1.ne_zero
  set extend_local_section_2 := map φ G with h_arg_12936
  have hGE : extend_local_section_2.IsHomogeneous δ := hG.map φ
  have h_le_329 : IsSmoothForm_1 extend_local_section_2 := is_smooth_form_map φ G hs
  have h_loc_19230 : ∀ m, extend_local_section_2.coeff m = φ (G.coeff m) := fun m => coeff_map φ G m
  have h_loc_4695 : ∀ t : E, value_1 Δ (C t * extend_local_section_2) = t ^ N * φ (value_1 Δ G) := fun t => by
    rw [discriminant_smul_1 hΔ, h_arg_12936, value_map_of_derivation_compatibility]
  set lx : AbsoluteValue E ℝ → ℝ := fun f => Real.log (⨆ i, f (h_loc_6950 i)) with h_le_2154
  set eta_100 : AbsoluteValue E ℝ → ℝ := fun f => Real.log (⨆ m, f (pow_mul_pow_mem m)) with hlg
  set number_field_log_bound : AbsoluteValue E ℝ → ℝ := fun f => Real.log (f (φ (value_1 Δ G))) with h_le_8600
  set lR : AbsoluteValue E ℝ → ℝ := fun f => Real.log (f (φ family_projection_1)) with h_loc_16046
  set b : AbsoluteValue E ℝ → ℝ := fun f => N * eta_100 f - number_field_log_bound f with hb
  have h_le_69 : ∀ f : AbsoluteValue E ℝ, 0 < ⨆ i, f (h_loc_6950 i) := fun f => by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxE
    exact lt_of_lt_of_le (f.pos hj) (le_ciSup (f := fun i => f (h_loc_6950 i)) (Set.finite_range _).bddAbove j)
  have h_le_3772 : ((δ - 3 : ℕ) : ℝ) = (δ : ℝ) - 3 := by rw [Nat.cast_sub hδ]; norm_num
  have h_loc_19003 : (N : ℝ) = 3 * ((δ : ℝ) - 1) ^ 2 := by
    rw [hN]; push_cast [Nat.cast_sub (by omega : 1 ≤ δ)]; ring
  have h_loc_3595 : ∀ (f : AbsoluteValue E ℝ) (m₀ : Fin 3 →₀ ℕ), m₀ ∈ G.support →
      (∀ m, f (φ (G.coeff m)) ≤ f (φ (G.coeff m₀))) → (⨆ m, f (pow_mul_pow_mem m)) = f (φ (G.coeff m₀)) := by
    intro f m₀ hm₀ hmax
    have : Nonempty G.support := ⟨⟨m₀, hm₀⟩⟩
    exact le_antisymm (ciSup_le fun m => hmax m) (le_ciSup (f := fun m : G.support => f (pow_mul_pow_mem m))
      (Set.finite_range _).bddAbove ⟨m₀, hm₀⟩)

  set C₁ : ℝ := (10 ^ 4 * δ) ^ 2 * 2 ^ (3 * δ) ^ 7 with hC₁
  have hinf : ∀ v : InfinitePlace E, ((δ : ℝ) - 3) * lx v.1 + Real.log (v (μ v)) + lR v.1 + eta_100 v.1 ≤
      b v.1 / 2 + Real.log C₁ / 2 ∧ -b v.1 ≤ Real.log (2 ^ (3 * δ) ^ 5) := by
    intro v
    obtain ⟨ι, hι⟩ := hμ v
    obtain ⟨X', ρ', c, y, z, n, H, H', hb', h_loc_17569, hy1, coordinate_height_bound_one, h_loc_1835, h_mem_2367, hc, h_subset_83, hH, h_le_7456, eva_108, heq⟩ :=
      h_arg_4585 E v.1 ι (μ v) hι
    have h_ne_zero_339 : extend_local_section_2 ≠ 0 := fun h => hne_106 (map_injective φ hφ (by rw [← h_arg_12936, h, map_zero]))
    obtain ⟨mv, h_cont_63, h_arg_5612⟩ := exists_maximal_coefficient v.1 extend_local_section_2 h_ne_zero_339
    have h_le_1258 : extend_local_section_2.coeff mv ≠ 0 := MvPolynomial.mem_support_iff.mp h_cont_63
    have h_mem_782 : mv ∈ G.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h
      exact h_le_1258 (by rw [h_loc_19230, h, map_zero])
    have noe_100 := NumberFieldPolynomialMap.smooth_homogeneous_form_place_bound hδ hΔ gb inf v extend_local_section_2 hGE h_le_329 (extend_local_section_2.coeff mv)⁻¹
      (inv_ne_zero h_le_1258) (fun m => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (h_arg_5612 m) (v.1.nonneg _))
      h_loc_6950 hxE X' ρ' c y z n H H' hb' hy1 coordinate_height_bound_one h_loc_1835 h_mem_2367 hc h_subset_83 hH h_le_7456 eva_108 heq
    rw [h_loc_4695, map_mul, map_pow] at noe_100
    have hμ0 : μ v ≠ 0 := hι.1
    have h_ne_zero_861 : 0 < v (extend_local_section_2.coeff mv) := v.pos_iff.mpr h_le_1258
    have hA : 0 < v (extend_local_section_2.coeff mv)⁻¹ := v.pos_iff.mpr (inv_ne_zero h_le_1258)
    have hV : 0 < v (φ (value_1 Δ G)) := v.pos_iff.mpr ((map_ne_zero φ).mpr h_loc_1869)
    have hP : 0 < v (ρ'.coeff 0) := by
      rw [h_loc_17569]; exact v.pos_iff.mpr (mul_ne_zero hμ0 ((map_ne_zero φ).mpr h_lt_505))
    have h_loc_11775 : Real.log (v (ρ'.coeff 0)) = Real.log (v (μ v)) + lR v.1 := by
      rw [h_loc_17569, map_mul, Real.log_mul (v.pos_iff.mpr hμ0).ne' (v.pos_iff.mpr ((map_ne_zero φ).mpr h_lt_505)).ne']
      rfl
    have hsup : (⨆ m, v.1 (pow_mul_pow_mem m)) = v (extend_local_section_2.coeff mv) := by
      rw [h_loc_3595 v.1 mv h_mem_782 fun m => by rw [← h_loc_19230, ← h_loc_19230]; exact h_arg_5612 m, h_loc_19230]
      rfl
    have hlg : eta_100 v.1 = -Real.log (v (extend_local_section_2.coeff mv)⁻¹) := by
      rw [map_inv₀, Real.log_inv, neg_neg]
      exact congrArg Real.log hsup
    have hlb := log_mul_le_of_factorial_bound (δ - 3) N (h_le_69 v.1) hP hA hV noe_100.2
    have h_le_974 := Real.log_le_log (by positivity) noe_100.1
    rw [Real.log_mul (by positivity) hV.ne', Real.log_pow] at h_le_974
    rw [h_le_3772] at hlb
    have e1 : lx v.1 = Real.log (⨆ i, v.1 (h_loc_6950 i)) := rfl
    have e2 : number_field_log_bound v.1 = Real.log (v (φ (value_1 Δ G))) := rfl
    have spe_100 : b v.1 = N * eta_100 v.1 - number_field_log_bound v.1 := rfl
    have integral_polynomial_hypothesis_of_aux_conditions : Real.log C₁ = Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) := rfl
    have eval_zero_combination_eq_sq : b v.1 = -(N * Real.log (v (extend_local_section_2.coeff mv)⁻¹)) - number_field_log_bound v.1 := by rw [spe_100, hlg]; ring
    rw [e1, eval_zero_combination_eq_sq, integral_polynomial_hypothesis_of_aux_conditions, hlg, e2]
    constructor <;> linarith
  have hbelow : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w} := by
    intro v
    have : v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E (Set.univ : Set (FinitePlace F)) := by rw [(exists_lift_of_coeff_mem_range.2.2.1 F E).1]; trivial
    obtain ⟨w, -, hw⟩ := this
    exact ⟨w, w, rfl, hw⟩
  have trace_bound_of_entry_bounds := (exists_lift_of_coeff_mem_range.2.2.1 F E).2.2
  set q : FinitePlace E → ℝ := fun v => ((δ : ℝ) - 3) * lx v.1 + Real.log (v (ν v)) + lR v.1 + eta_100 v.1 with hq
  set bind_map_algebra_map : FinitePlace E → ℝ := fun v => b v.1 with hbF
  have h_loc_12530 : ∀ w v, v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w} → bind_map_algebra_map v = -Real.log (v (φ (D w))) ∧
      q v ≤ -Real.log (v (φ (D w))) / 2 ∧
      ((∀ s t : F, w s < 1 → w t < 1 → D w ≠ s * t) → q v ≤ 0) := by
    intro w v wed_100
    obtain ⟨ι, hι⟩ := hν v
    obtain ⟨X', ρ', c, y, z, n, H, H', hb', h_loc_17569, hy1, coordinate_height_bound_one, h_loc_1835, h_mem_2367, hc, h_subset_83, hH, h_le_7456, eva_108, heq⟩ :=
      h_arg_4585 E v.1 ι (ν v) hι
    have noe_100 := relative_place_values_lower_bound_1.place_extension_comparison hδ hΔ exists_lift_of_coeff_mem_range fs indexed_polynomial_row_prime_matrix_condition w v wed_100 G hG hs (a w.1) (triple_fst_le_card_mul w.1)
      h_loc_6950 hxE X' ρ' c y z hb' hc h_subset_83 h_loc_1835 h_mem_2367
    have hc0 : φ (G.coeff (mF w.1)) ≠ 0 := (map_ne_zero φ).mpr (hcF _)
    have hpos : 0 < v (φ (G.coeff (mF w.1))) := FinitePlace.pos_iff.mpr hc0
    have h_le_1850 : ∀ m, v (φ (G.coeff m)) ≤ v (φ (G.coeff (mF w.1))) := fun m => by
      have h1 := ((trace_bound_of_entry_bounds w v wed_100 (a w.1 * G.coeff m)).1).mpr (triple_fst_le_card_mul w.1 m)
      rw [map_mul, map_mul, map_inv₀, map_inv₀] at h1
      rwa [inv_mul_le_one₀ hpos] at h1
    have hsup : (⨆ m, v.1 (pow_mul_pow_mem m)) = v (φ (G.coeff (mF w.1))) := h_loc_3595 v.1 (mF w.1) (definable_is_homogeneous w.1) h_le_1850
    have hA : 0 < v (φ (a w.1)) := by rw [map_inv₀, map_inv₀]; exact inv_pos.mpr hpos
    have hlg : eta_100 v.1 = -Real.log (v (φ (a w.1))) := by
      rw [map_inv₀, map_inv₀, Real.log_inv, neg_neg]
      exact congrArg Real.log hsup
    have h_loc_5653 : ν v ≠ 0 := hι.1
    have hV : 0 < v (φ (value_1 Δ G)) := FinitePlace.pos_iff.mpr ((map_ne_zero φ).mpr h_loc_1869)
    have hP : 0 < v (ρ'.coeff 0) := by
      rw [h_loc_17569]; exact FinitePlace.pos_iff.mpr (mul_ne_zero h_loc_5653 ((map_ne_zero φ).mpr h_lt_505))
    have h_loc_11775 : Real.log (v (ρ'.coeff 0)) = Real.log (v (ν v)) + lR v.1 := by
      rw [h_loc_17569, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr h_loc_5653).ne'
        (FinitePlace.pos_iff.mpr ((map_ne_zero φ).mpr h_lt_505)).ne']
      rfl
    have h_loc_17076 : v (φ (D w)) = v (φ (a w.1)) ^ N * v (φ (value_1 Δ G)) := by
      change v (φ (value_1 Δ (C (a w.1) * G))) = _
      rw [discriminant_smul_1 hΔ, map_mul, map_pow, map_mul, map_pow]
    have h_loc_10443 : Real.log (v (φ (D w))) = N * Real.log (v (φ (a w.1))) + Real.log (v (φ (value_1 Δ G))) := by
      rw [h_loc_17076, Real.log_mul (by positivity) hV.ne', Real.log_pow]
    have h1 := noe_100.1
    rw [show v (algebraMap F E (value_1 Δ (C (a w.1) * G))) = v (φ (a w.1)) ^ N * v (φ (value_1 Δ G)) from h_loc_17076] at h1
    have hlb := log_mul_le_of_factorial_bound (C := 1) (δ - 3) N (h_le_69 v.1) hP hA hV h1
    rw [h_le_3772, Real.log_one] at hlb
    have e1 : lx v.1 = Real.log (⨆ i, v.1 (h_loc_6950 i)) := rfl
    have e2 : number_field_log_bound v.1 = Real.log (v (φ (value_1 Δ G))) := rfl
    have spe_100 : bind_map_algebra_map v = N * eta_100 v.1 - number_field_log_bound v.1 := rfl
    have finite_prime_condition_of_max_valuation_diff : q v = ((δ : ℝ) - 3) * lx v.1 + Real.log (v (ν v)) + lR v.1 + eta_100 v.1 := rfl
    refine ⟨by rw [spe_100, h_loc_10443, hlg, e2]; ring, by rw [finite_prime_condition_of_max_valuation_diff, h_loc_10443, e1, hlg]; linarith, fun det_eq_weight_two_minor => ?_⟩
    have h_loc_1565 := log_ratio_nonpos (δ - 3) (h_le_69 v.1) hP hA (noe_100.2 det_eq_weight_two_minor)
    rw [h_le_3772] at h_loc_1565
    rw [finite_prime_condition_of_max_valuation_diff, e1, hlg]
    linarith

  have h_loc_12641 : φ family_projection_1 ≠ 0 := (map_ne_zero φ).mpr h_lt_505
  have h_ne_zero_1018 : φ (value_1 Δ G) ≠ 0 := (map_ne_zero φ).mpr h_loc_1869
  have hsx : (Function.support fun v : FinitePlace E => lx v.1).Finite := finite_support_log_place_sup h_loc_6950 hxE
  have hsg : (Function.support fun v : FinitePlace E => eta_100 v.1).Finite := finite_support_log_place_sup pow_mul_pow_mem h_loc_2252
  have h_le_951 : (Function.support fun v : FinitePlace E => Real.log (v (ν v))).Finite :=
    h_loc_19258.subset fun v wed_100 h1 => wed_100 (by show Real.log (v (ν v)) = 0; rw [show v (ν v) = 1 from h1, Real.log_one])
  have h_lt_54 : (Function.support fun v : FinitePlace E => lR v.1).Finite :=
    (FinitePlace.hasFiniteMulSupport h_loc_12641).subset fun v wed_100 h1 =>
      wed_100 (by change Real.log (v (φ family_projection_1)) = 0; rw [show v (φ family_projection_1) = 1 from h1, Real.log_one])
  have h_loc_15195 : (Function.support fun v : FinitePlace E => number_field_log_bound v.1).Finite :=
    (FinitePlace.hasFiniteMulSupport h_ne_zero_1018).subset fun v wed_100 h1 =>
      wed_100 (by change Real.log (v (φ (value_1 Δ G))) = 0; rw [show v (φ (value_1 Δ G)) = 1 from h1, Real.log_one])
  have h_loc_25231 : (Function.support fun v : FinitePlace E => ((δ : ℝ) - 3) * lx v.1).Finite :=
    hsx.subset (Function.support_mul_subset_right _ _)
  have h_surj_4 : (Function.support fun v : FinitePlace E => (N : ℝ) * eta_100 v.1).Finite :=
    hsg.subset (Function.support_mul_subset_right _ _)
  have h_loc_11355 := (h_loc_25231.union h_le_951).subset (Function.support_add _ _)
  have h_loc_13814 := (h_loc_11355.union h_lt_54).subset (Function.support_add _ _)
  have hsq : (Function.support q).Finite := (h_loc_13814.union hsg).subset (Function.support_add _ _)
  have qua_113 : (Function.support bind_map_algebra_map).Finite := (h_surj_4.union h_loc_15195).subset (Function.support_sub _ _)
  have h_mem_542 : ∑ᶠ v, q v = ((δ : ℝ) - 3) * ∑ᶠ v : FinitePlace E, lx v.1 + ∑ᶠ v : FinitePlace E, Real.log (v (ν v)) +
      ∑ᶠ v : FinitePlace E, lR v.1 + ∑ᶠ v : FinitePlace E, eta_100 v.1 := by
    rw [mul_finsum, ← finsum_add_distrib h_loc_25231 h_le_951, ← finsum_add_distrib h_loc_11355 h_lt_54, ← finsum_add_distrib h_loc_13814 hsg]
  have h_ne_zero_193 : ∑ᶠ v, bind_map_algebra_map v = N * ∑ᶠ v : FinitePlace E, eta_100 v.1 - ∑ᶠ v : FinitePlace E, number_field_log_bound v.1 := by
    rw [mul_finsum, ← finsum_sub_distrib h_surj_4 h_loc_15195]
  have hacc := finite_place_extension_estimate exists_lift_of_coeff_mem_range q bind_map_algebra_map hsq qua_113 D hD h_le_3096 hS2 (fun w v wed_100 => (h_loc_12530 w v wed_100).1)
    (fun w v wed_100 => (h_loc_12530 w v wed_100).2.1) (fun w v wed_100 => (h_loc_12530 w v wed_100).2.2) ε hε0
  set FiniteRelationWitnesses := ∑ v : InfinitePlace E, (v.mult : ℝ) * lx v.1
  set CompatibleRingLift := ∑ v : InfinitePlace E, (v.mult : ℝ) * eta_100 v.1
  set chart_minor_condition := ∑ v : InfinitePlace E, (v.mult : ℝ) * number_field_log_bound v.1
  set IR := ∑ v : InfinitePlace E, (v.mult : ℝ) * lR v.1
  set h_loc_4022 := ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v))
  set T := ∑ v : InfinitePlace E, (v.mult : ℝ) * b v.1
  set L := Real.log (2 ^ (3 * δ) ^ 5 : ℝ)
  have h_loc_1208 : (∑ v : InfinitePlace E, (v.mult : ℝ)) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hT : T = N * CompatibleRingLift - chart_minor_condition := by
    simp only [T, CompatibleRingLift, chart_minor_condition, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [hb]; ring
  have h_le_2689 : -(finrank ℚ E * L) ≤ T := by
    rw [← h_loc_1208, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun v _ => by nlinarith [(hinf v).2, (Nat.cast_nonneg v.mult : (0 : ℝ) ≤ v.mult)]
  have hIq : ((δ : ℝ) - 3) * FiniteRelationWitnesses + h_loc_4022 + IR + CompatibleRingLift ≤ T / 2 + finrank ℚ E * (Real.log C₁ / 2) := by
    rw [← h_loc_1208, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    nlinarith [(hinf v).1, (Nat.cast_nonneg v.mult : (0 : ℝ) ≤ v.mult)]
  have hhx : Height.logHeight h_loc_6950 = FiniteRelationWitnesses + ∑ᶠ v : FinitePlace E, lx v.1 := log_height_eq_sum_of_units_outside h_loc_6950 hxE
  have h_loc_23285 : Height.logHeight pow_mul_pow_mem = CompatibleRingLift + ∑ᶠ v : FinitePlace E, eta_100 v.1 := log_height_eq_sum_of_units_outside pow_mul_pow_mem h_loc_2252
  have h_loc_18163 : IR + ∑ᶠ v : FinitePlace E, lR v.1 = 0 := log_product_formula_of_mul_support_subset (φ family_projection_1) h_loc_12641
  have h_loc_2611 : chart_minor_condition + ∑ᶠ v : FinitePlace E, number_field_log_bound v.1 = 0 := log_product_formula_of_mul_support_subset (φ (value_1 Δ G)) h_ne_zero_1018
  have hex : Height.logHeight h_loc_6950 = finrank F E * Height.logHeight x := ring_hom_ext_of_surjective_mod F E (Fin 3) x
  have h_loc_3428 : Height.logHeight pow_mul_pow_mem = finrank F E * Height.logHeight pol_113 := ring_hom_ext_of_surjective_mod F E G.support pol_113

  set h_loc_16420 : ℝ := (finrank F E : ℝ) with h_arg_1504
  set pri_104 : ℝ := (finrank ℚ F : ℝ) with h_loc_10630
  set deriv_adjoint_exponential : ℝ := (finrank ℚ E : ℝ) with h_loc_4519
  have h_loc_12606 : deriv_adjoint_exponential = pri_104 * h_loc_16420 := by
    rw [h_loc_4519, h_loc_10630, h_arg_1504, ← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have h_lt_927 : 0 < h_loc_16420 := by rw [h_arg_1504]; exact_mod_cast Module.finrank_pos
  set ld := Real.log |(NumberField.discr F : ℝ)| with h_arg_8146
  set pS := finite_place_set_weight ((S : Set (FinitePlace F))) with h_arg_7022
  set h_loc_12086 := finite_place_set_weight S1 with h_arg_9058
  set h_loc_20977 := finite_place_set_weight {w : FinitePlace F | w (D w) < 1} with h_arg_4848
  have hSc : ((S : Set (FinitePlace F))) = S1 ∪ paired_coordinate_locus_1 := Set.Finite.coe_toFinset _
  have hpS : pS ≤ h_loc_12086 + h_loc_20977 := by
    have hU := finite_place_weight_union_le exists_lift_of_coeff_mem_range hS1 hS2
    rw [h_arg_7022, hSc]
    exact hU
  have h_le_1711 : h_loc_12086 ≤ pri_104 * Real.log (small g) := finite_place_weight_nat_le (small g) (Nat.factorial_pos _)
  have h_loc_20988 : ∑ᶠ v, bind_map_algebra_map v = N * Height.logHeight pow_mul_pow_mem - T := by
    rw [h_ne_zero_193, h_loc_23285, hT]; linear_combination (-1 : ℝ) * h_loc_2611
  rw [h_loc_20988] at hacc
  have h3 : ((δ : ℝ) - 3) * Height.logHeight h_loc_6950 = ((δ : ℝ) - 3) * FiniteRelationWitnesses + ((δ : ℝ) - 3) * ∑ᶠ v : FinitePlace E, lx v.1 := by
    rw [hhx, mul_add]
  have hY : ((δ : ℝ) - 3) * Height.logHeight h_loc_6950 + Height.logHeight pow_mul_pow_mem ≤ T / 2 + deriv_adjoint_exponential * (Real.log C₁ / 2) +
      (1 + ε) * (N * Height.logHeight pow_mul_pow_mem - T) - h_loc_16420 * (1 + ε) * h_loc_20977 + h_loc_16420 * ((1 + ε) * (pS + ld) + B) := by
    linarith [hIq, hacc, hsum, h_loc_18163, h_mem_542, h_loc_23285, h3]
  set Z : ℝ := (1 + ε) * N * Height.logHeight pol_113 + pri_104 * ((1 / 2 + ε) * L + Real.log C₁ / 2) +
    (1 + ε) * (pri_104 * Real.log (small g) + ld) + B with int_109
  have key : h_loc_16420 * (((δ : ℝ) - 3) * Height.logHeight x + Height.logHeight pol_113) ≤ h_loc_16420 * Z := by
    have scaled_corrections_mem_valuation_subring := mul_le_mul_of_nonneg_left h_le_2689 (by positivity : (0 : ℝ) ≤ 1 / 2 + ε)
    have BinaryPolynomial_1 := mul_le_mul_of_nonneg_left hpS (by positivity : (0 : ℝ) ≤ h_loc_16420 * (1 + ε))
    have finite_place_chordal_distance_properties := mul_le_mul_of_nonneg_left h_le_1711 (by positivity : (0 : ℝ) ≤ h_loc_16420 * (1 + ε))
    rw [hex, h_loc_3428, h_loc_12606] at hY
    rw [h_loc_12606] at scaled_corrections_mem_valuation_subring
    rw [int_109]
    ring_nf at hY scaled_corrections_mem_valuation_subring BinaryPolynomial_1 finite_place_chordal_distance_properties ⊢
    linarith
  have h1 : ((δ : ℝ) - 3) * Height.logHeight x + Height.logHeight pol_113 ≤ Z := le_of_mul_le_mul_left key h_lt_927

  have h_loc_20402 : (1 : ℝ) ≤ (small g : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h_le_8565 : pri_104 ≤ r := by rw [h_loc_10630]; exact_mod_cast hF
  rw [int_109, h_loc_19003] at h1
  exact fac_100 δ r hδ ε B hε0 congruent_one_pow (small g) h_loc_20402 _ _ ld pri_104 h_diff_61 (by positivity) h_le_8565 h1

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
