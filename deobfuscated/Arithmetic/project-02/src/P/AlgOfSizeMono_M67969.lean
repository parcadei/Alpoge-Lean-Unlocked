import P.ResidueBasisLifts_M39371
import P.Place_M37035

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open MvPolynomial NumberField Height Module Real w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition DenseRationalPlaceSystem

private theorem exceptional_mono_1 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem alg_111 {g g' : ℕ} {ι K : Type} [CommRing K] {y : ι → K} {x : K} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x :=
  exceptional_mono_1 h hx

private theorem differential_coordinate_criterion {n : ℕ} {X : Mie_100 n} {E : Type} [Field E] {z : AbsoluteValueExtensionPoint X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.DifferentialCoordinateSystem z e') : X.DifferentialCoordinateSystem z e :=
  fun f hf => hz f (alg_111 h hf)

private theorem window_linear_and_square_le {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b + b + 2 ≤ G b ∧ b * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

private theorem extension_val_one {K F : Type} [Field K] [Field F] (z : AbsoluteValueExtensionPoint K F) : z.val 1 = 1 := by
  unfold AbsoluteValueExtensionPoint.val
  split_ifs with h
  · exact z.φ.map_one
  · exact absurd z.A.one_mem h

private theorem place_norm_map_one {E : Type} [Field E] [NumberField E] (w : Place_1 E) : w.norm 1 = 1 := by
  cases w <;> simp [Place_1.norm]

private theorem log_bound_factorial_mono (hP : AbsoluteValueExtensionLaws) {E : Type} [Field E] [NumberField E] (w : Place_1 E)
    {a b : ℕ} (h : a ≤ b) : log (w.bound (counting_profile_condition_factorial a)) ≤ log (w.bound (counting_profile_condition_factorial b)) := by
  have hk : 0 < b.factorial / a.factorial := Nat.div_pos (Nat.factorial_le h) a.factorial_pos
  have he : counting_profile_condition_factorial b = counting_profile_condition_factorial a * ⟨_, hk⟩ := by
    apply PNat.eq
    simp only [PNat.mk_coe, counting_profile_condition_factorial]
    exact (Nat.mul_div_cancel' (Nat.factorial_dvd_factorial h)).symm
  obtain ⟨h1, hm, -⟩ := (hP E).2.1 w (counting_profile_condition_factorial a) ⟨_, hk⟩
  obtain ⟨h2, -⟩ := (hP E).2.1 w ⟨_, hk⟩ 1
  rw [he, hm]
  apply Real.log_le_log (by linarith)
  nlinarith

theorem intermediate_number_field_estimate : vojta_degree_condition := by
  intro hP h_loc_22160 G G' hL hV h_loc_24806 hF s n X E _ _ z hS hd hz ℓ hℓ hfr
  have hG := hL.1
  obtain ⟨d, y, T, hinj, hy0, hy1, hgen, hyT, definable_irreducible_chart_criterion⟩ := (h_loc_22160 n X).2 s hS
  set deriv_adjoint_exponential := finrank ℚ E with h_loc_4519
  set s₀ := (s + 1) * G (2 * s + 2) with hs₀
  have hb := window_linear_and_square_le hG
  have evr_100 : 2 * s + 2 ≤ G s := by have := hb s; omega
  have blm_100 : G (2 * s + 2) ≤ G (G s) := hG.1 evr_100
  have hAB : G s ≤ G (G s) := by have := hb (G s); omega
  have hBC : G (G s) ≤ G (G (G s)) := by have := hb (G (G s)); omega
  have def_100 : s₀ ≤ G (G (G s)) :=
    (Nat.mul_le_mul (show s + 1 ≤ G (G s) by omega) blm_100).trans (hb (G (G s))).2
  have par_102 : s₀ + deriv_adjoint_exponential ≤ G (G (G (G s))) := by have := hb (G (G (G s))); omega
  have auxiliary_height_bound : G (s₀ + deriv_adjoint_exponential) ≤ G (G (G (G (G s)))) := hG.1 par_102
  have polynomial_matrix_data_1 : G (G (s₀ + deriv_adjoint_exponential)) ≤ G^[6] s := hG.1 auxiliary_height_bound
  have h_le_488 : deriv_adjoint_exponential + G (s₀ + deriv_adjoint_exponential) ≤ G^[6] s := by
    change _ ≤ G (G (G (G (G (G s)))))
    have := hb s; have := hb (G (G (G s))); have := hb (G (G (G (G s)))); have := hb (G (G (G (G (G s))))); omega
  have abv_100 : G^[6] s ≤ G' s :=
    (hG.1.monotone_iterate_of_le_map (by have := hb s; omega) (by norm_num : 6 ≤ 99)).trans (hL.2 s)
  have h_le_2935 : G (s₀ + deriv_adjoint_exponential) ≤ G^[6] s := by have := hb (G (G (G (G (G s))))); change _ ≤ G _; omega
  have h_loc_12487 : G (2 * s + 2) ≤ G^[6] s := by
    have := hb (G (G (G (G (G s))))); have := hb (G (G (G (G s)))); have := hb (G (G (G s)))
    change _ ≤ G _; omega
  have h_lt_1250 : 2 * s + 2 < G (2 * s + 2) := by have := hb (2 * s + 2); omega
  have hss : 2 * s + 2 ≤ s₀ := by
    have : G (2 * s + 2) ≤ s₀ := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
    omega
  have coordinate_height_bound_one : X.DifferentialCoordinateSystem z (G (s₀ + deriv_adjoint_exponential)) := differential_coordinate_criterion (h_le_2935.trans abv_100) hz
  have hz2 : X.DifferentialCoordinateSystem z (G (G (s₀ + deriv_adjoint_exponential))) := differential_coordinate_criterion (polynomial_matrix_data_1.trans abv_100) hz
  have hz3 : X.DifferentialCoordinateSystem z (G (2 * s + 2)) := differential_coordinate_criterion (h_loc_12487.trans abv_100) hz
  let x : Fin (d + 1) → X.K := fun b => y b.succ
  have hx0 : x 0 = 1 := by simp [x, ← hy1, Fin.succ_zero_eq_one]
  have h_loc_7303 : ∀ b, x b ≠ 0 := fun b h => Fin.succ_ne_zero b (hinj (h.trans hy0.symm))
  have h_mem_11 : gen x = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => rw [hy0]; exact zero_mem _
    | succ b => exact IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩
  have hτ : ∀ l, ∃ b, x b = X.τ l := by
    intro l
    have hT : T l ≠ 0 := by
      intro h
      apply hS.1.ne_zero l
      rw [← hyT]
      simp [h, hy0]
    exact ⟨(T l).pred hT, by simp [x, ← hyT]⟩
  have hxF : X.Inv_100 s₀ x := ⟨by have := definable_irreducible_chart_criterion.1; omega, fun b => alg_111 hss (definable_irreducible_chart_criterion.2 b.succ)⟩
  have hn : n ≤ G (s₀ + deriv_adjoint_exponential) := by have := hS.2.1; have := hb (s₀ + deriv_adjoint_exponential); omega
  have h_loc_3471 := (hF s₀ n d X x hx0 h_loc_7303 h_mem_11 hτ hxF E z coordinate_height_bound_one).resolve_left (hV _ n X E z hn hz2).1 ℓ hℓ
    (fun w => by
      obtain ⟨u, ⟨hu1, hu2⟩, hw⟩ := hfr w
      exact ⟨u, ⟨fun l => alg_111 (by omega) (hu1 l), hu2⟩,
        hw.trans (by linarith [log_bound_factorial_mono hP w (show s ≤ s₀ by omega)])⟩)
  obtain ⟨c, h_loc_24439, h_le_7693, hc⟩ := h_loc_24806 (2 * s + 2) n X E z (by have := hS.2.1; omega) hz3
  have hx1 : (z.val ∘ x) ≠ 0 := fun h => by
    have := congrFun h 0
    simp [hx0, extension_val_one] at this
  have h_loc_5629 : ∀ w : Place_1 E, 0 ≤ log (⨆ i, w.norm ((z.val ∘ x) i)) ∧
      log (⨆ i, w.norm ((z.val ∘ x) i)) ≤ c w := by
    intro w
    have h1 : 1 ≤ ⨆ i, w.norm ((z.val ∘ x) i) := by
      have h0 : w.norm ((z.val ∘ x) 0) = 1 := by simp [hx0, extension_val_one, place_norm_map_one]
      exact h0 ▸ le_ciSup (f := fun i => w.norm ((z.val ∘ x) i)) (Set.finite_range _).bddAbove 0
    refine ⟨Real.log_nonneg h1, ?_⟩
    rw [Real.log_le_iff_le_exp (by linarith)]
    refine ciSup_le fun i => ?_
    rcases ((hP E).1 w ((z.val ∘ x) i) 0).2.2.1.eq_or_lt with h0 | hpos
    · rw [← h0]; exact (Real.exp_pos _).le
    · rw [← Real.log_le_iff_le_exp hpos]
      exact (hc w).2 _ (definable_irreducible_chart_criterion.2 i.succ)
  have h_le_1965 : logHeight (z.val ∘ x) ≤ ∑ᶠ w, c w := by
    rw [(hP E).2.2.2.2 (Fin (d + 1)) (z.val ∘ x) hx1]
    refine finsum_le_finsum (h_loc_24439.subset fun w hw => ?_) h_loc_24439 fun w => (h_loc_5629 w).2
    simp only [Function.mem_support] at hw ⊢
    intro h_loc_8932
    exact hw (le_antisymm (h_loc_8932 ▸ (h_loc_5629 w).2) (h_loc_5629 w).1)
  have h_le_4142 : 0 ≤ ∑ᶠ w, c w := finsum_nonneg fun w => (hc w).1
  have h_mem_2016 : (0 : ℝ) < G (2 * s + 2) := by exact_mod_cast (Nat.zero_lt_of_lt h_lt_1250)
  have hdr : (deriv_adjoint_exponential : ℝ) ≤ s := by exact_mod_cast hd
  have h_loc_17854 : 0 ≤ (deriv_adjoint_exponential : ℝ) + X.height_1 z := by
    by_contra hneg
    have hneg := not_le.mp hneg
    have : (G (2 * s + 2) : ℝ) * (deriv_adjoint_exponential + X.height_1 z) < 0 := mul_neg_of_pos_of_neg h_mem_2016 hneg
    linarith
  have h_loc_6152 : ((s₀ : ℕ) : ℝ) = (s + 1) * G (2 * s + 2) := by simp [hs₀]
  have hlo_102 : 1 / ((s₀ : ℝ) + 1) * logHeight (z.val ∘ x) ≤ X.height_1 z / (s + 1) + deriv_adjoint_exponential := by
    have hpos : (0 : ℝ) < (s + 1) * G (2 * s + 2) := by positivity
    calc 1 / ((s₀ : ℝ) + 1) * logHeight (z.val ∘ x)
        ≤ 1 / ((s₀ : ℝ) + 1) * (G (2 * s + 2) * (deriv_adjoint_exponential + X.height_1 z)) := by
          apply mul_le_mul_of_nonneg_left (h_le_1965.trans h_le_7693) (by positivity)
      _ ≤ 1 / ((s + 1) * G (2 * s + 2)) * (G (2 * s + 2) * (deriv_adjoint_exponential + X.height_1 z)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [h_loc_6152]
          exact one_div_le_one_div_of_le hpos (by linarith)
      _ = (deriv_adjoint_exponential + X.height_1 z) / (s + 1) := by field_simp
      _ ≤ X.height_1 z / (s + 1) + deriv_adjoint_exponential := by
          rw [add_div, add_comm]
          have : (deriv_adjoint_exponential : ℝ) / (s + 1) ≤ deriv_adjoint_exponential :=
            div_le_self (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
          linarith
  have hconst : (deriv_adjoint_exponential : ℝ) + G (s₀ + deriv_adjoint_exponential) ≤ G' s := by exact_mod_cast h_le_488.trans abv_100
  linarith
