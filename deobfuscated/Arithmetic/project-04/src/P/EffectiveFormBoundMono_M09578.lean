import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.InvariantSiegelFamily_M40294

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1

namespace integral_valuation_condition_of_polynomial

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

theorem alg_111 {ι K : Type} [CommRing K] {y : ι → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  unfold Alg_102 Exceptional_1 at *
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

theorem invariant_siegel_family_mono_2 {d : ℕ} (X : CharZeroCoordinateData d) {s s' N : ℕ} {e : Fin N → X.K} (h : s ≤ s') (he : X.Inv_100 s e) :
    X.Inv_100 s' e := by
  unfold CharZeroCoordinateData.Inv_100 at *
  exact ⟨he.1.trans h, fun i => alg_111 h (he.2 i)⟩

theorem arithmetic_chart_size_mono {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : s ≤ s') (hO : ArithmeticChartSizeBound s τ O) : ArithmeticChartSizeBound s' τ O := by
  unfold ArithmeticChartSizeBound at *
  obtain ⟨z, hz, hs, hu⟩ := hO
  exact ⟨z, hz, fun i => alg_111 h (hs i), hu⟩

theorem valuation_subrings_agree_mono {d : ℕ} (X : CharZeroCoordinateData d) {s s' : ℕ} {b : X.K} {S : Set X.K} (h : s ≤ s')
    (hb : X.valuation_subrings_agree_at s b S) : X.valuation_subrings_agree_at s' b S := by
  unfold CharZeroCoordinateData.valuation_subrings_agree_at at *
  obtain ⟨O, l, hO, hl, hbl, hS⟩ := hb
  exact ⟨O, l, arithmetic_chart_size_mono h hO, alg_111 h hl, hbl, hS⟩

theorem coordinate_ne_zero_2 {d : ℕ} (X : CharZeroCoordinateData d) (i : Fin X.n) : X.τ i ≠ 0 :=
  X.basis.1.ne_zero i

theorem scale_error_le_fourth_pow {d : ℕ} (X : CharZeroCoordinateData d) : X.n ≤ d + 2 := by
  have hT : Function.Injective X.T := Function.Injective.of_comp X.basis.1.injective
  simpa using Fintype.card_le_of_injective X.T hT

theorem valuation_coordinate_eq_one {d : ℕ} (X : CharZeroCoordinateData d) {O : ValuationSubring X.K} (hO : X.Num_100 O) (i : Fin X.n) :
    O.valuation (X.τ i) = 1 := by
  unfold CharZeroCoordinateData.Num_100 at hO
  have hT : X.T i ≠ 0 := by
    intro h
    apply coordinate_ne_zero_2 X i
    simp [CharZeroCoordinateData.τ, h, X.zero]
  have := hO.2 (X.T i) 0 hT
  rwa [X.zero, sub_zero] at this

theorem coordinate_size_bound {d : ℕ} (X : CharZeroCoordinateData d) (i : Fin X.n) : Alg_102 2 X.τ (X.τ i) := by
  unfold Alg_102 Exceptional_1
  refine ⟨MvPolynomial.X none + -MvPolynomial.X (some i), ?_, ?_, ?_⟩
  · rw [← sub_eq_add_neg, sub_ne_zero]
    exact fun h => Option.some_ne_none i (MvPolynomial.X_injective h).symm
  · have h1 := (bombieri_lang_height_conjecture_holds_1 (Option (Fin X.n)) (Option (Fin X.n)) 0 0 0 0).2.2.1
    have hn := (bombieri_lang_height_conjecture_holds_1 (Option (Fin X.n)) (Option (Fin X.n)) 1 0
      (MvPolynomial.X (some i)) 0).2.2.2.2.1 (h1 (some i))
    exact (bombieri_lang_height_conjecture_holds_1 (Option (Fin X.n)) (Option (Fin X.n)) 1 0 (MvPolynomial.X none)
      (-MvPolynomial.X (some i)) ).2.2.2.2.2.1 (h1 none) hn
  · simp

theorem invariant_siegel_family_coordinates {d s : ℕ} (X : CharZeroCoordinateData d) (hy : X.Inv_100 s X.y) : X.Inv_100 s X.τ := by
  unfold CharZeroCoordinateData.Inv_100 at *
  exact ⟨(scale_error_le_fourth_pow X).trans hy.1, fun i => alg_111 (by omega) (coordinate_size_bound X i)⟩

theorem derivation_height_eq_inverse_product {d : ℕ} (X : CharZeroCoordinateData d) : derivation_height X.D X.τ = ∏ i, (X.τ i)⁻¹ := by
  unfold derivation_height
  have : (Matrix.of fun a i => X.D a (X.τ i) / X.τ i) = Matrix.diagonal fun i => (X.τ i)⁻¹ := by
    ext a i
    rw [Matrix.of_apply, X.dual a i, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; simp
    · simp
  rw [this, Matrix.det_diagonal]

theorem derivation_height_valuation_one {d : ℕ} (X : CharZeroCoordinateData d) {O : ValuationSubring X.K} (hO : X.Num_100 O) :
    O.valuation (derivation_height X.D X.τ) = 1 := by
  rw [derivation_height_eq_inverse_product, map_prod]
  exact Finset.prod_eq_one fun i _ => by rw [map_inv₀, valuation_coordinate_eq_one X hO i, inv_one]

theorem uniformizer_power_comparison {K : Type} [Field K] {O : ValuationSubring K} {k : ℕ} {π a a' : K} (uniformizer_ne_zero_1 : π ≠ 0)
    (h_loc_6046 : O.valuation π ≤ 1) (h_ne_zero_475 : 0 < k → O.valuation π < 1) (hk : 1 ≤ O.valuation (π ^ k * a))
    (ha' : a' ≠ 0) (hlt : O.valuation a < O.valuation a') :
    ∃ π' : K, π' ≠ 0 ∧ O.valuation π' ≤ 1 ∧ O.valuation π' < 1 ∧
      1 ≤ O.valuation (π' ^ (k + 1) * a') := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [mul_zero, map_zero] at hk
    exact absurd hk (not_le.mpr zero_lt_one)
  set ρ := a / a' with hρ
  have h_loc_21011 : a = ρ * a' := by rw [hρ, div_mul_cancel₀ _ ha']
  have h_lt_505 : ρ ≠ 0 := div_ne_zero ha ha'
  have h_le_5827 : O.valuation ρ < 1 := by
    by_contra hc
    rw [not_lt] at hc
    apply (not_le.mpr hlt)
    rw [h_loc_21011, map_mul]
    calc O.valuation a' = 1 * O.valuation a' := (one_mul _).symm
      _ ≤ O.valuation ρ * O.valuation a' := by gcongr
  rw [h_loc_21011, map_mul, map_mul, map_pow] at hk
  by_cases hc : k = 0 ∨ O.valuation π ≤ O.valuation ρ
  · refine ⟨ρ, h_lt_505, h_le_5827.le, h_le_5827, ?_⟩
    have ten_101 : O.valuation π ^ k ≤ O.valuation ρ ^ k := by
      rcases hc with rfl | hc
      · simp
      · exact pow_le_pow_left' hc k
    rw [map_mul, map_pow, pow_succ]
    calc (1 : _) ≤ O.valuation π ^ k * (O.valuation ρ * O.valuation a') := hk
      _ ≤ O.valuation ρ ^ k * (O.valuation ρ * O.valuation a') := by gcongr
      _ = O.valuation ρ ^ k * O.valuation ρ * O.valuation a' := by rw [mul_assoc]
  · rw [not_or, not_le] at hc
    refine ⟨π, uniformizer_ne_zero_1, h_loc_6046, h_ne_zero_475 (Nat.pos_of_ne_zero hc.1), ?_⟩
    rw [map_mul, map_pow, pow_succ]
    calc (1 : _) ≤ O.valuation π ^ k * (O.valuation ρ * O.valuation a') := hk
      _ ≤ O.valuation π ^ k * (O.valuation π * O.valuation a') := by gcongr; exact hc.2.le
      _ = O.valuation π ^ k * O.valuation π * O.valuation a' := by rw [mul_assoc]

end integral_valuation_condition_of_polynomial

open integral_valuation_condition_of_polynomial in
theorem integral_valuation_condition_of_polynomial : integral_valuation_extension := by
  intro G G' blo_104 hR s d L m X b O hy hL h_le_610 hms hb hO
  have hG := blo_104.1
  have hsG : ∀ k ≤ L, G^[k] s ≤ G' s := fun k hk =>
    (hG.iterate_le_size_add_mul hk le_rfl).trans ((hG.iterate_le_jump_2 (h_le_610.trans (hG.le_iterate_of_growth 99 s))).trans
      (by simpa using blo_104.2 s))
  have key : ∀ k ≤ L, X.local_function_bound_2 O L m b ∨ X.valuation_subrings_agree_at (G' s) b {f | X.IsForm_1 m f} ∨
      ∃ u : Fin X.n → X.K, X.Inv_100 (G^[k] s) u ∧ (∀ i, O.valuation (u i) = 1) ∧
        derivation_height X.D u ≠ 0 ∧ ∃ π : X.K, π ≠ 0 ∧ O.valuation π ≤ 1 ∧ (0 < k → O.valuation π < 1) ∧
          1 ≤ O.valuation (π ^ k * derivation_height X.D u) := by
    intro k hk
    induction k with
    | zero =>
      have wed_100 := derivation_height_valuation_one X hO
      refine Or.inr (Or.inr ⟨X.τ, invariant_siegel_family_coordinates X hy, valuation_coordinate_eq_one X hO, ?_, 1, one_ne_zero, by simp,
        by simp, by rw [pow_zero, one_mul, wed_100]⟩)
      intro h
      rw [h, map_zero] at wed_100
      exact zero_ne_one wed_100
    | succ k ih =>
      rcases ih (by omega) with h | h | ⟨u, hu, hu1, hu0, π, uniformizer_ne_zero_1, h_loc_6046, h_ne_zero_475, hπ⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      have hsk : s ≤ G^[k] s := hG.le_iterate_of_growth k s
      rcases hR (G^[k] s) d m X b O u (invariant_siegel_family_mono_2 X hsk hy) (hms.trans hsk) (alg_111 hsk hb)
          hO hu hu1 hu0 with hle | ⟨u', hu', h_loc_6528, hlt⟩ | hsep
      · left
        unfold CharZeroCoordinateData.local_function_bound_2
        exact ⟨u, hu1, Or.inl hle⟩
      · have h_ne_zero_415 : derivation_height X.D u' ≠ 0 := by
          intro h
          rw [h, map_zero] at hlt
          exact (not_lt.mpr zero_le) hlt
        obtain ⟨π', h0, h1, h2, h3⟩ := uniformizer_power_comparison uniformizer_ne_zero_1 h_loc_6046 h_ne_zero_475 hπ h_ne_zero_415 hlt
        refine Or.inr (Or.inr ⟨u', ?_, h_loc_6528, h_ne_zero_415, π', h0, h1, fun _ => h2, h3⟩)
        rw [Function.iterate_succ_apply']
        exact hu'
      · refine Or.inr (Or.inl (valuation_subrings_agree_mono X ?_ hsep))
        rw [← Function.iterate_succ_apply' G k s]
        exact hsG _ hk
  rcases key L le_rfl with h | h | ⟨u, -, hu1, -, π, uniformizer_ne_zero_1, -, h_ne_zero_475, hπ⟩
  · exact Or.inl h
  · exact Or.inr h
  · left
    unfold CharZeroCoordinateData.local_function_bound_2
    exact ⟨u, hu1, Or.inr ⟨π, uniformizer_ne_zero_1, h_ne_zero_475 hL, hπ⟩⟩

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
