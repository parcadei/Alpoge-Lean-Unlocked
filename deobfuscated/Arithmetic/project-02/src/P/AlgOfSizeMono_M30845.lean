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

namespace valuation_integrality_of_polynomial

theorem alg_111 {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨P, hP, hb, h0⟩ := hx
  exact ⟨P, hP, (bombieri_lang_height_conjecture_holds_1 _ Empty g g' P P).1 h hb, h0⟩

theorem valuation_aeval_le_pow_total_degree_1 {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} (τ : Fin n → K)
    (l : Fin n) (hτ : ∀ k, k ≠ l → τ k ∈ O) (hl : 1 ≤ O.valuation (τ l))
    (P : MvPolynomial (Fin n) ℤ) :
    O.valuation (aeval τ P) ≤ O.valuation (τ l) ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff]
    simp
  have h2 : ∏ i ∈ d.support, O.valuation (τ i ^ d i) ≤
      O.valuation (τ l) ^ P.totalDegree := by
    calc ∏ i ∈ d.support, O.valuation (τ i ^ d i)
        ≤ ∏ i ∈ d.support, O.valuation (τ l) ^ d i := by
          apply Finset.prod_le_prod
          intro i _
          rw [map_pow]
          apply pow_le_pow_left'
          by_cases hi : i = l
          · rw [hi]
          · exact ((O.valuation_le_one_iff _).2 (hτ i hi)).trans hl
      _ = O.valuation (τ l) ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_right₀ hl (le_totalDegree hd)
  calc _ ≤ 1 * O.valuation (τ l) ^ P.totalDegree := mul_le_mul' h1 h2
    _ = _ := one_mul _

end valuation_integrality_of_polynomial

theorem valuation_integrality_of_polynomial : integral_valuation_descent := by
  intro hPL G G' h_le_8207 h_loc_2020 h_loc_2886 h_loc_24474 g d m X hy hm
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_le_2911⟩ := h_loc_2886 g d X hy
  have hG : Num_100 G := h_le_8207.1
  have hg₁ : g ≤ g * G g := Nat.le_mul_of_pos_right g (by have := hG.weight_lt_of_boundary_bound g; omega)
  have hy₁ : X.Inv_100 (g * G g) X.y :=
    ⟨hy.1.trans hg₁, fun i => valuation_integrality_of_polynomial.alg_111 hg₁ (hy.2 i)⟩
  obtain ⟨N, e, he, hlo_136⟩ := h_loc_24474 (g * G g) d X hy₁
  have h_le_4907 : ∀ i, X.τ i ≠ 0 := fun i => X.basis.1.ne_zero i
  have hc : aeval X.τ H ≠ 0 := by
    rw [← MvPolynomial.aeval_map_algebraMap ℚ]
    intro h0
    apply h_ne_zero_173
    have := (injective_iff_map_eq_zero _).1 X.basis.1 _ h0
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using this)
  have key : ∀ f, X.IsForm_1 m f → ∀ l O, dominant_after_coordinate_inversion X.τ l O →
      aeval X.τ H ^ m * f / X.τ l ^ (g * G g) ∈ O := by
    intro f hf l O hO
    obtain ⟨height_ratio_le, exh_100⟩ := (hPL d X O).2 l hO
    obtain ⟨u, -, hu⟩ := hf O height_ratio_le
    have hf1 : O.valuation f ≤ 1 :=
      hu.trans (pow_le_one' ((O.valuation_le_one_iff _).2 (exh_100 u)) m)
    obtain ⟨⟨-, hz⟩, h_le_1280, -⟩ := hO 0
    have h_loc_11977 : ∀ k, k ≠ l → X.τ k ∈ O := fun k hk => by
      simpa [Function.update_of_ne hk] using hz k
    have h_lt_139 : O.valuation (X.τ l)⁻¹ < 1 := by simpa using h_le_1280
    have hl : 1 ≤ O.valuation (X.τ l) := le_of_lt ((Valuation.one_lt_val_iff _ (h_le_4907 l)).2 h_lt_139)
    have hH := valuation_integrality_of_polynomial.valuation_aeval_le_pow_total_degree_1 O X.τ l h_loc_11977 hl H
    have exists_weighted_homogeneous_monic_relation : H.totalDegree * m ≤ g * G g := by
      rw [Nat.mul_comm g]; exact Nat.mul_le_mul h_loc_24104.1 hm
    have hle : O.valuation (aeval X.τ H) ^ m * O.valuation f ≤
        O.valuation (X.τ l) ^ (g * G g) :=
      calc _ ≤ (O.valuation (X.τ l) ^ H.totalDegree) ^ m * 1 :=
            mul_le_mul' (pow_le_pow_left' hH m) hf1
        _ = O.valuation (X.τ l) ^ (H.totalDegree * m) := by rw [mul_one, pow_mul]
        _ ≤ _ := pow_le_pow_right₀ hl exists_weighted_homogeneous_monic_relation
    rw [← O.valuation_le_one_iff, map_div₀, map_mul, map_pow, map_pow]
    have hpos : 0 < O.valuation (X.τ l) ^ (g * G g) :=
      lt_of_lt_of_le zero_lt_one (one_le_pow₀ hl)
    exact (div_le_one₀ hpos).2 hle
  set c := aeval X.τ H ^ m with h_arg_12545
  have hc' : c ≠ 0 := pow_ne_zero _ hc
  let E : FinitelyIndexedField := FinitelyIndexedField.mk (K := X.K) (τ := Fin X.n) X.τ X.basis.1
  have h_mem_1466 : Pol_100.integral_subfield_condition_1 G := h_loc_2020.1
  have h_loc_22492 : Pol_100.is_adapted_family G := h_loc_2020.2.1
  have h_mem_2368 : ∀ k, Alg_102 (G (g * G g)) X.τ (X.τ k) := fun k =>
    (h_mem_1466 E (g * G g) (X.y 0) (X.y 0) (hy₁.2 0) (hy₁.2 0)).2.2.2.2.1 k
  have evr_100 : G g ≤ G^[1] g := le_rfl
  have exi_122 : g ≤ G^[1] g := hG.le_iterate_of_growth 1 g
  have blm_100 : g * G g ≤ G^[2] g := hG.mat_101 exi_122 evr_100
  have def_100 : G (g * G g) ≤ G^[3] g := hG.apply_le_iterate_succ blm_100
  have par_102 : G (G (g * G g)) ≤ G^[4] g := hG.apply_le_iterate_succ def_100
  have weight_le : Bounded_1 (G (g * G g)) (H ^ m) := by
    have := (bombieri_lang_height_conjecture_holds_1 _ Empty (G g) 0 H H).2.2.2.2.2.2.2.1 h_loc_24104 m
    refine (bombieri_lang_height_conjecture_holds_1 _ Empty _ _ (H ^ m) (H ^ m)).1 ?_ this
    calc m * G g ≤ g * G g := Nat.mul_le_mul_right _ hm
      _ ≤ G (g * G g) := (hG.weight_lt_of_boundary_bound _).le
  refine ⟨N, fun i => e i * c⁻¹,
    ⟨he.1.trans ((hG.le_iterate_of_growth 0 _).trans ?_), fun i => ?_⟩, ?_⟩
  · exact h_le_8207.le (i := 3) def_100 (by norm_num)
  · let w : Option (Fin X.n) → X.K := fun o => o.elim (e i) X.τ
    have hw : ∀ o, Alg_102 (G (g * G g)) E.y (w o) := by
      intro o; cases o with
      | none => exact he.2 i
      | some k => exact h_mem_2368 k
    have hq : Quo_100 (G (g * G g)) w (e i * c⁻¹) := by
      refine ⟨MvPolynomial.X none, rename some (H ^ m), ?_, 
        (bombieri_lang_height_conjecture_holds_1 (Fin X.n) (Option (Fin X.n)) (G (g * G g)) 0 (H ^ m)
          (H ^ m)).2.2.2.2.2.2.2.2.2.1
          weight_le some,
        ?_, ?_⟩
      · have h1 := (bombieri_lang_height_conjecture_holds_1 (Option (Fin X.n)) Empty 0 0 0 0).2.2.1 none
        exact (bombieri_lang_height_conjecture_holds_1 _ Empty 1 _ (MvPolynomial.X none) (MvPolynomial.X none)).1
          (by have := hG.weight_lt_of_boundary_bound (g * G g); omega) h1
      · rw [aeval_rename]; simpa [w, Function.comp_def, h_arg_12545] using hc'
      · rw [aeval_rename, MvPolynomial.aeval_X]
        have : aeval (w ∘ some) (H ^ m) = c := by simp [w, Function.comp_def, h_arg_12545]
        rw [this]; simp [w]; field_simp
    have := (h_loc_22492 E (G (g * G g)) (Option (Fin X.n))).1 w (e i * c⁻¹) hw hq
    exact valuation_integrality_of_polynomial.alg_111 (h_le_8207.le (i := 4) par_102 (by norm_num)) this
  · intro f hf
    have hx := hlo_136 (c * f) (h_le_2911 m f hf) (key f hf)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨a, ?_⟩
    have : f = (c * f) * c⁻¹ := by field_simp
    rw [this, ← ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
