import P.ModelLiftingPrinciples_M96740
import P.ContinuousRootFactorization_M72413
import P.OrderedCentersOfSeparation_M56005
import P.ExistsPolynomialSpecialization_M86375

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
open Order FiniteGroupBounds Complex

private theorem ordered_root_germ_action (hH : commute_and_diagonal_germ) {d : ℕ} (R : OrderedRootData d) (x : ℝ × ℝ → Isn_100 d) (hx : Continuous x)
    (h₁ : Function.Periodic x (2 * Real.pi, 0)) (h₂ : Function.Periodic x (0, 2 * Real.pi))
    (g : MulAut (Order.DirectionalValuationData d)) (hg : DifferentiablePointGerm R.K (fun θ => x (θ, θ)) g) :
    ∃ g₁ g₂, DifferentiablePointGerm R.K (fun θ => x (θ, 0)) g₁ ∧ DifferentiablePointGerm R.K (fun θ => x (0, θ)) g₂ ∧ g = g₂ * g₁ := by
  have H := hH (Isn_100 d) (MulAut (Order.DirectionalValuationData d)) R.K R.cocycle
  obtain ⟨g₁, hg₁⟩ := (H.1 (fun θ => x (θ, 0)) (hx.comp (by fun_prop))).1.exists
  obtain ⟨g₂, hg₂⟩ := (H.1 (fun θ => x (0, θ)) (hx.comp (by fun_prop))).1.exists
  refine ⟨g₁, g₂, hg₁, hg₂, ?_⟩
  have hd := (H.2 x g₁ g₂ hx h₁ h₂ hg₁ hg₂).2
  exact (H.1 (fun θ => x (θ, θ)) (hx.comp (by fun_prop))).1.unique hg hd

private theorem exists_continuous_root_factorization (hN : analytic_differentiation_condition) {E : Type} [TopologicalSpace E] {d : ℕ}
    (Z : E → Fin d → ℂ) (int_109 : Continuous Z) (hinj : ∀ t, Function.Injective (Z t)) :
    ∃ x : E → Isn_100 d, Continuous x ∧ ∀ t, monic_of_monic_specializations (x t).1 = ∏ i, (X - C (Z t i)) := by
  obtain ⟨-, -, ⟨v, wed_100, h_monic_17⟩, -, -⟩ := hN d 0
  refine ⟨fun t => ⟨v (Z t), ?_⟩, ?_, fun t => h_monic_17 (Z t)⟩
  · show (monic_of_monic_specializations (v (Z t))).Separable
    rw [h_monic_17]
    exact separable_prod_X_sub_C_iff.mpr (hinj t)
  · exact ((continuousOn_univ.mp wed_100.continuousOn).comp int_109).subtype_mk _

private theorem exp_nat_mul_add_two_pi (m : ℕ) (a : ℝ) :
    exp (m * ((a + 2 * Real.pi : ℝ) : ℂ) * I) = exp (m * (a : ℂ) * I) := by
  have : (m : ℂ) * ((a + 2 * Real.pi : ℝ) : ℂ) * I = m * (a : ℂ) * I + (m : ℂ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [this, exp_add, exp_nat_mul_two_pi_mul_I, mul_one]

theorem polynomial_continuity_bound_2 : iteration_condition := by
  intro hH hN hC hB d R y hy hinj twisted_real_part_cosine_bound
  obtain ⟨ω, hω⟩ := AnalyticContinuity_12.exists_additive_lp_isometry y hy hinj twisted_real_part_cosine_bound
  refine ⟨ω, hω.mono fun r hr => ?_⟩
  obtain ⟨L, H, ρ, hL, hle_101, hHL, hY⟩ := hr
  intro m x g h_monic_17 h_loc_23680
  obtain ⟨Y, h_mem_1528, h_mem_1290, h_exists_169, prime_measure_eq_2, h_le_928⟩ := hY m
  have hmi : ∀ a b : Isn_100 d, monic_of_monic_specializations a.1 = monic_of_monic_specializations b.1 → a = b :=
    fun a b h => Subtype.ext ((hN d b.1).2.2.2.1 a.1 h)
  have h_lt_32 : ∀ l < L, ∀ x' : ℝ → Isn_100 d, (∀ θ, monic_of_monic_specializations (x' θ).1 = ∏ i, (X - C (Y l θ i))) →
      ∀ g', DifferentiablePointGerm R.K x' g' → ∃ (g₁ g₂ : MulAut (Order.DirectionalValuationData d)) (x₂ : ℝ → Isn_100 d), Continuous x₂ ∧
        (∀ θ, monic_of_monic_specializations (x₂ θ).1 = ∏ i, (X - C (Y (l + 1) θ i))) ∧ DifferentiablePointGerm R.K x₂ g₂ ∧ g' = g₂ * g₁ ∧
        ∃ col : Fin d → ℕ, Monotone col ∧ preserves_valuation_coloring col m g₁ ∧ ∀ p q i j, R.y (x' 0) p = Y l 0 i →
          R.y (x' 0) q = Y l 0 j → (col p = col q ↔ H (l + 1) i = H (l + 1) j) := by
    intro l hl x' hr' g' hg'
    have h_loc_18130 : l ≤ L := hl.le
    set T : ℝ × ℝ → Fin d → ℂ := fun θ =>
      H (l + 1) + exp (m * ((θ.1 - θ.2 : ℝ) : ℂ) * I) • (Y l θ.2 - H (l + 1)) with hT
    have hme_102 : Continuous T := by
      have := h_exists_169 l
      fun_prop
    have h_loc_13634 : ∀ θ i, ‖T θ i - H (l + 1) i‖ ≤ ρ l i := by
      intro θ i
      have h1 := ((h_le_928 l h_loc_18130 θ.2).2 i).1
      simp only [hT, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left, norm_mul]
      rw [show (m : ℂ) * ((θ.1 - θ.2 : ℝ) : ℂ) * I = ((m * (θ.1 - θ.2) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact h1
    have hTi : ∀ θ, Function.Injective (T θ) := by
      intro θ i j hij
      by_contra eva_108
      by_cases hh : H (l + 1) i = H (l + 1) j
      · apply eva_108
        apply (h_le_928 l h_loc_18130 θ.2).1
        have := hij
        simp only [hT, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hh, add_right_inj] at this
        have he := Complex.exp_ne_zero (m * ((θ.1 - θ.2 : ℝ) : ℂ) * I)
        have := mul_left_cancel₀ he this
        linear_combination this
      · have hs := ((h_le_928 l h_loc_18130 θ.2).2 i).2 j hh
        have hi := h_loc_13634 θ i
        have hj := h_loc_13634 θ j
        have real_imag_entry_realizations := (Complex.abs_re_le_norm (T θ i - H (l + 1) i))
        have rj := (Complex.abs_re_le_norm (T θ j - H (l + 1) j))
        rw [Complex.sub_re] at real_imag_entry_realizations rj
        rw [hij] at real_imag_entry_realizations hi
        rcases hs with hs | hs <;> · rw [abs_le] at real_imag_entry_realizations rj; linarith
    obtain ⟨complex_cross_ratio, h_loc_6446, h_mem_771⟩ := exists_continuous_root_factorization hN T hme_102 hTi
    have hdiag : x' = fun θ => complex_cross_ratio (θ, θ) := by
      funext θ
      apply hmi
      rw [hr', h_mem_771]
      simp [hT]
    have hper : ∀ a b : ℝ, complex_cross_ratio (a + 2 * Real.pi, b) = complex_cross_ratio (a, b) ∧ complex_cross_ratio (a, b + 2 * Real.pi) = complex_cross_ratio (a, b) := by
      intro a b
      constructor <;> apply hmi <;> rw [h_mem_771, h_mem_771]
      · have : T (a + 2 * Real.pi, b) = T (a, b) := by
          simp only [hT]
          rw [show a + 2 * Real.pi - b = (a - b) + 2 * Real.pi by ring, exp_nat_mul_add_two_pi]
        rw [this]
      · have : T (a, b + 2 * Real.pi) = T (a, b) := by
          simp only [hT]
          rw [prime_measure_eq_2 l b, ← exp_nat_mul_add_two_pi m (a - (b + 2 * Real.pi)),
            show a - (b + 2 * Real.pi) + 2 * Real.pi = a - b by ring]
        rw [this]
    obtain ⟨g₁, g₂, hg₁, hg₂, rfl⟩ := ordered_root_germ_action hH R complex_cross_ratio h_loc_6446
      (fun ⟨a, b⟩ => by simpa [Prod.mk_add_mk] using (hper a b).1)
      (fun ⟨a, b⟩ => by simpa [Prod.mk_add_mk] using (hper a b).2) g' (hdiag ▸ hg')
    refine ⟨g₁, g₂, fun θ => complex_cross_ratio (0, θ), h_loc_6446.comp (by fun_prop), fun θ => ?_, hg₂, rfl, ?_⟩
    · rw [h_mem_771, h_mem_1290]
      congr 1; funext i; congr 2
      simp only [hT]
      congr 3
      push_cast; ring
    · have hsep : ∀ i j, H (l + 1) i ≠ H (l + 1) j →
          (H (l + 1) i).re + ‖Y l 0 i - H (l + 1) i‖ < (H (l + 1) j).re - ‖Y l 0 j - H (l + 1) j‖ ∨
          (H (l + 1) j).re + ‖Y l 0 j - H (l + 1) j‖ < (H (l + 1) i).re - ‖Y l 0 i - H (l + 1) i‖ := by
        intro i j hij
        have hs := ((h_le_928 l h_loc_18130 0).2 i).2 j hij
        have hi := ((h_le_928 l h_loc_18130 0).2 i).1
        have hj := ((h_le_928 l h_loc_18130 0).2 j).1
        rcases hs with hs | hs
        · left; linarith
        · right; linarith
      have h_loc_21134 : ∀ θ : ℝ, monic_of_monic_specializations (complex_cross_ratio (θ, 0)).1 =
          ∏ i, (X - C (H (l + 1) i + exp (m * θ * I) * (Y l 0 i - H (l + 1) i))) := by
        intro θ
        rw [h_mem_771]
        congr 1; funext i; congr 2
        simp [hT]
      obtain ⟨col, hcol, hlo_166, hrel⟩ := PolynomialMapContinuity.ordered_centers_of_separation hB R (fun θ => complex_cross_ratio (θ, 0)) (Y l 0) (H (l + 1)) m g₁
        (h_loc_6446.comp (by fun_prop)) (h_le_928 l h_loc_18130 0).1 hsep h_loc_21134 hg₁
      refine ⟨col, hcol, hlo_166, fun p q i j hp hq => ?_⟩
      have h_loc_19828 : x' 0 = complex_cross_ratio (0, 0) := by rw [hdiag]
      rw [h_loc_19828] at hp hq
      exact hrel p q i j hp hq
  have h_le_4755 : ∀ k, k ≤ L → ∀ x' : ℝ → Isn_100 d, Continuous x' →
      (∀ θ, monic_of_monic_specializations (x' θ).1 = ∏ i, (X - C (Y (L - k) θ i))) → ∀ g', DifferentiablePointGerm R.K x' g' →
      ∃ smooth_exterior_expression : List (MulAut (Order.DirectionalValuationData d)), (∀ ψ ∈ smooth_exterior_expression, ∃ col', Monotone col' ∧ preserves_valuation_coloring col' m ψ) ∧
        g' = smooth_exterior_expression.prod := by
    intro k
    induction k with
    | zero =>
      intro _ x' hx' hr' g' hg'
      refine ⟨[], by simp, ?_⟩
      simp only [List.prod_nil]
      exact ContinuousPolynomialEvaluation.continuous_root_factorization hC R x' (Y L) (H (L + 1)) (ρ L) g' hx' (by simpa using hr')
        (fun θ i => ((h_le_928 L le_rfl θ).2 i).1)
        (fun i j hij => ((h_le_928 L le_rfl 0).2 i).2 j (hHL.ne hij)) hg'
    | succ k ih =>
      intro hk x' _ hr' g' hg'
      obtain ⟨g₁, g₂, x₂, hx₂, hr₂, hg₂, rfl, col, hcol, hlo_166, -⟩ := h_lt_32 (L - (k + 1)) (by omega) x' hr' g' hg'
      obtain ⟨smooth_exterior_expression, h_arg_10021, rfl⟩ := ih (by omega) x₂ hx₂
        (by rw [show L - k = L - (k + 1) + 1 by omega]; exact hr₂) g₂ hg₂
      refine ⟨smooth_exterior_expression ++ [g₁], fun ψ hψ => ?_, by simp [List.prod_append]⟩
      rcases List.mem_append.1 hψ with h | h
      · exact h_arg_10021 ψ h
      · rw [List.mem_singleton.1 h]; exact ⟨col, hcol, hlo_166⟩
  have hr0 : ∀ θ, monic_of_monic_specializations (x θ).1 = ∏ i, (X - C (Y 0 θ i)) := fun θ => by rw [h_mem_1528]; exact h_monic_17 θ
  obtain ⟨g₁, g₂, x₂, hx₂, hr₂, hg₂, rfl, col, hcol, hlo_166, hrel⟩ := h_lt_32 0 hL x hr0 g h_loc_23680
  obtain ⟨smooth_exterior_expression, h_arg_10021, rfl⟩ := h_le_4755 (L - 1) (by omega) x₂ hx₂
    (by rw [show L - (L - 1) = 0 + 1 by omega]; exact hr₂) g₂ hg₂
  refine ⟨col, g₁, smooth_exterior_expression, rfl, hcol, hlo_166, h_arg_10021, fun p q i j hp hq => ?_⟩
  have hz : Y 0 0 = y (circleMap 0 r ω) := by rw [h_mem_1528]; simp
  rw [← hz] at hp hq
  rw [hrel p q i j hp hq, hle_101]

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
