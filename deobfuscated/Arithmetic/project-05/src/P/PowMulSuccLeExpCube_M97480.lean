module

public import P.FractionalLinearDifference_M62941

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField AbcStatement_1 w_arith.V.EffectiveForm_1 IntegralPolynomialModules

private theorem map_rational_expression {K L : Type} [Field K] [Field L] (φ : K →+* L)
    (α β γ δ z w : K) :
    φ (fractional_linear_difference α β γ δ z w) = fractional_linear_difference (φ α) (φ β) (φ γ) (φ δ) (φ z) (φ w) := by
  simp [fractional_linear_difference]

private theorem pow_mul_succ_le_exp_cube {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    3 ^ (2 * G (G g) + 1) ≤ G' g := by
  have hG := h.1
  have hb : G (G g) ≤ G^[2] g := le_rfl
  have h2 : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_majorant g)
  have h1 : 1 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.thousand_le_majorant g) (by norm_num))
  have h3 : 3 ≤ G^[4] g := le_trans (by norm_num) (hG.up (hG.thousand_le_majorant g) (by norm_num))
  exact h.le (hG.pow_le_span_bounded_monomials h3 (hG.lev_100 (hG.mat_101 h2 hb) h1)) (by norm_num)

theorem complex_number_field_condition : field_integrality_condition_1 := by
  intro G G' hL hD hC hQ hF g S p hS hp hp0 hp1 hp2
  obtain ⟨hinj, hpS, hpd⟩ := hp
  have has_matrix_derivative_at_ratio : ∀ i, distance_condition g (p i) 0 := fun i => by rw [← hp0]; exact hpd i 0
  have exists_normalized_moment_derivative : ∀ i, distance_condition g (p i) 1 := fun i => by rw [← hp1]; exact hpd i 1
  have h_loc_19071 : (0 : ℂ) ∈ S := by rw [← hp0]; exact hpS 0
  have h_loc_20897 : (1 : ℂ) ∈ S := by rw [← hp1]; exact hpS 1
  obtain ⟨F, _, _, τ, φ, h_ne_zero_193, h_loc_24441, h_arg_2968, h_loc_19600⟩ :=
    hQ g S (p 2) hS h_loc_19071 h_loc_20897 (hpS 2) hp2 (has_matrix_derivative_at_ratio 2) (exists_normalized_moment_derivative 2)
  choose q hq using fun i => Set.mem_range.mp (h_arg_2968 (hpS i))
  have hT : automorphism_set_condition_1 τ (φ ⁻¹' S) := by
    intro x hx y hy
    obtain ⟨t, hdist⟩ := hS _ hx _ hy
    refine ⟨t, φ.injective ?_⟩
    rw [map_mul, h_loc_24441, map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, hdist]
    simp
  have h_loc_17165 : ∀ i, q i ∈ φ ⁻¹' S := fun i => by
    rw [Set.mem_preimage, hq]
    exact hpS i
  have h_inj_84 : Function.Injective q := fun i j h => hinj (by rw [← hq, ← hq, h])
  have h_le_3097 : ∀ i, ht (q i) ≤ G g := fun i =>
    h_loc_19600 _ (by rw [hq]; exact has_matrix_derivative_at_ratio i) (by rw [hq]; exact exists_normalized_moment_derivative i)
  have h_loc_19040 : ∀ x ∈ φ ⁻¹' S, ht x ≤ G (G g) → ∀ i, distance_condition (G' g) (φ x) (p i) := by
    intro x hx hxh i
    have hb : (G g : ℝ) ≤ G (G g) := by exact_mod_cast (hL.1.weight_lt_of_boundary_bound _).le
    obtain ⟨t, hdist⟩ := hS _ hx _ (hpS i)
    rw [← hq i]
    refine (hD F τ φ h_loc_24441 _ x (q i) hxh ((h_le_3097 i).trans hb) ⟨t, ?_⟩).mono (pow_mul_succ_le_exp_cube hL g)
    rw [Complex.dist_eq, hq, hdist]
  rcases hF (G g) F τ (φ ⁻¹' S) q h_ne_zero_193 hT h_inj_84 h_loc_17165 h_le_3097 with
    szp_100 | ⟨α, β, γ, δ, eva_108, ⟨e, he⟩, hoff⟩
  · left
    intro z hz i
    obtain ⟨x, rfl⟩ := h_arg_2968 hz
    exact h_loc_19040 x hz (szp_100 x hz) i
  right
  have hme_100 : ∀ x, fractional_linear_difference α β γ δ x (τ x) = 0 →
      fractional_linear_difference (φ α) (φ β) (φ γ) (φ δ) (φ x) (starRingEnd ℂ (φ x)) = 0 := fun x h => by
    rw [← h_loc_24441, ← map_rational_expression, h, map_zero]
  have hne' : φ α ≠ 0 ∨ φ β ≠ 0 ∨ φ γ ≠ 0 ∨ φ δ ≠ 0 := by
    simpa only [map_ne_zero] using eva_108
  have hei_103 : φ (q (e 0)) ≠ φ (q (e 1)) := fun h => by
    simpa using e.injective (h_inj_84 (φ.injective h))
  obtain ⟨Γ, hΓ, hon⟩ := hC _ _ _ _ _ _ hne' hei_103 (hme_100 _ (he 0)) (hme_100 _ (he 1))
  refine ⟨Γ, hΓ, ⟨e, fun k => ?_⟩, ?_⟩
  · rw [← hq]
    exact hon _ (hme_100 _ (he k))
  · rintro z ⟨hz, h_arg_3578⟩ i
    obtain ⟨x, rfl⟩ := h_arg_2968 hz
    exact h_loc_19040 x hz (hoff x hz fun h => h_arg_3578 (hon _ (hme_100 x h))) i

end Corollaries_1.NumberFieldPolynomials_4
