import P.ShiftedPolynomialRelations_M75211

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open NumberField Module w_arith.translated_modular_norm w_arith.AllDegreesForm_1

namespace small_bezout_coefficients
variable {F : Type} [Field F] [NumberField F]

theorem infinite_place_apply_le_house_1 (x : F) (w : InfinitePlace F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  have h2 : ‖w.embedding x‖ ≤ ‖canonicalEmbedding F x‖ := by simpa using h
  exact h2

theorem house_le_of_forall_le (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have e : (canonicalEmbedding F x) φ = φ x := by simp
  rw [e]
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

theorem log_height_le_log_add_log {x : 𝓞 F} {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ C * K) : lie_hom_of_commutator x ≤ Real.log C + Real.log K := by
  unfold lie_hom_of_commutator
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (by nlinarith) (house_le_of_forall_le _ (by positivity) h))

theorem log_degree_bound_le_height_constant (hμ : 2 ≤ degree_exponential_bound F) : Real.log (degree_exponential_bound F) ≤ number_field_height_constant_1 F :=
  Real.log_le_log (by linarith) (by linarith)

omit [NumberField F] in
theorem infinite_place_mul (w : InfinitePlace F) (x y : F) : w (x * y) = w x * w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_mul, norm_mul]

theorem finite_place_sub_le_max_2 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

end small_bezout_coefficients

open small_bezout_coefficients in
theorem small_bezout_coefficients_of_independence (hR : integral_basis_independence_condition) (hC : shifted_polynomial_field_degree_condition) : small_bezout_coefficients := by
  intro F _ _ β ζ s₀ φ hζ hφ hw
  obtain ⟨c, hc⟩ := hR F ζ φ hφ
  have hμ : 2 ≤ degree_exponential_bound F := (hC F).2.1
  have exh_100 := log_degree_bound_le_height_constant hμ
  refine ⟨ζ - c * φ, c * β, by rw [← hζ]; ring, ?_, ?_⟩
  · have h := log_height_le_log_add_log (x := ζ - c * φ) (by linarith) (le_max_left 1 (house (φ : F))) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left ((infinite_place_apply_le_house_1 _ w).trans (le_max_right _ _)) (by linarith))
    have e : lie_hom_of_commutator φ = Real.log (max 1 (house (φ : F))) := rfl
    linarith
  · have hM : ∀ w : InfinitePlace F, w ((c * β : 𝓞 F) : F) ≤
        (3 * degree_exponential_bound F) * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) := by
      intro w
      have h1 := hw w
      have hs := (infinite_place_apply_le_house_1 (s₀ : F) w).trans (le_max_right 1 _)
      have hb := (infinite_place_apply_le_house_1 (β : F) w).trans (le_max_right 1 _)
      have hs1 := le_max_left 1 (house (s₀ : F))
      have hb1 := le_max_left 1 (house (β : F))
      have hrel : ((c * β : 𝓞 F) : F) * φ = (s₀ : F) - ((ζ - c * φ : 𝓞 F) : F) * β := by
        rw [← hζ]; push_cast; ring
      have height_bound_prod := infinite_place_mul w ((c * β : 𝓞 F) : F) (φ : F)
      rw [hrel] at height_bound_prod
      have hsub := finite_place_sub_le_max_2 w (s₀ : F) (((ζ - c * φ : 𝓞 F) : F) * β)
      rw [infinite_place_mul] at hsub
      have hr := hc w
      have h_ne_zero_1056 : 0 ≤ w (β : F) := by positivity
      have hs0 : 0 ≤ w (s₀ : F) := by positivity
      have h_lt_505 : 0 ≤ w ((c * β : 𝓞 F) : F) := by positivity
      have h_le_170 : 0 ≤ w (φ : F) := by positivity
      have key : w ((c * β : 𝓞 F) : F) * w (φ : F) ≤ w (φ : F) * (w (s₀ : F) + degree_exponential_bound F * w (β : F)) := by
        nlinarith [mul_le_mul_of_nonneg_right hr h_ne_zero_1056]
      have grading_compatibility_of_conjugation : w ((c * β : 𝓞 F) : F) ≤ w (s₀ : F) + degree_exponential_bound F * w (β : F) := by
        nlinarith
      have m1 : max 1 (house (s₀ : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_right (by positivity) hb1
      have dot_product_singleton_words : max 1 (house (β : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_left (by positivity) hs1
      have ad_cube_apply_eq_ad_apply : degree_exponential_bound F * w (β : F) ≤ degree_exponential_bound F * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) :=
        mul_le_mul_of_nonneg_left (hb.trans dot_product_singleton_words) (by linarith)
      have number_field_polynomial_data_2 : 1 ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) := hs1.trans m1
      nlinarith
    have h := log_height_le_log_add_log (by linarith) (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) hM
    have e0 : Real.log (max 1 (house (s₀ : F)) * max 1 (house (β : F))) =
        Real.log (max 1 (house (s₀ : F))) + Real.log (max 1 (house (β : F))) :=
      Real.log_mul (by positivity) (by positivity)
    have e1 : lie_hom_of_commutator β = Real.log (max 1 (house (β : F))) := rfl
    have e2 : lie_hom_of_commutator s₀ = Real.log (max 1 (house (s₀ : F))) := rfl
    have spe_100 : number_field_height_constant_1 F = Real.log (3 * degree_exponential_bound F) := rfl
    linarith

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
