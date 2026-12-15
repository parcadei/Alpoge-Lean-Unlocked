import P.ReducedPeriodMatrix_M04187
import P.ExceptionalMono_M67967
import P.HeightAlgebraMap_M65979

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial NumberField Module w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open AbcStatement_1 (ht)
open w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound (add_two_le_majorant_1 le_iterate_of_growth siegel_generator_growth_bound iterated_coordinate_bound exceptional_mono_1
  polynomial_size_bounds_mono_4 ht_nonneg_of_number_field)
open Fintype (card)

namespace sequence_growth_of_siegel_generator_step

theorem height_algebra_map_rat (F : Type) [Field F] [NumberField F] (q : ℚ) : ht (algebraMap ℚ F q) = ht q := by
  rw [Corollaries_1.height_algebra_map]

theorem normalized_gap_basis_base_change {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (e : Fin s ↪ σ)
    (K : Type) [Field K] [Algebra ℚ K] (h : 𝒮.theta_value_entry_nonvanishing ρ c e) : 𝒮.theta_value_entry_nonvanishing ρ (algebraMap ℚ K ∘ c) e := by
  intro S' _ _ t ϑ hreg
  letI : Algebra ℚ S' := ((algebraMap K S').comp (algebraMap ℚ K)).toAlgebra
  exact h S' t ϑ hreg


theorem exists_iterated_exponential_bound {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (g m r s : ℕ) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    g * IntegralPolynomialCoordinates.integrality_degree_bound_2 (G (G (G g))) (G (G (G g))) ^ G (G (G g)) ≤ 2 ^ G' g ∧
      G (G (G g)) ≤ 2 ^ G' g ∧ (G g + 1) ^ ((m + r) ^ s + 1) ≤ 2 ^ G' g ∧
      IntegralPolynomialCoordinates.integrality_degree_bound_2 (G (G (G g))) (G (G (G g))) ^ 3 ≤ 2 ^ G' g := by
  have hK := siegel_generator_growth_bound h g m r s hs ha
  have h_le_422 : G g ≤ G (G g) := le_iterate_of_growth h.1 1 (G g)
  have h_le_7478 : g ≤ G g := le_iterate_of_growth h.1 1 g
  have continuous_matrix_eq : 1 ≤ G g := by have := add_two_le_majorant_1 h.1 g; omega
  set M := G (G (G g))
  set logarithmic_error_bound_1 := IntegralPolynomialCoordinates.integrality_degree_bound_2 M M
  set N := logarithmic_error_bound_1 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1)
  set K := (N + 2) ^ 6 * logarithmic_error_bound_1 ^ 3 * (1 + G g ^ 2)
  have he1 : 1 ≤ logarithmic_error_bound_1 := Nat.one_le_pow _ _ (by omega)
  have h_le_5182 : N ≤ (N + 2) ^ 6 := le_trans (Nat.le_add_right N 2) (Nat.le_self_pow (by norm_num) _)
  have hp1 : 1 ≤ logarithmic_error_bound_1 ^ 3 * (1 + G g ^ 2) := Nat.mul_pos (Nat.pow_pos he1) (by omega)
  have analytic_extension_condition_14 : N ≤ K := by
    have : (N + 2) ^ 6 ≤ (N + 2) ^ 6 * (logarithmic_error_bound_1 ^ 3 * (1 + G g ^ 2)) := Nat.le_mul_of_pos_right _ hp1
    have e : K = (N + 2) ^ 6 * (logarithmic_error_bound_1 ^ 3 * (1 + G g ^ 2)) := by simp only [K]; ring
    omega
  have h_le_1624 : logarithmic_error_bound_1 ^ 3 ≤ K := by
    have abv_100 : 1 ≤ (N + 2) ^ 6 := Nat.one_le_pow _ _ (by omega)
    calc logarithmic_error_bound_1 ^ 3 ≤ (N + 2) ^ 6 * logarithmic_error_bound_1 ^ 3 := Nat.le_mul_of_pos_left _ abv_100
      _ ≤ (N + 2) ^ 6 * logarithmic_error_bound_1 ^ 3 * (1 + G g ^ 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hKG : G g * K ≤ 2 ^ G' g := le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left K 1)) hK
  have hK2 : K ≤ 2 ^ G' g := le_trans (Nat.le_mul_of_pos_left K continuous_matrix_eq) hKG
  have hMN : M ≤ N := by simp only [N]; omega
  have ten_101 : (G g + 1) ^ ((m + r) ^ s + 1) ≤ N := by
    have := Nat.pow_le_pow_left (show G g + 1 ≤ G (G g) + 1 by omega) ((m + r) ^ s + 1)
    simp only [N]; omega
  refine ⟨?_, by omega, by omega, by omega⟩
  calc g * logarithmic_error_bound_1 ^ M ≤ G g * K := Nat.mul_le_mul h_le_7478 (by simp only [N] at analytic_extension_condition_14; omega)
    _ ≤ 2 ^ G' g := hKG

end sequence_growth_of_siegel_generator_step

open sequence_growth_of_siegel_generator_step

theorem integral_extension_condition_30 : sequence_growth_of_siegel_generator_step := by
  intro _ hT hS a G G' exists_square_parameter_configuration h_loc_8218 h_loc_8291 h_le_3214 F γ σ _ _ _ _ _ s r g e 𝒮 ρ c x ϑ hF ha h_loc_18029 com_102 hreg co_mul_vec_eq_map_of_real_mul_vec
  have hG : ∀ b, b + 2 ≤ G b := add_two_le_majorant_1 exists_square_parameter_configuration.1
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have hs : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  set m := G (G (G g)) with hm
  have h1 : g ≤ G g := (Nat.le_add_right _ 2).trans (hG _)
  have h2 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (hG _)
  have h3 : G (G g) ≤ m := (Nat.le_add_right _ 2).trans (hG _)
  have h_loc_3008 : 𝒮.Pol_100 ρ (G g) := polynomial_size_bounds_mono_4 𝒮 ρ h1 h_loc_18029
  obtain ⟨κ, _, V', h_arg_2048, hV'⟩ := h_le_3214 γ σ s r g 𝒮 ρ e ha' h_loc_18029
  obtain ⟨ι, κ₂, _, _, Y, hι, h_le_854, hY⟩ := h_loc_8291 γ σ s r (G g) (G g) 𝒮 ρ hs ha le_rfl h_loc_3008
  let Y' : κ₂ → MvPolynomial ((γ ⊕ Bool) ⊕ ι) ℤ := fun i => rename (Sum.map Sum.inl id) (Y i)
  have h_le_3720 : card (γ ⊕ Bool) ≤ m := by
    have := h_loc_18029.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG g
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ₂ κ m m V' Y' h_le_3720 (hι.trans h3)
    (fun i => bombieri_lang_height_conjecture_1.effective_form_bound_mono (h2.trans h3) (h_arg_2048 i))
    (fun i => bombieri_lang_height_conjecture_1.bounded_rename_of_le (bombieri_lang_height_conjecture_1.effective_form_bound_mono h3 (h_le_854 i)) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, h_loc_13664, h_le_7921⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, h_loc_18741, hw⟩ := h_loc_8218 γ σ Ω s r g 𝒮 ρ e (c' ∘ Sum.inl) (t' ∘ e) (c' (.inr true))
        ha' h_loc_18029 hvalid h_loc_13664 (by rw [h_le_7921]; exact hind)
      obtain ⟨y, hy⟩ := (hY Ω (c' ∘ Sum.inl)).1 z q t₀ h_loc_18741 hw
      refine ⟨y, fun i => ?_⟩
      simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id]
      exact hy i)
  set c' : γ → F := algebraMap ℚ F ∘ c with h_arg_2002
  obtain ⟨y₀, hy₀⟩ := (hV' F x c' ϑ).2 ⟨normalized_gap_basis_base_change 𝒮 ρ c e F com_102, hreg, co_mul_vec_eq_map_of_real_mul_vec⟩
  set Ω := AlgebraicClosure F
  rcases hT' Ω (algebraMap F Ω ∘ x) (algebraMap F Ω ∘ Sum.elim c' fun b => cond b ϑ y₀) (by
      intro i
      rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]) with h_loc_16384 | ⟨h_arg_1746, h_mem_1621⟩
  · left
    refine exceptional_mono_1 (iterated_coordinate_bound exists_square_parameter_configuration g) ?_
    obtain ⟨H, hH, hb, hz⟩ := h_loc_16384
    refine ⟨H, hH, hb, (algebraMap F Ω).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hz
  have hme_100 : IntegralPolynomialCoordinates.mv_polynomial_family_specialization Y (algebraMap F (AlgebraicClosure F) ∘ c') := by
    refine ⟨h_arg_1746, fun i => ?_⟩
    have := h_mem_1621 i
    simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id] at this
    exact this
  obtain ⟨E, _, _, _, specialized_y_eq_d, exists_weighted_homogeneous_monic_relation, h_arg_2376, h_loc_18099⟩ := hS γ ι κ₂ F m m Y c' (hι.trans h3)
    (fun i => bombieri_lang_height_conjecture_1.effective_form_bound_mono h3 (h_le_854 i)) hme_100
  have h_loc_15537 : algebraMap F E ∘ c' = algebraMap ℚ E ∘ c := by
    funext k
    simp [c']
  obtain ⟨z, q, t₀, h_loc_18741, hw, hzy, h_loc_14388⟩ := (hY E (algebraMap ℚ E ∘ c)).2 specialized_y_eq_d (by rw [← h_loc_15537]; exact h_loc_18099)
  obtain ⟨hb1, hb2, h_mem_2364, h_loc_15306⟩ := exists_iterated_exponential_bound exists_square_parameter_configuration g (card σ) r s hs ha
  classical
  right
  refine ⟨E, inferInstance, inferInstance, G g, Finset.univ.image specialized_y_eq_d, z, q, t₀, h_loc_18741, hw, ?_, ?_, h_mem_2364, ?_,
    fun b k => by simpa using hzy b k, fun b I l k α => by simpa using h_loc_14388 b I l k α⟩
  · rw [← Module.finrank_mul_finrank ℚ F E]
    exact le_trans (Nat.mul_le_mul hF exists_weighted_homogeneous_monic_relation) hb1
  · exact (Finset.card_image_le).trans (by simpa using (hι.trans h3).trans hb2)
  · intro w hw'
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hw'
    have hsum : ∑ j, ht (c' j) = ∑ j, ht (c j) := by
      simp only [c', Function.comp_apply, height_algebra_map_rat]
    have h0 : 0 ≤ 1 + ∑ j, ht (c j) := by
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg_of_number_field (c j)
      linarith
    have h_loc_9088 : ((IntegralPolynomialCoordinates.integrality_degree_bound_2 m m : ℕ) : ℝ) ^ 3 ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast h_loc_15306
    calc ht (specialized_y_eq_d l) ≤ (IntegralPolynomialCoordinates.integrality_degree_bound_2 m m : ℝ) ^ 3 * (1 + ∑ j, ht (c' j)) := by exact_mod_cast h_arg_2376 l
      _ ≤ ((2 ^ G' g : ℕ) : ℝ) * (1 + ∑ j, ht (c j)) := by rw [hsum]; exact mul_le_mul_of_nonneg_right h_loc_9088 h0
      _ = 2 ^ G' g * (1 + ∑ k, ht (c k)) := by push_cast; rfl

end w_arith.V.number_field_polynomial_2
