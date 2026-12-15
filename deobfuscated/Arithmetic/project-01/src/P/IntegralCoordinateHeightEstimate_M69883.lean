import P.PlaceSelectionHeightInequality_M39165
import P.EffectiveFormBoundMono_M59790

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm
open w_arith.V.is_adapted_family (specialize weighted_witt_fraction_bound witt_homogeneous_certificate TwistedHolomorphicRepresentation)
open w_arith.V.EffectiveForm_1 (Bounded_1)
open w_arith.V.EffectiveForm_1.FiniteIndexData.polynomial_lift_condition (witt_polynomial_comparison effective_form_bound_mono)
open Fintype (card)

namespace height_bound_composition

theorem integral_coordinate_height_estimate (hL : number_field_extension_condition_5) {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' B B' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F}
    {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F} (h : IntegralCoordinateHeightBounds den num k B ρ J c z τ M) (hk : k ≤ k')
    (hB : B' ≤ B) (blo_104 : 0 ≤ J) : IntegralCoordinateHeightBounds den num k' B' ρ J c z τ M where
  local_log_height := ((hL F).2 B').2.2 B hB |>.trans h.local_log_height
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  det_den_ne_zero := h.det_den_ne_zero
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) blo_104)⟩

end height_bound_composition

open height_bound_composition in
theorem height_bound_of_core_size : height_bound_composition := by
  intro hL G G' hG witt_bound_of_growth_duality bound model_lifting_principles_1 γ α β σ _ _ _ _ den num e u n k κ g r hn hk hg hden hnum hr
  classical
  have exists_weighted_homogeneous_monic_relation : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have h_le_2070 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, exists_spanning_coordinates⟩ := witt_bound_of_growth_duality n g hn
  set a : ℕ := k * (k * t + 1) with ha
  obtain ⟨E, k', h_loc_8860, hk'⟩ := exists_spanning_coordinates k κ a
  set g' : ℕ := g + 2 * a + G (n + g + k + κ + a) with hg'
  have hgg : g ≤ g' := by omega
  have hsize : n + max k k' + a + a + κ + E + card γ + card α + card β + card σ ≤ g' := by
    have : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega
  have hr' : 1 ≤ (g' : ℝ) * r := by
    have hr0 : 0 ≤ r := by
      by_contra hneg
      have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 hneg).le
      linarith
    exact hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hgg) hr0)
  obtain ⟨ρ, hρ, h_loc_3471⟩ := model_lifting_principles_1 γ α β σ den num e u n (max k k') a a κ E g' r hn hsize
    (effective_form_bound_mono hden hgg) (fun l => effective_form_bound_mono (hnum l) hgg) hr'
  have h_lt_505 : 0 < ρ := by
    by_contra hneg
    have : (G g' : ℝ) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hneg)
    linarith
  have h_le_422 : G g' ≤ G' g := by
    have h0 : g ≤ G^[0] g := le_rfl
    have hn1 : n ≤ G^[0] g := by simp; omega
    have val_151 : k ≤ G^[0] g := by simp; omega
    have h_le_1469 : κ ≤ G^[0] g := by simp; omega
    have hng : n + g ≤ G^[1] g := hG.1.lev_100 hn1 h0
    have height_pair_one : t ≤ G^[2] g := ht.trans (hG.1.apply_le_iterate_succ hng)
    have prime_condition_of_integral_matrix : k * t ≤ G^[3] g := hG.1.mat_101 (hG.1.up val_151 (by norm_num)) height_pair_one
    have bounded_field_representation_one : 1 ≤ G^[3] g := hG.1.up (i := 0) (show 1 ≤ g by omega) (by norm_num)
    have h_le_2092 : k * t + 1 ≤ G^[4] g := hG.1.lev_100 prime_condition_of_integral_matrix bounded_field_representation_one
    have h_le_7462 : a ≤ G^[5] g := hG.1.mat_101 (hG.1.up val_151 (by norm_num)) h_le_2092
    have h_loc_17797 : n + g + k ≤ G^[2] g := hG.1.lev_100 (hG.1.up hng (by norm_num)) (hG.1.up val_151 (by norm_num))
    have h_loc_4651 : n + g + k + κ ≤ G^[3] g := hG.1.lev_100 h_loc_17797 (hG.1.up h_le_1469 (by norm_num))
    have h_le_804 : n + g + k + κ + a ≤ G^[6] g := hG.1.lev_100 (hG.1.up h_loc_4651 (by norm_num)) h_le_7462
    have h_le_3485 : G (n + g + k + κ + a) ≤ G^[7] g := hG.1.apply_le_iterate_succ h_le_804
    have htwo : 2 ≤ G^[5] g :=
      hG.1.up (i := 1) (show 2 ≤ G g by have := hG.1.add_two_le_majorant_1 g; omega) (by norm_num)
    have h_loc_13632 : 2 * a ≤ G^[6] g := hG.1.mat_101 htwo h_le_7462
    have h_le_5557 : g + 2 * a ≤ G^[7] g := hG.1.lev_100 (hG.1.up h0 (by norm_num)) h_loc_13632
    have h_le_5170 : g' ≤ G^[8] g := hG.1.lev_100 h_le_5557 h_le_3485
    exact hG.le (hG.1.apply_le_iterate_succ h_le_5170) (by norm_num)
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_le_422) h_lt_505.le),
    fun F _ _ J γ' c z τ M hP hγ hnorm extended_function_family => ?_⟩
  have blo_104 : 0 < J := pos_of_mul_pos_right
    (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.local_log_height)) h_lt_505.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (integer_invariant_nonneg (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have matrix_comparison_of_local_data : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine h_loc_3471 F J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (integral_coordinate_height_estimate hL hP (le_max_left _ _) h_le_422 blo_104.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (a : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp h_loc_18412 h_loc_15074
    exact witt_polynomial_comparison (hk' p (PrimeLocalAnalysis.padic_matrix_set_transform p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (exists_weighted_homogeneous_monic_relation _ _) (fun l => h_le_2070 l _ _) h_loc_15074 hτ
      (extended_function_family p s (lt_of_le_of_lt (le_max_left _ _) hp) h_loc_18412)) (le_max_right _ _)

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
