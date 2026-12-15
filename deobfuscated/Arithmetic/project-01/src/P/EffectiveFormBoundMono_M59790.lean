module
public import P.InvariantFamilyPolynomialBounds_M48614
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)

namespace polynomial_lift_condition

theorem weight_filtration_mono_nat {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ} (h : k ≤ k') :
    weight_filtration_1 p (fun _ : ν => n) K 1 (k : ℝ) ≤ weight_filtration_1 p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 hQ b hb).trans (Nat.cast_le.2 h)

theorem witt_associated_submodule_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (h : k ≤ k') : associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (weight_filtration_mono_nat h))

theorem witt_polynomial_comparison {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : weighted_witt_fraction_bound p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    weighted_witt_fraction_bound p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_ne_zero_173, h_le_5420, hH⟩ := h
  refine ⟨𝒳, h1.trans (weight_filtration_mono_nat hk), h2, fun Q hQ => ?_, H, h_ne_zero_173, h_le_5420,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (witt_associated_submodule_mono _ hk) _) (weight_filtration_mono_nat hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, weight_filtration_mono_nat hk hB, SetLike.le_def.1 (mul_le_mul' (witt_associated_submodule_mono _ hk) (weight_filtration_mono_nat hk)) hB'⟩

theorem estimate_of_arithmetic_coordinate_bounds {γ α β F : Type} [Field F] [NumberField F] {den : MvPolynomial (γ ⊕ α) ℤ}
    {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ}
    {M : ℤ} (h : ArithmeticCoordinateBounds den num k ρ J c z τ M) (hk : k ≤ k') (blo_104 : 0 ≤ J) :
    ArithmeticCoordinateBounds den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  det_den_ne_zero := h.det_den_ne_zero
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) blo_104)⟩

theorem effective_form_bound_mono {g g' : ℕ} {ν : Type} {P : MvPolynomial ν ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem integer_invariant_nonneg {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ lie_hom_of_commutator x :=
  Real.log_nonneg (le_max_left _ _)

theorem one_le_number_field_log_bound_1 (F : Type) [Field F] [NumberField F] : 1 ≤ number_field_log_bound F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold number_field_log_bound
  linarith

end polynomial_lift_condition

open polynomial_lift_condition in
theorem polynomial_lift : polynomial_lift_condition := by
  intro G G' hG witt_bound_of_growth_duality bound model_lifting_principles_1 γ α β σ _ _ _ _ den num e u n k d κ g r hn hk hg hden hnum hr
  classical
  have exists_weighted_homogeneous_monic_relation : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have h_le_2070 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, exists_spanning_coordinates⟩ := witt_bound_of_growth_duality n g hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', h_loc_8860, hk'⟩ := exists_spanning_coordinates k κ a
  set g' : ℕ := g + 2 * a + G (n + g + k + κ + a) with hg'
  have hgg : g ≤ g' := by omega
  have hsize : n + max k k' + d + a + a + κ + E + card γ + card α + card β + card σ ≤ g' := by
    have : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega
  have hr' : 1 ≤ (g' : ℝ) * r := by
    have hr0 : 0 ≤ r := by
      by_contra hneg
      have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 hneg).le
      linarith
    exact hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hgg) hr0)
  obtain ⟨ρ, hρ, h_loc_3471⟩ := model_lifting_principles_1 γ α β σ den num e u n (max k k') d a a κ E g' r hn hsize
    (effective_form_bound_mono hden hgg) (fun l => effective_form_bound_mono (hnum l) hgg) hr'
  have h_lt_505 : 0 < ρ := by
    by_contra hneg
    have : (G g' : ℝ) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hneg)
    linarith
  have h_le_422 : G g' ≤ G' g := by
    have h0 : g ≤ G^[0] g := le_rfl
    have hn1 : n ≤ G^[0] g := by simp; omega
    have val_151 : k ≤ G^[0] g := by simp; omega
    have exists_normalized_moment_derivative : d ≤ G^[0] g := by simp; omega
    have h_le_1469 : κ ≤ G^[0] g := by simp; omega
    have hng : n + g ≤ G^[1] g := hG.1.lev_100 hn1 h0
    have height_pair_one : t ≤ G^[2] g := ht.trans (hG.1.apply_le_iterate_succ hng)
    have hdk : d * k ≤ G^[1] g := hG.1.mat_101 exists_normalized_moment_derivative val_151
    have h_le_6516 : d * k * t ≤ G^[3] g := hG.1.mat_101 (hG.1.up hdk (by norm_num)) height_pair_one
    have bounded_field_representation_one : 1 ≤ G^[3] g := hG.1.up (i := 0) (show 1 ≤ g by omega) (by norm_num)
    have h_le_4134 : d * k * t + 1 ≤ G^[4] g := hG.1.lev_100 h_le_6516 bounded_field_representation_one
    have h_le_7462 : a ≤ G^[5] g := hG.1.mat_101 (hG.1.up val_151 (by norm_num)) h_le_4134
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
    fun F _ _ hd J γ' c z τ M hP hγ hnorm extended_function_family => ?_⟩
  have blo_104 : 0 < J := pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((one_le_number_field_log_bound_1 F).trans hP.discr)) h_lt_505.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (integer_invariant_nonneg (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have matrix_comparison_of_local_data : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine h_loc_3471 F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M (estimate_of_arithmetic_coordinate_bounds hP (le_max_left _ _) blo_104.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp h_loc_18412 s h_loc_15074
    exact witt_polynomial_comparison (hk' p (PrimeLocalAnalysis.padic_matrix_set_transform p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (exists_weighted_homogeneous_monic_relation _ _) (fun l => h_le_2070 l _ _) h_loc_15074 hτ
      (extended_function_family p (lt_of_le_of_lt (le_max_left _ _) hp) h_loc_18412 s)) (le_max_right _ _)

end w_arith.V.EffectiveForm_1.FiniteIndexData
