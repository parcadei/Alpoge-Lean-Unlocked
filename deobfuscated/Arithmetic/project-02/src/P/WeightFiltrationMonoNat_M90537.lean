module
public import P.IndependentTriple_M16869

@[expose] public section

noncomputable section
namespace w_arith.V.is_adapted_family
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

private theorem weight_filtration_mono_nat {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ} (h : k ≤ k') :
    weight_filtration_1 p (fun _ : ν => n) K 1 (k : ℝ) ≤ weight_filtration_1 p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem witt_associated_submodule_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (h : k ≤ k') : associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (weight_filtration_mono_nat h))

private theorem weighted_witt_fraction_bound.mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : weighted_witt_fraction_bound p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    weighted_witt_fraction_bound p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_ne_zero_173, h_le_5420, hH⟩ := h
  refine ⟨𝒳, h1.trans (weight_filtration_mono_nat hk), h2, fun Q hQ => ?_, H, h_ne_zero_173, h_le_5420,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (witt_associated_submodule_mono _ hk) _) (weight_filtration_mono_nat hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, weight_filtration_mono_nat hk hB, SetLike.le_def.1 (mul_le_mul' (witt_associated_submodule_mono _ hk) (weight_filtration_mono_nat hk)) hB'⟩

private theorem ArithmeticCoordinateBounds.mono {γ α β F : Type} [Field F] [NumberField F] {den : MvPolynomial (γ ⊕ α) ℤ}
    {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ}
    {M : ℤ} (h : ArithmeticCoordinateBounds den num k ρ J c z τ M) (hk : k ≤ k') (blo_104 : 0 ≤ J) :
    ArithmeticCoordinateBounds den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  det_den_ne_zero := h.det_den_ne_zero
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) blo_104)⟩

theorem number_field_polynomial_estimate_39 : arithmetic_coordinates_of_model_lifting := by
  intro exists_bihomogeneous_coordinates witt_bound_of_growth_duality bound model_lifting_principles_1 γ α β σ _ _ _ _ den num e u n k d κ hn hk r hr
  classical
  obtain ⟨Non_101, h_loc_1758, -⟩ := bound γ α den
  choose growth_ideal h_loc_6076 _ using fun l => bound γ α (num l)
  obtain ⟨t, ht⟩ := witt_bound_of_growth_duality n (Non_101 + ∑ l, growth_ideal l) hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', hk'⟩ := ht k κ a
  obtain ⟨ρ, hρ, h_loc_3471⟩ := model_lifting_principles_1 γ α β σ den num e u n (max k k') d a a κ E hn r hr
  refine ⟨ρ, hρ, fun F _ _ hd J γ' c z τ M hP hγ hnorm extended_function_family => ?_⟩
  have blo_104 : 0 < J := pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((exists_bihomogeneous_coordinates F).1.trans hP.discr)) hρ.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := ((exists_bihomogeneous_coordinates F).2 (z l) (z l)).2.2.2.1.trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have matrix_comparison_of_local_data : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine h_loc_3471 F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M (hP.mono (le_max_left _ _) blo_104.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp h_loc_18412 s hden
    have hsum : ∀ l, growth_ideal l ≤ Non_101 + ∑ l, growth_ideal l := fun l =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Nat.le_add_left _ _)
    exact (hk' p (PrimeLocalAnalysis.padic_matrix_set_transform p) α β σ (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ'
      (k : ℝ) ((h_loc_1758 _ _).trans (Nat.le_add_right _ _)) (fun l => (h_loc_6076 l _ _).trans (hsum l)) hden hτ
      (extended_function_family p (lt_of_le_of_lt (le_max_left _ _) hp) h_loc_18412 s)).mono (le_max_right _ _)

end w_arith.V.is_adapted_family
