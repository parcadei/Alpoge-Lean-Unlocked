import P.CoordinateDichotomy_M47335

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair

open IntermediateField Module IntermediateFieldPlaces
open scoped NNReal

theorem finsupp_valuation_transfer : valued_intermediate_field_of_norm_mean := by
  intro _ hA L Ω _ _ _ t hB N
  have hM := hA.mean L Ω t hB
  have hI := hM.valuation_extension_condition_77
  refine ⟨fun σ hσ => extension_weight_nonsingular hB hM N σ hσ, fun h1 => ?_, fun h1 => ?_⟩
  · have hN : N.1 = ⊥ := IntermediateField.finrank_eq_one_iff.1 h1
    have h0 : (fun b : AbsoluteValueExtensionPoint L t => 1 - b.exists_adjoin_coeffs_of_valuation_cover N) = 0 :=
      funext fun b => by rw [extension_coordinate_eq_one hB hM N hN b]; simp
    rw [IterateUpperBound.analytic_growth_of_local_bounds, h0, hI.exists_bounded_local_ideal_expansion]
    norm_num
  classical
  have := torsion_free_over_simple_extension (L := L) (t := t)
  have := exists_invertible_matrix_of_composition hB
  have := hB.alg
  have := hB.closed
  have := hB.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have := N.2
  have hnc : Nat.card (N.1 →ₐ[L⟮t⟯] Ω) = finrank L⟮t⟯ N.1 := by
    rw [← Field.finSepDegree_eq_of_isAlgClosed _ _ Ω, Field.finSepDegree_eq_finrank_of_isSeparable]
  have : Finite (N.1 →ₐ[L⟮t⟯] Ω) :=
    Nat.finite_of_card_ne_zero (by rw [hnc]; exact Module.finrank_pos.ne')
  let _ : Fintype (N.1 →ₐ[L⟮t⟯] Ω) := Fintype.ofFinite _
  have hcard : Fintype.card (N.1 →ₐ[L⟮t⟯] Ω) = finrank L⟮t⟯ N.1 := by
    rw [Fintype.card_eq_nat_card, hnc]
  let lift : (N.1 →ₐ[L⟮t⟯] Ω) → (Ω ≃ₐ[L⟮t⟯] Ω) := fun τ =>
    AlgEquiv.ofBijective (τ.liftNormal Ω) (Algebra.IsAlgebraic.algHom_bijective _)
  have hlift : ∀ τ (c : N.1), lift τ c = τ c := fun τ c => by
    have h := τ.liftNormal_commutes Ω c
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  let incl : N.1 →ₐ[L⟮t⟯] Ω := N.1.val
  let T := (Finset.univ : Finset (N.1 →ₐ[L⟮t⟯] Ω)).erase incl
  have h_loc_3923 : ∀ τ ∈ T, ∃ c ∈ N.1, lift τ c ≠ c := by
    intro τ hτ
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact (Finset.mem_erase.1 hτ).1 (AlgHom.ext fun c => (hlift τ c).symm.trans (h c c.2))
  have h_loc_14836 : ∀ τ ∈ T, Isn_100 (extension_weight_1 N (lift τ)) := fun τ hτ => extension_weight_nonsingular hB hM N _ (h_loc_3923 τ hτ)
  let S : AbsoluteValueExtensionPoint L t → Finset (N.1 →ₐ[L⟮t⟯] Ω) := fun b =>
    Finset.univ.filter fun τ => ∀ c : N.1, b.1 (τ c) = b.1 c
  have residue_injective_outside_exception : ∀ τ b, extension_weight_1 N (lift τ) b = if τ ∈ S b then b.exists_adjoin_coeffs_of_valuation_cover N else 0 := by
    intro τ b
    have key : (∀ c ∈ N.1, b.1 (lift τ c) = b.1 c) ↔ τ ∈ S b := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h c => by rw [← hlift]; exact h c c.2, fun h c hc => by
        have := h ⟨c, hc⟩
        rwa [← hlift] at this⟩
    by_cases h : τ ∈ S b
    · rw [extension_weight_eq_coordinate N _ (key.2 h)]
      simp [h]
    · rw [extension_weight_eq_zero_of_not_invariant N _ (mt key.1 h)]
      simp [h]
  have h_loc_3525 : ∀ b, ∑ τ ∈ T, extension_weight_1 N (lift τ) b = ((S b).card - 1 : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N := by
    intro b
    have combine_arithmetic_bounds : incl ∈ S b := by simp [S, incl]
    simp only [residue_injective_outside_exception]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : T.filter (· ∈ S b) = (S b).erase incl := by
      ext τ
      simp [T, and_comm]
    rw [this, Finset.card_erase_of_mem combine_arithmetic_bounds, Nat.cast_sub (Finset.card_pos.2 ⟨incl, combine_arithmetic_bounds⟩)]
    simp
  have h_loc_7363 : ∀ b, 1 - b.exists_adjoin_coeffs_of_valuation_cover N ≤ ∑ τ ∈ T, extension_weight_1 N (lift τ) b := by
    intro b
    obtain ⟨m, f, hf, hk, h1⟩ := coordinate_dichotomy_1 hB hM N b
    have h_loc_8925 : m ≤ (S b).card := by
      have := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := S b)
        (fun j _ => by simp [S, hk j]) (fun i _ j _ h => hf h)
      simpa using this
    have hu := (hM.eventually_norm_sub_fderiv_le_second_variable N b).1
    rw [h_loc_3525 b]
    have : (m : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N ≤ (S b).card * b.exists_adjoin_coeffs_of_valuation_cover N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_8925) hu.le
    linarith
  obtain ⟨hψ, h_loc_21451⟩ := hI.pol_100 hM.both T (fun τ => extension_weight_1 N (lift τ)) h_loc_14836
  have hφ : Isn_100 fun b : AbsoluteValueExtensionPoint L t => 1 - b.exists_adjoin_coeffs_of_valuation_cover N := by
    refine ⟨⟨N, fun b b' h => by show 1 - b.exists_adjoin_coeffs_of_valuation_cover N = 1 - b'.exists_adjoin_coeffs_of_valuation_cover N; rw [coordinate_dichotomy_congr N h]⟩, ?_⟩
    obtain ⟨a, ha, hp⟩ := uniform_extension_finset_forall hM T (fun τ b => extension_weight_1 N (lift τ) b = 0)
      fun τ hτ => extension_weight_uniformly_zero hM N _ (h_loc_3923 τ hτ)
    refine ⟨a, ha, fun b hb => ?_⟩
    have h0 : ∑ τ ∈ T, extension_weight_1 N (lift τ) b = 0 := Finset.sum_eq_zero (hp b hb)
    have := h_loc_7363 b
    have := coordinate_weight_le_one_1 N b
    linarith
  have hle : N.analytic_growth_of_local_bounds + 2 ≤ ∑ τ ∈ T, mul_volume_ball_le_lintegral_of_circle_average (extension_weight_1 N (lift τ)) := by
    rw [← h_loc_21451, IterateUpperBound.analytic_growth_of_local_bounds, sub_add_cancel]
    exact hI.mono hM.both hφ hψ fun b => by rw [Finset.sum_apply]; exact h_loc_7363 b
  have hT : T.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    have := Module.finrank_pos (R := L⟮t⟯) (M := N.1)
    omega
  obtain ⟨τ₀, h_loc_6163, hmax⟩ := T.exists_max_image (fun τ => mul_volume_ball_le_lintegral_of_circle_average (extension_weight_1 N (lift τ))) hT
  have h0 : 0 ≤ mul_volume_ball_le_lintegral_of_circle_average (extension_weight_1 N (lift τ₀)) :=
    hI.nonneg _ (h_loc_14836 τ₀ h_loc_6163) fun b => extension_weight_nonneg hM N _ b
  have hme_102 : (T.card : ℝ) ≤ finrank L⟮t⟯ N.1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    exact_mod_cast Nat.sub_le _ _
  refine ⟨lift τ₀, h_loc_3923 τ₀ h_loc_6163, ?_⟩
  calc N.analytic_growth_of_local_bounds + 2 ≤ ∑ τ ∈ T, mul_volume_ball_le_lintegral_of_circle_average (extension_weight_1 N (lift τ)) := hle
    _ ≤ T.card • mul_volume_ball_le_lintegral_of_circle_average (extension_weight_1 N (lift τ₀)) := Finset.sum_le_card_nsmul _ _ _ hmax
    _ = T.card * mul_volume_ball_le_lintegral_of_circle_average (extension_weight_1 N (lift τ₀)) := nsmul_eq_mul _ _
    _ ≤ finrank L⟮t⟯ N.1 * mul_volume_ball_le_lintegral_of_circle_average (extension_weight_1 N (lift τ₀)) := mul_le_mul_of_nonneg_right hme_102 h0

end w_arith.IntermediateFieldIndependence_2.Pair
