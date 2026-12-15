import P.WeightedNormMulLe_M91932

noncomputable section
namespace w_arith.witt_homogeneous_certificate.derivation_place_condition
open V.ValuationIntegralityCriterion Finset

variable {S : System} {Λ : Set (S.σ ⊕ S.ν)} {F : Type} [Field F] {abv : AbsoluteValue F ℝ}
  {x : S.σ ⊕ S.ν → F} {b : S.B → S.σ ⊕ S.ν}

private theorem weighted_norm_basis_value (hb : ∀ s, S.β (b (S.β (.inl s))) = S.β (.inl s)) (s : S.σ) :
    weighted_norm_mul_le S Λ abv x b (b (S.β (.inl s))) = abv (x (b (S.β (.inl s)))) := by
  unfold weighted_norm_mul_le
  split_ifs
  · rfl
  · rw [hb s]

private theorem abv_coord_le_weighted_norm (hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (b (S.β (.inl s)))))
    {t : S.σ} {l : S.σ ⊕ S.ν} (hl : S.β l = S.β (.inl t)) : abv (x l) ≤ weighted_norm_mul_le S Λ abv x b l := by
  unfold weighted_norm_mul_le
  split_ifs
  · exact le_rfl
  · rw [hl]
    exact hmax t l hl

private theorem weighted_norm_pos (hΛ : ∀ l ∈ Λ, x l ≠ 0) (hxb : ∀ s, x (b (S.β (.inl s))) ≠ 0)
    {t : S.σ} {l : S.σ ⊕ S.ν} (hl : S.β l = S.β (.inl t)) : 0 < weighted_norm_mul_le S Λ abv x b l := by
  unfold weighted_norm_mul_le
  split_ifs with h
  · exact abv.pos (hΛ l h)
  · rw [hl]
    exact abv.pos (hxb t)

private theorem weighted_norm_update_bound (J : S.σ → S.σ ⊕ S.ν) (t : S.σ) (c : S.σ ⊕ S.ν) :
    (∏ r, weighted_norm_mul_le S Λ abv x b (J r)) * weighted_norm_mul_le S Λ abv x b c =
      (∏ r, weighted_norm_mul_le S Λ abv x b (Function.update J t c r)) * weighted_norm_mul_le S Λ abv x b (J t) := by
  rw [← Finset.mul_prod_erase univ (fun r => weighted_norm_mul_le S Λ abv x b (J r)) (mem_univ t),
    ← Finset.mul_prod_erase univ (fun r => weighted_norm_mul_le S Λ abv x b (Function.update J t c r)) (mem_univ t)]
  have h_mem_588 : ∏ r ∈ univ.erase t, weighted_norm_mul_le S Λ abv x b (Function.update J t c r) =
      ∏ r ∈ univ.erase t, weighted_norm_mul_le S Λ abv x b (J r) :=
    Finset.prod_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  simp only [Function.update_self, h_mem_588]
  ring

theorem finite_absolute_value_estimate : number_field_absolute_value_condition_1 := by
  intro hex S Λ F _ x v h hΛ lead abv κ h_le_1469 hκ b hb hmax hxb
  classical
  set W : (S.σ → S.σ ⊕ S.ν) → ℝ := fun J => ∏ t, weighted_norm_mul_le S Λ abv x b (J t) with hW
  set Q : (S.σ → S.σ ⊕ S.ν) → ℝ := fun J => abv (PolynomialAbsoluteValues.row_100 S v J) / W J with hQ
  have h_loc_13875 : ∀ J : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (J t) = S.β (.inl t)) → 0 < W J :=
    fun J blo_104 => Finset.prod_pos fun t _ => weighted_norm_pos hΛ hxb (blo_104 t)
  set good : Finset (S.σ → S.σ ⊕ S.ν) := univ.filter fun I => (∀ t, S.β (I t) = S.β (.inl t)) ∧
    ∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s)) with hlo_168
  have eva_108 : good.Nonempty := by
    refine ⟨fun t => if lead (S.β (.inl t)) = t then b (S.β (.inl t)) else .inl t, ?_⟩
    simp only [hlo_168, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun t => ?_, fun s hs => by simp [hs]⟩
    split_ifs
    · exact hb t
    · rfl
  obtain ⟨I, h_integrable_83, h_loc_16466⟩ := Finset.exists_max_image good Q eva_108
  have h_loc_23062 := h_integrable_83
  simp only [hlo_168, Finset.mem_filter, Finset.mem_univ, true_and] at h_loc_23062
  refine ⟨I, h_loc_23062.1, h_loc_23062.2, ?_⟩
  set reduction_of_canonical_height_hypotheses : (S.σ → S.σ ⊕ S.ν) → Finset S.σ := fun J =>
    univ.filter fun r => lead (S.β (.inl r)) = r ∧ J r ≠ b (S.β (.inl r)) with h_loc_9509
  have h_ne_zero_368 : 0 ≤ Q I := div_nonneg (abv.nonneg _) (h_loc_13875 I h_loc_23062.1).le
  have prime_window_of_map : ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → reduction_of_canonical_height_hypotheses J = ∅ → Q J ≤ Q I := by
    intro J blo_104 h_loc_13515
    apply h_loc_16466
    simp only [hlo_168, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨blo_104, fun s hs => ?_⟩
    by_contra eva_108
    have hmem : s ∈ reduction_of_canonical_height_hypotheses J := by simp [h_loc_9509, hs, eva_108]
    rw [h_loc_13515] at hmem
    simp at hmem
  have step : ∀ n : ℕ, ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → (reduction_of_canonical_height_hypotheses J).card ≤ n → Q J ≤ κ ^ n * Q I := by
    intro n
    induction n with
    | zero =>
      intro J blo_104 hc
      simpa using prime_window_of_map J blo_104 (Finset.card_eq_zero.mp (Nat.le_zero.mp hc))
    | succ n ih =>
      intro J blo_104 hc
      by_cases h_loc_13515 : reduction_of_canonical_height_hypotheses J = ∅
      · calc Q J ≤ Q I := prime_window_of_map J blo_104 h_loc_13515
          _ ≤ κ ^ (n + 1) * Q I := le_mul_of_one_le_left h_ne_zero_368 (one_le_pow₀ h_le_1469)
      obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr h_loc_13515
      have hs' : lead (S.β (.inl s)) = s ∧ J s ≠ b (S.β (.inl s)) := by simpa [h_loc_9509] using hs
      obtain ⟨t, ht, hle⟩ := hex S F x v h abv κ hκ J blo_104 s (b (S.β (.inl s))) (hb s)
      set U : S.σ → S.σ ⊕ S.ν := Function.update J t (b (S.β (.inl s))) with hU
      set J' : S.σ → S.σ ⊕ S.ν := U ∘ Equiv.swap s t with hJ'
      have dedekind_valuation : ∀ r, S.β (U r) = S.β (.inl r) := by
        intro r
        by_cases exists_log_height_bound_of_monic : r = t
        · rw [exists_log_height_bound_of_monic, hU, Function.update_self, hb s, ht]
        · rw [hU, Function.update_of_ne exists_log_height_bound_of_monic, blo_104 r]
      have h_le_5164 : ∀ r, S.β (J' r) = S.β (.inl r) := by
        intro r
        simp only [hJ', Function.comp_apply]
        by_cases hrs : r = s
        · rw [hrs, Equiv.swap_apply_left, hU, Function.update_self, hb s]
        by_cases exists_log_height_bound_of_monic : r = t
        · have hst : s ≠ t := fun hh => hrs (exists_log_height_bound_of_monic.trans hh.symm)
          rw [exists_log_height_bound_of_monic, Equiv.swap_apply_right, hU, Function.update_of_ne hst, blo_104 s, ← ht]
        · rw [Equiv.swap_apply_of_ne_of_ne hrs exists_log_height_bound_of_monic, hU, Function.update_of_ne exists_log_height_bound_of_monic, blo_104 r]
      have hsub : reduction_of_canonical_height_hypotheses J' ⊆ (reduction_of_canonical_height_hypotheses J).erase s := by
        intro r hr
        have hr' : lead (S.β (.inl r)) = r ∧ J' r ≠ b (S.β (.inl r)) := by simpa [h_loc_9509] using hr
        have hrs : r ≠ s := by
          intro hh
          apply hr'.2
          rw [hh, hJ', Function.comp_apply, Equiv.swap_apply_left, hU, Function.update_self]
        have exists_log_height_bound_of_monic : r ≠ t := by
          intro hh
          apply hrs
          rw [← hr'.1, hh, ht, hs'.1]
        have h_loc_12550 : J' r = J r := by
          rw [hJ', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hrs exists_log_height_bound_of_monic, hU, Function.update_of_ne exists_log_height_bound_of_monic]
        rw [Finset.mem_erase]
        refine ⟨hrs, ?_⟩
        simp only [h_loc_9509, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hr'.1, h_loc_12550 ▸ hr'.2⟩
      have hc' : (reduction_of_canonical_height_hypotheses J').card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hs] at h1
        omega
      have one_sub_projection_mul_eq_zero : Q J' = Q U := by
        simp only [hQ, hW, hJ', PolynomialAbsoluteValues.abs_det_reindex_1 S]
        congr 1
        exact Equiv.prod_comp (Equiv.swap s t) fun r => weighted_norm_mul_le S Λ abv x b (U r)
      have hwb : 0 < weighted_norm_mul_le S Λ abv x b (b (S.β (.inl s))) := by
        rw [weighted_norm_basis_value hb s]
        exact abv.pos (hxb s)
      have hWU := h_loc_13875 U dedekind_valuation
      have h_loc_14002 := h_loc_13875 J blo_104
      have h_le_8745 : Q J ≤ κ * Q U := by
        have height_bound_prod := weighted_norm_update_bound (Λ := Λ) (abv := abv) (x := x) (b := b) J t (b (S.β (.inl s)))
        have hJt := abv_coord_le_weighted_norm (Λ := Λ) hmax (blo_104 t)
        rw [weighted_norm_basis_value hb s] at height_bound_prod hwb
        rw [hQ]
        simp only
        rw [div_le_iff₀ h_loc_14002]
        apply le_of_mul_le_mul_right _ hwb
        calc abv (PolynomialAbsoluteValues.row_100 S v J) * abv (x (b (S.β (.inl s))))
            = abv (x (b (S.β (.inl s)))) * abv (PolynomialAbsoluteValues.row_100 S v J) := by ring
          _ ≤ κ * abv (x (J t)) * abv (PolynomialAbsoluteValues.row_100 S v U) := hle
          _ ≤ κ * weighted_norm_mul_le S Λ abv x b (J t) * abv (PolynomialAbsoluteValues.row_100 S v U) := by
            gcongr
          _ = κ * (abv (PolynomialAbsoluteValues.row_100 S v U) / W U) * (W U * weighted_norm_mul_le S Λ abv x b (J t)) := by
            field_simp
          _ = κ * (abv (PolynomialAbsoluteValues.row_100 S v U) / W U) * W J * abv (x (b (S.β (.inl s)))) := by
            have h_loc_17436 : W J * abv (x (b (S.β (.inl s)))) = W U * weighted_norm_mul_le S Λ abv x b (J t) := height_bound_prod
            rw [mul_assoc _ (W J), h_loc_17436]
      calc Q J ≤ κ * Q U := h_le_8745
        _ = κ * Q J' := by rw [one_sub_projection_mul_eq_zero]
        _ ≤ κ * (κ ^ n * Q I) := mul_le_mul_of_nonneg_left (ih J' h_le_5164 hc') (by linarith)
        _ = κ ^ (n + 1) * Q I := by ring
  intro J blo_104
  have h_le_6143 := step _ J blo_104 (Finset.card_le_univ _)
  have h_loc_14002 := h_loc_13875 J blo_104
  have h_loc_17559 := h_loc_13875 I h_loc_23062.1
  change abv (PolynomialAbsoluteValues.row_100 S v J) * W I ≤
    κ ^ Fintype.card S.σ * abv (PolynomialAbsoluteValues.row_100 S v I) * W J
  simp only [hQ] at h_le_6143
  rw [div_le_iff₀ h_loc_14002] at h_le_6143
  calc abv (PolynomialAbsoluteValues.row_100 S v J) * W I
      ≤ κ ^ Fintype.card S.σ * (abv (PolynomialAbsoluteValues.row_100 S v I) / W I) * W J * W I :=
        mul_le_mul_of_nonneg_right h_le_6143 h_loc_17559.le
    _ = κ ^ Fintype.card S.σ * abv (PolynomialAbsoluteValues.row_100 S v I) * W J := by
      field_simp

end w_arith.witt_homogeneous_certificate.derivation_place_condition
