import P.EquivariantRadialContraction_M76444

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.RingExpr

open Filter
open scoped NNReal Classical

namespace ValuationIntegrality_1

theorem integral_ratio_of_bounded_theta (hInt : Integral) {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {S T : Finset K} (hD : BoundedArithmeticTheta S T) {s t₀ : K} (hs : s ∈ S) (ht₀ : t₀ ≠ 0) :
    IsIntegral (Algebra.adjoin ℚ ((T.image (· / t₀) : Finset K) : Set K)) (s / t₀) := by
  apply hInt
  intro β hβ hT
  obtain ⟨t, htT, hst⟩ := hD β hβ s hs
  have h1 : β (t / t₀) ≤ 1 := hT _ (Finset.mem_image_of_mem _ htT)
  have h_ne_zero_1056 : 0 < β t₀ := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff β).mpr ht₀)
  rw [map_div₀] at h1 ⊢
  exact (div_le_one₀ h_ne_zero_1056).mpr (hst.trans ((div_le_one₀ h_ne_zero_1056).mp h1))

theorem theta_zero_of_all_bounds_zero {K : Type} [Field K] [CharZero K] {S T : Finset K} (hD : BoundedArithmeticTheta S T)
    (hT : ∀ t ∈ T, t = 0) : ∀ s ∈ S, s = 0 := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hD 1 (fun n hn => Valuation.one_apply_of_ne_zero (Nat.cast_ne_zero.mpr hn)) s hs
  rw [hT t ht, map_zero] at hst
  by_contra h
  rw [Valuation.one_apply_of_ne_zero h] at hst
  exact one_ne_zero (le_antisymm hst bot_le)

end ValuationIntegrality_1

open ValuationIntegrality_1 in
theorem core_hypothesis_holds_5 : admissibility_hypothesis := by
  intro hSup hInt h_le_2249 K _ _ _ S T hD
  by_cases hT : ∃ t ∈ T, t ≠ 0
  · obtain ⟨t₁, h_loc_11096, ht₁⟩ := hT
    set T₀ := T.filter (· ≠ 0) with hT₀
    have key : ∀ p : S × T₀, ∃ M L : ℕ, M ≠ 0 ∧ ∀ᶠ τ : supported_on K in gen K,
        (∀ a ∈ T.image (· / p.2.1), τ.v (τ.φ a) ≤ 1) →
        τ.v M * τ.v (τ.φ (p.1.1 / p.2.1)) ≤ L ∧
          (IsNonarchimedean τ.v → τ.v M * τ.v (τ.φ (p.1.1 / p.2.1)) ≤ 1) :=
      fun p => h_le_2249 K _ _ (integral_ratio_of_bounded_theta hInt hD p.1.2 (Finset.mem_filter.mp p.2.2).2)
    choose M L hM exi_115 using key
    have h_loc_6215 : ∏ p, M p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hM p
    refine ⟨∏ p, M p, (∏ p, M p) * ∏ p, (L p + 1), h_loc_6215,
      mul_ne_zero h_loc_6215 (Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero _), ?_⟩
    have h_loc_1055 : ∀ᶠ τ : supported_on K in gen K, ∀ q : T × T₀, τ.φ (q.1.1 / q.2.1) = τ.φ q.1.1 / τ.φ q.2.1 :=
      eventually_all.mpr fun q => eventually_field_hom_supported.hol_100 _ _
    have h_loc_3868 : ∀ᶠ τ : supported_on K in gen K, ∀ q : S × T₀, τ.φ (q.1.1 / q.2.1) = τ.φ q.1.1 / τ.φ q.2.1 :=
      eventually_all.mpr fun q => eventually_field_hom_supported.hol_100 _ _
    filter_upwards [eventually_all.mpr exi_115, h_loc_1055, h_loc_3868, eventually_field_hom_supported.exists_bounded_local_ideal_expansion, (hSup K T T).2]
      with τ hτ h_loc_24018 h_mem_1138 h0 hpos
    have h_iff_20 := (hSup K T T).1 τ
    obtain ⟨a, h_loc_10277, ha⟩ := h_iff_20.2.2.2.2 ⟨t₁, h_loc_11096⟩
    have h_lt_906 : 0 < τ.ana_100 T := hpos.2.mpr ⟨t₁, h_loc_11096, ht₁⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [h0, map_zero] at ha
      linarith
    have h_mem_867 : a ∈ T₀ := Finset.mem_filter.mpr ⟨h_loc_10277, ha0⟩
    have bounded_field_representation_one : ∀ s : S, τ.v ((∏ p, M p : ℕ) : τ.k) * τ.v (τ.φ s) ≤
        (((∏ p, M p) * ∏ p, (L p + 1) : ℕ) : ℝ) * τ.ana_100 T ∧
        (IsNonarchimedean τ.v → τ.v ((∏ p, M p : ℕ) : τ.k) * τ.v (τ.φ s) ≤ τ.ana_100 T) := by
      intro s
      have h_exists_91 : ∀ b ∈ T.image (· / a), τ.v (τ.φ b) ≤ 1 := by
        intro b hb
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
        have := h_loc_24018 (⟨t, ht⟩, ⟨a, h_mem_867⟩)
        simp only at this
        rw [this, map_div₀, ← ha]
        exact div_le_one_of_le₀ (h_iff_20.2.2.1 t ht) h_lt_906.le
      have hp := hτ (s, ⟨a, h_mem_867⟩) h_exists_91
      have hq := h_mem_1138 (s, ⟨a, h_mem_867⟩)
      simp only at hp hq
      rw [hq, map_div₀, ← ha, ← mul_div_assoc, div_le_iff₀ h_lt_906, div_le_iff₀ h_lt_906, one_mul] at hp
      obtain ⟨hX1, hX2⟩ := hp
      set p : S × T₀ := (s, ⟨a, h_mem_867⟩)
      have hsplit := Finset.mul_prod_erase Finset.univ M (Finset.mem_univ p)
      set R := ∏ x ∈ Finset.univ.erase p, M x
      rw [← hsplit]
      push_cast
      rw [map_mul, mul_comm (τ.v (M p : τ.k)), mul_assoc]
      have h_loc_24386 : 0 ≤ τ.v (M p : τ.k) * τ.v (τ.φ s) := by positivity
      have hlo_118 : 0 ≤ τ.v (R : τ.k) := by positivity
      refine ⟨?_, fun hna => ?_⟩
      · have h_loc_14013 : τ.v (R : τ.k) ≤ R := τ.v.apply_nat_le_self R
        have hMp : (1 : ℝ) ≤ M p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hM p)
        have hLp : (L p : ℝ) ≤ ∏ q, ((L q : ℝ) + 1) := by
          have h := Finset.single_le_prod (f := fun q => L q + 1) (s := Finset.univ)
            (fun q _ => Nat.le_add_left 1 (L q)) (Finset.mem_univ p)
          have h' : ((L p + 1 : ℕ) : ℝ) ≤ ((∏ q, (L q + 1) : ℕ) : ℝ) := by exact_mod_cast h
          push_cast at h'
          linarith
        have hR1 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
        have hP0 : (0 : ℝ) ≤ ∏ q, ((L q : ℝ) + 1) := by positivity
        calc τ.v (R : τ.k) * (τ.v (M p : τ.k) * τ.v (τ.φ s))
            ≤ R * (L p * τ.ana_100 T) := mul_le_mul h_loc_14013 hX1 h_loc_24386 hR1
          _ ≤ (M p * R) * ((∏ q, ((L q : ℝ) + 1)) * τ.ana_100 T) := by
            apply mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_right hLp h_lt_906.le)
              (mul_nonneg (Nat.cast_nonneg _) h_lt_906.le) (by positivity)
          _ = _ := by ring
      · have hR1 : τ.v (R : τ.k) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
        calc τ.v (R : τ.k) * (τ.v (M p : τ.k) * τ.v (τ.φ s)) ≤ 1 * τ.ana_100 T :=
              mul_le_mul hR1 (hX2 hna) h_loc_24386 zero_le_one
          _ = τ.ana_100 T := one_mul _
    rcases S.eq_empty_or_nonempty with h_loc_16074 | eva_108
    · have hS0 : τ.ana_100 S = 0 := by subst h_loc_16074; simp [supported_on.ana_100]
      rw [hS0, mul_zero]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) h_iff_20.1, fun _ => h_iff_20.1⟩
    · obtain ⟨s, hs, he⟩ := ((hSup K S T).1 τ).2.2.2.2 eva_108
      rw [he]
      exact bounded_field_representation_one ⟨s, hs⟩
  · push Not at hT
    have hS := theta_zero_of_all_bounds_zero hD hT
    refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
    filter_upwards [eventually_field_hom_supported.exists_bounded_local_ideal_expansion] with τ h0
    have hS0 : τ.ana_100 S = 0 := by
      rcases S.eq_empty_or_nonempty with rfl | eva_108
      · simp [supported_on.ana_100]
      · obtain ⟨a, ha, he⟩ := ((hSup K S T).1 τ).2.2.2.2 eva_108
        rw [he, hS a ha, h0, map_zero]
    have adj_101 := ((hSup K T T).1 τ).1
    rw [hS0]
    exact ⟨by simpa using adj_101, fun _ => by simpa using adj_101⟩

end w_arith.ValuedFieldExtensions_5.RingExpr
