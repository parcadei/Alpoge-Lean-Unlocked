module

public import P.GenericPointDegreeComparison_M86723

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ExtendedRiemannHypothesis_1.PrimeAverages_3

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem bounded_profile_support (sh : G → ℕ → ℝ) (K₀ : ℕ) {η' l U Z : ℝ} {n : ℕ} (hη : 0 < η') (hl : 0 ≤ l)
    (h_le_8002 : l ≤ U) (int_109 : Real.exp l ≤ Z) (F : G → ℝ → ℝ) (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n)
    (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (h_arg_11102 : ∀ τ, compatible_reduction_step η' (F τ)) :
    shifted_correlation sh K₀ Z U F F = shifted_function_average sh K₀ l F := by
  classical
  have hint : ∀ (s : ℝ) (τ σ : G),
      ∫ u in (0 : ℝ)..U, F τ (u - s) * F σ u * Real.exp (-u) =
        ∫ u in (0 : ℝ)..l, F τ (u - s) * F σ u * Real.exp (-u) := by
    intro s τ σ
    rw [intervalIntegral.integral_of_le (hl.trans h_le_8002), intervalIntegral.integral_of_le hl]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Set.Ioc_subset_Ioc_right h_le_8002) ?_
    intro x hx
    have h_le_2154 : l < x := by
      by_contra h
      exact hx.2 ⟨hx.1.1, not_lt.mp h⟩
    rw [hFs σ x (Or.inr h_le_2154.le)]
    ring
  have h_mem_816 : ∀ (s : ℝ) (τ σ : G), l ≤ s →
      ∫ u in (0 : ℝ)..l, F τ (u - s) * F σ u * Real.exp (-u) = 0 := by
    intro s τ σ hs
    have hz : ∀ u : ℝ, F τ (u - s) * F σ u * Real.exp (-u) = 0 := by
      intro u
      rcases lt_or_ge u l with h | h
      · rw [hFs τ (u - s) (Or.inl (by linarith))]
        ring
      · rw [hFs σ u (Or.inr h)]
        ring
    simp [hz]
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℝ, ∀ p j : ℕ, T p j = Real.log p * ∑ c : G, sh c p * ∑ τ : G,
      ∫ u in (0 : ℝ)..l, F τ (u - j * Real.log p) * F (c ^ j * τ) u * Real.exp (-u) :=
    ⟨_, fun _ _ => rfl⟩
  have h_loc_6865 : ∀ p j : ℕ, l ≤ j * Real.log p → T p j = 0 := by
    intro p j h
    have hz : ∀ c τ : G, ∫ u in (0 : ℝ)..l,
        F τ (u - j * Real.log p) * F (c ^ j * τ) u * Real.exp (-u) = 0 :=
      fun c τ => h_mem_816 _ _ _ h
    rw [hT]
    simp [hz]
  have hL : shifted_correlation sh K₀ Z U F F = ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p,
      ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z), T p j := by
    unfold shifted_correlation
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hT]
    simp only [hint]
  have hR : shifted_function_average sh K₀ l F = ∑ p ∈ Finset.Iic ⌊Real.exp l⌋₊ with p.Prime ∧ K₀ < p,
      ∑ j ∈ Finset.Icc 1 ⌊l / Real.log p⌋₊, T p j := by
    unfold shifted_function_average
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hT]
  rw [hL, hR]
  have exh_100 : ∀ p : ℕ, p.Prime → 0 < Real.log p := fun p hp =>
    Real.log_pos (by exact_mod_cast hp.one_lt)
  have h_subset_55 : (Finset.Iic ⌊Real.exp l⌋₊).filter (fun p => p.Prime ∧ K₀ < p) ⊆
      (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono int_109), hp.2⟩
  have h_loc_7099 : ∀ p ∈ (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p),
      p ∉ (Finset.Iic ⌊Real.exp l⌋₊).filter (fun p => p.Prime ∧ K₀ < p) →
      ∑ j ∈ Finset.Icc 1 ⌊l / Real.log p⌋₊, T p j = 0 := by
    intro p hp hp'
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp hp'
    have hlt : ⌊Real.exp l⌋₊ < p := by
      by_contra h
      exact hp' ⟨not_lt.mp h, hp.2⟩
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp l < p := (Nat.floor_lt (Real.exp_pos l).le).mp hlt
    have mul_map_div_of_fixed : l < Real.log p := (Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos l])).mpr parabolic_lie_automorphism_exp_of_nilpotent_ad
    refine Finset.sum_eq_zero fun j hj => h_loc_6865 p j ?_
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    nlinarith [exh_100 p hp.2.1]
  have h_subset_80 : ∀ p ∈ (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p),
      Finset.Icc 1 ⌊l / Real.log p⌋₊ ⊆ (Finset.Icc 1 ⌊Z⌋₊).filter (fun j => (p : ℝ) ^ j ≤ Z) := by
    intro p hp j hj
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp
    have hpr := hp.2.1
    have mul_map_div_of_fixed := exh_100 p hpr
    rw [Finset.mem_Icc] at hj
    have hjl : (j : ℝ) ≤ l / Real.log p :=
      (Nat.cast_le.mpr hj.2).trans (Nat.floor_le (div_nonneg hl mul_map_div_of_fixed.le))
    have h_loc_15183 : (j : ℝ) * Real.log p ≤ l := (le_div_iff₀ mul_map_div_of_fixed).mp hjl
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have ten_101 : (p : ℝ) ^ j = Real.exp (j * Real.log p) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hp0 j)]
    have h_loc_22801 : (p : ℝ) ^ j ≤ Z := by
      rw [ten_101]
      exact (Real.exp_le_exp.mpr h_loc_15183).trans int_109
    have h_le_639 : j ≤ p ^ j := (Nat.lt_pow_self hpr.one_lt).le
    have h_loc_4759 : (j : ℝ) ≤ Z := by
      have : (j : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h_le_639
      linarith
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hj.1, Nat.le_floor h_loc_4759⟩, h_loc_22801⟩
  have h_mem_1702 : ∀ p ∈ (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p),
      ∀ j ∈ (Finset.Icc 1 ⌊Z⌋₊).filter (fun j => (p : ℝ) ^ j ≤ Z),
      j ∉ Finset.Icc 1 ⌊l / Real.log p⌋₊ → T p j = 0 := by
    intro p hp j hj hj'
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp
    have mul_map_div_of_fixed := exh_100 p hp.2.1
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj hj'
    have hlt : ⌊l / Real.log p⌋₊ < j := by
      by_contra h
      exact hj' ⟨hj.1.1, not_lt.mp h⟩
    have h1 : l / Real.log p < j := (Nat.floor_lt (div_nonneg hl mul_map_div_of_fixed.le)).mp hlt
    exact h_loc_6865 p j ((div_lt_iff₀ mul_map_div_of_fixed).mp h1).le
  calc _ = ∑ p ∈ (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p),
        ∑ j ∈ Finset.Icc 1 ⌊l / Real.log p⌋₊, T p j :=
        Finset.sum_congr rfl fun p hp => (Finset.sum_subset (h_subset_80 p hp) (h_mem_1702 p hp)).symm
    _ = _ := (Finset.sum_subset h_subset_55 h_loc_7099).symm

end ExtendedRiemannHypothesis_1.PrimeAverages_3
