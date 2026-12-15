module
public import P.StandardMonomialFamily_M01572

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField

private lemma prod_zpow_single {M : Type} [DecidableEq M] [Fintype M] (μ : M → ℝ) (i : M) (j : ℕ) :
    ∏ k, μ k ^ (Pi.single i (j : ℤ) : M → ℤ) k = μ i ^ j := by
  rw [Fintype.prod_eq_single i (fun k hk => by simp [hk])]
  simp

private lemma local_value_bound {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (hV : ded_100) (D : Derivation F K K) (O : poi_100 F K) (w : AbsoluteValue F ℝ) (f : K)
    (L : ℕ) (μ ν : ℝ) (hμ : 0 < μ) (hν : 1 ≤ ν) (h0 : w (value_1 O f) ≤ ν)
    (hr : ∀ m < L, D^[m] f ≠ 0 →
      value_1 O (D^[m] f) ≠ 0 ∧ w (value_1 O (D^[m + 1] f) / value_1 O (D^[m] f)) ≤ μ) :
    ∀ j ≤ L, w (value_1 O (D^[j] f)) ≤ μ ^ j * ν := by
  have house_zero_2 : value_1 O (0 : K) = 0 := by
    simpa using ((hV F K).1 O).choose_spec.2.1 0
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ m ih =>
    have hm : m < L := hj
    have h_loc_18387 := ih hm.le
    by_cases hf : D^[m] f = 0
    · have : D^[m + 1] f = 0 := by
        rw [Function.iterate_succ_apply', hf, map_zero]
      rw [this, house_zero_2, map_zero]
      positivity
    · obtain ⟨eva_108, hle⟩ := hr m hm hf
      have hw : w (value_1 O (D^[m] f)) ≠ 0 := by simpa using eva_108
      have hpos : 0 < w (value_1 O (D^[m] f)) := lt_of_le_of_ne (by positivity) (Ne.symm hw)
      rw [map_div₀, div_le_iff₀ hpos] at hle
      calc w (value_1 O (D^[m + 1] f)) ≤ μ * w (value_1 O (D^[m] f)) := hle
        _ ≤ μ * (μ ^ m * ν) := by gcongr
        _ = μ ^ (m + 1) * ν := by ring

theorem number_field_absolute_value_estimate_9 : nonarchimedean_bound := by
  intro hV F K _ _ _ _ 𝓑 q M _ _ x Γ L S w μ ν θ hμ hν hθ hS _ hΓ hdiff
  refine ⟨fun i f hf => ⟨(hΓ i f hf).1, fun j hj => ?_⟩, fun i c hc => ?_⟩
  · rw [hS]
    obtain ⟨_, h0, hr⟩ := hΓ i f hf
    have := local_value_bound hV 𝓑.D (x i) w f L (μ i) ν (hμ i) hν h0 hr j hj
    rw [prod_zpow_single]
    simpa using this
  · obtain ⟨eva_108, hle⟩ := hdiff i c hc
    refine ⟨eva_108, ?_⟩
    rw [hS]
    have h1 : ∏ k, μ k ^ (Pi.single i ((1 : ℕ) : ℤ) : M → ℤ) k = μ i ^ 1 := prod_zpow_single μ i 1
    simp only [Nat.cast_one] at h1
    rw [h1]
    simpa using hle

end Corollaries_1.Curves_1
