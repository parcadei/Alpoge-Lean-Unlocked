module

public import P.WeierstrassValue_M10332

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField WeierstrassCurve

private theorem j_invariant_base_change {F K : Type} [Field F] [Field K] [Algebra F K]
    (W : WeierstrassCurve F) : jInv_1 (W.baseChange K) = algebraMap F K (jInv_1 W) := by
  simp [jInv_1, baseChange, map_c₄, map_Δ]

private theorem trivial_absolute_value_apply {K : Type} [Field K] [DecidablePred fun x : K => x = 0] (x : K) :
    AbsoluteValue.trivial (S := ℝ) x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [AbsoluteValue.trivial_apply hx]

private theorem trivial_absolute_value_nonarchimedean {K : Type} [Field K] [DecidablePred fun x : K => x = 0] :
    IsNonarchimedean (AbsoluteValue.trivial (R := K) (S := ℝ)) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  · exact (trivial_absolute_value_apply _).trans
      ((AbsoluteValue.trivial_apply (S := ℝ) hx).symm.le.trans (le_max_left _ _))

private theorem finite_place_order_zero_1 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    finite_place_order w (0 : F) = 0 := by
  simp [finite_place_order]

theorem elliptic_prime_estimate : weierstrass_degree_hypothesis := by
  classical
  intro ring_hom_ext_of_surjective_mod hint hclosed F _ _ W p T ρ hΔ hp hp3 hT hρ
  have h_ne_zero_901 : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have h_lt_505 : ρ ≠ 0 := by
    rintro rfl
    have h := hint _ AbsoluteValue.trivial _ trivial_absolute_value_nonarchimedean h_ne_zero_901 (trivial_absolute_value_apply _)
      (trivial_absolute_value_apply _) (trivial_absolute_value_apply _) (trivial_absolute_value_apply _) p T hp hp3 hT
    rw [← hρ, map_zero, map_zero, AbsoluteValue.trivial_apply h_ne_zero_901, one_pow] at h
    norm_num at h
  refine ⟨h_lt_505, fun w => ?_⟩
  obtain ⟨v, q, wed_100, hq, hvx⟩ := ring_hom_ext_of_surjective_mod F w
  have ten_101 (x : F) (n : ℕ) (hx : x ≠ 0) :
      v (algebraMap F _ x) ^ n = q ^ (-(n * finite_place_order w x)) := by
    rw [hvx x hx, ← zpow_natCast, ← zpow_mul]
    ring_nf
  have hle (m n : ℤ) : q ^ m ≤ q ^ n ↔ m ≤ n := zpow_le_zpow_iff_right₀ hq
  have hp1 : ((p - 1 : ℕ) : ℤ) = p - 1 := by have := hp.one_le; omega
  obtain ⟨h_loc_18716, h_loc_16619⟩ := hclosed _ v _ wed_100 h_ne_zero_901 p T hp hp3 hT
  rw [j_invariant_base_change, ← hρ] at h_loc_18716 h_loc_16619
  constructor
  · intro hj
    have hj1 : v (algebraMap F _ (jInv_1 W)) ≤ 1 := by
      by_cases hj0 : jInv_1 W = 0
      · simp [hj0]
      · rw [hvx _ hj0]
        exact zpow_le_one_of_nonpos₀ hq.le (by omega)
    have h := h_loc_18716 hj1
    rw [← map_ofNat (algebraMap F (AlgebraicClosure F)) 6, ten_101 _ _ (by norm_num), hvx _ h_lt_505,
      hle] at h
    push_cast [hp1] at h
    linarith
  · intro hj
    have hj0 : jInv_1 W ≠ 0 := fun h => by simp [h, finite_place_order_zero_1] at hj
    rcases h_loc_16619 (by rw [hvx _ hj0]; exact one_lt_zpow₀ hq (by omega)) with h | h
    · left
      rw [ten_101 _ _ hj0, hvx _ h_lt_505, hle, hp1] at h
      linarith
    · right
      rw [ten_101 _ _ h_lt_505, ten_101 _ _ hj0, ← zpow_add₀ (one_pos.trans hq).ne', ← zpow_zero q] at h
      have := zpow_right_injective₀ (one_pos.trans hq) hq.ne' h
      rw [hp1] at this
      linarith

end Corollaries_1
