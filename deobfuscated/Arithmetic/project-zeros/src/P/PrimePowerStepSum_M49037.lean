module

public import P.PrimePowerWindowIterateJump_M88766

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ExtendedRiemannHypothesis_1.PrimeAverages_3.FinitePrimeBounds

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem prime_power_step_sum (sh : G → ℕ → ℝ) (K₀ : ℕ) {Z u t : ℝ} (int_109 : Real.exp (u - t) ≤ Z) (φ : G → ℝ) :
    (∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p,
      ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
        Real.log p * ∑ c : G, sh c p * (if t ≤ u - j * Real.log p then φ (c ^ j) else 0)) =
      ∑ σ : G, φ σ * shift_profile_1 sh K₀ σ (Real.exp (u - t)) := by
  set ξ := Real.exp (u - t) with hξ
  have h_exists_120 : ∀ p : ℕ, p.Prime → ∀ j : ℕ, (t ≤ u - j * Real.log p ↔ (p : ℝ) ^ j ≤ ξ) := by
    intro p hp j
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [hξ, ← Real.log_le_iff_le_exp (pow_pos hp0 j), Real.log_pow]
    constructor <;> intro h <;> linarith
  have twisted_real_part_cosine_bound : ∀ N : ℕ, ⌊ξ⌋₊ ≤ N → ∀ g : ℕ → ℕ → ℝ,
      (∑ p ∈ Finset.Iic N with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 N with ((p : ℝ) ^ j ≤ ξ), g p j) =
        ∑ p ∈ Finset.Iic ⌊ξ⌋₊ with p.Prime ∧ K₀ < p,
          ∑ j ∈ Finset.Icc 1 ⌊ξ⌋₊ with ((p : ℝ) ^ j ≤ ξ), g p j := by
    intro N hN g
    have combine_arithmetic_bounds : ∀ p : ℕ, p.Prime →
        ((Finset.Icc 1 N).filter fun j => (p : ℝ) ^ j ≤ ξ) =
          (Finset.Icc 1 ⌊ξ⌋₊).filter fun j => (p : ℝ) ^ j ≤ ξ := by
      intro p hp
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        apply Nat.le_floor
        have hj2 : j < 2 ^ j := Nat.lt_two_pow_self
        have h_loc_8785 : (j : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast hj2
        have h2p : (2 : ℝ) ^ j ≤ (p : ℝ) ^ j :=
          pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) j
        linarith
      · rintro ⟨⟨h1, h3⟩, h2⟩
        exact ⟨⟨h1, h3.trans hN⟩, h2⟩
    calc (∑ p ∈ Finset.Iic N with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 N with ((p : ℝ) ^ j ≤ ξ), g p j)
        = ∑ p ∈ Finset.Iic N with p.Prime ∧ K₀ < p,
            ∑ j ∈ Finset.Icc 1 ⌊ξ⌋₊ with ((p : ℝ) ^ j ≤ ξ), g p j :=
          Finset.sum_congr rfl fun p hp => by rw [combine_arithmetic_bounds p (Finset.mem_filter.mp hp).2.1]
      _ = _ := by
          symm
          apply Finset.sum_subset
          · intro p hp
            have hp' := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hp'.1).trans hN), hp'.2⟩
          · intro p h_loc_6042 hpn
            have h_loc_10833 := (Finset.mem_filter.mp h_loc_6042).2
            have hlt : ⌊ξ⌋₊ < p := by
              by_contra hc
              exact hpn (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (not_lt.mp hc), h_loc_10833⟩)
            have h_le_6385 : ξ < p := Nat.lt_of_floor_lt hlt
            apply Finset.sum_eq_zero
            intro j hj
            have hj' := Finset.mem_filter.mp hj
            have hj1 := (Finset.mem_Icc.mp hj'.1).1
            exfalso
            have hpp : (p : ℝ) ≤ (p : ℝ) ^ j :=
              le_self_pow₀ (by exact_mod_cast h_loc_10833.1.one_le) (by omega)
            linarith [hj'.2]
  have h_loc_5629 : ∀ p j : ℕ, (∑ σ : G, φ σ * (Real.log p *
        ∑ c ∈ Finset.univ.filter (fun c : G => c ^ j = σ), sh c p)) =
      Real.log p * ∑ c : G, sh c p * φ (c ^ j) := by
    intro p j
    calc (∑ σ : G, φ σ * (Real.log p * ∑ c ∈ Finset.univ.filter (fun c : G => c ^ j = σ), sh c p))
        = ∑ σ : G, ∑ c ∈ Finset.univ.filter (fun c : G => c ^ j = σ), Real.log p * (sh c p * φ (c ^ j)) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c hc => ?_
          rw [(Finset.mem_filter.mp hc).2]
          ring
      _ = ∑ c : G, Real.log p * (sh c p * φ (c ^ j)) :=
          Finset.sum_fiberwise Finset.univ (fun c : G => c ^ j) _
      _ = Real.log p * ∑ c : G, sh c p * φ (c ^ j) := (Finset.mul_sum _ _ _).symm
  have hR : (∑ σ : G, φ σ * shift_profile_1 sh K₀ σ ξ) =
      ∑ p ∈ Finset.Iic ⌊ξ⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊ξ⌋₊ with ((p : ℝ) ^ j ≤ ξ),
        Real.log p * ∑ c : G, sh c p * φ (c ^ j) := by
    calc (∑ σ : G, φ σ * shift_profile_1 sh K₀ σ ξ)
        = ∑ σ : G, ∑ p ∈ Finset.Iic ⌊ξ⌋₊ with p.Prime ∧ K₀ < p,
            ∑ j ∈ Finset.Icc 1 ⌊ξ⌋₊ with ((p : ℝ) ^ j ≤ ξ),
              φ σ * (Real.log p * ∑ c ∈ Finset.univ.filter (fun c : G => c ^ j = σ), sh c p) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [shift_profile_1, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
      _ = ∑ p ∈ Finset.Iic ⌊ξ⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊ξ⌋₊ with ((p : ℝ) ^ j ≤ ξ),
            ∑ σ : G, φ σ * (Real.log p * ∑ c ∈ Finset.univ.filter (fun c : G => c ^ j = σ), sh c p) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => h_loc_5629 p j
  have hL : (∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p,
      ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
        Real.log p * ∑ c : G, sh c p * (if t ≤ u - j * Real.log p then φ (c ^ j) else 0)) =
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ ξ),
        Real.log p * ∑ c : G, sh c p * φ (c ^ j) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
    calc (∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
          Real.log p * ∑ c : G, sh c p * (if t ≤ u - j * Real.log p then φ (c ^ j) else 0))
        = ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
            if (p : ℝ) ^ j ≤ ξ then Real.log p * ∑ c : G, sh c p * φ (c ^ j) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : (p : ℝ) ^ j ≤ ξ
          · rw [if_pos hj]
            congr 1
            exact Finset.sum_congr rfl fun c _ => by rw [if_pos ((h_exists_120 p hpp j).mpr hj)]
          · rw [if_neg hj]
            simp [if_neg (mt (h_exists_120 p hpp j).mp hj)]
      _ = ∑ j ∈ (Finset.Icc 1 ⌊Z⌋₊).filter (fun j => (p : ℝ) ^ j ≤ Z) with ((p : ℝ) ^ j ≤ ξ),
            Real.log p * ∑ c : G, sh c p * φ (c ^ j) := (Finset.sum_filter _ _).symm
      _ = _ := by
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext j
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨h1, _⟩, h3⟩
            exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩
            exact ⟨⟨h1, h3.trans int_109⟩, h3⟩
  rw [hL, hR]
  exact twisted_real_part_cosine_bound ⌊Z⌋₊ (Nat.floor_mono int_109) (fun p j => Real.log p * ∑ c : G, sh c p * φ (c ^ j))

end ExtendedRiemannHypothesis_1.PrimeAverages_3.FinitePrimeBounds
