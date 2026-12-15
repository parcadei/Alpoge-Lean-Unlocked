import P.ConstantSizeC_M35199

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

theorem one_le_constant_size (k : ℕ) : 1 ≤ constantSizeC_1 k := Nat.one_le_two_pow

def bounded_index_polynomial_system_condition (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) : Prop :=
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List FiniteVariableData, (∀ T ∈ 𝒯, T.AdmissibleHeightParameters ∧ k < T.k ∧ T.k ≤ constantSizeC_1 k) ∧
      ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
        (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * constantSizeC_1 k : ℕ) : ℝ) ≤ J → packing_polynomial_bounds s k ((Q + 1) * constantSizeC_1 k) J z ρ u g τ γ →
        ∃ T ∈ 𝒯, ∃ y : T.V → T.ι → ℤ, T.Val Q J y ∧
          ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), T.k < p → T.k ≤ N → N ^ 3 ≤ p →
            T.prime_coordinate_estimate_2 p N y (fun v l => derivation_finset_prod (y v l) / J) → weighted_polynomial_family n s k p z ρ u g τ γ

theorem constant_size_of_polynomial_bound (h : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), bounded_index_polynomial_system_condition ι κ φ n s k) :
    constant_size_condition constantSizeC_1 := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 abv_100
  obtain ⟨𝒯, hwf, h_mem_1440⟩ := h ι κ φ n s k h1 h2 h3 h4 h5 abv_100
  refine ⟨𝒯, fun T hT => ⟨(hwf T hT).1, (hwf T hT).2.2⟩, fun J₀ Q hH => ?_⟩
  intro J z ρ u g τ γ M blo_104 hz hρ hu hM h_loc_3483
  have h_loc_12961 := one_le_constant_size k
  have h_le_55 : J₀ ≤ (J₀ + Q + 1) * constantSizeC_1 k := by
    have := Nat.le_mul_of_pos_right (J₀ + Q + 1) h_loc_12961
    omega
  have h_le_1334 : (Q + 1) * constantSizeC_1 k ≤ (J₀ + Q + 1) * constantSizeC_1 k := Nat.mul_le_mul_right _ (by omega)
  have h_loc_16021 : (J₀ : ℝ) ≤ J := le_trans (by exact_mod_cast h_le_55) blo_104
  have h_loc_10616 : (((Q + 1) * constantSizeC_1 k : ℕ) : ℝ) ≤ J := le_trans (by exact_mod_cast h_le_1334) blo_104
  have h_loc_933 : (0 : ℝ) ≤ J := le_trans (by positivity) h_loc_10616
  obtain ⟨T, hT, y, hV, hK⟩ := h_mem_1440 Q J z ρ u g τ γ h_loc_10616 ⟨hz, hρ, hu⟩
  obtain ⟨_, h_mem_1543, _⟩ := hwf T hT
  have h_le_3860 : derivation_finset_prod M ≤ T.k * J :=
    le_trans h_loc_3483 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_mem_1543.le) h_loc_933)
  obtain ⟨p, hp, N, h_loc_18412, h_mem_894, hN, size_le_theta_pow, hr⟩ := hH T hT J h_loc_16021 y hV M hM h_le_3860
  exact ⟨p, hp, h_loc_18412, lt_trans h_mem_1543 h_mem_894, hK p N h_mem_894 hN size_le_theta_pow hr⟩

end w_arith.ConstantTuple_1
