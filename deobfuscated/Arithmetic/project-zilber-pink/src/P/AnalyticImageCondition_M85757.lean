import Mathlib
import P.ExistsIntegralCommutatorExpansion_M78230

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.S

theorem enat_le_three_mul (a b k : ℕ∞) (c : ℕ) (h1 : ¬ ((c : ℕ∞) + 1 ≤ a + b))
    (h2 : k ≤ a + b + 2 * (c : ℕ∞)) : k ≤ 3 * (c : ℕ∞) := by
  have h3 : a + b ≤ (c : ℕ∞) :=
    (ENat.lt_add_one_iff (by simp)).mp (lt_of_not_ge h1)
  calc k ≤ a + b + 2 * (c : ℕ∞) := h2
    _ ≤ (c : ℕ∞) + 2 * (c : ℕ∞) := add_le_add h3 le_rfl
    _ = 3 * (c : ℕ∞) := by ring

theorem analytic_image_condition_1 : AnalyticFieldExtensions_1.S.analytic_image_condition_3 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h_arg_7443 _ _ _ _ _ _ _ h_le_7916 h_arg_10578 h_arg_3689 polynomial_field_data h_le_1860 h_loc_2888
    C F _ _ _ _ _ D hD ι _ _ t P Q R h_loc_9617 hQR h_loc_2301
  by_cases h1 : (Fintype.card ι : ℕ∞) + 1 ≤ exi_111 C (Set.range t) + exi_111 C (Set.range (coordinate_combination Q R))
  · exact Or.inl h1
  · right
    obtain ⟨K, _, _, _, t', l, s, r, LieDirectSumDecomposition, h_arg_685, hrk, ht, hx⟩ :=
      h_arg_7443 C F D hD ι t P Q R h_loc_9617 hQR h_loc_2301
    have h_loc_7828 : exi_111 C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) :=
      enat_le_three_mul _ _ _ _ h1 hrk
    have hlo_136 := h_le_7916 C K ι t' l s r LieDirectSumDecomposition h_arg_685
    obtain ⟨i, k, hik, θ, hθ, hu⟩ :=
      h_le_1860 C ι (linear_relation_space C t' l s r) (h_arg_10578 C K ι t' l s r LieDirectSumDecomposition h_arg_685) (h_arg_3689 C K ι t' l s r LieDirectSumDecomposition h_arg_685 h_loc_7828)
        (polynomial_field_data C K ι t' l s r LieDirectSumDecomposition h_arg_685 hlo_136)
    obtain ⟨h_loc_5180, h_le_1855⟩ := h_loc_2888 C K ι t' l s r LieDirectSumDecomposition h_arg_685 hlo_136 i k hik θ hθ hu
    refine ⟨i, k, hik, ?_, (hx i k).trans h_le_1855⟩
    rw [← ht i k]
    exact h_loc_5180

end AnalyticFieldExtensions_1.S
