import Mathlib
import P.DistLeOfRareResidueError_M16618

set_option autoImplicit false
namespace MatrixSubmoduleGeometry

private def lattice_weight_submodule {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ) (L : AddSubgroup (ι → ℤ))
    (ω : ι → ℤ) (n : ℕ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {ξ | ∀ j : ℤ, ∀ a ∈ L, ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • mixed_monomial_coordinate ω + mixed_monomial_coordinate a) = 0}
  add_mem' := by
    intro ξ ζ hξ hζ j a ha
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hξ j a ha,
      hζ j a ha, add_zero]
  zero_mem' := by
    intro j a ha
    simp
  smul_mem' := by
    intro c ξ hξ j a ha
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      hξ j a ha, mul_zero]

private lemma filtration_succ_le {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
    (L : AddSubgroup (ι → ℤ)) (ω : ι → ℤ) (n : ℕ) :
    lattice_weight_submodule r f L ω (n + 1) ≤ lattice_weight_submodule r f L ω n := by
  intro ξ hξ j a ha
  have h := hξ (2 * j) a ha
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ((2 * j : ℤ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings] at h
  exact h

theorem small_kernel_vector_of_independence : uniform_lie_comparison → differential_independence_3 → exists_small_kernel_vector_3 := by
  intro hA1 matrix_submodule_law ι _ _ E J r f L N ω W hN hL hf hW hξ
  set V := lattice_weight_submodule r f L ω
  have hanti : Antitone V := antitone_nat_of_succ_le (filtration_succ_le r f L ω)
  have eva_108 : ∀ n, V n ≠ ⊥ := by
    intro n h
    obtain ⟨ξ, h_ne_zero_246, h_loc_6851⟩ := hξ n
    have hmem : ξ ∈ V n := h_loc_6851
    rw [h, Submodule.mem_bot] at hmem
    exact h_ne_zero_246 hmem
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n, Module.finrank ℂ (V n₀) ≤ Module.finrank ℂ (V n) := by
    obtain ⟨n₀, h⟩ := Nat.sInf_mem (Set.range_nonempty fun n => Module.finrank ℂ (V n))
    refine ⟨n₀, fun n => ?_⟩
    have h' : Module.finrank ℂ (V n₀) = _ := h
    rw [h']
    exact Nat.sInf_le ⟨n, rfl⟩
  have szp_100 : ∀ n, V n₀ ≤ V n := by
    intro n
    have hmax : V (max n n₀) = V n₀ :=
      Submodule.eq_of_le_of_finrank_le (hanti (le_max_right n n₀)) (hn₀ _)
    exact hmax ▸ hanti (le_max_left n n₀)
  obtain ⟨ξ, h_mem_739, h_ne_zero_246⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (eva_108 n₀)
  obtain ⟨W', hW', house_zero_2⟩ := matrix_submodule_law ι E J (fun p => ∑ i, ξ i * f i p) L N ω hN hL
    ((hA1 ι E J).2.2 r ξ f hf) (fun n j a ha => szp_100 n h_mem_739 j a ha)
  exact ⟨ξ, h_ne_zero_246, fun x hx => house_zero_2 x (hW.2 hW' hx)⟩

end MatrixSubmoduleGeometry
