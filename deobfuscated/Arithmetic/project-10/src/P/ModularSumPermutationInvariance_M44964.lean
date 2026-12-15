module
public import P.ModularTransformMul_M24239
public import P.CoeShiftDiv_M96580

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem modular_sum_permutation_invariance {Φ : ℍ → ℂ} {M N h : ℕ} (hh : 0 < h) (hMN : M ∣ N)
    (hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, modular_transform_1 Φ γ τ = modular_transform_1 Φ γ τ') {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) (ρ : Equiv.Perm (Fin h)) (δ : Fin h → SL(2, ℤ))
    (hδ : ∀ i, δ i * γ⁻¹ ∈ Gamma1 N ∧
      !![1, ((i : ℕ) : ℤ); 0, (h : ℤ)] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ i : Matrix (Fin 2) (Fin 2) ℤ) * !![1, ((ρ i : ℕ) : ℤ); 0, (h : ℤ)]) :
    ∃ g ∈ Gamma1 M, ∀ τ : ℍ,
      ∑ i ∈ Finset.range h, Φ (upper_half_plane_shift_div h i (γ • τ)) - ∑ i ∈ Finset.range h, Φ (upper_half_plane_shift_div h i τ) =
        h * modular_transform_1 Φ γ τ + modular_transform_1 Φ g τ := by
  have h_le_296 : Gamma1 N ≤ Gamma1 M := gamma_one_le_of_dvd hMN
  have h_le_6979 : Gamma0 N ≤ Gamma0 M := gamma_zero_le_of_dvd hMN
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin h)), δ i * γ⁻¹ ∈ Gamma1 M := fun i _ => h_le_296 (hδ i).1
  obtain ⟨g, h_le_8841, h_mem_1895⟩ :=
    exists_modular_transform_eq_sum (Gamma1_in_Gamma0 M) hΦ Finset.univ (fun i => δ i * γ⁻¹) hg
  refine ⟨g, h_le_8841, fun τ => ?_⟩
  have key : ∀ i : Fin h, Φ (upper_half_plane_shift_div h i (γ • τ)) =
      Φ (upper_half_plane_shift_div h (ρ i) τ) + modular_transform_1 Φ (δ i * γ⁻¹) τ + modular_transform_1 Φ γ τ := by
    intro i
    have hgi : δ i * γ⁻¹ ∈ Gamma0 M := Gamma1_in_Gamma0 M (hg i (Finset.mem_univ i))
    rw [fractional_transform_intertwines_action hh (hδ i).2 τ]
    have h1 := modular_transform_mul hΦ hgi γ (upper_half_plane_shift_div h (ρ i) τ)
    rw [inv_mul_cancel_right, hΦ _ hgi (upper_half_plane_shift_div h (ρ i) τ) τ,
      hΦ _ (h_le_6979 hγ) (upper_half_plane_shift_div h (ρ i) τ) τ] at h1
    simp only [modular_transform_1] at h1 ⊢
    linear_combination h1
  have hsum : ∑ i ∈ Finset.range h, Φ (upper_half_plane_shift_div h i (γ • τ)) =
      ∑ i : Fin h, Φ (upper_half_plane_shift_div h i (γ • τ)) :=
    (Fin.sum_univ_eq_sum_range (fun i => Φ (upper_half_plane_shift_div h i (γ • τ))) h).symm
  have hsum' : ∑ i ∈ Finset.range h, Φ (upper_half_plane_shift_div h i τ) = ∑ i : Fin h, Φ (upper_half_plane_shift_div h (ρ i) τ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => Φ (upper_half_plane_shift_div h i τ)) h]
    exact (Equiv.sum_comp ρ (fun i : Fin h => Φ (upper_half_plane_shift_div h i τ))).symm
  rw [hsum, hsum', h_mem_1895 τ]
  simp only [key, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

end Corollaries_1
