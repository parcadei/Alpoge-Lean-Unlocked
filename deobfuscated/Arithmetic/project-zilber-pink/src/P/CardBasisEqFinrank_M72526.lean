module
public import P.IsTranscendenceBasisSumElim_M90161
public import P.ExistsSmallIdealRepresentative_M12782
public import P.CardCarryPairsLe_M43925
public import P.ConvexBodyVolumeBound_M64554

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
open NumberField
namespace com_125.Field

namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem card_basis_eq_finrank : (Fintype.card h.D : ℝ) = (Module.finrank ℚ L : ℝ) := by
  rw [Module.finrank_eq_card_basis h.b]

theorem eventually_ideal_norm_bound : ∃ c : ℝ, ∀ extension_set_of_finset ≥ c, h.global_measure_hypothesis extension_set_of_finset := by
  classical
  choose C analytic_geometry hC using fun τ : L ≃ₐ[ℚ] L => exists_small_ideal_representative L (h.is_transcendence_basis_sum_elim τ)
  refine ⟨∑ τ, C τ, fun extension_set_of_finset extension_size_le τ 𝔞 depth_mul_dist_le x => ?_⟩
  obtain ⟨y, hy, hyb⟩ := hC τ 𝔞 depth_mul_dist_le x
  refine ⟨y, hy, fun j => (hyb j).trans ?_⟩
  rw [card_basis_eq_finrank]
  gcongr
  exact (Finset.single_le_sum (fun τ _ => (analytic_geometry τ).le) (Finset.mem_univ τ)).trans extension_size_le

theorem eventually_field_bound : ∃ c : ℝ, ∀ extension_set_of_finset ≥ c, h.uniform_measure_hypothesis extension_set_of_finset := by
  classical
  choose c hc0 hc using fun τ : L ≃ₐ[ℚ] L => exists_repr_le_house (L := L) (h.is_transcendence_basis_sum_elim τ)
  set K : (L ≃ₐ[ℚ] L) → ℝ := fun τ => c τ + ∑ j, house ((h.is_transcendence_basis_sum_elim τ j : 𝓞 L) : L) with hK
  have h_le_6175 : ∀ τ, 0 ≤ ∑ j, house ((h.is_transcendence_basis_sum_elim τ j : 𝓞 L) : L) := fun τ =>
    Finset.sum_nonneg fun j _ => house_nonneg _
  have hK0 : ∀ τ, 0 ≤ K τ := fun τ => add_nonneg (hc0 τ) (h_le_6175 τ)
  refine ⟨∑ τ, K τ, fun extension_set_of_finset extension_size_le τ a => ⟨fun j => ?_, ?_⟩⟩
  · have hKc : K τ ≤ extension_set_of_finset := (Finset.single_le_sum (fun τ _ => hK0 τ) (Finset.mem_univ τ)).trans extension_size_le
    have hcc : c τ ≤ extension_set_of_finset := le_trans (by simp only [hK]; linarith [h_le_6175 τ]) hKc
    exact (hc τ a j).trans (mul_le_mul_of_nonneg_right hcc (house_nonneg _))
  · have hKc : K τ ≤ extension_set_of_finset := (Finset.single_le_sum (fun τ _ => hK0 τ) (Finset.mem_univ τ)).trans extension_size_le
    have h_loc_1738 : ∑ j, house ((h.is_transcendence_basis_sum_elim τ j : 𝓞 L) : L) ≤ extension_set_of_finset :=
      le_trans (by simp only [hK]; linarith [hc0 τ]) hKc
    have ha : (h.is_transcendence_basis_sum_elim τ).equivFun.symm (fun j => (h.is_transcendence_basis_sum_elim τ).repr a j) = a :=
      (h.is_transcendence_basis_sum_elim τ).equivFun.symm_apply_apply a
    have h1 := house_basis_sum_le_1 (L := L) (h.is_transcendence_basis_sum_elim τ) (fun j => (h.is_transcendence_basis_sum_elim τ).repr a j)
    rw [ha] at h1
    refine h1.trans ?_
    calc ∑ j, |((h.is_transcendence_basis_sum_elim τ).repr a j : ℝ)| * house ((h.is_transcendence_basis_sum_elim τ j : 𝓞 L) : L)
        ≤ ∑ j, |((h.is_transcendence_basis_sum_elim τ).repr a j : ℝ)| * extension_set_of_finset := by
          gcongr with j
          exact (Finset.single_le_sum (fun i _ => house_nonneg ((h.is_transcendence_basis_sum_elim τ i : 𝓞 L) : L))
            (Finset.mem_univ j)).trans h_loc_1738
      _ = extension_set_of_finset * ∑ j, (|(h.is_transcendence_basis_sum_elim τ).repr a j| : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by push_cast; ring

theorem exists_uniform_norm_threshold : ∃ (m0 : ℕ) (c : ℝ), 0 < m0 ∧ ∀ extension_set_of_finset ≥ c, h.balanced_principal_multiple_spec extension_set_of_finset m0 := by
  obtain ⟨c, C, hc, hC, hS⟩ := exists_balanced_ideal_representatives L
  refine ⟨Nat.factorial ⌈C⌉₊, C + c⁻¹, Nat.factorial_pos _, fun extension_set_of_finset extension_size_le 𝔞 depth_mul_dist_le => ?_⟩
  obtain ⟨π, hπ, -, hb, 𝔪, hlo_136, -, hdvd⟩ := hS 𝔞 depth_mul_dist_le
  refine ⟨π, hπ, 𝔪, hlo_136, Ideal.le_of_dvd hdvd, fun φ => ?_⟩
  obtain ⟨h1, h2⟩ := hb φ
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  rw [card_basis_eq_finrank]
  refine ⟨h2.trans ?_, ?_⟩
  · gcongr; linarith
  · have h3 : (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ c⁻¹ * ‖φ (π : L)‖ := by
      rw [le_inv_mul_iff₀ hc]; exact h1
    exact h3.trans (by gcongr; linarith)

end MaskedCoefficientBounds

end com_125.Field
