module
public import P.BasisCardPos_M08997
public import P.DomainMul_M02695
public import P.SublatticeInjectiveMatrixBound_M48806

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem generated_subspaces_height_comparison {S S' : h.W.M.Sub κ} (hS : h.W.GeneratedSublattice S) (hS' : h.W.GeneratedSublattice S') (hle : S' ≤ S)
    (g : Matrix κ' κ (𝓞 L)) (hg : Function.Injective (derivation_frame_base_change h.ω g).mulVec) {N : ℕ} (hN : 1 ≤ N)
    (h_loc_11898 : rational_matrix_height_bound (cast_int_matrix ℚ (derivation_frame_base_change h.ω g)) N) :
    h.finite_model_statistic S - h.finite_model_statistic S' - (Fin_101.eta_100 S - Fin_101.eta_100 S') * Real.log N -
        3 * scaled_observable_preserves_invariant_tensors (Fintype.card κ + 2 * Fintype.card κ') -
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D) ≤
      h.finite_model_statistic (S.map (toF g)) - h.finite_model_statistic (S'.map (toF g)) := by
  have h_loc_2541 : ∀ T : h.W.M.Sub κ, h.e κ' (T.map (toF g)) = DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (derivation_frame_base_change h.ω g) (h.e κ T) := by
    intro T
    rw [h.e_map, derivation_frame_map_cast h.ω h.b h.b_eq]
  have key := com_125.sublattice_injective_matrix_bound h.deg (h.generated_sublattice_restrict_scalars S hS) (h.generated_sublattice_restrict_scalars S' hS') (OrderHomClass.mono (h.e κ) hle)
    (derivation_frame_base_change h.ω g) hg hN h_loc_11898
  rw [h.rank_map_eq_card_mul, h.rank_map_eq_card_mul, Fintype.card_prod, Fintype.card_prod] at key
  have eva_108 : Nonempty h.D := h.ω.index_nonempty
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast Fintype.card_pos
  have exists_homogeneous_specialization : scaled_observable_preserves_invariant_tensors (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      (Fintype.card h.D : ℝ) * (scaled_observable_preserves_invariant_tensors (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) := by
    have hc : Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
        (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D := by ring
    rw [hc]
    unfold scaled_observable_preserves_invariant_tensors
    rcases Nat.eq_zero_or_pos (Fintype.card κ + 2 * Fintype.card κ') with h0 | h0
    · have h_loc_23187 : (Fintype.card κ : ℝ) + 2 * Fintype.card κ' = 0 := by exact_mod_cast h0
      rw [h0]
      simp [h_loc_23187]
    · have h_loc_23187 : (0 : ℝ) < Fintype.card κ + 2 * Fintype.card κ' := by exact_mod_cast h0
      push_cast
      rw [show (2 : ℝ) * ((Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D) =
          (2 * (Fintype.card κ + 2 * Fintype.card κ')) * Fintype.card h.D  by ring,
        Real.log_mul (by positivity) hd.ne']
      ring
  rw [exists_homogeneous_specialization] at key
  unfold finite_model_statistic
  rw [h_loc_2541 S, h_loc_2541 S']
  have height_ratio_le := div_le_div_of_nonneg_right key hd.le
  calc _ = (h.deg.deg (h.e κ S) - h.deg.deg (h.e κ S') -
          (Fintype.card h.D * Fin_101.eta_100 S - Fintype.card h.D * Fin_101.eta_100 S') * Real.log N -
          3 * ((Fintype.card h.D : ℝ) * (scaled_observable_preserves_invariant_tensors (Fintype.card κ + 2 * Fintype.card κ') +
            (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)))) /
          Fintype.card h.D := by
        field_simp
        ring
    _ ≤ _ := height_ratio_le
    _ = _ := by ring

end Ext

end com_125.Field
