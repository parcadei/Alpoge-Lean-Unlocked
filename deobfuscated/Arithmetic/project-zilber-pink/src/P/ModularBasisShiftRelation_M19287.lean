module

public import P.MeasureFinsetUnionLeSum_M50867
public import P.MixedRadixLt_M24918
public import P.DifferentialCoverTransform_M59972

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field.ResidueLevelMaps
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field ResidueSet

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem modular_basis_shift_relation (b : Module.Basis D ℤ O) {q N M : ℕ} [NeZero q] [NeZero N] [NeZero M] (π : O)
    {X X' : characteristic_locus → mem_of_coordinate_extension D q} {Y : characteristic_locus → mem_of_coordinate_extension D N} {W : characteristic_locus → mem_of_coordinate_extension D M} (hY : siegel_uniformization_1 Y)
    (hX' : ∀ ω, X' ω = X ω + basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b (Y ω)) -
      basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b (fun j => Y ω j + (((W ω j).val : ℕ) : ZMod N))))
    {τ : ℝ} (hM : (M : ℝ) ≤ τ * N) :
    thi_100 (fun ω => X' ω ≠ translate_coordinates b (X ω) (-(π * exists_uniform_adjoint_residual_bound b (W ω)))) ≤ (Fintype.card D : ℝ) * τ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key : ∀ ω, X' ω ≠ translate_coordinates b (X ω) (-(π * exists_uniform_adjoint_residual_bound b (W ω))) → ∃ j, N - M ≤ (Y ω j).val := by
    intro ω eva_108
    by_contra hno
    push_neg at hno
    apply eva_108
    have wed_100 : ∀ j, (Y ω j + (((W ω j).val : ℕ) : ZMod N)).val = (Y ω j).val + (W ω j).val := by
      intro j
      have hW : (W ω j).val < M := ZMod.val_lt _
      have hlt := hno j
      have hsum : (Y ω j).val + (W ω j).val < N := by omega
      have h_loc_14161 : (W ω j).val < N := by omega
      rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast, Nat.mod_eq_of_lt h_loc_14161]
      exact hsum
    have hiv : exists_uniform_adjoint_residual_bound b (fun j => Y ω j + (((W ω j).val : ℕ) : ZMod N)) = exists_uniform_adjoint_residual_bound b (Y ω) + exists_uniform_adjoint_residual_bound b (W ω) := by
      simp only [com_125.Field.exists_uniform_adjoint_residual_bound, wed_100, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    have hneg : basis_coordinates_mod b q (-(π * exists_uniform_adjoint_residual_bound b (W ω))) = -basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b (W ω)) := by
      rw [← coordinates_eq_basis_mod, map_neg, coordinates_eq_basis_mod]
    rw [hX' ω, hiv, mul_add, basis_coordinates_mod_add, translate_coordinates, hneg]
    abel
  have hY' : ∀ j, siegel_uniformization_1 fun ω => Y ω j := fun j => ((joint_iff_marginals_and_independence (E := fun j ω => Y ω j)).1 hY).1 j
  calc thi_100 _ ≤ thi_100 (fun ω => ∃ j, N - M ≤ (Y ω j).val) := ModularMeasure_12.event_weight_mono key
    _ ≤ ∑ j, thi_100 (fun ω => N - M ≤ (Y ω j).val) := measure_finset_union_le_sum (fun j ω => N - M ≤ (Y ω j).val)
    _ ≤ ∑ _j : D, τ := by
        apply Finset.sum_le_sum
        intro j _
        have hMN : N - (N - M) ≤ M := by omega
        calc thi_100 _ ≤ ((N - (N - M) : ℕ) : ℝ) / N := ModularMeasure_12.uniform_upper_tail_le (hY' j) _
          _ ≤ (M : ℝ) / N := by
              apply div_le_div_of_nonneg_right _ hN.le
              exact_mod_cast hMN
          _ ≤ τ := by rw [div_le_iff₀ hN]; exact hM
    _ = (Fintype.card D : ℝ) * τ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem frame_coordinate_probability_bound {h n : ℕ} [NeZero h] [NeZero n] [NeZero (n * h ^ 2)] [NeZero (h * n)]
    {V₀ : characteristic_locus → mem_of_coordinate_extension D (h ^ 2)} {H : characteristic_locus → mem_of_coordinate_extension D h} {Lt Y₀ : characteristic_locus → mem_of_coordinate_extension D n} (hH : siegel_uniformization_1 H) :
    thi_100 (fun ω => (fun j => (((V₀ ω j).val * n + (Y₀ ω j).val : ℕ) : ZMod (n * h ^ 2)) +
             ((((((H ω j).val * n + (Lt ω j).val : ℕ) : ZMod (h * n)) - (((Y₀ ω j).val : ℕ) : ZMod (h * n))).val : ℕ) :
               ZMod (n * h ^ 2))) ≠
      fun j => (((V₀ ω j + (((H ω j).val : ℕ) : ZMod (h ^ 2))).val * n + (Lt ω j).val : ℕ) : ZMod (n * h ^ 2))) ≤
      (Fintype.card D : ℝ) / h := by
  have gen : ∀ f g : characteristic_locus → mem_of_coordinate_extension D (n * h ^ 2),
      thi_100 (fun ω => f ω ≠ g ω) ≤ ∑ j, thi_100 (fun ω => f ω j ≠ g ω j) := fun f g =>
    (ModularMeasure_12.event_weight_mono fun ω hfg => Function.ne_iff.mp hfg).trans
      (measure_finset_union_le_sum (fun j ω => f ω j ≠ g ω j))
  have h_le_7456 : ∀ j, siegel_uniformization_1 fun ω => H ω j := fun j => ((joint_iff_marginals_and_independence (E := fun j ω => H ω j)).1 hH).1 j
  refine (gen _ _).trans ?_
  calc ∑ j, _ ≤ ∑ _j : D, (1 : ℝ) / h := by
        apply Finset.sum_le_sum
        intro j _
        exact ModularMeasure_12.frame_matrix_modular_expansion (D := n) (V₀ := fun ω => V₀ ω j) (L := fun ω => Lt ω j)
          (Y₀ := fun ω => Y₀ ω j) (h_le_7456 j)
    _ = (Fintype.card D : ℝ) / h := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end com_125.Field.ResidueLevelMaps
