module
public import P.BasisCoordinatesMod_M45971
public import P.UniformizationRowSum_M31066

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field.IdealResidues
open Ari_102 PrimeLocalAnalysis com_125.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace ResidueFinset

theorem basis_lift_add_smul (b : Module.Basis D ℤ O) {q M : ℕ} (s : ℕ) (y : mem_of_coordinate_extension D q) (z : mem_of_coordinate_extension D M) :
    exists_uniform_adjoint_residual_bound b y + (s : O) * exists_uniform_adjoint_residual_bound b z = ∑ c, (((y c).val : ℤ) + s * (z c).val) • b c := by
  simp only [exists_uniform_adjoint_residual_bound, Finset.mul_sum, add_smul, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem basis_lift_coordinates_mod (b : Module.Basis D ℤ O) {N : ℕ} [NeZero N] (n : D → ℤ)
    (h0 : ∀ c, 0 ≤ n c) (hN : ∀ c, n c < N) :
    exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b N (∑ c, n c • b c)) = ∑ c, n c • b c := by
  simp only [exists_uniform_adjoint_residual_bound, basis_coordinates_mod, b.repr_sum_self]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h0 c) (hN c)]

theorem card_carry_pairs_le {s M N₁ : ℕ} [NeZero M] (h_arg_13166 : s ∣ N₁) (hs : 0 < s) {a : ℕ} (ha : a < N₁)
    {_ : DecidablePred fun c : ZMod M => s * M ≤ a + s * c.val} :
    ((Finset.univ.filter fun c : ZMod M => s * M ≤ a + s * c.val).card : ℝ) ≤ (N₁ / s : ℕ) := by
  obtain ⟨k, rfl⟩ := h_arg_13166
  rw [Nat.mul_div_cancel_left k hs]
  have hle : (Finset.univ.filter fun c : ZMod M => s * M ≤ a + s * c.val).card ≤
      (Finset.Ico (M - k) M).card := by
    refine Finset.card_le_card_of_injOn (fun c => c.val) ?_ ?_
    · intro c hc
      have hc' : s * M ≤ a + s * c.val := (Finset.mem_filter.1 hc).2
      have hlt : c.val < M := ZMod.val_lt c
      have hMk : M < k + c.val + 1 := by
        by_contra hh
        push_neg at hh
        have h1 : s * (k + c.val + 1) ≤ s * M := Nat.mul_le_mul_left s hh
        nlinarith
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega
    · intro c _ c' _ h
      exact ZMod.val_injective M h
  rw [Nat.card_Ico] at hle
  exact_mod_cast hle.trans (by omega)

end ResidueFinset

open ResidueFinset com_125.Field.ResidueFinset_1 in
theorem uniform_independent_coordinate_extension (b : Module.Basis D ℤ O) {s N N₁ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (h_arg_13166 : s ∣ N₁) {X₁ : characteristic_locus → mem_of_coordinate_extension D N₁} {T : characteristic_locus → O} {Z' : characteristic_locus → mem_of_coordinate_extension D M}
    (int_109 : siegel_uniformization_1 Z') (hi : Indep Z' fun ω => (X₁ ω, T ω)) :
    thi_100 (fun ω => exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b N (exists_uniform_adjoint_residual_bound b (translate_coordinates b (X₁ ω) (T ω)) + (s : O) * exists_uniform_adjoint_residual_bound b (Z' ω))) ≠
      exists_uniform_adjoint_residual_bound b (translate_coordinates b (X₁ ω) (T ω)) + (s : O) * exists_uniform_adjoint_residual_bound b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exact absurd (by rw [hNM, h, zero_mul]) (NeZero.ne N)
    · exact h
  have h_loc_1740 : ∀ j, thi_100 (fun ω => s * M ≤ (translate_coordinates b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) ≤
      (N₁ : ℝ) / N := by
    intro j
    have hij : Indep (fun ω => Z' ω j) (fun ω => (X₁ ω, T ω)) :=
      hi.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => h)
    refine (ResidueSums.uniform_probability_le_of_card (uniformization_row_sum int_109 j) hij
      (fun matrix_lattice_of_coprime_level c => s * M ≤ (translate_coordinates b matrix_lattice_of_coprime_level.1 matrix_lattice_of_coprime_level.2 j).val + s * c.val) (m := ((N₁ / s : ℕ) : ℝ))
      fun ω => card_carry_pairs_le h_arg_13166 hs (ZMod.val_lt (translate_coordinates b (X₁ ω) (T ω) j))).trans
      (le_of_eq ?_)
    rw [ZMod.card, Nat.cast_div h_arg_13166 (by exact_mod_cast hs.ne'), hNM, Nat.cast_mul]
    field_simp
  calc thi_100 _ ≤ thi_100 (fun ω => ∃ j ∈ (Finset.univ : Finset D),
        s * M ≤ (translate_coordinates b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) := by
        refine ResidueSums.event_functional_mono fun ω hω => ?_
        by_contra hc
        push_neg at hc
        apply hω
        rw [basis_lift_add_smul]
        refine basis_lift_coordinates_mod b _ (fun c => by positivity) fun c => ?_
        have := hc c (Finset.mem_univ c)
        rw [hNM]
        exact_mod_cast this
    _ ≤ ∑ j ∈ (Finset.univ : Finset D),
        thi_100 (fun ω => s * M ≤ (translate_coordinates b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) := finite_union_le_sum _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), ((N₁ : ℝ) / N) := Finset.sum_le_sum fun j _ => h_loc_1740 j
    _ = Fintype.card D * (N₁ : ℝ) / N := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end com_125.Field.IdealResidues
