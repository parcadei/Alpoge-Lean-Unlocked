module
public import P.RealLinearOfComplexMatrix_M91282
public import P.UniformizationOfEncodingBounds_M64431
public import P.ProbabilityFinsetExistsLeSum_M82610
public import P.MeasureLiftAddErrorLe_M30674
public import P.EventFunctionalMono_M01722

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field
open Ari_102 PrimeLocalAnalysis

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem exists_unit_basis_image {P n : ℕ} (hP : P.Prime) (h_loc_19757 : m = P ^ n) (hn : n ≠ 0)
    (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) : ∃ j, IsUnit (ρ (b j)) := by
  subst h_loc_19757
  haveI : NeZero (P ^ n) := ⟨pow_ne_zero _ hP.ne_zero⟩
  haveI : Fact (1 < P ^ n) := ⟨Nat.one_lt_pow hn hP.one_lt⟩
  by_contra h
  push_neg at h
  have hdvd : ∀ x : ZMod (P ^ n), ¬ IsUnit x → ∃ y, x = (P : ZMod (P ^ n)) * y := by
    intro x hx
    have hnc : ¬ (x.val).Coprime (P ^ n) := fun hc =>
      hx (by rw [← ZMod.natCast_zmod_val x]; exact (ZMod.isUnit_iff_coprime _ _).2 hc)
    have h_loc_13041 : P ∣ x.val := by
      by_contra hnd
      exact hnc (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hP).2 hnd).symm)
    obtain ⟨k, hk⟩ := h_loc_13041
    exact ⟨k, by rw [← ZMod.natCast_zmod_val x, hk]; push_cast; ring⟩
  choose y hy using fun j => hdvd _ (h j)
  have h1 : (1 : ZMod (P ^ n)) = ∑ j, ((b.repr 1 j : ℤ) : ZMod (P ^ n)) * ρ (b j) := by
    conv_lhs => rw [← map_one ρ, ← b.sum_repr (1 : O)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, zsmul_eq_mul]
  have h2 : (1 : ZMod (P ^ n)) = P * ∑ j, ((b.repr 1 j : ℤ) : ZMod (P ^ n)) * y j := by
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy j]
    ring
  have h0 : (1 : ZMod (P ^ n)) = 0 := by
    calc (1 : ZMod (P ^ n)) = 1 ^ n := (one_pow n).symm
      _ = (P : ZMod (P ^ n)) ^ n * (∑ j, ((b.repr 1 j : ℤ) : ZMod (P ^ n)) * y j) ^ n := by
          rw [← mul_pow, ← h2]
      _ = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  exact one_ne_zero h0

theorem map_adjoint_residual_eq_sum {q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (x : mem_of_coordinate_extension D q) :
    ρ (exists_uniform_adjoint_residual_bound b x) = ∑ j, (((x j).val : ℕ) : ZMod m) * ρ (b j) := by
  show ρ (∑ c, ((x c).val : ℤ) • b c) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul]
  push_cast
  rfl

namespace PrimeResidueField_1

theorem residual_sum_split {q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (x : mem_of_coordinate_extension D q) :
    ρ (exists_uniform_adjoint_residual_bound b x) = (((x j₀).val : ℕ) : ZMod m) * ρ (b j₀) +
      ∑ i : {i // i ≠ j₀}, (((x i.1).val : ℕ) : ZMod m) * ρ (b i.1) := by
  rw [map_adjoint_residual_eq_sum, Fintype.sum_eq_add_sum_subtype_ne _ j₀]

end PrimeResidueField_1

theorem uniform_basis_residue_bound {q : ℕ} [NeZero m] [NeZero q] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {X : characteristic_locus → mem_of_coordinate_extension D q} (hX : siegel_uniformization_1 X) {Δ : Type}
    {Z : characteristic_locus → Δ} (int_109 : Loc Z) (hXZ : Indep X Z) (hm : m ≤ q) :
    ∃ E : characteristic_locus → ZMod m, siegel_uniformization_1 E ∧ Indep E Z ∧ thi_100 (fun ω => E ω ≠ ρ (exists_uniform_adjoint_residual_bound b (X ω))) ≤ (m : ℝ) / q := by
  obtain ⟨j₀, hu⟩ := hρ
  have h_loc_7534 : siegel_uniformization_1 (exi_114 (fun ω => X ω j₀) (fun ω (i : {i // i ≠ j₀}) => X ω i.1)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.piSplitAt j₀ fun _ => ZMod q)
  obtain ⟨hY, _, h_arg_13501⟩ := uniform_pair_iff.1 h_loc_7534
  have h_loc_1057 : Indep (exi_114 (fun ω => X ω j₀) (fun ω (i : {i // i ≠ j₀}) => X ω i.1)) Z :=
    hXZ.mono (fun ω ω' h => congrArg (fun x : mem_of_coordinate_extension D q => (x j₀, fun i : {i // i ≠ j₀} => x i.1)) h)
      (FiniteMeasureModels.random_variable_relation_refl Z)
  have h_loc_15988 := (Indep.indep_pair_reassoc h_loc_1057.symm h_arg_13501).2
  obtain ⟨E', hle_121, h_loc_13117, hlo_101⟩ := ResidueSums.exists_subquotient_order_hom hm hY h_loc_15988
  have hs := Indep.finite_polynomial_system_estimate hle_121 h_loc_13117 fun w : Δ × ({i // i ≠ j₀} → ZMod q) =>
    (Units.mulRight hu.unit).trans
      (Equiv.addRight (∑ i : {i // i ≠ j₀}, (((w.2 i).val : ℕ) : ZMod m) * ρ (b i.1)))
  refine ⟨_, hs.1, hs.2.mono (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _), ?_⟩
  refine (ResidueSums.event_functional_mono fun ω hω => ?_).trans hlo_101
  intro heq
  apply hω
  rw [PrimeResidueField_1.residual_sum_split b ρ j₀, ← heq]
  simp [IsUnit.unit_spec]

theorem residue_uniformization_estimate {σ : Type} [Fintype σ] [DecidableEq σ] [NeZero m] (b : σ → Module.Basis D ℤ O)
    {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → characteristic_locus → mem_of_coordinate_extension D (q α)} (hX : siegel_uniformization_1 fun o α => X α o)
    {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z) (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (F : σ → characteristic_locus → mem_of_coordinate_extension D m) (Q : (α : σ) → characteristic_locus → (D → Fin (q α / m))),
      siegel_uniformization_1 (fun o α => (F α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => F α o), (fun α => Q α o))) Z ∧
        ∀ α, thi_100 (fun o => exists_uniform_adjoint_residual_bound (b α) (X α o) ≠
          exists_uniform_adjoint_residual_bound (b α) (F α o) + (m : ℤ) • ∑ j, ((Q α o j : ℕ) : ℤ) • b α j) ≤
            Fintype.card D * (m : ℝ) / q α :=
  ResidueFinset_2.uniform_coordinate_reduction_bound b hX int_109 hXZ hm

end com_125.Field
