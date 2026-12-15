module
public import P.ErrorBoundTransform_M77087
public import P.SmallShiftDisagreementBound_M03986
public import P.LocalComponentLifting_M51577
public import P.PrimeFamilyEstimate_M49943
public import P.DistLeOfRareResidueError_M93241
public import P.ProfileSequenceBound_M29175
public import P.ExistsRightInverseMinorBound_M22128

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace PrimeDistribution_10

theorem loc_of_observable_relation {Γ Δ : Type} {Z : characteristic_locus → Γ} {Y : characteristic_locus → Δ} (h : Loc Z) (hY : observable_relation Y Z) : Loc Y := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => hY x y (hI hxy)⟩

theorem exists_uniform_local_pair (q₁ specialize_first_variable : ℕ) [NeZero q₁] [NeZero specialize_first_variable] :
    ∃ (X : characteristic_locus → ZMod q₁) (Y : characteristic_locus → ZMod specialize_first_variable), siegel_uniformization_1 (exi_114 X Y) ∧ Loc (exi_114 X Y) := by
  obtain ⟨E, J, -, hE, -⟩ := finsupp_dual_coordinate_relation (ZMod q₁ × ZMod specialize_first_variable) ∅
  exact ⟨fun ω => (E ω).1, fun ω => (E ω).2, hE, hE.1⟩

theorem uniformization_projective_transform {q₁ specialize_first_variable : ℕ} [NeZero q₁] [NeZero specialize_first_variable] {X : characteristic_locus → ZMod q₁} {Y : characteristic_locus → ZMod specialize_first_variable}
    (h : siegel_uniformization_1 (exi_114 X Y)) (k : ℤ) : siegel_uniformization_1 (valuation_of_directional_difference X fun ω => k * exists_uniform_adjoint_residual_bound Y ω) := by
  obtain ⟨hX, -, hXY⟩ := uniform_pair_iff.mp h
  refine Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.uniformization_of_indep hX (hXY.mono (FiniteMeasureModels.random_variable_relation_refl X) ?_)
  intro ω ω' he
  simp only [exists_uniform_adjoint_residual_bound, he]

theorem galois_translate_compatibility {q₁ specialize_first_variable : ℕ} {X : characteristic_locus → ZMod q₁} {Y : characteristic_locus → ZMod specialize_first_variable} (h : Loc (exi_114 X Y)) (k : ℤ) :
    Loc (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => k * exists_uniform_adjoint_residual_bound Y ω)) := by
  refine loc_of_observable_relation h ?_
  intro ω ω' he
  simp only [exi_114, Prod.mk.injEq] at he
  simp only [exists_uniform_adjoint_residual_bound, valuation_of_directional_difference, he.1, he.2]

theorem uniform_single_coordinate {Γ : Type} [Fintype Γ] {Z : characteristic_locus → Γ} (h : siegel_uniformization_1 Z) : siegel_uniformization_1 fun o (_ : Unit) => Z o := by
  let e : Γ ≃ (Unit → Γ) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv h e

def residue_pair_sub_mul_equiv {R : Type} [CommRing R] (u : Rˣ) (c : R) : R ≃ R :=
  (Units.mulLeft u).trans (Equiv.subLeft c)

theorem unit_difference_apply {R : Type} [CommRing R] (u : Rˣ) (c b : R) :
    residue_pair_sub_mul_equiv u c b = c - (u : R) * b := rfl

def exists_admissible_scale_index (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) : (ZMod ((P : ℕ) ^ 1))ˣ :=
  ZMod.unitOfCoprime 4 (by
    have h2 : Nat.Coprime 2 (P : ℕ) := (Nat.coprime_primes Nat.prime_two P.2).mpr (by omega)
    have h4 : Nat.Coprime (2 ^ 2) ((P : ℕ) ^ 1) := Nat.Coprime.pow 2 1 h2
    simpa using h4)

theorem coe_scale_unit_eq_four (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) : ((exists_admissible_scale_index P hP : (ZMod ((P : ℕ) ^ 1))ˣ) : ZMod ((P : ℕ) ^ 1)) = 4 := by
  unfold exists_admissible_scale_index
  rw [ZMod.coe_unitOfCoprime]
  norm_num

theorem frame_measure_nonneg (A : characteristic_locus → Prop) : 0 ≤ thi_100 A := by
  unfold thi_100
  exact measureReal_nonneg

theorem uniformized_pair_estimate {q₁ specialize_first_variable : ℕ} [NeZero q₁] [NeZero specialize_first_variable] {X : characteristic_locus → ZMod q₁} {Y : characteristic_locus → ZMod specialize_first_variable}
    (hXY : siegel_uniformization_1 (exi_114 X Y)) {m : ℕ} [NeZero m] {E₆ E' : characteristic_locus → ZMod m} (hE : siegel_uniformization_1 (exi_114 E₆ E')) {τ : ℝ}
    (hτ : thi_100 (fun ω => E₆ ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω)) ω) + thi_100 (fun ω => E' ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound Y) ω) +
      12 * (specialize_first_variable : ℝ) / q₁ ≤ τ) (v : ℕ) (wed_100 : v ≤ 6) :
    prime_power_residue_condition_1 τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω)
      (fun _ => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => (v : ℤ) * exists_uniform_adjoint_residual_bound Y ω)) := by
  obtain ⟨abv_100, -, h_ne_zero_575⟩ := uniform_pair_iff.mp hE
  have hu := (Indep.finite_polynomial_system_estimate abv_100 h_ne_zero_575.symm.symm (fun b => Equiv.subRight (((6 - v : ℕ) : ZMod m) * b))).1
  refine ⟨uniform_single_coordinate hu, fun _ => ?_⟩
  exact (small_shift_disagreement_bound hXY v wed_100).trans hτ

theorem uniform_residue_pair_of_large_prime {q₁ specialize_first_variable : ℕ} [NeZero q₁] [NeZero specialize_first_variable] {X : characteristic_locus → ZMod q₁} {Y : characteristic_locus → ZMod specialize_first_variable}
    (hXY : siegel_uniformization_1 (exi_114 X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {E₆ E' : characteristic_locus → ZMod ((P : ℕ) ^ 1)}
    (hE : siegel_uniformization_1 (exi_114 E₆ E')) (hind : Indep E' (exi_114 (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω)) E₆)) {τ : ℝ}
    (hτ : thi_100 (fun ω => E₆ ω ≠ derivation_residue_set ((P : ℕ) ^ 1) (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω)) ω) +
      thi_100 (fun ω => E' ω ≠ derivation_residue_set ((P : ℕ) ^ 1) (exists_uniform_adjoint_residual_bound Y) ω) + 12 * (specialize_first_variable : ℝ) / q₁ ≤ τ) :
    prime_power_residue_condition_1 τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω))
          (fun (_ : Unit) => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => ((2 : ℕ) : ℤ) * exists_uniform_adjoint_residual_bound Y ω))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (exi_114 (fun o (_ : Unit) => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω) o) (fun o (_ : Unit) => E₆ o)) := by
  set u := exists_admissible_scale_index P hP with hu
  have h_lt_332 : (u : ZMod ((P : ℕ) ^ 1)) = 4 := coe_scale_unit_eq_four P hP
  let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
    { toFun := fun x α => Sum.elim (fun _ => x.1) (fun _ => x.1 - 4 * x.2) α
      invFun := fun f => (f (Sum.inl ()), (u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) * (f (Sum.inl ()) - f (Sum.inr ())))
      left_inv := fun x => by
        obtain ⟨a, b⟩ := x
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, true_and]
        rw [← h_lt_332, sub_sub_cancel, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun f => by
        funext α
        rcases α with ⟨⟩ | ⟨⟩
        · rfl
        · simp only [Sum.elim_inr]
          rw [← h_lt_332, ← mul_assoc, Units.mul_inv, one_mul, sub_sub_cancel] }
  have h_loc_892 : (fun o α => Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω) α o) =
      fun ω => e (exi_114 E₆ E' ω) := by
    funext o α
    rcases α with ⟨⟩ | ⟨⟩ <;> rfl
  refine ⟨⟨?_, fun α => ?_⟩, ?_⟩
  · rw [h_loc_892]
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv hE e
  · rcases α with ⟨⟩ | ⟨⟩
    · have h1 := frame_measure_nonneg (fun ω => E' ω ≠ derivation_residue_set ((P : ℕ) ^ 1) (exists_uniform_adjoint_residual_bound Y) ω)
      have h2 : (0 : ℝ) ≤ 12 * (specialize_first_variable : ℝ) / q₁ := by positivity
      simp only [Sum.elim_inl]
      linarith
    · have h := (small_shift_disagreement_bound (m := (P : ℕ) ^ 1) (E₆ := E₆) (E' := E') hXY 2 (by norm_num)).trans hτ
      simp only [Sum.elim_inr]
      convert h using 4
  ·
    obtain ⟨-, h', -⟩ := uniform_pair_iff.mp hE
    have h_loc_20222 := (Indep.finite_polynomial_system_estimate h' hind fun w => residue_pair_sub_mul_equiv u w.2).2
    refine h_loc_20222.mono ?_ ?_
    · intro ω ω' h
      funext _
      simp only [unit_difference_apply, h_lt_332] at h
      exact h
    · intro ω ω' h
      simp only [exi_114, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩

theorem local_prime_residue_estimate {σ : Type} [Fintype σ] [DecidableEq σ] {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : prime_family_estimate ω S n a) {V : σ → characteristic_locus → ℤ} (hV : ∀ α, Loc (V α))
    (hE : ∀ P ∈ ω.S, ∃ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 (local_component_lifting S) E V) : SublatticeShiftAndTailConditions ω S n a V :=
  ⟨hV, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, hE P hP⟩⟩

theorem profile_bound_of_measurable_bounded {ω : indexed_polynomial_family_parameter_condition} {S r : ℝ} (hS : 1 ≤ S) (hrS : r ≤ S)
    (exh_100 : ∀ P ∈ ω.S, Real.log P ≤ S) {γ : Nat.Primes → ℝ → ℝ≥0}
    (hγ : ∀ P ∈ ω.S, Measurable (γ P) ∧ ∀ μ, (γ P μ : ℝ) ≤ r) :
    prime_family_estimate ω S 1 fun P (_ : Unit) => profile_sequence (γ P) := by
  refine ⟨fun P hP => ⟨fun _ => ?_, fun _ m μ => ?_⟩, by simpa using hS, fun P hP => by simpa using exh_100 P hP⟩
  · have hr : 0 ≤ r := le_trans (γ P 0).2 ((hγ P hP).2 0)
    exact profile_sequence_bound (hγ P hP).1 ⟨r.toNNReal, fun μ => by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr]; exact (hγ P hP).2 μ⟩
  · by_cases hm : m = 0
    · simp only [profile_sequence, hm, if_true]
      exact ((hγ P hP).2 μ).trans hrS
    · simp only [profile_sequence, hm, if_false, Pi.zero_apply, NNReal.coe_zero]
      linarith [(hγ P hP).2 0, (γ P 0).2]

end PrimeDistribution_10

end com_125
