module
public import P.ComapTrivialOrDiscrete_M45721
public import P.BaseChangeCompatibility_M95510
public import P.PrimeFamilyEstimate_M49943

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem uniformization_of_indep_local (w : FlatUltrafilterModel L) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → characteristic_locus → mem_of_coordinate_extension w.D (q α)} (hX : siegel_uniformization_1 fun o α => X α o) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    (hm : ∀ α, (P : ℕ) ^ n ≤ q α) :
    ∃ (Θ : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (Q : (α : σ) → characteristic_locus → Θ α)
      (dec : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α → mem_of_coordinate_extension w.D (q α)),
      (∀ α, Function.Injective (dec α)) ∧
        (∀ α e θ, w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (dec α (e, θ))) = e) ∧
        siegel_uniformization_1 (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, thi_100 (fun o => X α o ≠ dec α (E α o, Q α o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨j, hj⟩ := ArithmeticMass.exists_unit_basis_image (w.is_transcendence_basis_sum_elim β) (P : ℕ) n (w.prime_power_reduction P hP n)
  obtain ⟨E, Q, hU, hI, hpr⟩ := ArithmeticMass.exists_uniform_indep_residue_pair (σ := σ)
    (fun c => w.prime_power_reduction P hP n (w.is_transcendence_basis_sum_elim β c)) j hj.unit hX int_109 hXZ hm
  refine ⟨fun α => Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)),
    fun α => (inferInstance : Fintype (Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)))),
    fun α => (inferInstance : DecidableEq (Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)))),
    fun α => ⟨(⟨0, Nat.div_pos (hm α) (NeZero.pos _)⟩, 0)⟩, E, Q,
    fun α => ArithmeticMass.lift_residue_coordinates_1 (q := q α) (fun c => w.prime_power_reduction P hP n (w.is_transcendence_basis_sum_elim β c)) j hj.unit,
    fun α => ArithmeticMass.residue_coordinate_map_injective _ j hj.unit hj.unit_spec.symm, fun α e θ => ?_, hU, hI, ?_⟩
  · rw [ArithmeticMass.different_bound_eq_coordinate_sum w hP n]
    exact ArithmeticMass.sum_residue_param_eq _ j hj.unit hj.unit_spec.symm (e, θ)
  · intro α
    exact_mod_cast hpr α

theorem uniformization_of_encoding_bounds (w : FlatUltrafilterModel L) {β : L ≃ₐ[ℚ] L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} (hS : 1 ≤ S) (hω : w.GeneratedFunctionAlgebra ω) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : prime_family_estimate ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.EncodingSizeBounds ω S n q) {X : (α : σ) → characteristic_locus → mem_of_coordinate_extension w.D (q α)} (hX : siegel_uniformization_1 fun o α => X α o) :
    w.SublatticeShiftAndTailConditions ω S n a fun α => w.conjugate_integer_family β (X α) := by
  obtain ⟨hA, hcard, exh_100⟩ := hst
  obtain ⟨base_point_ideal, hIX⟩ := hX.1
  refine ⟨fun α => hX.1.smooth_curve_pair_function (fun o o' h => by
    have h' : X α o = X α o' := congrFun h α
    simp only [FlatUltrafilterModel.conjugate_integer_family, h']), hcard,
    fun P hP => ⟨(hA P hP).1, (hA P hP).2, exh_100 P hP, ?_⟩⟩
  have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have h_loc_6700 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have parabolic_lie_automorphism_iff_real : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have h := (hq α).2 P hP
    have h_mem_1963 := pow_pos hP0 n
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by nlinarith
    exact_mod_cast this
  obtain ⟨Θ, h_loc_19442, finite_configuration_data, iN, E, Q, dec, -, h_loc_10644, h_le_784, -, hpr⟩ := uniformization_of_indep_local w (β := β) hX
    (Z := fun _ : characteristic_locus => ()) ⟨∅, fun _ _ _ => rfl⟩
    (indep_of_disjoint_supports hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _))
    (hω (Finset.mem_coe.2 hP)) parabolic_lie_automorphism_iff_real
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Θ α) ≃ ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Θ α) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : siegel_uniformization_1 (exi_114 (fun o α => E α o) (fun o α => Q α o)) := FiniteMeasureModels.siegel_uniformization_comp_equiv h_le_784 e
  refine ⟨E, FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ w.pow_100 P n (w.conjugate_integer_family β (X α) o)} ⊆ {o | X α o ≠ dec α (E α o, Q α o)} := by
    intro o ho heq
    apply ho
    show E α o = w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X α o))
    rw [heq, h_loc_10644]
  have tan_101 : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  have h_loc_15316 := (hq α).2 P hP
  calc thi_100 (fun o => E α o ≠ w.pow_100 P n (w.conjugate_integer_family β (X α) o))
      ≤ thi_100 (fun o => X α o ≠ dec α (E α o, Q α o)) := measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ local_component_lifting S := by
      rw [div_le_iff₀ tan_101, local_component_lifting, inv_pow]
      push_cast
      have hS0 : (0 : ℝ) < S ^ 20 := by linarith
      have h_mem_1963 := pow_pos hP0 n
      calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (((P : ℕ) : ℝ) ^ n * S ^ 20) := by field_simp
        _ ≤ (S ^ 20)⁻¹ * q α := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hS0.le)
          nlinarith

end com_125.Field.Quantitative_1
