module
public import P.FiniteSystemHypotheses_M63480
public import P.SpanNatCastMulLe_M05607
public import P.FinsetSumMemCone_M52545
public import P.CharacteristicFamilyPostcomp_M47067

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1.ContinuousFieldMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

theorem valuation_matrix_comp {K : Type} [Field K] (W : NormalizedMeasureAction K) {A Γ Γ' Δ : Type} (f : A → Γ) (g : A → Δ)
    (hfg : Setoid.ker f = Setoid.ker g) (φ : Γ → Γ') (hφ : Function.Injective φ) (Y : characteristic_locus → A) :
    witt_lift_matrix_condition W (fun o => φ (f (Y o))) = witt_lift_matrix_condition W (fun o => g (Y o)) := by
  have hk : ∀ x y : A, f x = f y ↔ g x = g y := fun x y => Setoid.ext_iff.mp hfg x y
  apply valuation_matrix_eq_of_same_fibers
  · intro o o' h
    exact congrArg φ ((hk (Y o) (Y o')).mpr h)
  · intro o o' h
    exact (hk (Y o) (Y o')).mp (hφ h)

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ} [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair]

variable (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair) {X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair}

open Classical in
theorem weighted_conjugate_residue_sum (hX : siegel_uniformization_1 fun o i => X i o) {p : PadicComplexValuation L} (hp : p ∈ D.Ps ∪ D.P₂) :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun i : κ × Fin D.N => (D.affine_product_remainder_le i.1 p).toNNReal • witt_lift_matrix_condition w.W (fun o =>
      (Ideal.Quotient.mk (D.padic_prime_ideal p) (w.conjugate_integer_family D.σ (X i) o), optional_coordinate_row (D.Ω i.1) (X i o), ()))) = D.padic_coordinate_value X p := by
  classical
  have hm0 : w.m0 ≠ 0 := w.radial_contraction.initial_index_pos_1.ne'
  haveI : NeZero w.m0 := ⟨hm0⟩
  have hlo_100 : ∀ α, add_le_pow_add_succ α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.factor_eq_prime_prod α]; simp only [RankOneComparisonData.M, RankOneComparisonData.N₀, mul_assoc]
  have h_ne_zero_1044 : ∀ α, w.m0 * D.M α * D.v₁ ≠ 0 := fun α => by rw [← hlo_100 α]; exact NeZero.ne _
  have h_loc_6172 : ∀ i : κ × Fin D.N, NeZero (D.M i.1) ∧ NeZero D.v₁ ∧ NeZero (D.v' i.1) := fun i => by
    have h := h_ne_zero_1044 i.1
    refine ⟨⟨fun h' => h (by rw [h', mul_zero, zero_mul])⟩, ⟨fun h' => h (by rw [h', mul_zero])⟩,
      ⟨fun h' => NeZero.ne representation_mem_of_pair (by rw [D.eq_mul_factor i.1, h', mul_zero])⟩⟩
  have hσ' : ∀ j, w.is_transcendence_basis_sum_elim D.σ j = (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) D.σ).toRingEquiv (w.is_transcendence_basis_sum_elim 1 j) := fun j => by
    simp only [Ext.is_transcendence_basis_sum_elim, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply, MulSemiringAction.toAlgEquiv_apply,
      one_smul]
    rfl
  by_cases hPs : p ∈ D.Ps
  · have commuting_matrix_polynomial_relation := D.frobenius_at_places p hPs
    have hι : p.1.ι ((w.m0 : ℕ) : 𝓞 L) ≠ 0 := by
      rw [map_natCast]
      intro h
      rw [CharP.cast_eq_zero_iff (prime_field_alg_closure p.1.P) (p.1.P : ℕ)] at h
      have hle : ((p.1.P : ℕ) : ℝ) ≤ (w.m0 : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
      linarith [w.radial_contraction.initial_mass_le_extension, commuting_matrix_polynomial_relation.2.1]
    have e1 : ∀ i : κ × Fin D.N, witt_lift_matrix_condition w.W (fun o =>
        (Ideal.Quotient.mk (D.padic_prime_ideal p) (w.conjugate_integer_family D.σ (X i) o), optional_coordinate_row (D.Ω i.1) (X i o), ())) =
          witt_lift_matrix_condition w.W (D.local_coordinate_pair X p i) := by
      intro i
      haveI := (h_loc_6172 i).1; haveI := (h_loc_6172 i).2.1; haveI := (h_loc_6172 i).2.2
      exact valuation_matrix_comp w.W (ideal_residue_coordinates (w.is_transcendence_basis_sum_elim D.σ) (D.padic_prime_ideal p) w.m0 (D.M i.1) (q := representation_mem_of_pair))
        (fun x : mem_of_coordinate_extension w.D representation_mem_of_pair => (p.1.ι (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (change_coordinate_modulus w.m0 (D.M i.1) x)),
          split_witt_coordinates w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
        (frobenius_residue_kernel_comparison (add_le_pow_add_succ := add_le_pow_add_succ i.1) (hlo_100 i.1) (D.eq_mul_factor i.1) (w.is_transcendence_basis_sum_elim 1) (w.is_transcendence_basis_sum_elim D.σ) _ hσ' p.1.ι hι
          (fun a => commuting_matrix_polynomial_relation.1 a) (by simp only [RankOneComparisonData.padic_prime_ideal, if_pos hPs]))
        (fun z => (z.1, z.2, ())) (fun z z' h => by simpa [Prod.ext_iff] using h) (X i)
    unfold RankOneComparisonData.padic_coordinate_value
    rw [if_pos hPs]
    simp only [exists_iterate_close_to_constant]
    congr 1
    funext i
    rw [e1 i]
    simp only [RankOneComparisonData.affine_product_remainder_le, if_pos hPs]
  · have hP2 : p ∈ D.P₂ := (Finset.mem_union.mp hp).resolve_left hPs
    have e2 : ∀ i : κ × Fin D.N, witt_lift_matrix_condition w.W (fun o =>
        (Ideal.Quotient.mk (D.padic_prime_ideal p) (w.conjugate_integer_family D.σ (X i) o), optional_coordinate_row (D.Ω i.1) (X i o), ())) =
          witt_lift_matrix_condition w.W (D.split_fiber_coordinates X i) := by
      intro i
      haveI := (h_loc_6172 i).1; haveI := (h_loc_6172 i).2.1; haveI := (h_loc_6172 i).2.2
      exact valuation_matrix_comp w.W (ideal_residue_coordinates (w.is_transcendence_basis_sum_elim D.σ) (D.padic_prime_ideal p) w.m0 (D.M i.1) (q := representation_mem_of_pair))
        (fun x : mem_of_coordinate_extension w.D representation_mem_of_pair => (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) D.N₀ (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (change_coordinate_modulus w.m0 (D.M i.1) x)),
          split_witt_coordinates w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
        (principal_residue_kernel_eq (add_le_pow_add_succ := add_le_pow_add_succ i.1) (hlo_100 i.1) (D.eq_mul_factor i.1) (w.is_transcendence_basis_sum_elim 1) (w.is_transcendence_basis_sum_elim D.σ) _ hσ'
          (N₀ := D.N₀) ⟨D.u i.1, rfl⟩ (by simp only [RankOneComparisonData.padic_prime_ideal, if_neg hPs]))
        (fun z => (z.1, z.2, ())) (fun z z' h => by simpa [Prod.ext_iff] using h) (X i)
    have hU := joint_iff_marginals_and_independence.mp hX
    have h_loc_10636 : joint_observable_condition (D.split_fiber_coordinates X) := characteristic_family_postcomp hU.2 (fun i (x : mem_of_coordinate_extension w.D representation_mem_of_pair) =>
      (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) D.N₀ (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (change_coordinate_modulus w.m0 (D.M i.1) x)), split_witt_coordinates w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
    have h_loc_20694 : ∀ i, Loc (D.split_fiber_coordinates X i) := h_loc_10636.1
    unfold RankOneComparisonData.padic_coordinate_value
    rw [if_neg hPs, RankOneComparisonData.section_coordinate_condition, ← first_iterate_eq_joint_value w.W h_loc_10636 h_loc_20694, ← close_to_constant_smul]
    simp only [exists_iterate_close_to_constant]
    congr 1
    funext i
    rw [e2 i]
    simp only [RankOneComparisonData.affine_product_remainder_le, if_neg hPs, if_pos hP2, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]

end com_125.Field.Quantitative_1.ContinuousFieldMeasure
