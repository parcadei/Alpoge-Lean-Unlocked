module
public import P.InvariantPairApproximation_M30483
public import P.PeriodUniformization_M74610
public import P.BallCoefficientFormula_M77977
public import P.UniformizationRowSum_M31066
public import P.BoundOfGaloisAction_M48304

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.GaloisReduction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_approximation_reindex (w : FlatUltrafilterModel L) (sc : RationalUltrascale) {τ σ : Type} [Fintype τ] [DecidableEq τ]
    [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, nonnegative_function_family_bound sc.n (a k)) {V : σ → characteristic_locus → 𝓞 L} {x : w.W.M.F} (h : w.galois_approximation_condition sc a V x) :
    w.galois_approximation_condition sc (fun t : τ × (L ≃ₐ[ℚ] L) => a (e t.1, t.2)) (fun t => V (e t)) x := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, indexed_polynomial_family_parameter_condition.hol_101.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E hE
  obtain ⟨h_loc_22855, h_loc_16582⟩ := hE
  let e' : τ × (L ≃ₐ[ℚ] L) ≃ σ × (L ≃ₐ[ℚ] L) := Equiv.prodCongr e (Equiv.refl _)
  have hle_121 : siegel_uniformization_1 fun o k => E (e'.symm k) o := siegel_uniformization_1.exists_integral_reindexing (by convert h_loc_22855) e'.symm.injective
  have hp' : ∀ α τ', thi_100 (fun o => E (e'.symm (α, τ')) o ≠ w.pow_100 P sc.n (τ' • V α o)) ≤ sc.τ := by
    intro α τ'
    have := h_loc_16582 (e.symm α) τ'
    simpa [e', Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e'.symm k)) ⟨by convert hle_121, hp'⟩
  have hb := com_125.GaloisReduction.prime_power_profile_estimate w.exists_derivation_over_algebraic_extension P sc.n e' ha hle_121
  simp only [Equiv.symm_apply_apply] at hb
  have hb' : (prime_power_fiber_scaling_finset_sum Finset.univ fun t : τ × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (e t.1, t.2)) (E t)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun k => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a k) (E (e'.symm k)) := hb
  exact (congrArg (dist (w.dist_le_of_rare_residue_error P x)) hb').le.trans hd

theorem galois_uniform_pair_bound (w : FlatUltrafilterModel L) (scaled_pair_sum : L ≃ₐ[ℚ] L) {exponents specialize_first_variable : ℕ} [NeZero exponents] [NeZero specialize_first_variable]
    {X : characteristic_locus → mem_of_coordinate_extension w.D exponents} {Y : characteristic_locus → mem_of_coordinate_extension w.D specialize_first_variable} (h : siegel_uniformization_1 (exi_114 X Y)) (π : 𝓞 L) {τ : ℝ}
    (h4 : 4 * (Fintype.card w.D : ℝ) * w.extension_set_of_finset ^ 3 * NumberField.house (π : L) * specialize_first_variable ≤ τ * exponents) :
    thi_100 (fun ω => w.conjugate_integer_family 1 (w.galois_translate scaled_pair_sum X fun o => -(π * w.conjugate_integer_family scaled_pair_sum Y o)) ω ≠
      w.conjugate_integer_family 1 X ω + (scaled_pair_sum⁻¹ • (-π)) * w.conjugate_integer_family 1 Y ω) ≤ τ / 4 := by
  obtain ⟨hX, -, hXY⟩ := uniform_pair_iff.1 h
  have hb := w.radial_contraction.bound_of_galois_action scaled_pair_sum
  set t : characteristic_locus → 𝓞 L := fun o => -(π * w.conjugate_integer_family scaled_pair_sum Y o) with h_arg_6956
  have hi : Indep X t :=
    hXY.mono (FiniteMeasureModels.random_variable_relation_refl X)
      (FiniteMeasureModels.observable_relation_comp_1 Y (fun y => -(π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) y)))
  have hc0 : 0 ≤ w.extension_set_of_finset ^ 3 * NumberField.house (π : L) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hb.one_le) 3) (NumberField.house_nonneg _)
  have hB : ∀ o, basis_coordinate_size (w.is_transcendence_basis_sum_elim scaled_pair_sum) (t o) ≤ ⌊w.extension_set_of_finset ^ 3 * NumberField.house (π : L) * specialize_first_variable⌋₊ := by
    intro o
    apply Nat.le_floor
    have hneg : basis_coordinate_size (w.is_transcendence_basis_sum_elim scaled_pair_sum) (t o) = basis_coordinate_size (w.is_transcendence_basis_sum_elim scaled_pair_sum) (π * w.conjugate_integer_family scaled_pair_sum Y o) := by
      simp [h_arg_6956, basis_coordinate_size, map_neg, Int.natAbs_neg]
    rw [hneg]
    refine (hb.basis_coordinate_size_mul_le π _).trans ?_
    have hY : (basis_coordinate_size (w.is_transcendence_basis_sum_elim scaled_pair_sum) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (Y o)) : ℝ) ≤ specialize_first_variable := by
      exact_mod_cast (residual_coordinate_size_lt (w.is_transcendence_basis_sum_elim scaled_pair_sum) (Y o)).le
    exact mul_le_mul_of_nonneg_left hY hc0
  have hw := modular_shift_error_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) hX hi hB
  have hsub : ∀ ω, (w.conjugate_integer_family 1 (w.galois_translate scaled_pair_sum X t) ω ≠ w.conjugate_integer_family 1 X ω + (scaled_pair_sum⁻¹ • (-π)) * w.conjugate_integer_family 1 Y ω) →
      exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (translate_coordinates (w.is_transcendence_basis_sum_elim scaled_pair_sum) (X ω) (t ω)) ≠ exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (X ω) + t ω := by
    intro ω eva_108 heq
    apply eva_108
    have h1 : w.conjugate_integer_family scaled_pair_sum (w.galois_translate scaled_pair_sum X t) ω = w.conjugate_integer_family scaled_pair_sum X ω + t ω := heq
    rw [w.conjugate_integer_family_eq_smul scaled_pair_sum, w.conjugate_integer_family_eq_smul scaled_pair_sum X] at h1
    have h2 := congrArg (fun z => scaled_pair_sum⁻¹ • z) h1
    simp only [inv_smul_smul, smul_add] at h2
    rw [h2, h_arg_6956]
    simp only [w.conjugate_integer_family_eq_smul scaled_pair_sum Y, smul_neg, smul_mul', inv_smul_smul, neg_mul]
  refine (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono hsub).trans (hw.trans ?_)
  have hq : (0 : ℝ) < exponents := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne exponents)
  have hfl : (⌊w.extension_set_of_finset ^ 3 * NumberField.house (π : L) * specialize_first_variable⌋₊ : ℝ) ≤ w.extension_set_of_finset ^ 3 * NumberField.house (π : L) * specialize_first_variable :=
    Nat.floor_le (mul_nonneg hc0 (Nat.cast_nonneg _))
  rw [div_le_iff₀ hq]
  have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hfl hD]

def galois_coordinate_family (w : FlatUltrafilterModel L) (scaled_pair_sum : L ≃ₐ[ℚ] L) (π : 𝓞 L) {σ : Type} [DecidableEq σ] {exponents specialize_first_variable : σ → ℕ}
    (A : Finset σ) (U : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (exponents α)) (upper_half_plane_quadruple : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (specialize_first_variable α)) :
    ∀ k : σ ⊕ σ, characteristic_locus → mem_of_coordinate_extension w.D (com_125.GaloisReduction.sum_index_degree_1 exponents specialize_first_variable k)
  | .inl β => if β ∈ A then w.galois_translate scaled_pair_sum (U β) (fun o => -(π * w.conjugate_integer_family scaled_pair_sum (upper_half_plane_quadruple β) o)) else U β
  | .inr β => upper_half_plane_quadruple β

end com_125.Field.Quantitative_1.GaloisReduction
