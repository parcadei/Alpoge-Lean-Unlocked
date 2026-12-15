module
public import P.InvariantPairApproximation_M30483
public import P.RealLinearOfComplexMatrix_M91282
public import P.UniformizationOfBasisResidues_M89008
public import P.SiegelUniformizationCoordinate_M48199

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def galois_weight_extension {ν : Type} (β : L ≃ₐ[ℚ] L) (a : ν → ℕ → ℝ → ℝ≥0) : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => if i.2 = β then a i.1 else 0

open Classical in
def conjugate_bound_family {g : FiniteSetWithZeroAndFinset} (σ : L ≃ₐ[ℚ] L) (A B : ValuativeRankOneBounds g) : (L ≃ₐ[ℚ] L) → ValuativeRankOneBounds g := fun τ' =>
  { φ := fun _ => 1
    f := fun i => (if τ' = 1 then A.f i else 0) + (if τ' = σ then B.f i else 0)
    pointwise_le := fun _ => le_rfl
    φ_one := fun _ _ => rfl }

namespace GlobalMeasure

theorem finite_union_le_sum {ι : Type} [Fintype ι] (A : ι → characteristic_locus → Prop) :
    thi_100 (fun o => ∃ i, A i o) ≤ ∑ i, thi_100 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold thi_100
  rw [e]
  exact measureReal_biUnion_finset_le _ _

end GlobalMeasure

namespace FlatUltrafilterModel
variable (w : FlatUltrafilterModel L)

abbrev scaled_measure_family (sc : RationalUltrascale) (q : ℕ) [NeZero q] (a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) : Type :=
  ∀ τ' : L ≃ₐ[ℚ] L, w.InvariantPairApproximation sc τ' q (a τ')

def coordinate_measure {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.scaled_measure_family sc q a)
    (X : characteristic_locus → mem_of_coordinate_extension w.D q) : w.W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => (J τ').Y X

def joint_coordinate_element {σ : Type} [Fintype σ] {sc : RationalUltrascale} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.scaled_measure_family sc (q α) (a α)) (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) :
    w.W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.coordinate_measure (J α) (X α)

theorem conjugate_integer_family_eq_smul (τ : L ≃ₐ[ℚ] L) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension w.D q) (o : characteristic_locus) :
    w.conjugate_integer_family τ X o = τ • w.conjugate_integer_family 1 X o := by
  simp only [conjugate_integer_family]
  rw [adjoint_residual_smul w.toExt τ, adjoint_residual_smul w.toExt 1, one_smul]

theorem reduction_comp_galois {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (n : ℕ) :
    Function.Bijective (real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1)
      (fun τ' : L ≃ₐ[ℚ] L => (w.prime_power_reduction P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))) :=
  conjugate_residue_matrix_bijective (w.prime_power_window_2 P hP) (w.prime_power_reduction P hP n) (w.is_transcendence_basis_sum_elim 1)

theorem large_modulus_coordinate_estimate {ν : Type} [Fintype ν] [DecidableEq ν] {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (n : ℕ)
    {q : ν → ℕ} [∀ α, NeZero (q α)] (Q : ℕ) (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : ∀ α, Q ≤ q α)
    (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (hX : siegel_uniformization_1 fun o α => X α o) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_approximation_1 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E (fun α => w.conjugate_integer_family 1 (X α)) := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n
  let quadratic_form_eq_neg_trace : ν × w.D → ℕ := fun k => q k.1
  haveI : ∀ k, NeZero (quadratic_form_eq_neg_trace k) := fun k => inferInstanceAs (NeZero (q k.1))
  let h_cont_92 : (k : ν × w.D) → characteristic_locus → ZMod (quadratic_form_eq_neg_trace k) := fun k o => X k.1 o k.2
  let e : ((α : ν) → mem_of_coordinate_extension w.D (q α)) ≃ ((k : ν × w.D) → ZMod (quadratic_form_eq_neg_trace k)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y α j => y (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_loc_8274 : siegel_uniformization_1 fun o k => h_cont_92 k o := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hX e
  obtain ⟨phase_pair_condition, h_loc_22855, h_loc_16582⟩ := com_125.uniform_coordinates_at_good_prime (σ := ν × w.D) (q := quadratic_form_eq_neg_trace) (X := h_cont_92) h_loc_8274 (m := m)
    (fun k => hPQ.trans (hQ k.1))
  let e' : ((k : ν × w.D) → ZMod m) ≃ (ν → mem_of_coordinate_extension w.D m) :=
    { toFun := fun y α j => y (α, j)
      invFun := fun x k => x k.1 k.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Y : characteristic_locus → ν → mem_of_coordinate_extension w.D m := fun o => e' fun k => phase_pair_condition k o
  have hY : siegel_uniformization_1 Y := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_22855 e'
  let coordinate_polynomials_1 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.prime_power_reduction P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1) := w.reduction_comp_galois hP n
  refine ⟨fun i o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (Y o i.1) i.2, ?_, fun α τ' => ?_⟩
  · convert uniformization_of_basis_residues (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 hb hY
  · have hrd : ∀ a, w.pow_100 P n a = w.prime_power_reduction P hP n a := fun a => by rw [FlatUltrafilterModel.pow_100, dif_pos hP]; rfl
    have hsub : ∀ o, real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (Y o α) τ' ≠ w.pow_100 P n (τ' • w.conjugate_integer_family 1 (X α) o) →
        ∃ j : w.D, phase_pair_condition (α, j) o ≠ derivation_residue_set m (Ari_102.PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound (h_cont_92 (α, j))) o := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have h_loc_9511 : Y o α = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        exact hc j
      rw [h_loc_9511, hrd]
      simp only [real_linear_of_complex_matrix, coordinate_polynomials_1, conjugate_integer_family, com_125.Field.exists_uniform_adjoint_residual_bound, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc thi_100 (fun o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (Y o α) τ' ≠ w.pow_100 P n (τ' • w.conjugate_integer_family 1 (X α) o))
        ≤ thi_100 (fun o => ∃ j : w.D, phase_pair_condition (α, j) o ≠ derivation_residue_set m (Ari_102.PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound (h_cont_92 (α, j))) o) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, thi_100 (fun o => phase_pair_condition (α, j) o ≠ derivation_residue_set m (Ari_102.PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound (h_cont_92 (α, j))) o) :=
          GlobalMeasure.finite_union_le_sum _
      _ ≤ ∑ _j : w.D, ((m : ℕ) : ℝ) / Q := by
          refine Finset.sum_le_sum fun j _ => (h_loc_16582 (α, j)).trans ?_
          have h_ne_zero_368 : (0 : ℝ) < Q := by
            have : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
            exact_mod_cast this.trans_le hPQ
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h_ne_zero_368 (by exact_mod_cast hQ α)
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
