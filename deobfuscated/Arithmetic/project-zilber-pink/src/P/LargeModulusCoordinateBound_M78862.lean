module
public import P.InvariantPairApproximation_M30483
public import P.FiniteUnionLeSum_M19182
public import P.ExistsUnitBasisImage_M90820
public import P.UniformizationOfBasisResidues_M89008

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.AdelicResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem large_modulus_coordinate_bound {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (n : ℕ) {q : ℕ} [NeZero q]
    (h_loc_3991 : (P : ℕ) ^ n ≤ q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ}
    (int_109 : Loc Z) (hXZ : Indep X Z) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_approximation_1 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q) E (fun _ => w.conjugate_integer_family 1 X) ∧
        Indep (fun t i => E i t) Z := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n with hm
  let e1 : mem_of_coordinate_extension w.D q ≃ (Unit → mem_of_coordinate_extension w.D q) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun u => by cases u; rfl }
  have hX1 : siegel_uniformization_1 fun o (_ : Unit) => X o := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hX e1
  have h_loc_15760 : Indep (fun o (_ : Unit) => X o) Z :=
    Indep.mono hXZ (fun _ _ h => funext fun _ => h) (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl Z)
  obtain ⟨F, indexed_auxiliary_polynomial_1, h_loc_3372, h_loc_10636, hpr⟩ := residue_uniformization_estimate (σ := Unit) (m := m) (fun _ => w.is_transcendence_basis_sum_elim 1)
    (q := fun _ => q) (X := fun _ => X) hX1 int_109 h_loc_15760 (fun _ => h_loc_3991)
  let e2 : (Unit → mem_of_coordinate_extension w.D m × (w.D → Fin (q / m))) ≃
      (Unit → mem_of_coordinate_extension w.D m) × (Unit → (w.D → Fin (q / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have dimension_eq_1 := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_3372 e2
  have hF : siegel_uniformization_1 fun o (u : Unit) => F u o :=
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun o (u : Unit) => indexed_auxiliary_polynomial_1 u o) dimension_eq_1
  let coordinate_polynomials_1 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.prime_power_reduction P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1) := w.reduction_comp_galois hP n
  refine ⟨fun i o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert uniformization_of_basis_residues (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 hb hF
  · have hrd : ∀ a, w.pow_100 P n a = w.prime_power_reduction P hP n a := fun a => by rw [FlatUltrafilterModel.pow_100, dif_pos hP]; rfl
    have hg : ∀ a : 𝓞 L, w.pow_100 P n (τ' • a) = coordinate_polynomials_1 τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X o) =
        exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (F α o) + (m : ℤ) • ∑ j, ((indexed_auxiliary_polynomial_1 α o j : ℕ) : ℤ) • w.is_transcendence_basis_sum_elim 1 j →
        real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F α o) τ' = w.pow_100 P n (τ' • w.conjugate_integer_family 1 X o) := by
      intro o ho
      rw [hg, FlatUltrafilterModel.conjugate_integer_family, ho, map_add, map_zsmul, map_adjoint_residual_eq_sum]
      simp only [real_linear_of_complex_matrix, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc thi_100 (fun o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F α o) τ' ≠ w.pow_100 P n (τ' • w.conjugate_integer_family 1 X o))
        ≤ thi_100 (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X o) ≠
            exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (F α o) + (m : ℤ) • ∑ j, ((indexed_auxiliary_polynomial_1 α o j : ℕ) : ℤ) • w.is_transcendence_basis_sum_elim 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / q := hpr α
  · refine Indep.mono h_loc_10636 (fun ω ω' h => ?_) (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl Z)
    have hF' : (fun α => F α ω) = fun α => F α ω' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

end com_125.Field.Quantitative_1.AdelicResidues
