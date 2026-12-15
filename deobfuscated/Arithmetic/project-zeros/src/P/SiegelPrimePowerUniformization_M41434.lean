module

public import P.SmallRangeSequence_M22798
public import P.InvariantPairApproximation_M30483
public import P.FiniteUnionLeSum_M19182
public import P.ExistsUnitBasisImage_M90820
public import P.UniformizationOfBasisResidues_M89008
public import P.ObservableRelationPrimePowerZeroOne_M72875
public import P.EventFunctionalMono_M01722

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PrimeIndependence
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem siegel_prime_power_uniformization (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (n : ℕ) {q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] (h_loc_3991 : (P : ℕ) ^ n ≤ q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) {Δ : Type} [Fintype Δ]
    {Z : characteristic_locus → Δ} (hXZ : Indep X Z) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_approximation_1 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun _ => w.conjugate_integer_family 1 X) ∧
        Indep (fun o i => E i o) Z := by
  classical
  set m := (P : ℕ) ^ n with hm
  let e1 : mem_of_coordinate_extension w.D q ≃ (Unit → mem_of_coordinate_extension w.D q) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun u => by cases u; rfl }
  have hX1 : siegel_uniformization_1 fun o (_ : Unit) => X o := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hX e1
  have h_diff : Loc (fun _ : characteristic_locus => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have h_loc_15333 : Indep (fun o (_ : Unit) => X o) (fun _ : characteristic_locus => ()) := Ari_102.PrimeLocalAnalysis.ResidueSums.indep_const_of_loc hX1.1
  obtain ⟨F, indexed_auxiliary_polynomial_1, h_loc_3372, -, hpr⟩ := residue_uniformization_estimate (σ := Unit) (m := m) (fun _ => w.is_transcendence_basis_sum_elim 1)
    (q := fun _ => q) (X := fun _ => X) hX1 h_diff h_loc_15333 (fun _ => h_loc_3991)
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
  have h_loc_1940 : siegel_uniformization_1 fun o (i : Unit × (L ≃ₐ[ℚ] L)) => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F i.1 o) i.2 :=
    uniformization_of_basis_residues (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 hb hF
  have hrd : ∀ a, w.pow_100 P n a = w.prime_power_reduction P hP n a := fun a => by rw [FlatUltrafilterModel.pow_100, dif_pos hP]; rfl
  have hg : ∀ (τ' : L ≃ₐ[ℚ] L) (a : 𝓞 L), w.pow_100 P n (τ' • a) = coordinate_polynomials_1 τ' a := fun τ' a => by rw [hrd]; rfl
  let V : characteristic_locus → Unit × (L ≃ₐ[ℚ] L) → ZMod m := fun o i => w.pow_100 P n (i.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X o))
  have hV : observable_relation V X := fun ω ω' h => congrArg (fun x (i : Unit × (L ≃ₐ[ℚ] L)) => w.pow_100 P n (i.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x)) h
  obtain ⟨E, h_loc_22855, h_loc_4228, h_arg_6789⟩ := Ari_102.PrimeLocalAnalysis.ModularMeasure_3.exists_independent_uniform_coupling hXZ hV h_loc_1940
  have key : ∀ o, exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X o) =
      exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (F () o) + (m : ℤ) • ∑ j, ((indexed_auxiliary_polynomial_1 () o j : ℕ) : ℤ) • w.is_transcendence_basis_sum_elim 1 j →
      (fun i : Unit × (L ≃ₐ[ℚ] L) => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F i.1 o) i.2) = V o := by
    intro o ho
    funext i
    obtain ⟨u, τ'⟩ := i
    cases u
    show real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F () o) τ' = w.pow_100 P n (τ' • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X o))
    rw [hg, ho, map_add, map_zsmul, map_adjoint_residual_eq_sum]
    simp only [real_linear_of_complex_matrix, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero]
  have h0 : thi_100 (fun o => (fun i : Unit × (L ≃ₐ[ℚ] L) => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F i.1 o) i.2) ≠ V o) ≤
      (Fintype.card w.D : ℝ) * (m : ℝ) / q :=
    calc thi_100 (fun o => (fun i : Unit × (L ≃ₐ[ℚ] L) => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F i.1 o) i.2) ≠ V o)
        ≤ thi_100 (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X o) ≠
            exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (F () o) + (m : ℤ) • ∑ j, ((indexed_auxiliary_polynomial_1 () o j : ℕ) : ℤ) • w.is_transcendence_basis_sum_elim 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ _ := hpr ()
  refine ⟨fun i o => E o i, ⟨by convert h_loc_22855, fun α τ' => ?_⟩, ?_⟩
  · cases α
    calc thi_100 (fun o => E o ((), τ') ≠ w.pow_100 P n (τ' • w.conjugate_integer_family 1 X o))
        ≤ thi_100 (fun o => E o ≠ V o) := measureReal_mono (fun o ho h => ho (congrFun h ((), τ')))
      _ ≤ _ := h_arg_6789
      _ ≤ _ := h0
  · exact h_loc_4228.mono (fun ω ω' h => congrArg Prod.fst h) (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl Z)

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PrimeIndependence
