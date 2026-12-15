import P.ExistsUniformAdjointResidualBound_M47487
import P.AlgebraicIndependentOfAdjoinEqTop_M91412

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.centralizes_rational_vector
open Module Complex
open scoped ComplexConjugate

theorem extend_with_witnesses.continuous_sesquilinear_transpose {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
    [FiniteDimensional ℂ (E n →L[ℝ] ℂ)] (matrix_reduction_of_auxiliary_bounds : ∀ q : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ, ∃ Q : V →L⋆[ℂ] V →L[ℂ] ℂ, ∀ u v, Q u v = q v u)
    {e : (E n →L[ℝ] ℂ) →ₗ[ℂ] End ℂ V} {c : Dual ℂ (E n →L[ℝ] ℂ) →ₗ[ℂ] End ℂ V} {o : V} (p : extend_with_witnesses.FermionicVacuumRelations e c o) : Nonempty (ExteriorOperatorData n V) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : (E n →L[ℝ] ℂ) →ₗ⋆[ℂ] (E n →L[ℝ] ℂ), ∀ ξ, κ ξ = exists_alg_equiv_of_fixed_values ξ :=
    ⟨{ toFun := exists_alg_equiv_of_fixed_values
       map_add' := fun x y => ContinuousLinearMap.ext fun z => map_add (starRingEnd ℂ) (x z) (y z)
       map_smul' := fun a x => ContinuousLinearMap.ext fun z => map_mul (starRingEnd ℂ) a (x z) }, fun _ => rfl⟩
  have kronecker_mul_vec_apply_1 : ∀ ξ y, κ ξ y = conj (ξ y) := fun ξ y => by
    rw [hκ]
    rfl
  have transfer_of_algebraic_independent_images : ∀ ξ, κ (κ ξ) = ξ := fun ξ => ContinuousLinearMap.ext fun y => by rw [kronecker_mul_vec_apply_1, kronecker_mul_vec_apply_1, conj_conj]
  have mixed_monomial_coordinate : ∀ (j : Fin n) (y : E n), derivation_eq_on_transcendence_basis j y = y j := fun _ _ => rfl
  obtain ⟨ev, exi_115⟩ : ∃ ev : E n → Dual ℂ (E n →L[ℝ] ℂ), ∀ X ξ, ev X ξ = ξ X :=
    ⟨fun X => { toFun := fun ξ => ξ X, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, fun _ _ => rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : Fin n → Dual ℂ (E n →L[ℝ] ℂ), ∀ j ξ, α j ξ = 1 / 2 * (ξ (Pi.single j 1) - I * ξ (Pi.single j I)) :=
    ⟨fun j => (1 / 2 : ℂ) • (ev (Pi.single j 1) - I • ev (Pi.single j I)), fun j ξ => by
      rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, exi_115, exi_115, smul_eq_mul, smul_eq_mul]⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin n → Dual ℂ (E n →L[ℝ] ℂ), ∀ j ξ, β j ξ = 1 / 2 * (ξ (Pi.single j 1) + I * ξ (Pi.single j I)) :=
    ⟨fun j => (1 / 2 : ℂ) • (ev (Pi.single j 1) + I • ev (Pi.single j I)), fun j ξ => by
      rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, exi_115, exi_115, smul_eq_mul, smul_eq_mul]⟩
  have h1 : ∀ j k, α j (derivation_eq_on_transcendence_basis k) = if k = j then 1 else 0 := fun j k => by
    rw [hα, mixed_monomial_coordinate, mixed_monomial_coordinate, Pi.single_apply, Pi.single_apply]
    split_ifs
    · rw [I_mul_I]
      ring
    · ring
  have h2 : ∀ j k, β j (κ (derivation_eq_on_transcendence_basis k)) = if k = j then 1 else 0 := fun j k => by
    rw [hβ, kronecker_mul_vec_apply_1, kronecker_mul_vec_apply_1, mixed_monomial_coordinate, mixed_monomial_coordinate, Pi.single_apply, Pi.single_apply]
    split_ifs
    · rw [map_one, conj_I, mul_neg, I_mul_I]
      ring
    · rw [map_zero]
      ring
  have h3 : ∀ j k, β j (derivation_eq_on_transcendence_basis k) = 0 := fun j k => by
    rw [hβ, mixed_monomial_coordinate, mixed_monomial_coordinate, Pi.single_apply, Pi.single_apply]
    split_ifs
    · rw [I_mul_I]
      ring
    · ring
  have dec : ∀ ξ : E n →L[ℝ] ℂ, ξ = ∑ j, (α j ξ • derivation_eq_on_transcendence_basis j + β j ξ • κ (derivation_eq_on_transcendence_basis j)) := fun ξ => ContinuousLinearMap.ext fun y => by
    rw [extend_with_witnesses.split ξ y, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, hα, hβ, kronecker_mul_vec_apply_1, mixed_monomial_coordinate, smul_eq_mul, smul_eq_mul]
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := p.valuation_comparison_of_linear_forms κ transfer_of_algebraic_independent_images derivation_eq_on_transcendence_basis α β h1 h2 h3 dec
  obtain ⟨Q, hQ⟩ := matrix_reduction_of_auxiliary_bounds q
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : End ℂ V →ₐ[ℂ] (V →L[ℂ] V), ∀ X u, Ψ X u = X u := ⟨(End.toContinuousLinearMap V).toAlgHom, fun _ _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e' : (E n →L[ℝ] ℂ) →L[ℂ] V →L[ℂ] V, ∀ ξ, e' ξ = Ψ (e ξ) :=
    ⟨LinearMap.toContinuousLinearMap (Ψ.toLinearMap ∘ₗ e), fun _ => rfl⟩
  have prime_power_condition_of_eigenvalue_bound : ∀ X Y, ev (X + Y) = ev X + ev Y := fun X Y => LinearMap.ext fun ξ => by rw [LinearMap.add_apply, exi_115, exi_115, exi_115, map_add]
  have eval_eq_sum_of_degree_cover : ∀ (r : ℝ) X, ev (r • X) = (r : ℂ) • ev X := fun r X => LinearMap.ext fun ξ => by
    rw [LinearMap.smul_apply, exi_115, exi_115, map_smul, real_smul, smul_eq_mul]
  have cont_diff_at_smul_fderiv_apply : ∀ (r : ℝ) (Y : V →L[ℂ] V), (r : ℂ) • Y = r • Y := fun r Y => ContinuousLinearMap.ext fun u => Complex.coe_smul r (Y u)
  obtain ⟨i', hi⟩ : ∃ i' : E n →L[ℝ] V →L[ℂ] V, ∀ X, i' X = Ψ (c (ev X)) :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun X => Ψ (c (ev X))
        map_add' := fun X Y => by rw [prime_power_condition_of_eigenvalue_bound, map_add, map_add]
        map_smul' := fun r X => by rw [eval_eq_sum_of_degree_cover, map_smul, map_smul, cont_diff_at_smul_fderiv_apply, RingHom.id_apply] }, fun _ => rfl⟩
  have g : ∀ A : E n →L[ℝ] E n, ∃ F : End ℂ V, F o = o ∧ ∀ ξ u, F (e ξ u) = e (ξ ∘L A) (F u) := fun A =>
    p.univ V (e ∘ₗ { toFun := fun ξ => ξ ∘L A, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }) (fun ξ => p.eval_product_coeff_relation (ξ ∘L A)) o
  choose Γ g1 g2 using g
  have sum_vanishes_iff_on_uniqueness_sets : (List.ofFn fun j => e' (derivation_eq_on_transcendence_basis j)).prod o = ((List.ofFn derivation_eq_on_transcendence_basis).map e).prod o := by
    rw [← hΨ, map_list_prod, List.map_ofFn, List.map_ofFn]
    exact congrArg (fun f : Fin n → V →L[ℂ] V => (List.ofFn f).prod o) (funext fun j => he (derivation_eq_on_transcendence_basis j))
  refine ⟨⟨e', i', o, fun A => Ψ (Γ A), Q, fun ξ ζ => ?_, fun X Y => ?_, fun ξ X => ?_, fun X => ?_, fun S a b => ?_, fun A => ?_,
    fun A ξ => ?_, fun ξ u v => ?_, fun X u v => ?_, fun u v => ?_, ?_⟩⟩
  · rw [he, he, ← map_mul Ψ, ← map_mul Ψ, ← map_add Ψ, extend_with_witnesses.swap p.eval_product_coeff_relation, map_zero]
  · rw [hi, hi, ← map_mul Ψ, ← map_mul Ψ, ← map_add Ψ, extend_with_witnesses.swap p.cc, map_zero]
  · have k : e ξ * c (ev X) + c (ev X) * e ξ = ξ X • 1 := LinearMap.ext fun u => by
      rw [LinearMap.add_apply, End.mul_apply, End.mul_apply, p.aeval_tower_eq_eval_map, exi_115, add_sub_cancel]
      rfl
    rw [he, hi, ← map_mul Ψ, ← map_mul Ψ, ← map_add Ψ, k, map_smul, map_one]
  · rw [hi, hΨ, p.co]
  · exact p.cyc S a fun ξ u m => by
      have := b ξ u m
      rwa [he, hΨ] at this
  · rw [hΨ, g1]
  · have k : Γ A * e ξ = e (ξ ∘L A) * Γ A := LinearMap.ext (g2 A ξ)
    rw [he, he, ← map_mul Ψ, ← map_mul Ψ, k]
  · rw [hQ, hQ, he, he, hΨ, hΨ, bracket_quadratic_form_le, ← hκ, transfer_of_algebraic_independent_images]
  · rw [hQ, hQ, hi, hΨ, hΨ, definable_formula_exists_arrays (ev X) (ev X) fun ξ => by rw [exi_115, exi_115, kronecker_mul_vec_apply_1, conj_conj]]
  · rw [hQ, hQ, eva_104]
  · rw [hQ, sum_vanishes_iff_on_uniqueness_sets, definable_exists_finite_coefficient_data]

theorem finite_norm_condition_11 : exterior_operator_data_nonempty := fun n => by
  have : FiniteDimensional ℂ (E n →L[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  obtain ⟨m, e, c, o, p⟩ := extend_with_witnesses.lifted_constraint_subspace (E n →L[ℝ] ℂ)
  exact ⟨m, extend_with_witnesses.continuous_sesquilinear_transpose extend_with_witnesses.continuous_at_gram_of_coordinates p⟩

end ProjectiveVarieties_1.centralizes_rational_vector
