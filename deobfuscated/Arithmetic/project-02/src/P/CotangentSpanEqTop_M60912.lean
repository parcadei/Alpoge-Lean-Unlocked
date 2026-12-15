module
public import P.GeneratedCotangentOfHomogeneousSystem_M31510
public import P.DerivationConstraintOfEtale_M20424

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial GeneratedCotangent_1

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

def extend_derivation_scalars {K : Type} [Field K] [CharZero K] [Algebra k K] (δ : Derivation ℚ K K) : Derivation k K K where
  toFun := δ
  map_add' := δ.map_add
  map_smul' c y := by
    rw [Algebra.smul_def, Derivation.leibniz, derivation_vanishes_on_base_field, smul_zero, add_zero, smul_eq_mul,
      RingHom.id_apply, Algebra.smul_def]
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

@[simp]
theorem field_derivation_apply {K : Type} [Field K] [CharZero K] [Algebra k K] (δ : Derivation ℚ K K) (y : K) :
    extend_derivation_scalars (k := k) δ y = δ y := rfl

theorem HomogeneousCoefficientSystem.cotangent_span_eq_top (ω : HomogeneousCoefficientSystem ρ) (commuting_matrix_polynomial_relation : ω.IntegralSubsetMonomials) (Z : PointedFieldExtension k r) (int_109 : ω.projective_chart_condition_1 Z.o Z.ξ) :
    Submodule.span Z.K (Set.range fun a i => Z.gram_form_eq_quadratic_of_sum ω.generated_cotangent_of_homogeneous_system a (Z.D i)) = ⊤ := by
  by_contra eva_108
  obtain ⟨f, eq_zero_of_rat_mul_integral, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr eva_108)
  set v : Fin Z.n → Z.K := fun i => f fun j => if i = j then 1 else 0
  have hf : ∀ w, f w = ∑ i, v i * w i := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ f w]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  have hδ : ∀ u, (∑ i, v i • Z.D i) u = ∑ i, v i * Z.D i u := by
    intro u
    simp
  have complex_function_pairing : ∀ a, Z.gram_form_eq_quadratic_of_sum ω.generated_cotangent_of_homogeneous_system a (∑ i, v i • Z.D i) = 0 := by
    intro a
    have h : Z.gram_form_eq_quadratic_of_sum ω.generated_cotangent_of_homogeneous_system a (∑ i, v i • Z.D i) = f (fun i => Z.gram_form_eq_quadratic_of_sum ω.generated_cotangent_of_homogeneous_system a (Z.D i)) := by
      rw [hf]
      simp only [PointedFieldExtension.gram_form_eq_quadratic_of_sum, hδ, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    rw [h]
    exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨a, rfl⟩))
  have h_loc_5765 := commuting_matrix_polynomial_relation Z.K Z.o Z.ξ int_109 (extend_derivation_scalars (∑ i, v i • Z.D i)) fun a => complex_function_pairing a
  have prime_bound_le : ∑ i, v i • Z.D i = 0 :=
    derivation_eq_zero_on_generators Z.ξ Z.adjoin _ fun l => h_loc_5765 l
  have height_cons_one_le_sum : ∀ i, v i = 0 := Fintype.linearIndependent_iff.mp Z.D.linearIndependent v prime_bound_le
  exact eq_zero_of_rat_mul_integral (LinearMap.ext fun w => by simp [hf, height_cons_one_le_sum])

theorem HomogeneousCoefficientSystem.cotangent_bracket_identity (ω : HomogeneousCoefficientSystem ρ) (nonvanishing_on_closed_ball_of_frequently : ω.Closed_1) (Z : PointedFieldExtension k r) (int_109 : ω.projective_chart_condition_1 Z.o Z.ξ)
    (a : Fin ω.g) (δ δ' : Derivation ℚ Z.K Z.K) :
    δ (Z.gram_form_eq_quadratic_of_sum ω.generated_cotangent_of_homogeneous_system a δ') - δ' (Z.gram_form_eq_quadratic_of_sum ω.generated_cotangent_of_homogeneous_system a δ) = Z.gram_form_eq_quadratic_of_sum ω.generated_cotangent_of_homogeneous_system a ⁅δ, δ'⁆ := by
  have h := nonvanishing_on_closed_ball_of_frequently Z.K Z.o Z.ξ int_109 a (extend_derivation_scalars δ) (extend_derivation_scalars δ')
  simpa [HomogeneousCoefficientSystem.value_1, PointedFieldExtension.gram_form_eq_quadratic_of_sum, Derivation.commutator_apply] using h

end Corollaries_1.LogCotangent_1
