import P.HilbertGrowthAndCardBound_M55593

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace arithmetic_prime_bound_3

variable {A : MaskedCoefficientBounds} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem cast_int_matrix_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : cast_int_matrix A.F (s * t) = cast_int_matrix A.F s * cast_int_matrix A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

theorem matrix_kernel_intersection (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (s * t)) (⊥ : A.M.Sub μ) ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F t) (⊥ : A.M.Sub κ) =
      S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F t) (⊥ : A.M.Sub κ) := by
  rw [cast_int_matrix_mul, ← int_102.Sub.matrix_pullback_comp, inf_assoc, ← int_102.Sub.comap_inf_1, inf_bot_eq]

theorem integer_matrix_image_bot (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (s * t)) (⊥ : A.M.Sub μ)).map (cast_int_matrix A.F t) =
      S.map (cast_int_matrix A.F t) ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F s) (⊥ : A.M.Sub μ) := by
  rw [cast_int_matrix_mul, ← int_102.Sub.matrix_pullback_comp, int_102.Sub.map_inf_comap]

theorem integer_matrix_image_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S.map (cast_int_matrix A.F (s * t)) = (S.map (cast_int_matrix A.F t)).map (cast_int_matrix A.F s) := by
  rw [cast_int_matrix_mul, int_102.Sub.ring_map_comp_compatible]

theorem local_component_eq_measure_to_real {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.matrix_subspace_measure t S ≠ ∞) :
    A.B.local_component_lifting t S = (A.B.matrix_subspace_measure t S).toReal := by
  rw [PrimeLocalModels.matrix_subspace_measure, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), PrimeLocalModels.local_component_lifting]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem local_lifting_add {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.B.toNormalizedMeasureAction.GeneratedSublattice S) (hS' : A.B.toNormalizedMeasureAction.GeneratedSublattice S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.B.local_component_lifting t S + A.B.local_component_lifting t' S' =
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * (A.B.local_matrix_error ℓ t S + A.B.local_matrix_error ℓ t' S')).toReal := by
  have h := A.dg.summable t S hS
  have h' := A.dg.summable t' S' hS'
  rw [local_component_eq_measure_to_real h, local_component_eq_measure_to_real h', ← ENNReal.toReal_add h h', PrimeLocalModels.matrix_subspace_measure, PrimeLocalModels.matrix_subspace_measure,
    ← ENNReal.tsum_add]
  simp only [mul_add]

theorem local_lifting_mul_add_kernel (mul : has_prescribed_residue_degree) {S : A.M.Sub ι} (hS : A.B.toNormalizedMeasureAction.GeneratedSublattice S) (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) :
    A.B.local_component_lifting (s * t) S + A.B.local_component_lifting t (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.local_component_lifting s (S.map (cast_int_matrix A.F t)) + A.B.local_component_lifting t S := by
  have hK : A.B.toNormalizedMeasureAction.GeneratedSublattice (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (s * t)) (⊥ : A.M.Sub μ)) :=
    int_102.GeneratedSublattice.inf hS (int_102.GeneratedSublattice.comap _ (int_102.GeneratedSublattice.bot μ))
  rw [local_lifting_add hS hK, local_lifting_add (int_102.GeneratedSublattice.map _ hS) hS]
  exact congrArg (fun f : Nat.Primes → ℝ≥0∞ => (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ).toReal)
    (funext fun ℓ => mul A ℓ s t S)

end arithmetic_prime_bound_3

theorem arithmetic_prime_bound_of_residue_degree (mul : has_prescribed_residue_degree) : arithmetic_prime_bound_3 := by
  intro A ι κ μ _ _ _ s t S hS
  have := arithmetic_prime_bound_3.local_lifting_mul_add_kernel mul hS s t
  simp only [hilbert_growth_and_card_bound, arithmetic_prime_bound_3.matrix_kernel_intersection, arithmetic_prime_bound_3.integer_matrix_image_bot, arithmetic_prime_bound_3.integer_matrix_image_mul]
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
