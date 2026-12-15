import P.NumberFieldCoordinateConditions_M25323
import P.FiniteDimensionalAdjoinOfBaseExtension_M64000
set_option autoImplicit false

namespace ValuedFieldExtensions_3.valuation_tuple_relation
open IntermediateField ValuedFieldExtensions_6 Submodule
section
variable (k : Type) {K σ : Type} [Field k] [Field K] [CharZero k] [CharZero K] [Algebra k K] [Algebra.IsAlgebraic ℚ k] [Fintype σ]
  [DecidableEq σ] {z : σ → K}
theorem section_derivative_matrix_congr {D : σ → Derivation ℚ K K} (f : DifferentialGeneratingSystem.DifferentialGeneratingSystem z D) : ∃ D' : σ → Derivation k K K, DifferentialGeneratingSystem.DifferentialGeneratingSystem z D' ∧ ∀ h, DifferentialGeneratingSystem.exists_section_derivative_matrix D' h = DifferentialGeneratingSystem.exists_section_derivative_matrix D h := by
  choose D' e using fun b => Q.exists_derivation_over_larger_base k (D b)
  have := f.fin
  have := Q.finite_dimensional_adjoin_of_base_extension (k₀ := ℚ) k (Set.range z)
  exact ⟨D', ⟨fun a b => (e _ _).trans (f.dual a b), f.ind.extendScalars k, this, inferInstance⟩,
    fun _ => congrArg Matrix.det (Matrix.ext fun _ _ => e _ _)⟩
theorem bounded_product_ring_of_algebraic_range {D : σ → Derivation k K K} (f : DifferentialGeneratingSystem.DifferentialGeneratingSystem z D) (h : ∀ a : K, IsAlgebraic ℚ a → ∃ c, algebraMap k K c = a) : BoundedProductRing k K :=
  have := f.fin
  { fg := Q.fg_top_of_finite_dimensional_adjoin k (Set.finite_range z), reg := fun a m => IntermediateField.mem_bot.2 (h a (m.restrictScalars ℚ)) }
end
theorem BoundedProjectionData.ex {Ω K : Type} [Field Ω] [Field K] [CharZero Ω] [CharZero K] [Algebra Ω K] (h : BoundedProjectionData Ω K) (a : K) (m : IsAlgebraic ℚ a) :
    ∃ c : algebraicClosure ℚ Ω, algebraMap _ K c = a := by
  obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.1 (h a m)
  exact ⟨⟨b, mem_algebraicClosure_iff.2 ((isAlgebraic_algebraMap_iff (algebraMap Ω K).injective).1 m)⟩, rfl⟩
theorem field_algebra_property_6 : intermediate_field_valuation_condition_23 := fun H ν a n e Ω Y R _ _ _ _ _ _ _ _ _ S weierstrass_coordinate_data nat_matrix_to_real h f L _ _ _ m ι l X s c l' b extension_set_of_finset ⟨D₃, map_ring_bifiltration_exp_mul_exp⟩ s0 h1 h2 h3 => by
  let k := algebraicClosure ℚ Ω
  have : Algebra.IsAlgebraic ℚ k := algebraicClosure.isAlgebraic ℚ Ω
  obtain ⟨⟨D₁, f1⟩, ⟨D₀, pair_eq_code_of_equality⟩, D, f2, eventually_eq_of_equal_invariants, derivation_coordinate_eq_sum⟩ := h.fr
  obtain ⟨_, f1, -⟩ := section_derivative_matrix_congr k f1
  obtain ⟨_, pair_eq_code_of_equality, -⟩ := section_derivative_matrix_congr k pair_eq_code_of_equality
  obtain ⟨_, f2, e2⟩ := section_derivative_matrix_congr k f2
  obtain ⟨_, map_ring_bifiltration_exp_mul_exp, -⟩ := section_derivative_matrix_congr k map_ring_bifiltration_exp_mul_exp
  have := bounded_product_ring_of_algebraic_range k f1 fun a m => ⟨⟨a, mem_algebraicClosure_iff.2 m⟩, rfl⟩
  have := bounded_product_ring_of_algebraic_range k pair_eq_code_of_equality weierstrass_coordinate_data.ex
  have := bounded_product_ring_of_algebraic_range k f2 nat_matrix_to_real.ex
  have := bounded_product_ring_of_algebraic_range k map_ring_bifiltration_exp_mul_exp extension_set_of_finset.ex
  have t := h.tow.1
  rw [← e2] at eventually_eq_of_equal_invariants derivation_coordinate_eq_sum
  obtain ⟨M, p, q⟩ := H k ν a n e Ω Y R S ⟨⟨t, .of_algebraMap_eq fun _ => rfl, .of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply Ω Y R x.1⟩, h.two, ⟨⟨_, f1⟩, ⟨_, pair_eq_code_of_equality⟩, _, f2, eventually_eq_of_equal_invariants, derivation_coordinate_eq_sum⟩, h.lin.trans (span_le_restrictScalars ℚ k _),
    h.top, h.bas, h.int, h.cont_diff_and_polynomial_of_linear_generators⟩ f L m ι l X s c l' b ⟨_, map_ring_bifiltration_exp_mul_exp⟩ s0 h1 h2 fun O o => h3 O fun c =>
      (IsScalarTower.algebraMap_apply ℚ k R c).symm ▸ o _
  refine ⟨M, p, fun g m O u i D f d => ?_⟩
  obtain ⟨D', f, e⟩ := section_derivative_matrix_congr k f
  have o := Q.algebra_map_mem_valuation_subring_of_algebraic k d.1
  rw [← e]
  exact q g m O u i D' f ⟨o, d.2.1, Q.valuation_aeval_eq_one_of_base_extension k (fun c => (O.valuation_le_one_iff _).2 (o c)) d.2.2⟩
end ValuedFieldExtensions_3.valuation_tuple_relation
