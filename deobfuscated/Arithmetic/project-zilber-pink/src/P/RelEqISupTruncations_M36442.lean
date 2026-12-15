module
public import P.SublatticeTransformVal_M11735

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace SubmoduleMeasure
variable {T : Closed_1} {ω : Module.Basis D ℤ O} {f : ℕ} {h_ne_99 : SubmoduleRankComparison T ω f} {B : PairedPrincipalPartBases T ω f}

theorem rel_eq_i_sup_truncations (hf : 0 < f) {ι : Type} [Fintype ι] : ∀ S ∈ coordinate_sublattice_2 h_ne_99 B ι, ∀ S' ∈ coordinate_sublattice_2 h_ne_99 B ι,
    h_ne_99.Q.rel S S' = ⨆ φ : ℕ, h_ne_99.Q.rel (S ⊔ S' ⊔ add_mul_mul_le_pow h_ne_99 (φ : ℝ) ((h_ne_99.is_unit_of_not_dvd_1 B).pow ι))
      (S' ⊔ add_mul_mul_le_pow h_ne_99 (φ : ℝ) ((h_ne_99.is_unit_of_not_dvd_1 B).pow ι)) := by
  intro S hS S' hS'
  have key : ∀ φ : ℕ, T.rel (h_ne_99.J ι S ⊔ h_ne_99.J ι S' ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (φ : ℝ) (T.o.pow (ι × D)))
      (h_ne_99.J ι S' ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (φ : ℝ) (T.o.pow (ι × D))) =
      T.rel (h_ne_99.J ι (S ⊔ S' ⊔ add_mul_mul_le_pow h_ne_99 (φ : ℝ) ((h_ne_99.is_unit_of_not_dvd_1 B).pow ι)))
        (h_ne_99.J ι (S' ⊔ add_mul_mul_le_pow h_ne_99 (φ : ℝ) ((h_ne_99.is_unit_of_not_dvd_1 B).pow ι))) := by
    intro φ
    have hu : B.GeneratedFunctionAlgebra (T.exists_uniform_valuation_bound_of_is_algebraic (φ : ℝ) (B.u ι)) := PairedPrincipalPartBases.GeneratedFunctionAlgebra.exists_uniform_valuation_bound_of_is_algebraic B B.mem_adjoin_and_derivation (PairedPrincipalPartBases.generated_function_algebra_universal B) _
    rw [h_ne_99.matrix_subspace_map_sup, h_ne_99.matrix_subspace_map_sup, h_ne_99.matrix_subspace_map_sup, shift_unit_pow, B.scaled_power_eq_sup]
    simp only [← sup_assoc]
    exact B.relative_value_sup_invariant (PairedPrincipalPartBases.GeneratedFunctionAlgebra.ana_100 B (PairedPrincipalPartBases.GeneratedFunctionAlgebra.ana_100 B hS.2 hS'.2) hu)
      (PairedPrincipalPartBases.GeneratedFunctionAlgebra.ana_100 B hS'.2 hu) _
  rw [h_ne_99.subspace_comparison_of_norm_scaling hf S S', T.relative_measure_eq_of_le (h_ne_99.J ι S) hS.1 (h_ne_99.J ι S') hS'.1, ENNReal.mul_iSup]
  refine iSup_congr fun φ => ?_
  rw [h_ne_99.subspace_comparison_of_norm_scaling hf, key φ]

theorem tendsto_rel_scaled_base (hf : 0 < f) {ι : Type} [Fintype ι] : ∀ A ∈ coordinate_sublattice_1 h_ne_99 B ι, Tendsto (fun φ : ℝ =>
    h_ne_99.Q.rel A (add_mul_mul_le_pow h_ne_99 (-φ) ((h_ne_99.is_unit_of_not_dvd_1 B).pow ι)) + h_ne_99.Q.rel (add_mul_mul_le_pow h_ne_99 φ ((h_ne_99.is_unit_of_not_dvd_1 B).pow ι)) A) atTop (𝓝 0) := by
  intro A hA
  have hXC : h_ne_99.J ι A ∈ T.C (ι × D) := hA.1.1
  have hXI : B.GeneratedFunctionAlgebra (h_ne_99.J ι A) := hA.1.2
  have hZC : h_ne_99.J ι A ⊔ B.u' ι ∈ T.C (ι × D) := (T.C _).sup_mem hXC B.lift_mem_product_class
  have h_mem_1363 : h_ne_99.J ι A ⊔ B.u' ι ∈ T.L (ι × D) := by
    rw [Closed_1.mem_iff_relative_measure_ne_top hZC, ← B.sup ι]
    refine ne_top_of_le_ne_top ?_ (rel_sup_le _ _ _)
    rw [T.ree_100 (le_sup_right : B.u' ι ≤ h_ne_99.J ι A ⊔ B.u' ι), add_zero]
    exact ne_top_of_le_ne_top hA.2 (rel_antitone_right _ le_sup_left)
  have h2 : Tendsto (fun φ : ℝ => T.rel (T.exists_uniform_valuation_bound_of_is_algebraic φ (B.u ι)) (h_ne_99.J ι A)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ h_mem_1363)
      (fun _ => zero_le) (fun φ => ?_)
    show T.rel (T.exists_uniform_valuation_bound_of_is_algebraic φ (B.u ι)) (h_ne_99.J ι A) ≤ _
    calc T.rel (T.exists_uniform_valuation_bound_of_is_algebraic φ (B.u ι)) (h_ne_99.J ι A)
        = T.rel (T.exists_uniform_valuation_bound_of_is_algebraic φ (B.u ι) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 0 (B.u' ι)) (h_ne_99.J ι A ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 0 (B.u' ι)) :=
          (B.relative_value_sup_invariant (PairedPrincipalPartBases.GeneratedFunctionAlgebra.exists_uniform_valuation_bound_of_is_algebraic B B.mem_adjoin_and_derivation (PairedPrincipalPartBases.generated_function_algebra_universal B) φ) hXI 0).symm
      _ = T.rel (T.exists_uniform_valuation_bound_of_is_algebraic φ (B.u ι)) (h_ne_99.J ι A ⊔ B.u' ι) := by
          rw [Closed_1.zero_stage_eq_self B.lift_mem_product_class, rel_sup_eq_of_le_1 _ le_sup_right]
      _ ≤ T.rel (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow (ι × D))) (h_ne_99.J ι A ⊔ B.u' ι) := by
          apply rel_mono_left
          rw [B.scaled_power_eq_sup]
          exact le_sup_left
      _ ≤ _ := le_add_self
  have h1 : Tendsto (fun φ : ℝ => T.rel (h_ne_99.J ι A) (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u ι))) atTop (𝓝 0) := hXI
  have e1 := h_ne_99.tendsto_rel_zero_of_map hf (fun _ : ℝ => A) (fun φ : ℝ => add_mul_mul_le_pow h_ne_99 (-φ) ((h_ne_99.is_unit_of_not_dvd_1 B).pow ι))
    (by simpa only [shift_unit_pow] using h1)
  have e2 := h_ne_99.tendsto_rel_zero_of_map hf (fun φ : ℝ => add_mul_mul_le_pow h_ne_99 φ ((h_ne_99.is_unit_of_not_dvd_1 B).pow ι)) (fun _ : ℝ => A)
    (by simpa only [shift_unit_pow] using h2)
  simpa only [add_zero] using e1.add e2

end SubmoduleMeasure

end com_125.Field
