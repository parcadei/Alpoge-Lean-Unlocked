import P.FgAdjoinAndIsTranscendenceBasis_M69025

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem polynomial_submodule_principle : jacobian_polynomial_relation_condition := by
  intro cl g P hP S G C hC hc
  obtain ⟨p₀⟩ := hP
  let ev : P → S →+* ℂ := fun p => (Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom
  have hmem : ∀ (j : ℕ) (n : ℤ), (fun p => ((C p).f j).coeff n) ∈ S := fun j n => by
    simpa [FixedPairDecomposition.c] using hc j (n + j)
  have h_loc_23654 : ∀ p (j : ℕ), laurent_order_condition_2 (j + 2 * g : ℕ) ((C p).f j) := fun p j n hn =>
    (cl g ℂ (C p) (hC p).1).2.2.1 j n (by omega) (by omega)
  let f₀ : ℕ → S⸨X⸩ := fun j => HahnSeries.ofSuppBddBelow (fun n => ⟨_, hmem j n⟩) ⟨-(j + 2 * g : ℕ), fun n hn =>
    not_lt.1 fun h => hn (Subtype.ext (funext fun p => h_loc_23654 p j n h))⟩
  have is_unit_of_matrix_base_change : ∀ p j, map_cell_measure (ev p) (f₀ j) = (C p).f j := fun p j => HahnSeries.ext rfl
  have ring_hom_ext_of_surjective_mod : ∀ y z : S⸨X⸩, (∀ p, map_cell_measure (ev p) y = map_cell_measure (ev p) z) → y = z := fun y z h =>
    HahnSeries.ext (funext fun n => Subtype.ext (funext fun p => congrArg (·.coeff n) (h p)))
  refine ⟨⟨G, f₀⟩, ⟨(hC p₀).2 ▸ (hC p₀).1.card, (hC p₀).2 ▸ (hC p₀).1.range, ring_hom_ext_of_surjective_mod _ _ fun p => ?_,
    fun j hj => ring_hom_ext_of_surjective_mod _ _ fun p => ?_, fun j hj i hi => Subtype.ext (funext fun p => ?_), fun i j => ?_⟩, fun p => ?_⟩
  · rw [is_unit_of_matrix_base_change, map_one, (hC p).1.one]
  · rw [is_unit_of_matrix_base_change, map_zero, (hC p).1.zero j ((hC p).2 ▸ hj)]
  · refine ((hC p).1.exists_optimal_coeff_minor j ((hC p).2 ▸ hj) i ((hC p).2 ▸ hi)).trans ?_
    split_ifs <;> rfl
  · have h : f₀ i * f₀ j = ∑ l ∈ Finset.range ((i + 2 * g) + (j + 2 * g) + 1),
        (f₀ i * f₀ j).coeff (-(l : ℤ)) • f₀ l := ring_hom_ext_of_surjective_mod _ _ fun p => by
      have hy : map_cell_measure (ev p) (f₀ i * f₀ j) = (C p).f i * (C p).f j := by rw [map_mul, is_unit_of_matrix_base_change, is_unit_of_matrix_base_change]
      rw [hy, (cl g ℂ (C p) (hC p).1).2.1 _
        (mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (Algebra.subset_adjoin ⟨j, rfl⟩)) ((i + 2 * g) + (j + 2 * g))
        (by rw [Nat.cast_add]; exact (h_loc_23654 p i).mul (h_loc_23654 p j)), map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_cell_measure_smul, is_unit_of_matrix_base_change, ← hy]; rfl
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · exact congrArg₂ FixedPairDecomposition.mk (hC p).2.symm (funext (is_unit_of_matrix_base_change p))

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
