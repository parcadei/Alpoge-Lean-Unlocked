import P.BoundedLatticePairsOfMem_M14448
import P.SumInfinitePlacesEqSumEmbeddings_M92919
import P.ExistsFieldExtensionOfIntegral_M82761
noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open Module NumberField KaehlerDifferential SmoothCurve_1
open Scheme (EquivariantDomainMap)
open scoped ENNReal NNReal
namespace scheme_valuation_property_2
theorem rank_preserving_evaluation_bound (hB : valuation_subrings_as_unit_balls) (E L : Type) [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] :
    ∃ f : FinitePlace L → FinitePlace E, (∀ w, (exists_ball_differentiable_scaled_chart w).comap (algebraMap E L) = exists_ball_differentiable_scaled_chart (f w)) ∧
      ∀ β : FinitePlace E → E, {v : FinitePlace E | v (β v) ≠ 1}.Finite →
        {w : FinitePlace L | w (algebraMap E L (β (f w))) ≠ 1}.Finite ∧
        ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap E L (β (f w)))) =
          finrank E L * ∑ᶠ v : FinitePlace E, Real.log (v (β v)) := by
  classical
  obtain ⟨f, t, ht, hft, hS⟩ := valued_extension_condition.finite_place_restriction_2 E L
  choose S hS h_mem_2436 using hS
  refine ⟨f, fun w => ?_, fun β hβ => ?_⟩
  · ext a
    rw [ValuationSubring.mem_comap, (hB L).1, (hB E).1, hft,
      pow_le_one_iff_of_nonneg (apply_nonneg _ _) (ht w).ne']
  have hsub : {w : FinitePlace L | w (algebraMap E L (β (f w))) ≠ 1} ⊆ ↑(hβ.toFinset.biUnion S) := by
    intro w hw
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset]
    refine ⟨f w, fun h => hw ?_, (hS _ w).2 rfl⟩
    rw [hft, h, one_pow]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := hβ.toFinset.biUnion S) _
      (fun w hw => hsub fun h => hw (by simp only [h, Real.log_one])),
    finsum_eq_sum_of_support_subset (s := hβ.toFinset) _
      (fun v wed_100 => by
        rw [Set.Finite.coe_toFinset]
        exact fun h => wed_100 (by simp only [h, Real.log_one])), Finset.sum_biUnion]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl : ∀ w ∈ S l, Real.log (w (algebraMap E L (β (f w)))) = t w * Real.log (l (β l)) := fun w hw => by
      rw [hft, Real.log_pow, (hS l w).1 hw]
    rw [Finset.sum_congr rfl hl, ← Finset.sum_mul, ← Nat.cast_sum, h_mem_2436 l]
  · intro l _ l' _ eva_108
    rw [Function.onFun, Finset.disjoint_left]
    intro v h1 h2
    exact eva_108 (((hS l v).1 h1).symm.trans ((hS l' v).1 h2))
theorem scalar_tower_comparison {E K L K' : Type} [Field E] [Field K] [Field L] [Field K'] [Algebra E K] [Algebra E L]
    [Algebra K K'] [Algebra L K'] [Algebra E K'] [IsScalarTower E K K'] [IsScalarTower E L K'] {n : ℕ}
    (c : Fin n → E) (s : Fin n → K) :
    ∑ j, algebraMap E L (c j) • algebraMap K K' (s j) = algebraMap K K' (∑ j, c j • s j) := by
  simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
theorem det_map_embedding {E L : Type} [Field E] [Field L] (σ : E →+* L) {n : ℕ} (γ : Matrix (Fin n) (Fin n) E) :
    (γ.map σ).det = σ γ.det := (σ.map_det γ).symm
end scheme_valuation_property_2
end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
