import P.PeriodPairSmul_M49963
import P.SeparatingFormFamily_M76739

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem det_eq_prod_diag_of_ordered_triangular {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] (o : valuation_index_type σ)
    (A : Matrix σ σ K) (h : ∀ i j, index_precedes o i j → A i j = 0) : A.det = ∏ i, A i i := by
  let _ : LinearOrder σ := LinearOrder.lift' (fun i => o.toSyn (Finsupp.single i 1))
    fun i j hij => Finsupp.single_left_injective one_ne_zero (o.toSyn.injective hij)
  convert Matrix.det_of_isLowerTriangular A (fun i j hij => h i j hij)

theorem valuation_det_le_one_of_entries_mem {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] (V : ValuationSubring K)
    (C : Matrix σ σ K) (h : ∀ i j, C i j ∈ V) : V.valuation C.det ≤ 1 := by
  have hC : C = V.subtype.mapMatrix (Matrix.of fun i j => (⟨C i j, h i j⟩ : V)) := by
    ext i j; rfl
  rw [hC, ← RingHom.map_det]
  exact V.valuation_le_one _

theorem valuation_of_linear_combination {K W σ : Type} [Field K] [AddCommGroup W] [Module K W] [Fintype σ]
    [DecidableEq σ] (V : ValuationSubring K) (e : Basis σ K W) (u u' : σ → W)
    (h : ∀ i, ∃ c : σ → K, (∀ j, c j ∈ V) ∧ u' i = ∑ j, c j • u j) :
    V.valuation (Matrix.of fun i j => e.repr (u' i) j).det ≤
      V.valuation (Matrix.of fun i j => e.repr (u i) j).det := by
  choose c hc hu using h
  have hm : (Matrix.of fun i j => e.repr (u' i) j) =
      Matrix.of c * Matrix.of fun i j => e.repr (u i) j := by
    ext i k
    simp [Matrix.mul_apply, hu i, map_sum, Finsupp.finsetSum_apply]
  rw [hm, Matrix.det_mul, map_mul]
  exact mul_le_of_le_one_left' (valuation_det_le_one_of_entries_mem V _ fun i j => hc i j)

theorem ordered_coordinate_elimination {K W σ : Type} [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W]
    [Fintype σ] [DecidableEq σ] (V : ValuationSubring K) (e : Basis σ K W) (o : valuation_index_type σ)
    (M : σ → is_metric_interpolant K)
    (u : σ → W) (h1 : ∀ i j, index_precedes o i j → e.repr (u i) j = 0)
    (h2 : ∀ i, V.valuation (e.repr (u i) i) = hom_100 (M i) V) :
    V.valuation (Matrix.of fun i j => e.repr (u i) j).det = hom_100 (∑ i, M i) V := by
  rw [det_eq_prod_diag_of_ordered_triangular o _ (fun i j hij => by simpa using h1 i j hij), map_prod, exists_uniform_sum_complexity_bound]
  simp [h2]

theorem modular_linear_independence_4 : weightless_point_mass_of_valuation_norm_mean := by
  intro hF L Ω K _ _ _ _ _ t x hL hx W σ _ _ _ o G e M hC o' M' hC' V hV
  have := hx.closed
  obtain ⟨w, hw, hg⟩ := hF L Ω K t x hL hx W σ o G e M hC V hV
  obtain ⟨w', hw', hg'⟩ := hF L Ω K t x hL hx W σ o' G e M' hC' V hV
  rw [← ordered_coordinate_elimination V e o M w (fun i j => (hw i).2.1 j) (fun i => (hw i).2.2),
    ← ordered_coordinate_elimination V e o' M' w' (fun i j => (hw' i).2.1 j) (fun i => (hw' i).2.2)]
  exact le_antisymm (valuation_of_linear_combination V e w' w fun i => hg' (w i) (hw i).1)
    (valuation_of_linear_combination V e w w' fun i => hg (w' i) (hw' i).1)

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
