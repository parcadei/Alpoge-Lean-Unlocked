import P.FgAdjoinAndIsTranscendenceBasis_M69164

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

open MvPolynomial in
theorem transcendence_basis_place_bound {k : Type} [Field k] {s : ℕ} (d : Derivation ℤ k k) (b : Fin s → k) (p : MvPolynomial (Fin s) ℤ) :
    d (aeval b p) = ∑ i, aeval b (pderiv i p) * d (b i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [pderiv_C, map_zero, zero_mul, Finset.sum_const_zero, aeval_C, d.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc, add_left_inj]
    rw [Finset.sum_eq_single n (fun i _ h => by simp [pderiv_X_of_ne h.symm]) (by simp)]
    simp

open MvPolynomial in
theorem tangent_of_valuation_conditions : tangent_of_valuation_chain := by
  intro transformed_chart_value k _ s r n' p b u
  refine ⟨fun ⟨h1, h2, h3, h4⟩ d => ?_, fun I k' _ U φ h => ?_⟩
  · let J : Matrix (Fin n') (Fin s) k := .of fun j i => aeval b (pderiv i (p j))
    have e : Submodule.span k (Set.range u) = LinearMap.ker J.mulVecLin := by
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨a, rfl⟩
        exact funext fun j => (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans ((h4 j).2 a)
      · have h5 := J.mulVecLin.finrank_range_add_finrank_ker
        have abv_100 : finrank k (LinearMap.range J.mulVecLin) = Fintype.card (Fin n') :=
          LinearIndependent.rank_matrix (M := J) h3
        rw [finrank_span_eq_card h2]
        simp only [Fintype.card_fin, finrank_fintype_fun_eq_card] at h5 abv_100 ⊢
        omega
    have h7 : (fun i => d (b i)) ∈ LinearMap.ker J.mulVecLin :=
      funext fun j => (transcendence_basis_place_bound d b (p j)).symm.trans (by rw [(h4 j).1, map_zero]; rfl)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (e ▸ h7)
    exact ⟨c, fun i => by simpa using (congrFun hc i).symm⟩
  · have li {n : ℕ} (M : Matrix (Fin n) (Fin s) k) :
        ∀ᶠ i in U, LinearIndependent k' (M.map (φ i)) ↔ LinearIndependent k M := by
      filter_upwards [eventually_all.mpr fun σ : Fin n → Fin s => h.det (M.submatrix id σ),
        eventually_all.mpr fun σ : Fin n → Fin s => h.valuation_bound_zero_iff (M.submatrix id σ).det] with i h1 h2
      rw [(transformed_chart_value k' _ n _).1, (transformed_chart_value k _ n _).1]
      exact exists_congr fun σ => not_congr (by rw [← h2, h1]; rfl)
    filter_upwards [li u, li fun j i => aeval b (pderiv i (p j)), eventually_all.mpr fun j => h.aeval b (p j),
      eventually_all.mpr fun j => eventually_all.mpr fun i => h.aeval b (pderiv i (p j)),
      eventually_all.mpr fun j => h.valuation_bound_zero_iff (aeval b (p j)),
      eventually_all.mpr fun j => eventually_all.mpr fun a =>
        h.weighted_laurent_linear_combination Finset.univ (u a) fun i => aeval b (pderiv i (p j)),
      eventually_all.mpr fun j => eventually_all.mpr fun a =>
        h.valuation_bound_zero_iff (∑ i, u a i * aeval b (pderiv i (p j)))] with i h1 h2 h3 h4 h5 abv_100 h7
    simp only [polynomial_direction_condition, ← h3, ← h4, ← abv_100, h5, h7]
    exact and_congr Iff.rfl (and_congr h1 (and_congr h2 Iff.rfl))

end w_arith.ValuedFieldExtensions_5.Data_1
