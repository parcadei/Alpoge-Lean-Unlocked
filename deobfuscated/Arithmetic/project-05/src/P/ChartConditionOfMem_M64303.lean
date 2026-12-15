module
public import P.ExistsChartForParameterFiber_M91011

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.integer_integrality_condition_2
open AbcStatement_1

namespace PrimeIdeal_2

variable {P : Pair} {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.exists_chart_for_parameter_fiber b)}

theorem chart_condition_of_mem {y : P.K} (hy : y ∈ P.exists_chart_for_parameter_fiber b) : P.chart_fiber_condition b q y :=
  ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hy⟩

theorem chart_fiber_mul {y z : P.K} (hy : P.chart_fiber_condition b q y) (hz : P.chart_fiber_condition b q z) :
    P.chart_fiber_condition b q (y * z) := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, h_loc_7232⟩ := hz
  refine ⟨s * t, q.isPrime.mul_notMem hs ht, ?_⟩
  have e : ((s * t : P.exists_chart_for_parameter_fiber b) : P.K) * (y * z) = (s * y) * (t * z) := by push_cast; ring
  rw [e]
  exact mul_mem hsy h_loc_7232

theorem chart_fiber_condition_prod {ι : Type*} (s : Finset ι) (f : ι → P.K) (hf : ∀ i ∈ s, P.chart_fiber_condition b q (f i)) :
    P.chart_fiber_condition b q (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ => chart_fiber_mul) (chart_condition_of_mem (one_mem _)) hf

theorem exists_nonvanishing_derivation_representative (x : P.exists_chart_for_parameter_fiber b) :
    ∃ w : P.exists_chart_for_parameter_fiber b, w ∉ q.asIdeal ∧ ∀ D : Derivation ℚ P.K P.K, D w = D x := by
  by_cases hx : x ∈ q.asIdeal
  · refine ⟨1 + x, fun h => ?_, fun D => by simp⟩
    have h1 : (1 : P.exists_chart_for_parameter_fiber b) ∈ q.asIdeal := by simpa using q.asIdeal.sub_mem h hx
    exact (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top h1
  · exact ⟨x, hx, fun _ => rfl⟩

theorem local_prime_condition_of_not_mem {w : P.exists_chart_for_parameter_fiber b} (hw : w ∉ q.asIdeal) : P.chart_height_condition b q w := by
  have h0 : (w : P.K) ≠ 0 := fun h => hw (by rw [show w = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)
  refine ⟨h0, fun j => ⟨0, ?_, ⟨w, hw, ?_⟩⟩⟩
  · simpa using chart_condition_of_mem (q := q) w.2
  · rw [pow_zero, one_mul, mul_inv_cancel₀ h0]
    exact one_mem _

end PrimeIdeal_2

open PrimeIdeal_2 in
theorem exists_local_differential_expansion (P : Pair) (h : Fin P.n → Derivation ℚ P.K P.K → P.K)
    (hloc : ∀ b (q : PrimeSpectrum (P.exists_chart_for_parameter_fiber b)) i, ∃ (t : ℕ) (R s : Fin t → P.K),
      (∀ a, P.chart_fiber_condition b q (R a)) ∧ (∀ a, s a ∈ P.exists_chart_for_parameter_fiber b) ∧ ∀ D, h i D = ∑ a, R a * D (s a)) :
    P.is_regular_differential 1 0 (Matrix.of fun i j => h i (P.aev_100 j)).det := by
  intro b q
  choose t R s hR hs hD using hloc b q
  choose w hw h_mem_1693 using fun i a => exists_nonvanishing_derivation_representative (q := q) (⟨s i a, hs i a⟩ : P.exists_chart_for_parameter_fiber b)
  have h0 : ∀ i a, (w i a : P.K) ≠ 0 := fun i a h =>
    hw i a (by rw [show w i a = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)
  let c : (i : Fin P.n) → Fin (t i) → P.K := fun i a => R i a * w i a
  let l : (i : Fin P.n) → Fin (t i) → Fin P.n → P.K := fun i a j => P.aev_100 j (w i a) / w i a
  have height_bihomogeneous_le : (fun i j => h i (P.aev_100 j)) = fun i => ∑ a, c i a • l i a := by
    funext i j
    rw [hD, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, c, l]
    rw [← h_mem_1693 i a, mul_assoc, mul_div_cancel₀ _ (h0 i a)]
  have dif_105 : (Matrix.of fun i j => h i (P.aev_100 j)).det =
      ∑ τ : (i : Fin P.n) → Fin (t i), (∏ i, c i (τ i)) * P.der_117 fun i => (w i (τ i) : P.K) := by
    change (Matrix.detRowAlternating (n := Fin P.n) (R := P.K)).toMultilinearMap (fun i j => h i (P.aev_100 j)) = _
    rw [height_bihomogeneous_le, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  let e := Fintype.equivFin ((i : Fin P.n) → Fin (t i))
  refine ⟨_, fun a => ∏ i, c i (e.symm a i), fun a _ i => (w i (e.symm a i) : P.K), fun a => ?_,
    fun a _ i => local_prime_condition_of_not_mem (hw _ _), ?_⟩
  · exact chart_fiber_condition_prod _ _ fun i _ => chart_fiber_mul (hR i _) (chart_condition_of_mem (w i _).2)
  · rw [pow_zero, div_one, dif_105, ← e.symm.sum_comp]
    simp

end Corollaries_1.LogCotangent_1.integer_integrality_condition_2
