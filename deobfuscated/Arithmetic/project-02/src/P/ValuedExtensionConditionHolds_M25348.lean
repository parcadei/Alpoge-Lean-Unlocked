import P.PolynomialParameterBoundOfPowLe_M82316

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

private theorem valuation_eq_one_of_sub_one_lt_one {F : Type} [Field F] (w : Valuation F ℝ≥0) {e : F}
    (h : w (e - 1) < 1) : w e = 1 := by
  have h' : w (e - 1) < w 1 := by rwa [map_one]
  have := Valuation.map_add_eq_of_lt_left w h'
  rw [add_sub_cancel, map_one] at this
  exact this

theorem simultaneous_valuation_approximation {K F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype ι]
    (w₀ : Valuation K ℝ≥0) (v : ι → Valuation F ℝ≥0) (wed_100 : ∀ i r, v i (algebraMap K F r) = w₀ r)
    (e : ι → F) (h1 : ∀ i, v i (e i - 1) < 1) (h0 : ∀ i j, j ≠ i → v i (e j) < 1) :
    LinearIndependent K e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra eva_108
  push Not at eva_108
  obtain ⟨k, hk⟩ := eva_108
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => w₀ (g i)) ⟨k, Finset.mem_univ k⟩
  have hpos : 0 < w₀ (g j) :=
    lt_of_lt_of_le (by simpa [pos_iff_ne_zero] using hk) (hj k (Finset.mem_univ k))
  have h_loc_5629 : ∀ i, v j (g i • e i) = w₀ (g i) * v j (e i) := by
    intro i
    rw [Algebra.smul_def, map_mul, wed_100]
  have h_mem_588 : v j (∑ i ∈ Finset.univ.erase j, g i • e i) < w₀ (g j) := by
    refine Valuation.map_sum_lt _ hpos.ne' ?_
    intro i hi
    rw [h_loc_5629]
    calc w₀ (g i) * v j (e i) ≤ w₀ (g j) * v j (e i) :=
          mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ i)) zero_le
      _ < w₀ (g j) * 1 := mul_lt_mul_of_pos_left (h0 j i (Finset.ne_of_mem_erase hi)) hpos
      _ = w₀ (g j) := mul_one _
  have h_loc_3471 : v j (g j • e j) = w₀ (g j) := by
    rw [h_loc_5629, valuation_eq_one_of_sub_one_lt_one _ (h1 j), mul_one]
  have hsum : v j (∑ i, g i • e i) = w₀ (g j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [h_loc_3471]; exact h_mem_588), h_loc_3471]
  rw [hg, map_zero] at hsum
  exact hpos.ne' hsum.symm

theorem valuation_extension_of_weighted_fiber_estimate (h_loc_12862 : WeightedFiberEstimate) {L Ω F : Type} [Field L] [Field Ω] [Field F]
    [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0} (hb : AlgebraicallyClosedValuedExtension L b) {K : Type} [Field K]
    [Algebra K F] [FiniteDimensional K F] (w₀ : Valuation K ℝ≥0)
    (t : Finset (Valuation F ℝ≥0)) (ht : ∀ w ∈ t, edge_embedding_compatible b w ∧ ∀ r, w (algebraMap K F r) = w₀ r) :
    t.card ≤ finrank K F := by
  have happ := h_loc_12862 L Ω F b hb t (fun i => i.1) Subtype.val_injective (fun i => (ht i.1 i.2).1)
  choose e he using fun j : t => happ (fun i => if i = j then 1 else 0) 1 one_pos
  have hli : LinearIndependent K e := by
    refine simultaneous_valuation_approximation w₀ (fun i : t => i.1) (fun i => (ht i.1 i.2).2) e ?_ ?_
    · intro i
      simpa using he i i
    · intro i j hji
      simpa [Ne.symm hji] using he j i
  simpa using hli.fintype_card_le_finrank

theorem valued_extension_condition_holds_3 : valued_extension_condition_40 := by
  intro h_loc_10950 h_loc_4718 h_loc_12862 L Ω F _ _ _ _ _ b hb K _ _ _ _ _ w₀ hw₀
  set S : Set (Valuation F ℝ≥0) := {w | ∀ r, w (algebraMap K F r) = w₀ r} with h_loc_17124
  have ring_hom_ext_of_surjective_mod : ∀ w ∈ S, edge_embedding_compatible b w := fun w hw => h_loc_4718 L Ω F b hb K w₀ w hw₀ hw
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨t, polynomial_criterion_of_level_bounds, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank K F + 1)
    have := valuation_extension_of_weighted_fiber_estimate h_loc_12862 hb w₀ t (fun w hw => ⟨ring_hom_ext_of_surjective_mod w (polynomial_criterion_of_level_bounds hw), polynomial_criterion_of_level_bounds hw⟩)
    omega
  obtain ⟨w₁, hw₁⟩ := h_loc_10950 K F w₀
  have : Finite S := hfin
  have eva_108 : Nat.card S ≠ 0 := by
    have : Nonempty S := ⟨⟨w₁, hw₁⟩⟩
    exact Nat.card_pos.ne'
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero eva_108
  let eq : S ≃ Fin (n + 1) := (Finite.equivFin S).trans (finCongr hn)
  refine ⟨n, fun k => (eq.symm k).1, Subtype.val_injective.comp eq.symm.injective, ?_⟩
  intro w
  constructor
  · intro hw
    exact ⟨eq ⟨w, hw⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact (eq.symm i).2

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
