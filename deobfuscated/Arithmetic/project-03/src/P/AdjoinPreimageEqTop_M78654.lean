module
public import P.WeierstrassZeroProductEncardLe_M61395
public import P.ExistsEqualAdjacentSubfields_M95153
public import P.ExistsFinitePlaceExtension_M46192
public import P.UniformNumberFieldSolutionBound_M14585

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial w_arith.V AbcStatement_1 Corollaries_1.Curves_1

theorem adjoin_preimage_eq_top {F : Type} [Field F] [NumberField F] (S : Set F) :
    IntermediateField.adjoin ℚ (((↑) : IntermediateField.adjoin ℚ S → F) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  congr 1
  ext z
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hz => ⟨⟨z, IntermediateField.subset_adjoin ℚ S hz⟩, hz, rfl⟩⟩

private theorem abc_height_nonneg {F : Type} [Field F] [NumberField F] (z : F) : 0 ≤ ht z :=
  div_nonneg (zero_le_logHeight₁ z) (Nat.cast_nonneg _)

private theorem exists_bound_of_trdeg (eventually_uniform_galois_estimate : padic_coordinate_height_condition) (facts : LocalHeightEstimates)
    (sum : ∀ d, absolute_value_error_condition {d} fun C L => L + C) (d c : ℕ) (hc : c ≠ 0) : ∃ L : ℕ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ a b : F, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      ∀ s : Finset (F × F), (∀ p ∈ s, p ∈ solution_pairs a b (c : F) ∧ p.1 * p.2 ≠ 0) →
        s.card ≤ d * (L + 1) := by
  obtain ⟨ScaledLaurentMonomialData, h_le_3895, hh⟩ := id eventually_uniform_galois_estimate
  obtain ⟨L, hL⟩ := uniform_number_field_solution_bound eventually_uniform_galois_estimate facts sum d c hc (ScaledLaurentMonomialData + ScaledLaurentMonomialData ^ 2)
  refine ⟨L, fun F _ _ hd a b hΔ s hs => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨P, h_inj_2, hPs, h_mono_13⟩ := exists_monotone_enumeration (fun p : F × F => weighted_coordinate_sum a b p.1) s
  have hn : 0 < s.card := by omega
  have h_loc_19951 : ∀ i, (P i).2 ^ 2 = (P i).1 ^ 3 + a * (P i).1 + b := fun i => (hs _ (hPs i)).1.1
  have hle_118 : ∀ i j, i ≤ j → weighted_coordinate_sum a b (P i).1 ≤ weighted_coordinate_sum a b (P j).1 :=
    fun i j hij => h_mono_13 hij
  set u := (P ⟨0, hn⟩).1 / (P ⟨0, hn⟩).2 with h_arg_6372
  have hu : u ≠ 0 := by
    have h0 := (hs _ (hPs ⟨0, hn⟩)).2
    exact div_ne_zero (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
  set a' := u ^ 4 * a with h_arg_7532
  set b' := u ^ 6 * b with h_arg_10013
  have h_ne_zero_1057 : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0 := by
    have : 4 * a' ^ 3 + 27 * b' ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  let Q : Fin s.card → F × F := fun i => (u ^ 2 * (P i).1, u ^ 3 * (P i).2)
  have h_loc_23490 : ∀ i, (Q i).2 ^ 2 = (Q i).1 ^ 3 + a' * (Q i).1 + b' := fun i => by
    simp only [Q, a', b']
    linear_combination u ^ 6 * h_loc_19951 i
  have h_mem_1677 : ∀ i, weighted_coordinate_sum a' b' (Q i).1 = weighted_coordinate_sum a b (P i).1 := fun i =>
    (hh F a b _ _ (h_loc_19951 i) hΔ).2.2.1 u hu
  have h_loc_3054 : ∀ H, weighted_coordinate_sum a b (P ⟨0, hn⟩).1 ≤ H → ht a' + ht b' ≤ ScaledLaurentMonomialData * (1 + H) := by
    intro H hH
    calc ht a' + ht b' ≤ ScaledLaurentMonomialData * (1 + weighted_coordinate_sum a b (P ⟨0, hn⟩).1) :=
          (hh F a b _ _ (h_loc_19951 ⟨0, hn⟩) hΔ).2.2.2.1
      _ ≤ ScaledLaurentMonomialData * (1 + H) := mul_le_mul_of_nonneg_left (by linarith) h_le_3895
  have h_le_3990 : ∀ i H, weighted_coordinate_sum a b (P ⟨0, hn⟩).1 ≤ H → weighted_coordinate_sum a b (P i).1 ≤ H →
      ht (Q i).1 + ht (Q i).2 ≤ (ScaledLaurentMonomialData + ScaledLaurentMonomialData ^ 2) * (1 + H) := by
    intro i H h0 hi
    have h := (hh F a' b' _ _ (h_loc_23490 i) h_ne_zero_1057).2.1
    rw [h_mem_1677] at h
    have hm := h_loc_3054 H h0
    calc ht (Q i).1 + ht (Q i).2 ≤ ScaledLaurentMonomialData * (1 + ht a' + ht b' + weighted_coordinate_sum a b (P i).1) := h
      _ ≤ ScaledLaurentMonomialData * (1 + ScaledLaurentMonomialData * (1 + H) + H) := mul_le_mul_of_nonneg_left (by linarith) h_le_3895
      _ = (ScaledLaurentMonomialData + ScaledLaurentMonomialData ^ 2) * (1 + H) := by ring
  let S : ℕ → Set F := fun i => {a', b'} ∪ {z | ∃ j : Fin s.card, j.val < i ∧ (z = (Q j).1 ∨ z = (Q j).2)}
  let is_admissible_complex_vector : ℕ → IntermediateField ℚ F := fun i => IntermediateField.adjoin ℚ (S i)
  have hmono : Monotone is_admissible_complex_vector := by
    intro i i' hii'
    apply IntermediateField.adjoin.mono
    rintro z (hz | ⟨j, hj, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨j, lt_of_lt_of_le hj hii', hz⟩
  obtain ⟨j, hj, h_loc_5⟩ := exists_equal_adjacent_subfields is_admissible_complex_vector hmono (L + 1)
  rw [hd] at hj
  have h2 : j * (L + 1) + L + 1 = (j + 1) * (L + 1) := by ring
  have h1 : (j + 1) * (L + 1) ≤ d * (L + 1) := Nat.mul_le_mul_right _ hj
  set i₀ := j * (L + 1) with h_arg_10844
  have hi₀ : i₀ + L < s.card := by omega
  set K := is_admissible_complex_vector i₀ with h_arg_5142
  have h_loc_2455 : ∀ i : Fin s.card, i.val ≤ i₀ + L → (Q i).1 ∈ K ∧ (Q i).2 ∈ K := by
    intro i hi
    have hlt : i.val < (j + 1) * (L + 1) := by omega
    have hm : (Q i).1 ∈ is_admissible_complex_vector ((j + 1) * (L + 1)) ∧ (Q i).2 ∈ is_admissible_complex_vector ((j + 1) * (L + 1)) :=
      ⟨IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hlt, Or.inl rfl⟩),
        IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hlt, Or.inr rfl⟩)⟩
    rw [← h_loc_5] at hm
    exact hm
  have h_mem_1230 : a' ∈ K := IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert _ _))
  have h_mem_1990 : b' ∈ K := IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert_of_mem _ rfl))
  let h_loc_19056 : K := ⟨a', h_mem_1230⟩
  let augmented_witt_coordinate : K := ⟨b', h_mem_1990⟩
  let idx : Fin (L + 1) → Fin s.card := fun k => ⟨i₀ + k.val, by have := k.isLt; omega⟩
  have hidx : ∀ k, (idx k).val ≤ i₀ + L := fun k => by have := k.isLt; simp only [idx]; omega
  let pt : Fin (L + 1) → K × K := fun k =>
    (⟨(Q (idx k)).1, (h_loc_2455 _ (hidx k)).1⟩, ⟨(Q (idx k)).2, (h_loc_2455 _ (hidx k)).2⟩)
  have hinj : Function.Injective pt := by
    intro k k' h
    simp only [pt, Prod.mk.injEq, Subtype.mk.injEq, Q] at h
    have e1 : (P (idx k)).1 = (P (idx k')).1 := mul_left_cancel₀ (pow_ne_zero 2 hu) h.1
    have e2 : (P (idx k)).2 = (P (idx k')).2 := mul_left_cancel₀ (pow_ne_zero 3 hu) h.2
    have := congrArg Fin.val (h_inj_2 (Prod.ext e1 e2))
    simp only [idx] at this
    exact Fin.ext (by omega)
  set H := weighted_coordinate_sum a b (P (idx 0)).1 with h_arg_3458
  have h_le_3483 : weighted_coordinate_sum a b (P ⟨0, hn⟩).1 ≤ H := hle_118 _ _ (by simp [Fin.le_def, idx])
  have h_le_1205 : ∀ k, H ≤ weighted_coordinate_sum a b (P (idx k)).1 := fun k => hle_118 _ _ (by simp [Fin.le_def, idx])
  have backward_orbit_weight_2 : ∀ z : K, ht z = ht (z : F) := fun z => (facts.2.2 K F (algebraMap K F) z).symm
  have hab : ht h_loc_19056 + ht augmented_witt_coordinate ≤ (ScaledLaurentMonomialData + ScaledLaurentMonomialData ^ 2) * (1 + H) := by
    rw [backward_orbit_weight_2, backward_orbit_weight_2]
    have := h_loc_3054 H h_le_3483
    nlinarith [sq_nonneg ScaledLaurentMonomialData, abc_height_nonneg (F := F) a', (hh F a b _ _ (h_loc_19951 (idx 0)) hΔ).1]
  have h_ne_zero_901 : 4 * h_loc_19056 ^ 3 + 27 * augmented_witt_coordinate ^ 2 ≠ 0 := by
    intro h
    apply h_ne_zero_1057
    have hnum (m : ℕ) [m.AtLeastTwo] : ((OfNat.ofNat m : K) : F) = OfNat.ofNat m :=
      map_ofNat (algebraMap K F) m
    have h' := congrArg (fun z : K => (z : F)) h
    push_cast at h'
    rw [hnum, hnum] at h'
    exact h'
  have key := hL K h_loc_19056 augmented_witt_coordinate (((↑) : K → F) ⁻¹' S i₀) (Set.range pt) H
    (hd ▸ Submodule.finrank_le K.toSubalgebra.toSubmodule) h_ne_zero_901 (adjoin_preimage_eq_top (S i₀))
    (hh F a b _ _ (h_loc_19951 (idx 0)) hΔ).1 ?_ hab ?_
  · rw [hinj.encard_range] at key
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at key
    norm_cast at key
    omega
  ·
    intro z hz
    rw [backward_orbit_weight_2]
    rcases hz with hz | ⟨i, hi, hz | hz⟩
    · have hm := h_loc_3054 H h_le_3483
      have h_ne_zero_173 := (hh F a b _ _ (h_loc_19951 (idx 0)) hΔ).1
      rcases hz with hz | hz <;> rw [hz] <;>
        nlinarith [sq_nonneg ScaledLaurentMonomialData, abc_height_nonneg a', abc_height_nonneg b']
    · have hq := h_le_3990 i H h_le_3483 (hle_118 _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [abc_height_nonneg (Q i).2]
    · have hq := h_le_3990 i H h_le_3483 (hle_118 _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [abc_height_nonneg (Q i).1]
  ·
    rintro _ ⟨k, rfl⟩
    have h_loc_12812 : (pt k).2 ^ 2 = (pt k).1 ^ 3 + h_loc_19056 * (pt k).1 + augmented_witt_coordinate := by
      apply Subtype.ext
      simpa [pt, h_loc_19056, augmented_witt_coordinate] using h_loc_23490 (idx k)
    refine ⟨h_loc_12812, ?_, fun w abv_100 h_loc_8932 ha hb hlo_106 => ?_⟩
    · have hw := (hh K h_loc_19056 augmented_witt_coordinate _ _ h_loc_12812 h_ne_zero_901).2.2.2.2 F (algebraMap K F)
      rw [← hw]
      change H ≤ weighted_coordinate_sum a' b' (Q (idx k)).1
      rw [h_mem_1677]
      exact h_le_1205 k
    · exact integral_condition_of_scaling K (hs _ (hPs (idx k))).1.2 (a' := h_loc_19056) (b' := augmented_witt_coordinate) (x' := (pt k).1)
        rfl rfl (by simp) rfl w abv_100 h_loc_8932 ha hb hlo_106

theorem intermediate_field_absolute_value_bound_3 : archimedean_height_condition := by
  intro eventually_uniform_galois_estimate facts sum d c hc
  obtain ⟨L, hL⟩ := exists_bound_of_trdeg eventually_uniform_galois_estimate facts sum d c hc
  refine ⟨d * (L + 1) + 5, fun F _ _ hd a b hΔ => ?_⟩
  have hsub : solution_pairs a b (c : F) ⊆ {p ∈ solution_pairs a b (c : F) | p.1 * p.2 ≠ 0} ∪
      {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0} := by
    intro p hp
    by_cases h : p.1 * p.2 = 0
    · exact Or.inr ⟨hp.1, h⟩
    · exact Or.inl ⟨hp, h⟩
  have h_loc_3471 : {p ∈ solution_pairs a b (c : F) | p.1 * p.2 ≠ 0}.encard ≤ (d * (L + 1) : ℕ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t, polynomial_criterion_of_level_bounds, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htf : t.Finite := Set.finite_of_encard_eq_coe htc
    have hcard := hL F hd a b hΔ htf.toFinset (fun p hp => polynomial_criterion_of_level_bounds ((Set.Finite.mem_toFinset htf).mp hp))
    have he : t.encard = (htf.toFinset.card : ℕ∞) := htf.encard_eq_coe_toFinset_card
    rw [htc] at he
    norm_cast at he
    omega
  calc (solution_pairs a b (c : F)).encard
      ≤ ({p ∈ solution_pairs a b (c : F) | p.1 * p.2 ≠ 0} ∪
          {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0}).encard := Set.encard_mono hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (d * (L + 1) : ℕ) + 5 := add_le_add h_loc_3471 (weierstrass_zero_product_encard_le a b)
    _ = ((d * (L + 1) + 5 : ℕ) : ℕ∞) := by push_cast; ring

end Corollaries_1.Integral
