module
public import P.AugmentedCoordinateVector_M43861
public import P.RealCastFinrankRatPos_M08399
public import P.PolynomialHeightConditionHolds_M98213
public import P.AffineHeightEqLogHeightDivRank_M75957

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem infinite_place_neg_one (w : InfinitePlace K) : w (-1) = 1 := by
  rw [← w.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one]

private theorem finite_place_neg_one (v : FinitePlace K) : v (-1) = 1 := by
  rw [map_neg_eq_map, map_one]

private theorem sum_augmented_eq_zero {n : ℕ} (a x : Fin n → K) (h : ∑ i, a i * x i = 1) :
    ∑ j, augmented_coordinate_vector a x j = 0 := by
  rw [Fin.sum_univ_succ]
  simp [augmented_coordinate_vector, h]

private theorem augmented_non_degenerate {n : ℕ} (a x : Fin n → K) (h : ∑ i, a i * x i = 1)
    (hI : ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) :
    integer_exponent_condition (augmented_coordinate_vector a x) := by
  classical
  have tail : ∀ J : Finset (Fin (n + 1)), J.Nonempty → (0 : Fin (n + 1)) ∉ J →
      ∑ j ∈ J, augmented_coordinate_vector a x j ≠ 0 := by
    intro J blo_104 h0
    have hinj : Set.InjOn Fin.succ (Fin.succ ⁻¹' (J : Set (Fin (n + 1)))) :=
      (Fin.succ_injective n).injOn
    rw [← Finset.sum_preimage Fin.succ J hinj (augmented_coordinate_vector a x)
      (fun j hj hr => absurd (Set.mem_range.2 (Fin.exists_succ_eq.2 fun h' => h0 (h' ▸ hj))) hr)]
    simp only [augmented_coordinate_vector, Fin.cons_succ]
    apply hI
    obtain ⟨j, hj⟩ := blo_104
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun h' : j = 0 => h0 (h' ▸ hj)
    exact ⟨i, Finset.mem_preimage.2 hj⟩
  intro I hI0 h_loc_15040
  by_cases h0 : (0 : Fin (n + 1)) ∈ I
  · have hc : (Iᶜ).Nonempty := Finset.nonempty_iff_ne_empty.2 fun he => h_loc_15040 ((Finset.compl_eq_empty_iff I).1 he)
    have hc0 : (0 : Fin (n + 1)) ∉ Iᶜ := by simpa [Finset.mem_compl] using h0
    have hs : ∑ j ∈ I, augmented_coordinate_vector a x j + ∑ j ∈ Iᶜ, augmented_coordinate_vector a x j = 0 := by
      rw [Finset.sum_add_sum_compl]
      exact sum_augmented_eq_zero a x h
    intro house_zero_2
    rw [house_zero_2, zero_add] at hs
    exact tail _ hc hc0 hs
  · exact tail I hI0 h0

private theorem affine_height_cons_neg_one {n : ℕ} (a : Fin n → K) :
    affineHeight_1 (Fin.cons (-1) a : Fin (n + 1) → K) = affineHeight_1 (Fin.cons 1 a : Fin (n + 1) → K) := by
  have hw : ∀ w : InfinitePlace K,
      infiniteNorm_1 w (Fin.cons (-1) a : Fin (n + 1) → K) = infiniteNorm_1 w (Fin.cons 1 a : Fin (n + 1) → K) := by
    intro w
    unfold infiniteNorm_1
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [infinite_place_neg_one]
    · simp
  have wed_100 : ∀ v : FinitePlace K,
      finite_place_vector_value v (Fin.cons (-1) a : Fin (n + 1) → K) = finite_place_vector_value v (Fin.cons 1 a : Fin (n + 1) → K) := by
    intro v
    unfold finite_place_vector_value
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finite_place_neg_one]
    · simp
  simp only [affineHeight_1, relativeLogHeight_1, hw, wed_100]

private theorem form_height_le_augmented {n : ℕ} (a x : Fin n → K) (ha : ∀ i, a i ≠ 0) :
    formHeight_1 x ≤ affineHeight_1 (augmented_coordinate_vector a x) + n * formHeight_1 a := by
  have ha' : ∀ i, (Fin.cons (-1) a : Fin (n + 1) → K) i ≠ 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using ha j
  have h := (field_finite_set_property K n (Fin.cons (-1) a) (Fin.cons 1 x) ha').2
  have e : (fun i => (Fin.cons (-1) a : Fin (n + 1) → K) i * (Fin.cons 1 x : Fin (n + 1) → K) i) =
      augmented_coordinate_vector a x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [augmented_coordinate_vector]
  rw [e, affine_height_cons_neg_one] at h
  exact h

private theorem ite_zero_le {P : Prop} [Decidable P] {N G : ℝ} (hG : P → N ≤ G) (hne_106 : 0 ≤ G) :
    (if P then N else 0) ≤ G := by
  split_ifs with h
  exacts [hG h, hne_106]

private theorem finite_place_weight_height_bound {n : ℕ} (T : Finset (FinitePlace K)) (a x : Fin n → K)
    (hx : ∀ i, supported_at_places T (x i)) (ha : ∀ i, a i ≠ 0) :
    coordinate_height_2 (augmented_coordinate_vector a x) ≤ Real.log (finite_place_finset_weight T) / (Module.finrank ℚ K : ℝ) + 2 * n * formHeight_1 a := by
  classical
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  let N : FinitePlace K → ℝ := fun v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have lie_103 : ∀ v, 0 ≤ N v := fun v => Real.log_natCast_nonneg _
  let coordinate_valuation_data : FinitePlace K → ℝ := fun v => if v ∈ T then N v else 0
  let g : Fin n → FinitePlace K → ℝ := fun i v => if v (a i) ≠ 1 then N v else 0
  have hg0 : ∀ i v, 0 ≤ g i v := fun i v => by
    dsimp only [g]
    split_ifs
    exacts [lie_103 v, le_rfl]
  have adj_101 : ∀ v, 0 ≤ coordinate_valuation_data v := fun v => by
    dsimp only [coordinate_valuation_data]
    split_ifs
    exacts [lie_103 v, le_rfl]
  have hne_106 : ∀ v, 0 ≤ coordinate_valuation_data v + ∑ i, g i v := fun v =>
    add_nonneg (adj_101 v) (Finset.sum_nonneg fun i _ => hg0 i v)
  have hgs : ∀ i, Function.HasFiniteSupport (g i) := by
    intro i
    have hS : (Function.mulSupport fun v : FinitePlace K => v (a i)).Finite :=
      FinitePlace.hasFiniteMulSupport (ha i)
    refine hS.subset fun v wed_100 => ?_
    by_contra h
    simp only [Function.mem_mulSupport, ne_eq, not_not] at h
    exact wed_100 (by simp [g, h])
  have hTs : Function.HasFiniteSupport coordinate_valuation_data := by
    refine T.finite_toSet.subset fun v wed_100 => ?_
    by_contra h
    have h' : v ∉ T := fun hm => h (Finset.mem_coe.2 hm)
    exact wed_100 (by simp [coordinate_valuation_data, h'])
  have h_finite_25 : Function.HasFiniteSupport fun v => ∑ i, g i v :=
    Function.HasFiniteSupport.sum (fun i => hgs i) Finset.univ
  have h_le_3485 : Function.HasFiniteSupport fun v => coordinate_valuation_data v + ∑ i, g i v := hTs.add h_finite_25
  have key : ∀ v : FinitePlace K, (∃ i j, v (augmented_coordinate_vector a x i) ≠ v (augmented_coordinate_vector a x j)) →
      N v ≤ coordinate_valuation_data v + ∑ i, g i v := by
    intro v eva_108
    by_cases hT : v ∈ T
    · have e : coordinate_valuation_data v = N v := if_pos hT
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hg0 i v
      linarith
    · have hex : ∃ i, v (a i) ≠ 1 := by
        by_contra szp_100
        push_neg at szp_100
        obtain ⟨i, j, hij⟩ := eva_108
        have h1 : ∀ k, v (augmented_coordinate_vector a x k) = 1 := by
          intro k
          refine Fin.cases ?_ (fun m => ?_) k
          · simp [augmented_coordinate_vector, finite_place_neg_one]
          · simp [augmented_coordinate_vector, szp_100 m, (hx m).2 v hT]
        exact hij (by rw [h1, h1])
      obtain ⟨i, hi⟩ := hex
      have e : g i v = N v := if_pos hi
      have := Finset.single_le_sum (f := fun k => g k v) (fun k _ => hg0 k v) (Finset.mem_univ i)
      linarith [adj_101 v]
  have h_loc_1514 : ∑ᶠ v, coordinate_valuation_data v = Real.log (finite_place_finset_weight T) := by
    rw [finsum_eq_sum_of_support_subset coordinate_valuation_data (s := T) fun v wed_100 => ?_]
    · rw [finite_place_finset_weight, Real.log_prod fun v _ => ?_]
      · exact Finset.sum_congr rfl fun v wed_100 => if_pos wed_100
      · have := HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
        exact Nat.cast_ne_zero.2 (by omega)
    · by_contra h
      have h' : v ∉ T := fun hm => h (Finset.mem_coe.2 hm)
      exact wed_100 (by simp [coordinate_valuation_data, h'])
  have hgi : ∀ i, ∑ᶠ v, g i v ≤ 2 * formHeight_1 a * (Module.finrank ℚ K : ℝ) := by
    intro i
    have h5 := (log_height_estimate K).2.2.2.2 (a i) (ha i)
    have hc := polynomial_height_condition_holds_9 K n a i
    rw [div_le_iff₀ hd] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right (by linarith) hd.le)
  unfold coordinate_height_2
  rw [div_le_iff₀ hd]
  refine le_trans (finsum_le_finsum ?_ h_le_3485 fun v => ite_zero_le (key v) (hne_106 v)) ?_
  · refine h_le_3485.subset fun v wed_100 => ?_
    by_contra h
    have h0 : coordinate_valuation_data v + ∑ i, g i v = 0 := by simpa using h
    apply wed_100
    dsimp only
    split_ifs with hP
    · have := key v hP
      have h_loc_15339 : N v = Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := rfl
      linarith [lie_103 v]
    · rfl
  rw [finsum_add_distrib hTs h_finite_25, h_loc_1514,
    finsum_sum_comm Finset.univ (fun v i => g i v) fun i _ => hgs i]
  have hsum : ∑ i, ∑ᶠ v, g i v ≤ ∑ _i : Fin n, 2 * formHeight_1 a * (Module.finrank ℚ K : ℝ) :=
    Finset.sum_le_sum fun i _ => hgi i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have e : (Real.log (finite_place_finset_weight T) / (Module.finrank ℚ K : ℝ) + 2 * n * formHeight_1 a) * (Module.finrank ℚ K : ℝ) =
      Real.log (finite_place_finset_weight T) + n * (2 * formHeight_1 a * (Module.finrank ℚ K : ℝ)) := by
    field_simp
  rw [e]
  linarith

theorem finite_set_height_condition_holds : finite_set_height_condition := by
  intro K _ _ n T a x hx hsum hI
  have ha : ∀ i, a i ≠ 0 := fun i h0 => hI {i} (Finset.singleton_nonempty i) (by simp [h0])
  exact ⟨augmented_non_degenerate a x hsum hI, finite_place_weight_height_bound T a x hx ha,
    form_height_le_augmented a x ha⟩

end w_arith.Roth_1.Subspace_1
