import P.ExistsUniformTraceBound_M31939
import P.AbsAevalLeOfBounded_M51169
import P.BoundOfDisjointPrimeSupports_M19364

noncomputable section

namespace w_arith.ExtensionMatrices.PolynomialHeight

open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound.Moc_101 NumberField

namespace Data_1

variable {ι κ μ ν F : Type} [Field F] [NumberField F] (D : Data_1 ι κ μ ν F)
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def local_coordinate_height (V : D.T → F) (b : AbsoluteValue F ℝ → ι) (k : AbsoluteValue F ℝ → κ → μ)
    (w : AbsoluteValue F ℝ) : ℝ :=
  Real.log (weighted_family_absolute_value_bound w D.y (D.v V) (b w) (fun j => D.p j (k w j)) D.e)

theorem prime_matrix_derivation_condition (h_loc_6093 : tower_local_absolute_value_condition)
    (hom : ∀ c, (D.exists_exponential_counting_parameters c).IsHomogeneous (D.finrank_adjoin_le_card_of_galois_labels c) ∧ (D.den c).IsHomogeneous (D.finrank_adjoin_le_card_of_galois_labels c))
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j)) {g : ℕ} (V : D.T → F) (hV : augmented_coordinate_pair_condition g D.x V)
    (hrel : ∀ l, Bounded_1 g (D.rel l)) (hD : ∀ j, ∃ k, aeval D.y (D.p j k) ≠ 0) (eva_108 : ∃ a, D.coordinate_weight V a ≠ 0)
    (b : AbsoluteValue F ℝ → ι) (k : AbsoluteValue F ℝ → κ → μ)
    (hb : ∀ (w : AbsoluteValue F ℝ) a, w (D.y a) ≤ w (D.y (b w)))
    (hk : ∀ (w : AbsoluteValue F ℝ) j k', w (aeval D.y (D.p j k')) ≤ w (aeval D.y (D.p j (k w j)))) :
    (Function.support fun w : FinitePlace F => D.local_coordinate_height V b k w.1).Finite ∧
      ∃ (a' : InfinitePlace F → D.T) (b' : FinitePlace F → D.T),
        ∑ v : InfinitePlace F, v.mult * D.local_coordinate_height V b k v.1 + ∑ᶠ w : FinitePlace F, D.local_coordinate_height V b k w.1 ≤
          adelic_height (fun l => V l / D.x l) (fun l (_ : Unit) => D.x l) a' b' +
            ∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j),
              AffineRatioCover.log_residue_norm w := by
  classical
  obtain ⟨q, nn, hq, -⟩ := h_loc_6093 F
  have hpk := fun w : AbsoluteValue F ℝ => D.exists_independent_subfamily_span_eq hom V hV hrel eva_108 hD w (b w) (k w) (hb w) (hk w)
  choose lw hpos h_mem_2233 using hpk
  have hr0 : ∀ w : AbsoluteValue F ℝ, V (lw w) / D.x (lw w) ≠ 0 := fun w h => by
    have h1 := hpos w
    rw [h, map_zero] at h1
    exact lt_irrefl _ h1
  have bounded_field_representation_one : ∀ w : FinitePlace F, w (V (lw w.1) / D.x (lw w.1)) = 1 → w (D.x (lw w.1)) = 1 →
      D.local_coordinate_height V b k w.1 = 0 := fun w h1 h2 => by
    unfold local_coordinate_height
    rcases h_mem_2233 w.1 with ⟨h3, -⟩ | ⟨j, -, h3⟩
    · rw [h3]
      change Real.log (w (V (lw w.1) / D.x (lw w.1)) * w (D.x (lw w.1))) = 0
      rw [h1, h2, mul_one, Real.log_one]
    · rw [h3]
      change Real.log (w (V (lw w.1) / D.x (lw w.1))) = 0
      rw [h1, Real.log_one]
  have hS : (Function.support fun w : FinitePlace F => D.local_coordinate_height V b k w.1).Finite := by
    refine (finite_exceptional_places_of_finite_family (Sum.elim (fun l => V l / D.x l) D.x)).subset fun w hw => ?_
    by_contra hcon
    simp only [Set.mem_setOf_eq, not_exists, not_and, not_not] at hcon
    exact hw (bounded_field_representation_one w (hcon (.inl (lw w.1)) (hr0 w.1)) (hcon (.inr (lw w.1)) (D.frame_coordinate_ne_zero _)))
  refine ⟨hS, fun v => lw v.1, fun w => lw w.1, bound_of_disjoint_prime_supports (D.local_coordinate_height V b k)
    (fun w => ∑ᶠ (_ : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j), AffineRatioCover.log_residue_norm w)
    _ _ _ _ ?_ ?_ hS ?_ ?_⟩
  · intro v
    have hx0 : 0 < v.1 (D.x (lw v.1)) := v.1.pos (D.frame_coordinate_ne_zero _)
    change Real.log (weighted_family_absolute_value_bound v.1 D.y (D.v V) (b v.1) (fun j => D.p j (k v.1 j)) D.e) ≤
      Real.log (v.1 (V (lw v.1) / D.x (lw v.1)))
    rcases h_mem_2233 v.1 with ⟨h1, h2⟩ | ⟨j, -, h1⟩
    · rw [h1, Real.log_mul (hpos v.1).ne' hx0.ne']
      have h3 : Real.log (v.1 (D.x (lw v.1))) ≤ 0 := Real.log_nonpos hx0.le h2
      linarith
    · rw [h1]
  · intro w
    have hx0 : 0 < w.1 (D.x (lw w.1)) := w.1.pos (D.frame_coordinate_ne_zero _)
    have h_mem_1474 : 0 ≤ ∑ᶠ (_ : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j), AffineRatioCover.log_residue_norm w :=
      finsum_nonneg fun _ => Real.log_natCast_nonneg _
    change Real.log (weighted_family_absolute_value_bound w.1 D.y (D.v V) (b w.1) (fun j => D.p j (k w.1 j)) D.e) ≤ _
    rcases h_mem_2233 w.1 with ⟨h1, h2⟩ | ⟨j, hj, h1⟩
    · rw [h1, Real.log_mul (hpos w.1).ne' hx0.ne']
      split_ifs with h
      · obtain ⟨_, hne1⟩ := h
        have hlt : w.1 (D.x (lw w.1)) < 1 := lt_of_le_of_ne h2 hne1
        have hle := Real.log_le_log hx0 ((hq w).2.2.2 _ hlt)
        rw [Real.log_inv] at hle
        change Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) + Real.log (w.1 (D.x (lw w.1))) ≤
          Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) + _
        linarith
      · have h_loc_21736 : w.1 (D.x (lw w.1)) = 1 := by
          push_neg at h
          exact h ()
        rw [h_loc_21736, Real.log_one]
        change Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) + 0 ≤ Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) - 0 + _
        linarith
    · rw [h1]
      split_ifs with h
      · obtain ⟨_, hne1⟩ := h
        have hyb : 0 < w.1 (D.y (b w.1)) := (w.1.pos D.hb₀).trans_le (hb w.1 D.b₀)
        have hxl : D.x (lw w.1) = aeval D.y (D.p j (k w.1 j)) / D.y (b w.1) ^ D.e j := by
          unfold Data_1.x
          rw [hj]
          simp [Data_1.exists_exponential_counting_parameters, Data_1.den]
        have hP := abs_aeval_le_of_bounded_1 w (hp j (k w.1 j)) D.y (b w.1) (hb w.1)
        have h_lt_1150 : 0 < w.1 (D.y (b w.1)) ^ D.e j := pow_pos hyb _
        have h_le_3549 : w.1 (D.x (lw w.1)) ≤ 1 := by
          rw [hxl, map_div₀, map_pow, div_le_one h_lt_1150]
          exact hP
        have hlt : w.1 (aeval D.y (D.p j (k w.1 j))) < w.1 (D.y (b w.1)) ^ D.e j := by
          have h3 := lt_of_le_of_ne h_le_3549 hne1
          rwa [hxl, map_div₀, map_pow, div_lt_one h_lt_1150] at h3
        have h_loc_14297 : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j :=
          ⟨j, fun k' => ⟨b w.1, lt_of_le_of_lt (hk w.1 j k') hlt⟩⟩
        rw [finsum_eq_if, if_pos h_loc_14297]
        unfold AffineRatioCover.log_residue_norm
        change Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) ≤
          Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
        linarith
      · change Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) ≤ Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) - 0 + _
        linarith
  · refine (finite_exceptional_places_of_finite_family (Sum.elim (fun l => V l / D.x l) D.x)).subset fun w hw => ?_
    by_contra hcon
    simp only [Set.mem_setOf_eq, not_exists, not_and, not_not] at hcon
    apply hw
    have h1 : w (V (lw w.1) / D.x (lw w.1)) = 1 := hcon (.inl (lw w.1)) (hr0 w.1)
    have h2 : w (D.x (lw w.1)) = 1 := hcon (.inr (lw w.1)) (D.frame_coordinate_ne_zero _)
    simp [h1, h2]
  · obtain ⟨k₀, hk₀⟩ : ∃ k₀ : κ → μ, ∀ j, aeval D.y (D.p j (k₀ j)) ≠ 0 := ⟨fun j => (hD j).choose,
      fun j => (hD j).choose_spec⟩
    refine (finite_exceptional_places_of_finite_family (Sum.elim (fun c : κ × ι => aeval D.y (D.p c.1 (k₀ c.1)) / D.y c.2 ^ D.e c.1)
      fun j => aeval D.y (D.p j (k₀ j)))).subset fun w hw => ?_
    have hm : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j := by
      by_contra hc
      apply hw
      change (∑ᶠ (_ : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j), AffineRatioCover.log_residue_norm w) = 0
      rw [finsum_eq_if, if_neg hc]
    obtain ⟨j, hj⟩ := hm
    obtain ⟨a, ha⟩ := hj (k₀ j)
    by_cases hya : D.y a = 0
    · refine ⟨.inr j, hk₀ j, ne_of_lt (lt_of_lt_of_le ha ?_)⟩
      rw [hya, map_zero]
      exact pow_le_one₀ le_rfl zero_le_one
    · refine ⟨.inl (j, a), div_ne_zero (hk₀ j) (pow_ne_zero _ hya), ne_of_lt ?_⟩
      change w (aeval D.y (D.p j (k₀ j)) / D.y a ^ D.e j) < 1
      have hlo_148 : 0 < w (D.y a) ^ D.e j := pow_pos (w.1.pos hya) _
      rw [map_div₀, map_pow, div_lt_one hlo_148]
      exact ha

end Data_1

end w_arith.ExtensionMatrices.PolynomialHeight
