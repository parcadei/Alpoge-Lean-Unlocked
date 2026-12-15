module
public import P.SquareCornerBounds_M12944

namespace w_arith.V.number_field_polynomial_2

variable {Ω : Type} [Field Ω] {O : ValuationSubring Ω}

private theorem valuation_mul_lt_one_of_lt_of_le {y z : Ω} (hy : O.valuation y < 1) (hz : O.valuation z ≤ 1) :
    O.valuation (y * z) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' hz).trans_lt hy

private theorem valuation_sub_lt_one_of_solutions {y z : Ω} (hy : O.valuation y < 1) (hz : O.valuation z < 1) :
    O.valuation (y - z) < 1 := by
  rw [sub_eq_add_neg]
  exact O.valuation.map_add_lt hy (by rwa [Valuation.map_neg])

private theorem specialization_bound_of_alg_size {y : Ω} (hy : y ≠ 0) : O.valuation y ≠ 0 :=
  fun h => hy ((Valuation.zero_iff _).1 h)

private theorem valuation_inv_mul_lt_one {t c : Ω} (ht : O.valuation t ≤ 1) (hc : 1 < O.valuation c) :
    O.valuation (c⁻¹ * t) < 1 := by
  have hc0 : O.valuation c ≠ 0 := ne_of_gt (zero_lt_one.trans hc)
  rw [map_mul, map_inv₀]
  by_contra h
  have h2 := mul_le_mul_right (not_lt.1 h) (O.valuation c)
  rw [mul_one, mul_inv_cancel_left₀ hc0] at h2
  exact absurd (h2.trans ht) (not_le.2 hc)

variable [CharZero Ω]

private theorem valuation_log_derivative_le_one {N : ℕ} {𝒲 : ValuationUnitChart O N} {D : Derivation ℚ Ω Ω} {y : Ω}
    (h : 𝒲.SquareCornerBounds D y) : O.valuation (D y / y) ≤ 1 := by
  rcases h with rfl | ⟨hy, hd⟩
  · simp
  · have hc : O.valuation (𝒲.ch y) ≤ 1 := (O.valuation_le_one_iff _).2 (𝒲.integral y hy)
    calc O.valuation (D y / y) = O.valuation ((D y / y - 𝒲.ch y) + 𝒲.ch y) := by
          rw [sub_add_cancel]
      _ ≤ max _ _ := O.valuation.map_add _ _
      _ ≤ 1 := max_le hd.le hc

private theorem cubic_ne_zero_on_polydisc {N : ℕ} (𝒲 : ValuationUnitChart O N) (D : Derivation ℚ Ω Ω) : 𝒲.SquareCornerBounds D 1 := by
  have h := 𝒲.unit 1 (map_one _)
  refine Or.inr ⟨h.1, ?_⟩
  rw [Derivation.map_one_eq_zero, zero_div, zero_sub, Valuation.map_neg]
  exact h.2

private theorem mem_of_square_corner_perturbation {N : ℕ} {𝒲 : ValuationUnitChart O N} {D : Derivation ℚ Ω Ω} {ρ σ η : Ω}
    (hρ : ρ ≠ 0) (hσ : O.valuation σ = 1) (hη : O.valuation η < 1)
    (hq : 𝒲.SquareCornerBounds D (ρ * (σ + η))) : ρ ∈ 𝒲.H := by
  have hu : O.valuation (σ + η) = 1 := by
    rw [O.valuation.map_add_eq_of_lt_left (by rwa [hσ]), hσ]
  have hu0 : σ + η ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact zero_ne_one hu
  have huH := (𝒲.unit _ hu).1
  rcases hq with hq | ⟨h_mem_18, -⟩
  · exact absurd hq (mul_ne_zero hρ hu0)
  · have := (𝒲.mul _ h_mem_18 _ (𝒲.inv _ huH)).1
    rwa [mul_inv_cancel_right₀ hu0] at this

private theorem valuation_bound_of_small_error (hL : square_corner_absolute_valuation_condition) {N : ℕ} {𝒲 : ValuationUnitChart O N}
    {D : Derivation ℚ Ω Ω} {ρ σ η : Ω} (hρ : ρ ≠ 0) (h_mem_1183 : ρ ∈ 𝒲.H)
    (h_loc_6198 : O.valuation (D ρ / ρ) ≤ 1) (hσ : O.valuation σ ≤ 1) (hη : O.valuation η < 1)
    (h_le_6605 : O.valuation (D η) < 1) (hq : 𝒲.SquareCornerBounds D (ρ * (σ + η))) :
    O.valuation (D σ + σ * (D ρ / ρ - 𝒲.ch ρ)) < 1 := by
  have hd : O.valuation (D ρ / ρ - 𝒲.ch ρ) ≤ 1 := by
    have hc : O.valuation (𝒲.ch ρ) ≤ 1 := (O.valuation_le_one_iff _).2 (𝒲.integral ρ h_mem_1183)
    exact (O.valuation.map_sub _ _).trans (max_le h_loc_6198 hc)
  have hu : O.valuation (σ + η) ≤ 1 := (O.valuation.map_add _ _).trans (max_le hσ hη.le)
  have key : D σ + σ * (D ρ / ρ - 𝒲.ch ρ) =
      (D (σ + η) + (σ + η) * (D ρ / ρ - 𝒲.ch ρ)) - D η - η * (D ρ / ρ - 𝒲.ch ρ) := by
    rw [map_add]
    ring
  rw [key]
  refine valuation_sub_lt_one_of_solutions (valuation_sub_lt_one_of_solutions ?_ h_le_6605) (valuation_mul_lt_one_of_lt_of_le hη hd)
  generalize σ + η = u at hu hq
  rcases hq with hq | ⟨h_mem_18, h_loc_3709⟩
  · have hu0 : u = 0 := (mul_eq_zero.1 hq).resolve_left hρ
    rw [hu0, map_zero, zero_mul, add_zero, map_zero]
    exact zero_lt_one
  · have hu0 : u ≠ 0 := right_ne_zero_of_mul fun h => 𝒲.ne_zero (h ▸ h_mem_18)
    have huH : u ∈ 𝒲.H := by
      have := (𝒲.mul _ h_mem_18 _ (𝒲.inv _ h_mem_1183)).1
      rwa [mul_comm ρ u, mul_inv_cancel_right₀ hρ] at this
    have hch := (𝒲.mul u huH ρ h_mem_1183).2
    have h3 := (hL Ω O N 𝒲 D).2.2.1 u huH ((O.valuation_le_one_iff _).1 hu)
    have exh_100 : D (ρ * u) / (ρ * u) = D u / u + D ρ / ρ := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
    have grading_compatibility_of_conjugation : D u + u * (D ρ / ρ - 𝒲.ch ρ) = (D u - u * (D u / u - 𝒲.ch u)) +
        u * ((D (ρ * u) / (ρ * u) - 𝒲.ch (ρ * u)) + (𝒲.ch (u * ρ) - 𝒲.ch u - 𝒲.ch ρ)) := by
      rw [exh_100, mul_comm ρ u]
      field_simp
      ring
    rw [grading_compatibility_of_conjugation]
    refine O.valuation.map_add_lt h3 ?_
    rw [mul_comm]
    exact valuation_mul_lt_one_of_lt_of_le (O.valuation.map_add_lt h_loc_3709 hch) hu

private theorem scaled_coordinate_corner_bound (hL : square_corner_absolute_valuation_condition) (hE : small_valuation_derivation_condition) {N n m : ℕ}
    (𝒲 : ValuationUnitChart O N) (D : Derivation ℚ Ω Ω) {a ρ : Ω} {x : Fin n → Ω} {U : Finset (Fin n)}
    {l : Fin n} (ha : a ≠ 0) (hρ : ρ ≠ 0) (hna : 𝒲.SquareCornerBounds D a) (hw : 𝒲.SquareCornerBounds D (scaled_coordinate a x m l))
    (hU : ∀ k, k ∈ U ↔ O.valuation (x l - x k) ≤ O.valuation ρ) (hcard : U.card = m + 1)
    (h_le_8549 : ∀ k ∉ U, 𝒲.SquareCornerBounds D (x l - x k)) (h_loc_6198 : D ρ / ρ ∈ O)
    (hD : ∀ k, D (x l - x k) / (x l - x k) ∈ O) :
    ∃ η, O.valuation η < 1 ∧ O.valuation (D η) < 1 ∧
      𝒲.SquareCornerBounds D (ρ * (∑ k ∈ U, (x l - x k) / ρ + η)) := by
  obtain ⟨h1, h2⟩ := hE Ω O n m a ρ x U l ha hρ hU hcard
  refine ⟨_, h1, h2 D h_loc_6198 hD, ?_⟩
  have h_ne_zero_732 : ∀ k ∈ Uᶜ, x l - x k ≠ 0 := by
    intro k hk h
    have := (hU k).not.1 (Finset.mem_compl.1 hk)
    rw [h, map_zero] at this
    exact this zero_le
  have height_bound_prod : ∏ k ∈ Uᶜ, (x l - x k) ≠ 0 := Finset.prod_ne_zero_iff.2 h_ne_zero_732
  have hmul : ∀ y y', 𝒲.SquareCornerBounds D y → 𝒲.SquareCornerBounds D y' → 𝒲.SquareCornerBounds D (y * y') :=
    fun y y' hy hy' => ((hL Ω O N 𝒲 D).1 y y' hy hy').1
  have hP : 𝒲.SquareCornerBounds D (a * ∏ k ∈ Uᶜ, (x l - x k)) :=
    hmul _ _ hna (Finset.prod_induction _ _ hmul (cubic_ne_zero_on_polydisc 𝒲 D)
      fun k hk => h_le_8549 k (Finset.mem_compl.1 hk))
  have hq : 𝒲.SquareCornerBounds D (scaled_coordinate a x m l * (a * ∏ k ∈ Uᶜ, (x l - x k))⁻¹) :=
    hmul _ _ hw ((hL Ω O N 𝒲 D).1 _ _ hP hP).2.1
  convert hq using 1
  rw [add_sub_cancel]
  field_simp

private theorem corner_bounds_of_scaled_coordinates (hL : square_corner_absolute_valuation_condition) (hE : small_valuation_derivation_condition) {N n : ℕ}
    (𝒲 : ValuationUnitChart O N) (D : Derivation ℚ Ω Ω) {a : Ω} {x : Fin n → Ω} (hn : n ≤ N) (ha : a ≠ 0)
    (hna : 𝒲.SquareCornerBounds D a) (hw : ∀ (m i : Fin n), 𝒲.SquareCornerBounds D (scaled_coordinate a x m i))
    (hD : ∀ i k, D (x i - x k) / (x i - x k) ∈ O) : ∀ i k, 𝒲.SquareCornerBounds D (x i - x k) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, k₀, h₀⟩ := hcon
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => ¬ 𝒲.SquareCornerBounds D (x p.1 - x p.2)
  have h_loc_22759 : S.Nonempty := ⟨(i₀, k₀), by simpa [S] using h₀⟩
  obtain ⟨⟨i, k⟩, hp, hmax⟩ := S.exists_max_image (fun p => O.valuation (x p.1 - x p.2)) h_loc_22759
  have hnot : ¬ 𝒲.SquareCornerBounds D (x i - x k) := by simpa [S] using hp
  have h_loc_15676 : ∀ l k', O.valuation (x i - x k) < O.valuation (x l - x k') →
      𝒲.SquareCornerBounds D (x l - x k') := by
    intro l k' hlt
    by_contra h
    exact absurd (hmax (l, k') (by simpa [S] using h)) (not_le.2 hlt)
  have hρ : x i - x k ≠ 0 := fun h => hnot (Or.inl h)
  let U := (Finset.univ : Finset (Fin n)).filter
    fun l => O.valuation (x i - x l) ≤ O.valuation (x i - x k)
  have h_loc_24473 : ∀ l, l ∈ U ↔ O.valuation (x i - x l) ≤ O.valuation (x i - x k) := by
    intro l
    simp [U]
  have h_loc_10156 : ∀ l, l ∈ U ↔ O.valuation (x k - x l) ≤ O.valuation (x i - x k) := by
    intro l
    rw [h_loc_24473]
    constructor
    · intro h
      have e : x k - x l = (x i - x l) + -(x i - x k) := by ring
      rw [e]
      exact (O.valuation.map_add _ _).trans (max_le h (by rw [Valuation.map_neg]))
    · intro h
      have e : x i - x l = (x k - x l) + (x i - x k) := by ring
      rw [e]
      exact (O.valuation.map_add _ _).trans (max_le h le_rfl)
  have hik : i ≠ k := fun h => hρ (by rw [h, sub_self])
  have hiU : i ∈ U := (h_loc_24473 i).2 (by rw [sub_self, map_zero]; exact zero_le)
  have h_mem_1392 : k ∈ U := (h_loc_24473 k).2 le_rfl
  have h_le_1152 : 2 ≤ U.card := by
    have := Finset.card_le_card (Finset.insert_subset hiU (Finset.singleton_subset_iff.2 h_mem_1392))
    rwa [Finset.card_pair hik] at this
  have h_le_1754 : U.card ≤ n := (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
  obtain ⟨m, hm⟩ : ∃ m, U.card = m + 1 := ⟨U.card - 1, by omega⟩
  have hmn : m < n := by omega
  have h_le_8549 : ∀ l, (∀ k', k' ∈ U ↔ O.valuation (x l - x k') ≤ O.valuation (x i - x k)) →
      ∀ k' ∉ U, 𝒲.SquareCornerBounds D (x l - x k') :=
    fun l hl k' hk' => h_loc_15676 l k' (not_le.1 fun h => hk' ((hl k').2 h))
  have h_iff_5 : ∀ l, (∀ k', k' ∈ U ↔ O.valuation (x l - x k') ≤ O.valuation (x i - x k)) →
      O.valuation (∑ k' ∈ U, (x l - x k') / (x i - x k)) ≤ 1 := by
    intro l hl
    refine O.valuation.map_sum_le fun k' hk' => ?_
    rw [div_eq_inv_mul, map_mul, map_inv₀]
    calc (O.valuation (x i - x k))⁻¹ * O.valuation (x l - x k')
        ≤ (O.valuation (x i - x k))⁻¹ * O.valuation (x i - x k) :=
          mul_le_mul_right ((hl k').1 hk') _
      _ = 1 := inv_mul_cancel₀ (specialization_bound_of_alg_size hρ)
  obtain ⟨h_arg_9276, h_mem_2276, h_arg_2441, h_mem_1918⟩ := scaled_coordinate_corner_bound hL hE 𝒲 D ha hρ hna (hw ⟨m, hmn⟩ i) h_loc_24473 hm
    (h_le_8549 i h_loc_24473) (hD i k) (hD i)
  obtain ⟨h_le_3278, h_le_5424, h_arg_14795, h_ne_zero_1187⟩ := scaled_coordinate_corner_bound hL hE 𝒲 D ha hρ hna (hw ⟨m, hmn⟩ k) h_loc_10156 hm
    (h_le_8549 k h_loc_10156) (hD i k) (hD k)
  have hdiff : ∑ l ∈ U, (x i - x l) / (x i - x k) - ∑ l ∈ U, (x k - x l) / (x i - x k) =
      (U.card : Ω) := by
    rw [← Finset.sum_sub_distrib, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← sub_div, sub_sub_sub_cancel_right, div_self hρ]
  have h_le_1258 : O.valuation (U.card : Ω) = 1 := 𝒲.nat _ (by omega) (h_le_1754.trans hn)
  have h_mem_1183 : x i - x k ∈ 𝒲.H := by
    rcases (h_iff_5 i h_loc_24473).lt_or_eq with hi | hi
    · rcases (h_iff_5 k h_loc_10156).lt_or_eq with hk | hk
      · have := valuation_sub_lt_one_of_solutions hi hk
        rw [hdiff, h_le_1258] at this
        exact absurd this (lt_irrefl 1)
      · exact mem_of_square_corner_perturbation hρ hk h_le_5424 h_ne_zero_1187
    · exact mem_of_square_corner_perturbation hρ hi h_mem_2276 h_mem_1918
  have h_loc_6198 := (O.valuation_le_one_iff _).2 (hD i k)
  have hsub := valuation_sub_lt_one_of_solutions (valuation_bound_of_small_error hL hρ h_mem_1183 h_loc_6198 (h_iff_5 i h_loc_24473) h_mem_2276 h_arg_2441 h_mem_1918)
    (valuation_bound_of_small_error hL hρ h_mem_1183 h_loc_6198 (h_iff_5 k h_loc_10156) h_le_5424 h_arg_14795 h_ne_zero_1187)
  have e : ∀ s t d : Ω, D s + s * d - (D t + t * d) = D (s - t) + (s - t) * d := by
    intro s t d
    rw [map_sub]
    ring
  rw [e, hdiff, Derivation.map_natCast, zero_add, map_mul, h_le_1258, one_mul] at hsub
  exact hnot (Or.inr ⟨h_mem_1183, hsub⟩)

public theorem absolute_value_of_finite_valuations : resultant_absolute_value_bound := by
  classical
  intro hL hE Ω _ _ O N n 𝒲 D a x hn ha hna hw
  have hD : ∀ i k, D (x i - x k) / (x i - x k) ∈ O := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i₀, k₀, h₀⟩ := hcon
    let T := (Finset.univ : Finset (Fin n × Fin n)).image
      fun p => D (x p.1 - x p.2) / (x p.1 - x p.2)
    have hT₀ : D (x i₀ - x k₀) / (x i₀ - x k₀) ∈ T :=
      Finset.mem_image_of_mem _ (Finset.mem_univ (i₀, k₀))
    obtain ⟨c, h_loc_6340, h_loc_15871⟩ := T.exists_max_image O.valuation ⟨_, hT₀⟩
    obtain ⟨⟨i, k⟩, -, h_loc_24255⟩ := Finset.mem_image.1 h_loc_6340
    have hc1 : 1 < O.valuation c :=
      (not_le.1 fun h => h₀ ((O.valuation_le_one_iff _).1 h)).trans_le (h_loc_15871 _ hT₀)
    have hc0 : c ≠ 0 := fun h => by rw [h, map_zero] at hc1; exact not_lt.2 zero_le hc1
    let h_loc_22344 : ValuationUnitChart O N :=
      { H := {y | y ≠ 0}
        ch := fun _ => 0
        ne_zero := fun h => h rfl
        unit := fun y hy => ⟨fun h => by rw [h, map_zero] at hy; exact zero_ne_one hy, by simp⟩
        mul := fun y hy y' hy' => ⟨mul_ne_zero hy hy', by simp⟩
        inv := fun y hy => inv_ne_zero hy
        root := fun y j hj _ h hy => h (by rw [hy, zero_pow hj.ne'])
        integral := fun _ _ => O.zero_mem
        nat := 𝒲.nat }
    have h_loc_4699 : ∀ y, 𝒲.SquareCornerBounds D y → h_loc_22344.SquareCornerBounds (c⁻¹ • D) y := by
      intro y hy
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · refine Or.inr ⟨hy0, ?_⟩
        change O.valuation ((c⁻¹ • D) y / y - 0) < 1
        rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc, sub_zero]
        exact valuation_inv_mul_lt_one (valuation_log_derivative_le_one hy) hc1
    have hD' : ∀ i' k', (c⁻¹ • D) (x i' - x k') / (x i' - x k') ∈ O := by
      intro i' k'
      rw [← O.valuation_le_one_iff, Derivation.smul_apply, smul_eq_mul, mul_div_assoc, map_mul,
        map_inv₀]
      calc (O.valuation c)⁻¹ * O.valuation (D (x i' - x k') / (x i' - x k'))
          ≤ (O.valuation c)⁻¹ * O.valuation c :=
            mul_le_mul_right (h_loc_15871 _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i', k')))) _
        _ = 1 := inv_mul_cancel₀ (specialization_bound_of_alg_size hc0)
    rcases corner_bounds_of_scaled_coordinates hL hE h_loc_22344 (c⁻¹ • D) hn ha (h_loc_4699 a hna)
      (fun m i => h_loc_4699 _ (hw m i)) hD' i k with h | ⟨-, h⟩
    · rw [h, map_zero, zero_div] at h_loc_24255
      exact hc0 h_loc_24255.symm
    · change O.valuation ((c⁻¹ • D) (x i - x k) / (x i - x k) - 0) < 1 at h
      rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc, sub_zero, h_loc_24255,
        inv_mul_cancel₀ hc0, map_one] at h
      exact lt_irrefl _ h
  exact corner_bounds_of_scaled_coordinates hL hE 𝒲 D hn ha hna hw hD

end w_arith.V.number_field_polynomial_2
