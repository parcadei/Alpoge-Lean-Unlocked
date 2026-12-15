module
public import P.PoleBoundData_M68380
public import P.Jump_M35996
public import P.ExpNatLeThreePow_M96123

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights

open NumberField Height Module w_arith.V.EffectiveForm_1

namespace has_continuous_derivative

theorem log_height_coordinate_le {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (y : Fin (n + 1) → F) (hy : y 0 = 1) (i : Fin (n + 1)) : logHeight₁ (y i) ≤ logHeight y := by
  rw [logHeight₁_eq_logHeight]
  have h : (![y i, 1] : Fin 2 → F) = y ∘ ![i, 0] := by
    ext j
    fin_cases j <;> simp [hy]
  rw [h]
  exact logHeight_comp_le _ _

theorem degree_power_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {g d b M : ℕ} (hd : d ≤ g) (hb : b ≤ g)
    (hM : M ≤ g) :
    (3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d) ^ (M + 1) ≤ G^[99] g := by
  obtain ⟨-, -, -, hmono, nonvanishing_on_closed_ball_of_frequently, h_loc_102, -⟩ := polynomial_presentation_property G hG
  have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun h hij =>
    h.trans (hmono _ _ g g hij le_rfl)
  have base : ∀ {x}, x ≤ g → x ≤ G^[3] g := fun h => up (i := 0) h (by norm_num)
  have const : ∀ {x}, x ≤ 10 ^ 9 → x ≤ G^[3] g := fun h => h.trans (h_loc_102 g)
  have h_le_2024 : 3 ^ b ≤ G^[4] g := (nonvanishing_on_closed_ball_of_frequently 3 g 3 b (const (by norm_num)) (base hb)).2.2.1
  have h_loc_17252 : 2 ^ d ≤ G^[4] g := (nonvanishing_on_closed_ball_of_frequently 3 g d d (base hd) (base hd)).2.2.2.1
  have noe_100 : b * d ≤ G^[4] g := (nonvanishing_on_closed_ball_of_frequently 3 g b d (base hb) (base hd)).2.1
  have h_le_2098 : 9 ^ (b * d) ≤ G^[5] g :=
    (nonvanishing_on_closed_ball_of_frequently 4 g 9 (b * d) (up (const (by norm_num)) (by norm_num)) noe_100).2.2.1
  have height_bound_prod : 2 ^ d * 9 ^ (b * d) ≤ G^[6] g := (nonvanishing_on_closed_ball_of_frequently 5 g _ _ (up h_loc_17252 (by norm_num)) h_le_2098).2.1
  have htwo : 2 * (2 ^ d * 9 ^ (b * d)) ≤ G^[7] g :=
    (nonvanishing_on_closed_ball_of_frequently 6 g 2 _ (up (const (by norm_num)) (by norm_num)) height_bound_prod).2.1
  have bounded_field_representation_one : 2 * (2 ^ d * 9 ^ (b * d)) + 1 ≤ G^[8] g :=
    (nonvanishing_on_closed_ball_of_frequently 7 g _ 1 htwo (up (const (by norm_num)) (by norm_num))).1
  have exists_normalized_moment_derivative : d + 1 ≤ G^[8] g := up (nonvanishing_on_closed_ball_of_frequently 3 g d 1 (base hd) (const (by norm_num))).1 (by norm_num)
  have ten_101 : (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) ≤ G^[9] g := (nonvanishing_on_closed_ball_of_frequently 8 g _ _ bounded_field_representation_one exists_normalized_moment_derivative).2.2.1
  have hmul : 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) ≤ G^[10] g :=
    (nonvanishing_on_closed_ball_of_frequently 9 g _ _ (up h_le_2024 (by norm_num)) ten_101).2.1
  have hN : 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d ≤ G^[11] g :=
    (nonvanishing_on_closed_ball_of_frequently 10 g _ _ hmul (up (base hd) (by norm_num))).2.1
  have hM1 : M + 1 ≤ G^[11] g := up (nonvanishing_on_closed_ball_of_frequently 3 g M 1 (base hM) (const (by norm_num))).1 (by norm_num)
  exact up (nonvanishing_on_closed_ball_of_frequently 11 g _ _ hN hM1).2.2.1 (by norm_num)

end has_continuous_derivative

open has_continuous_derivative in
theorem continuous_derivative_1 : has_continuous_derivative := by
  intro G G' hGG' g M F _ _ h_loc_14898
  classical
  obtain ⟨T, hT, hcard⟩ := number_field_degree_factor_bound F g
  have hsub : {y : Fin (M + 1) → F | y 0 = 1 ∧ logHeight y ≤ g} ⊆
      ↑(Fintype.piFinset fun _ : Fin (M + 1) => T) :=
    fun y hy => Finset.mem_coe.2 <| Fintype.mem_piFinset.2 fun i =>
      hT ((log_height_coordinate_le y hy.1 i).trans hy.2)
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hle := (Nat.pow_le_pow_left hcard (M + 1)).trans
    ((degree_power_le_iterate hGG'.1 (by omega) le_rfl (by omega)).trans (hGG'.2 g))
  exact_mod_cast hle

end w_arith.NumberFieldProjectiveHeights
