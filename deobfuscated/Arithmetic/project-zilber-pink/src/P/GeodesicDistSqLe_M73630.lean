module

public import P.LocalValuationTransfer_M87689
public import P.DistGeodesic_M63361
import P.SquareCornerBounds_M52546

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace finite_index_family_2


theorem geodesic_dist_sq_le {P : Type} (G : GeodesicTensorFunctional P) (z c p : P) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hp : G.d z p ≤ t) :
    G.d (G.exists_iterate_stable_prime_subset z c t) p ^ 2 ≤
      t ^ 2 * (G.d z c - 1) ^ 2 + 2 * t * G.d z c * (t - (G.d z c - G.d p c)) := by
  obtain ⟨h1, h2⟩ := G.dist_interpolate_2 z c t ⟨ht.1.le, ht.2⟩
  have h := G.common_zero_iff_of_span_eq ⟨ht.1.le, ht.2⟩ h1 h2 p
  rw [G.dist_comm_1 c p] at h
  have h3 := G.dist_triangle_1 z p c
  have h4 := G.dist_triangle_1 p z c
  rw [G.dist_comm_1 p z] at h4
  have h5 := G.degree_nonneg_of_frame z p
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hp)) (add_nonneg ht.1.le h5),
    mul_nonneg (mul_nonneg ht.1.le (by linarith : 0 ≤ t - (G.d z c - G.d p c)))
      (by linarith : 0 ≤ t + (G.d z c - G.d p c))]

private theorem geodesic_dist_le_of_near_unit {P : Type} (G : GeodesicTensorFunctional P) (z c p : P) {t η ρ : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hp : G.d z p ≤ t) (hη : 0 < η) (hρ : |G.d z c - 1| ≤ ρ)
    (h_le_2977 : ρ ≤ 2) :
    G.d (G.exists_iterate_stable_prime_subset z c t) p ≤ t * (ρ + η / 2) + 3 / η * (t - (G.d z c - G.d p c)) := by
  have hs := geodesic_dist_sq_le G z c p ht hp
  have exc_101 : 0 < t := ht.1
  have hδ : 0 ≤ t - (G.d z c - G.d p c) := by linarith [G.dist_triangle_1 z p c]
  have h_lt_505 : 0 ≤ ρ := (abs_nonneg _).trans hρ
  have hD : G.d z c ≤ 3 := by linarith [(abs_le.1 hρ).2]
  have hsq : (G.d z c - 1) ^ 2 ≤ ρ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hρ 2
  set δ := t - (G.d z c - G.d p c)
  set u := 3 / η * δ with hu
  have hu0 : 0 ≤ u := by positivity
  have h_loc_2330 : u * η = 3 * δ := by rw [hu]; field_simp
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg t),
    mul_nonneg (mul_nonneg ht.1.le hδ) (sub_nonneg.2 hD),
    mul_nonneg (mul_nonneg ht.1.le h_lt_505) (by positivity : 0 ≤ t * η / 2 + u),
    sq_nonneg (t * η / 2 - u)]

private theorem square_corner_sum_le {P : Type} (G : GeodesicTensorFunctional P) {m h : ℕ} {ι : FiniteSetWithZeroAndFinset m → P} {Φ : double_block_equiv → P}
    {κ η : ℝ} (hm : 2 ≤ m) (hh : 0 < h) (hκ : κ ≤ 1) (hη : 0 < η) (hΦ : FiniteEnumeration_6.bounded_embedding_set G.toMonotoneTensorFunctional Φ)
    (hι : FiniteEnumeration_6.SquareCornerBounds G.toMonotoneTensorFunctional ι Φ κ) :
    ∑ s : EquivariantResidueModel (2 * m * h), ∑ l, G.d (G.exists_iterate_stable_prime_subset (Φ (residue_block_equiv_1 s)) (ι (target (one_le_valuation_of_integral_ratios s) l))
        (1 / (2 * m * h : ℕ))) (Φ (block_equiv_of_measure (marked_residue_condition s l))) ≤
      (4 * (κ + 2 / m + η / 2) + 3 / η * (8 * m * (1 / m ^ 2 + 2 * κ))) * (2 * m * h : ℕ) := by
  have hg : (1 : ℝ) ≤ (2 * m * h : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos (by omega) hh)
  have hm' : (2 : ℝ) / m ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) (by positivity)
  have ht : (1 / (2 * m * h : ℕ) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨one_div_pos.2 (by linarith), div_le_one_of_le₀ hg (by positivity)⟩
  refine (sum_le_sum fun s _ => sum_le_sum fun l _ => geodesic_dist_le_of_near_unit G _ _ _ ht
    (hΦ.residue_block_dist_le s l) hη (hι.target_pairing_error_le s l) (by linarith)).trans ?_
  have hS := mul_le_mul_of_nonneg_left (hΦ.coarsening_contribution_le (h := h) hι hm) (by positivity : 0 ≤ 3 / η)
  simp only [FiniteEnumeration_6.etale_solution_of_coarsening] at hS
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_pow] at hS ⊢
  generalize ((2 * m * h : ℕ) : ℝ) = g at *
  norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  have key : 1 / g * (4 * (g ^ 2 * κ) + 4 * (g ^ 2 * (2 / m)) + 4 * (g ^ 2 * (η / 2))) =
      4 * (κ + 2 / m + η / 2) * g := by field_simp
  linarith

theorem eventually_exists_metric_map {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ κ > 0, ∀ h : ℕ, 0 < h →
    ∀ {P : Type} (G : GeodesicTensorFunctional P) (ι : FiniteSetWithZeroAndFinset m → P) (Φ : double_block_equiv → P),
      (∀ a a' : double_block_equiv, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) →
        G.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|) →
      (∀ a : double_block_equiv, (∀ i, |a i| ≤ 2) → ∀ p, |G.d (Φ a) (ι p) - dist a (ball_block_equiv p)| ≤ κ) →
      ∑ s : EquivariantResidueModel (2 * m * h), ∑ l, G.d (G.exists_iterate_stable_prime_subset (Φ (residue_block_equiv_1 s)) (ι (target (one_le_valuation_of_integral_ratios s) l))
          (1 / (2 * m * h : ℕ))) (Φ (block_equiv_of_measure (marked_residue_condition s l))) ≤ ε * (2 * m * h : ℕ) ∧
        ∀ e : Moc_101 (2 * m * h), G.d (Φ (block_equiv_of_measure (measure_condition_of_local_transfer e))) (ι (split_weight_coordinates (rescale_ultrascale e))) ≤ ε := by
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (12 + 288 / ε)).eventually
    (gt_mem_nhds (half_pos hε)), eventually_ge_atTop 2] with m hc hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 1 / (m : ℝ) ^ 2 ≤ 1 / m := one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have hc' : (12 + 288 / ε) / m = 12 * (1 / m) + 288 / ε * (1 / m) := by ring
  have h0 : 0 ≤ 288 / ε * (1 / (m : ℝ)) := by positivity
  have h2 : (2 : ℝ) / m = 2 * (1 / m) := by ring
  refine ⟨1 / m ^ 2, by positivity, fun h hh P G ι Φ hΦ hι => ⟨?_, fun e => ?_⟩⟩
  · refine (square_corner_sum_le G hm hh (hx.trans (by rw [div_le_one] <;> linarith))
      (by positivity : 0 < ε / 4) hΦ hι).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have : 3 / (ε / 4) * (8 * m * (1 / m ^ 2 + 2 * (1 / m ^ 2))) = 288 / ε * (1 / m) := by
      field_simp; ring
    rw [this]; linarith
  · exact (FiniteEnumeration_6.SquareCornerBounds.transfer_pairing_error_le (F := G.toMonotoneTensorFunctional) hι e).trans (by linarith)

end finite_index_family_2

end Ari_102
