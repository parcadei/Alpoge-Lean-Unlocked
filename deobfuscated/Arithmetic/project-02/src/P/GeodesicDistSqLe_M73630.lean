module

public import P.LocalValuationTransfer_M87689
public import P.DistGeodesic_M63361
import P.SquareCornerBounds_M52546

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace finite_index_family_2

theorem geodesic_dist_sq_le {P : Type} (G : GeodesicTensorFunctional P) (z c p : P) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hp : G.d z p ≤ t) :
    G.d (G.exists_iterate_stable_prime_subset z c t) p ^ 2 ≤ t ^ 2 * (G.d z c - 1) ^ 2 + 2 * t * G.d z c * (t - (G.d z c - G.d p c)) := by
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
  have uniform_point_valuation_bound := G.common_zero_iff_of_span_eq ht' (G.dist_interpolate_2 z c t ht').1 (G.dist_interpolate_2 z c t ht').2 p
  have hD : |G.d z c - G.d p c| ≤ t := by
    have h₁ := G.dist_triangle_1 z p c
    have h₂ := G.dist_triangle_1 p z c
    rw [G.dist_comm_1 p z] at h₂
    rw [abs_le]
    constructor <;> linarith
  have h₁ : G.d z p ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (G.degree_nonneg_of_frame z p) hp 2
  have h₂ : (G.d z c - G.d p c) ^ 2 ≤ t ^ 2 := sq_le_sq' (abs_le.1 hD).1 (abs_le.1 hD).2
  rw [G.dist_comm_1 c p] at uniform_point_valuation_bound
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left h₂ ht.1.le]

private theorem geodesic_dist_le_of_near_unit {P : Type} (G : GeodesicTensorFunctional P) (z c p : P) {t η ρ : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hp : G.d z p ≤ t) (hη : 0 < η) (hρ : |G.d z c - 1| ≤ ρ) (h_le_2977 : ρ ≤ 2) :
    G.d (G.exists_iterate_stable_prime_subset z c t) p ≤ t * (ρ + η / 2) + 3 / η * (t - (G.d z c - G.d p c)) := by
  have exists_square_parameter_configuration := geodesic_dist_sq_le G z c p ht hp
  have hδ : 0 ≤ t - (G.d z c - G.d p c) := by linarith [G.dist_triangle_1 z p c]
  generalize t - (G.d z c - G.d p c) = δ at *
  have exc_101 := ht.1
  have h_lt_505 : 0 ≤ ρ := (abs_nonneg _).trans hρ
  have h₁ : t ^ 2 * (G.d z c - 1) ^ 2 ≤ (t * ρ) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 hρ).1 (abs_le.1 hρ).2) (sq_nonneg t)
  have h₂ : 2 * t * G.d z c * δ ≤ (t * (η / 2) + 3 / η * δ) ^ 2 := by
    have hℓ : G.d z c ≤ 3 := by linarith [(abs_le.1 hρ).2]
    have h_loc_21451 : 4 * (t * (η / 2) * (3 / η * δ)) = 2 * t * 3 * δ := by field_simp; ring
    have : 2 * t * G.d z c * δ ≤ 2 * t * 3 * δ := by gcongr
    linarith [sq_nonneg (t * (η / 2) - 3 / η * δ)]
  have h₃ : 0 ≤ t * ρ * (t * (η / 2) + 3 / η * δ) := by positivity
  exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2

private theorem square_corner_sum_le {P : Type} (G : GeodesicTensorFunctional P) {m h : ℕ} {ι : FiniteSetWithZeroAndFinset m → P} {Φ : double_block_equiv → P} {κ η : ℝ}
    (hm : 2 ≤ m) (hh : 0 < h) (hκ : κ ≤ 1) (hη : 0 < η) (hΦ : FiniteEnumeration_6.bounded_embedding_set G.toMonotoneTensorFunctional Φ)
    (hι : FiniteEnumeration_6.SquareCornerBounds G.toMonotoneTensorFunctional ι Φ κ) :
    ∑ s : EquivariantResidueModel (2 * m * h), ∑ l, G.d (G.exists_iterate_stable_prime_subset (Φ (residue_block_equiv_1 s)) (ι (target (one_le_valuation_of_integral_ratios s) l)) (1 / (2 * m * h : ℕ)))
        (Φ (block_equiv_of_measure (marked_residue_condition s l))) ≤
      (4 * (κ + 2 / m + η / 2) + 3 / η * (8 * m * (1 / m ^ 2 + 2 * κ))) * (2 * m * h : ℕ) := by
  have hg : (1 : ℝ) ≤ (2 * m * h : ℕ) := by exact_mod_cast (by positivity : 0 < 2 * m * h)
  have ht : (1 : ℝ) / (2 * m * h : ℕ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 hg⟩
  have hρ : κ + 2 / m ≤ 2 := by
    have : (2 : ℝ) / m ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hm)
    linarith
  calc _ ≤ ∑ s : EquivariantResidueModel (2 * m * h), ∑ l : MarkedLabel,
        (1 / (2 * m * h : ℕ) * (κ + 2 / m + η / 2) + 3 / η * FiniteEnumeration_6.etale_solution_of_coarsening G.toMonotoneTensorFunctional ι Φ s l) :=
        sum_le_sum fun s _ => sum_le_sum fun l _ =>
          geodesic_dist_le_of_near_unit G _ _ _ ht (hΦ.residue_block_dist_le s l) hη (hι.target_pairing_error_le s l) hρ
    _ = 4 * (κ + 2 / m + η / 2) * (2 * m * h : ℕ) +
        3 / η * ∑ s : EquivariantResidueModel (2 * m * h), ∑ l : MarkedLabel, FiniteEnumeration_6.etale_solution_of_coarsening G.toMonotoneTensorFunctional ι Φ s l := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
        rw [Nat.cast_pow, add_left_inj]
        generalize ((2 * m * h : ℕ) : ℝ) = g at hg ⊢
        field_simp
        push_cast
        ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (hΦ.coarsening_contribution_le (h := h) hι hm) (by positivity : 0 ≤ 3 / η)
        linarith

theorem eventually_exists_metric_map {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ κ > 0, ∀ h : ℕ, 0 < h →
    ∀ {P : Type} (G : GeodesicTensorFunctional P) (ι : FiniteSetWithZeroAndFinset m → P) (Φ : double_block_equiv → P),
      (∀ a a' : double_block_equiv, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → G.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|) →
      (∀ a : double_block_equiv, (∀ i, |a i| ≤ 2) → ∀ p, |G.d (Φ a) (ι p) - dist a (ball_block_equiv p)| ≤ κ) →
      ∑ s : EquivariantResidueModel (2 * m * h), ∑ l, G.d (G.exists_iterate_stable_prime_subset (Φ (residue_block_equiv_1 s)) (ι (target (one_le_valuation_of_integral_ratios s) l)) (1 / (2 * m * h : ℕ)))
          (Φ (block_equiv_of_measure (marked_residue_condition s l))) ≤ ε * (2 * m * h : ℕ) ∧
        ∀ e : Moc_101 (2 * m * h), G.d (Φ (block_equiv_of_measure (measure_condition_of_local_transfer e))) (ι (split_weight_coordinates (rescale_ultrascale e))) ≤ ε := by
  have hlim : ∀ᶠ m : ℕ in atTop, (12 + 288 / ε) / (m : ℝ) ≤ ε / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const (half_pos hε)
  filter_upwards [hlim, eventually_ge_atTop 2] with m h_loc_18716 hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast one_le_two.trans hm
  have hκ : (1 : ℝ) / m ^ 2 ≤ 1 / m := one_div_le_one_div_of_le (by positivity) (le_self_pow₀ hm1 two_ne_zero)
  have hμ : (1 : ℝ) / m ≤ 1 := (div_le_one (by positivity)).2 hm1
  have hsplit : (12 + 288 / ε) / (m : ℝ) = 12 * (1 / m) + 288 / ε / m := by ring
  refine ⟨1 / m ^ 2, by positivity, fun h hh P G ι Φ hΦ hι => ⟨?_, fun e => ?_⟩⟩
  · refine (square_corner_sum_le G hm hh (hκ.trans hμ) (by positivity : 0 < ε / 4) hΦ hι).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h₁ : 3 / (ε / 4) * (8 * m * (1 / m ^ 2 + 2 * (1 / m ^ 2))) = 288 / ε / (m : ℝ) := by field_simp; ring
    have h₂ : (2 : ℝ) / m = 2 * (1 / m) := by ring
    linarith
  · have h₁ : 0 ≤ 288 / ε / (m : ℝ) := by positivity
    have h₂ : (0 : ℝ) ≤ 1 / m := by positivity
    linarith [FiniteEnumeration_6.SquareCornerBounds.transfer_pairing_error_le (F := G.toMonotoneTensorFunctional) hι e]

end finite_index_family_2

end Ari_102
