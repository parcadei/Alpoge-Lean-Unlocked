module

public import P.DistGeodesic_M63361
public import P.ExistsBoundAfterMatrixMap_M73617
import P.DistSegmentLeMax_M19399
import P.ScaledPairingSubQuadLe_M76207

@[expose] public section

open Finset Filter Topology

namespace Ari_102

theorem growth_scale_condition.energy_gap_le_perturbed_norm_sq {O : GrowthScale} (h : growth_scale_condition O) : exists_flat_with_analytic_matrix_bounds O := by
  obtain ⟨F, hF, hlt⟩ := h
  obtain ⟨Q, G, i, rfl, hG⟩ := F.exists_analytic_matrix_extension hF
  refine GaloisEquivariantPlaneData.prime_integral_of_analytic_bounds (fun hno => hlt.not_ge ?_) hG
  simpa only [MonotoneTensorFunctional.pullback_distance, G.dist_comm_1 (i 2) (i 3)] using hno.four_point_inequality (i 0) (i 1) (i 2) (i 3)

noncomputable def double_block_index (l : Fin 2 × Bool) : double_block_equiv :=
  !₂[0, -3] + EuclideanSpace.single l.1 (if l.2 then 8 else -8)

private theorem double_block_index_zero (b : Bool) : double_block_index (0, b) = !₂[if b then 8 else -8, -3] := by
  ext i; fin_cases i <;> simp [double_block_index]

private theorem double_block_index_one (b : Bool) : double_block_index (1, b) = !₂[0, -3 + if b then 8 else -8] := by
  ext i; fin_cases i <;> simp [double_block_index]

private theorem double_block_index_injective : Function.Injective double_block_index := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
    first | rfl | (exfalso; revert h0 h1; norm_num [double_block_index])

private theorem one_lt_double_block_norm (l : Fin 2 × Bool) : 1 < ‖double_block_index l‖ := by
  refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le (double_block_index l) 1)
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> norm_num [double_block_index]

private theorem dist_sq_double_block (b c : Bool) : dist (double_block_index (1, b)) (double_block_index (0, c)) ^ 2 = 128 := by
  rw [double_block_index_zero, double_block_index_one, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [Real.dist_eq]

private theorem translated_triangle_coordinates (i : Fin 3) : double_block_index (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
    (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → double_block_equiv) i := by
  ext j; fin_cases i <;> fin_cases j <;> norm_num [double_block_index]

private theorem double_block_norm_le_eleven (l : Fin 2 × Bool) : ‖double_block_index l‖ ≤ 11 := by
  refine (norm_add_le ..).trans ?_
  have h := GaloisEquivariantPlaneData.pair_distance_le_sum_abs_sub 0 (-3) 0 0
  rw [show (!₂[0, 0] : double_block_equiv) = 0 by ext i; fin_cases i <;> simp, dist_zero_right] at h
  rw [PiLp.norm_single]
  split_ifs <;> norm_num at h ⊢ <;> linarith

private theorem double_block_distance_estimate {Λ Q : Type} (pos : Λ → double_block_equiv) (e : Fin 2 × Bool → Λ) (he : ∀ l, pos (e l) = double_block_index l)
    (G : GeodesicTensorFunctional Q) (ι : Λ → Q) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε : 0 ≤ ε) (h_loc_11568 : 816 * δ ≤ ε ^ 2)
    (hd : ∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs : 32 - δ ^ 2 / 32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F' : Flat, (∀ O, G.dist_le_of_observable_family_close O → F'.dist_le_of_observable_family_close O) ∧ F'.finsupp_integer_weight_compatibility ∧ ∀ (x : IsCompatibleSplitIndex Λ) (N : ℝ), x.has_real_bound N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y } + (ε + 17 * δ) * N := by
  have hinj : Function.Injective e := fun l l' h => double_block_index_injective (by rw [← he, ← he, h])
  have h_le_8100 : ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c))) ^ 2 ≤ 128 := fun b c => by
    rw [← dist_sq_double_block b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.degree_nonneg_of_frame ..) (hd _ _ fun i b' h => ?_) 2
    have h1 := congrArg Prod.fst (hinj (congrArg Prod.fst h))
    have h0 := congrArg Prod.fst (hinj (congrArg Prod.snd h))
    exact one_ne_zero (α := Fin 2) (h1.trans h0.symm)
  rw [Fin.sum_univ_two, G.dist_comm_1] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, has_deriv_at_radial_eval, h_loc_19040⟩ := GaloisEquivariantPlaneData.exists_radius_of_distance_bounds G _ _ _ _ hδ hδ1 (h_le_8100 true false) (h_le_8100 true true)
    (h_le_8100 false false) (h_le_8100 false true) hs
  obtain ⟨F', dimension_eq, dimension_eq_1, polynomial_data_16⟩ := G.first_variation_of_distance _ _ _ r θ hr hθ hab hq has_deriv_at_radial_eval _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', dimension_eq_1, dimension_eq, fun x N hN hx => ?_⟩
  choose l hl level_ne_one mul_map_div_of_fixed using fun v => GaloisEquivariantPlaneData.barycenter_variance_inequality _ (hx v)
  have h1 := polynomial_data_16 { x with y := ι ∘ x.y } N ε l hN hε (fun v => ⟨hl v, level_ne_one v⟩) fun v => by
    refine (GaloisEquivariantPlaneData.scaled_pairing_sub_quad_le (R := 12) (hl v) (level_ne_one v) h_loc_19040 (fun _ => G.degree_nonneg_of_frame ..) (fun i => ?_) fun i => ?_).trans
      (by linarith)
    · rw [mul_map_div_of_fixed, ← translated_triangle_coordinates, dist_add_right, ← he]
      refine le_of_eq_of_le ?_ (hd _ _ fun j b h => ?_)
      · fin_cases i <;> rfl
      · exact (one_lt_double_block_norm (j, b)).not_ge (by rw [← he, ← (Prod.mk.inj h).1]; exact hx v)
    · rw [mul_map_div_of_fixed, ← translated_triangle_coordinates, dist_add_right]
      exact (dist_le_norm_add_norm ..).trans ((add_le_add (hx v) (double_block_norm_le_eleven _)).trans (by norm_num))
  rw [add_mul, ← add_assoc]
  refine le_trans (F'.functional_bound_of_perturbation (x := { x with y := _ }) hN (pos ∘ x.y) (by linarith) fun v => ?_)
    (add_le_add h1 le_rfl)
  rw [F'.distance_eq_dist, ← dist_add_right _ _ !₂[0, 3], sub_add_cancel, Function.comp_apply, ← mul_map_div_of_fixed]
  exact GaloisEquivariantPlaneData.dist_weighted_sum_le (hl v) (level_ne_one v) h_loc_19040

theorem exists_uniform_growth_exponent (κ : ℝ) (hκ : 0 < κ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → double_block_equiv) (e : Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = double_block_index l) → ∀ (O : GrowthScale) (G : MonotoneTensorFunctional Λ), G.dist_le_of_observable_family_close O →
      (∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F' : Flat, F'.dist_le_of_observable_family_close O ∧ F'.finsupp_integer_weight_compatibility ∧ ∀ (x : IsCompatibleSplitIndex Λ) (N : ℝ), x.has_real_bound N → (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x + κ * N := by
  obtain ⟨δ, hδ, hδ1, hδ2, h_le_1512⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧ δ ≤ κ / 34 ∧ δ ≤ (κ / 2) ^ 2 / 816 :=
    ⟨min (1 / 2) (min (κ / 34) ((κ / 2) ^ 2 / 816)), by positivity, min_le_left .., le_min_iff.1 (min_le_right ..)⟩
  refine ⟨δ ^ 2 / 32, by positivity, fun Λ pos e he O G hG hd hs => ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.exists_analytic_matrix_extension hG
  simp only [MonotoneTensorFunctional.pullback_distance] at hd hs
  obtain ⟨F', h1, h2, h3⟩ := double_block_distance_estimate pos e he G' ι hδ hδ1 (half_pos hκ).le (by linarith) hd hs
  refine ⟨F', h1 O hG', h2, fun x N hN hx => (h3 x N hN hx).trans (add_le_add le_rfl ?_)⟩
  obtain ⟨A, -, hA⟩ := hN
  exact mul_le_mul_of_nonneg_right (by linarith) ((sum_nonneg fun v _ => Real.log_natCast_nonneg _).trans hA)

end Ari_102
