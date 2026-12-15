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
  by_cases hn : GaloisEquivariantPlaneData.finite_differential_condition G
  · simp only [MonotoneTensorFunctional.pullback_distance] at hlt
    exact absurd (hn.four_point_inequality (i 0) (i 1) (i 2) (i 3)) (not_le.2 hlt)
  · exact GaloisEquivariantPlaneData.prime_integral_of_analytic_bounds hn hG

noncomputable def double_block_index (l : Fin 2 × Bool) : double_block_equiv :=
  !₂[0, -3] + EuclideanSpace.single l.1 (if l.2 then 8 else -8)

private theorem double_block_index_injective : Function.Injective double_block_index := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [double_block_index]

private theorem double_block_index_norm_bounds (l : Fin 2 × Bool) : 1 < ‖double_block_index l‖ ∧ ‖double_block_index l‖ ≤ 11 := by
  revert l
  simp only [Prod.forall, Fin.forall_fin_two, Bool.forall_bool]
  norm_num [double_block_index, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.lt_sqrt, Real.sqrt_le_left]

private theorem dist_sq_double_block (b c : Bool) :
    dist (double_block_index (1, b)) (double_block_index (0, c)) ^ 2 = 128 := by
  cases b <;> cases c <;>
    norm_num [double_block_index, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.sq_sqrt]

private theorem translated_triangle_coordinates (i : Fin 3) :
    double_block_index (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
      (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → double_block_equiv) i := by
  fin_cases i <;> ext j <;> fin_cases j <;> norm_num [double_block_index]

private theorem double_block_distance_estimate {Λ Q : Type} (pos : Λ → double_block_equiv) (e : Fin 2 × Bool → Λ)
    (he : ∀ l, pos (e l) = double_block_index l) (G : GeodesicTensorFunctional Q) (ι : Λ → Q) {δ ε : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 ≤ ε) (h_loc_11568 : 816 * δ ≤ ε ^ 2)
    (hd : ∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) →
      G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs : 32 - δ ^ 2 / 32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F' : Flat, (∀ O, G.dist_le_of_observable_family_close O → F'.dist_le_of_observable_family_close O) ∧ F'.finsupp_integer_weight_compatibility ∧ ∀ (x : IsCompatibleSplitIndex Λ) (N : ℝ), x.has_real_bound N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y } + (ε + 17 * δ) * N := by
  have hinj : e.Injective := fun l l' h =>
    double_block_index_injective (by simpa only [he] using congrArg pos h)
  have hsq : ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c))) ^ 2 ≤ 128 := fun b c => by
    rw [← dist_sq_double_block b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.degree_nonneg_of_frame _ _) (hd _ _ fun i d h => ?_) 2
    cases hinj (Prod.mk.inj h).1
    cases hinj (Prod.mk.inj h).2
  rw [Fin.sum_univ_two, G.dist_comm_1 (ι (e (0, true)))] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, has_deriv_at_radial_eval, h_loc_8553⟩ := GaloisEquivariantPlaneData.exists_radius_of_distance_bounds G _ _ _ _ hδ hδ1
    (hsq true false) (hsq true true) (hsq false false) (hsq false true) hs
  obtain ⟨F', h_arg_13281, h_arg_1412, hF'⟩ :=
    G.first_variation_of_distance _ _ _ r θ hr hθ hab hq has_deriv_at_radial_eval _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', h_arg_1412, h_arg_13281, fun x N hN hx => ?_⟩
  choose l hlo_200 level_ne_one mul_map_div_of_fixed using fun v => GaloisEquivariantPlaneData.barycenter_variance_inequality (pos (x.y v)) (hx v)
  have eva_108 : ∀ v i c, x.y v ≠ e (i, c) := fun v i c h => by
    have := hx v
    rw [h, he] at this
    linarith [(double_block_index_norm_bounds (i, c)).1]
  refine (F'.functional_bound_of_perturbation (x := { x with y := _ }) (r := 17 * δ) hN (pos ∘ x.y) (by linarith)
    fun v => ?_).trans
    ((add_le_add (hF' { x with y := ι ∘ x.y } N ε l hN hε (fun v => ⟨hlo_200 v, level_ne_one v⟩) fun v => ?_)
      le_rfl).trans_eq (by ring))
  · simp only [F'.distance_eq_dist, Function.comp_apply, eq_sub_of_add_eq (mul_map_div_of_fixed v).symm, dist_sub_right]
    exact GaloisEquivariantPlaneData.dist_weighted_sum_le (hlo_200 v) (level_ne_one v) h_loc_8553
  · refine (GaloisEquivariantPlaneData.scaled_pairing_sub_quad_le (hlo_200 v) (level_ne_one v) h_loc_8553 (R := 1 + 11) (fun i => G.degree_nonneg_of_frame _ _)
      (fun i => ?_) (fun i => ?_)).trans (by linarith)
    all_goals rw [mul_map_div_of_fixed v, ← translated_triangle_coordinates i, dist_add_right]
    · rw [← he]
      fin_cases i <;> exact hd _ _ fun j c h => eva_108 v j c (Prod.mk.inj h).1
    · exact (dist_le_norm_add_norm _ _).trans (add_le_add (hx v) (double_block_index_norm_bounds _).2)

theorem exists_uniform_growth_exponent (κ : ℝ) (hκ : 0 < κ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → double_block_equiv)
    (e : Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = double_block_index l) → ∀ (O : GrowthScale) (G : MonotoneTensorFunctional Λ), G.dist_le_of_observable_family_close O →
      (∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F' : Flat, F'.dist_le_of_observable_family_close O ∧ F'.finsupp_integer_weight_compatibility ∧ ∀ (x : IsCompatibleSplitIndex Λ) (N : ℝ), x.has_real_bound N →
        (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x + κ * N := by
  obtain ⟨δ, prime_bound_le, hδ1, h_loc_10344, h_loc_11568⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ κ / 34 ∧ δ ≤ (κ / 2) ^ 2 / 816 :=
    ⟨_, by positivity, min_le_left _ (min (κ / 34) ((κ / 2) ^ 2 / 816)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ ^ 2 / 32, by positivity, fun Λ pos e he O G hG hd hs => ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.exists_analytic_matrix_extension hG
  obtain ⟨F', h_arg_1412, h_arg_13281, hF'⟩ := double_block_distance_estimate pos e he G' ι prime_bound_le hδ1 (by positivity : 0 ≤ κ / 2)
    (by linarith) (by simpa only [MonotoneTensorFunctional.pullback_distance] using hd) (by simpa only [MonotoneTensorFunctional.pullback_distance] using hs)
  refine ⟨F', h_arg_1412 O hG', h_arg_13281, fun x N hN hx => (hF' x N hN hx).trans ?_⟩
  obtain ⟨A, -, hA⟩ := hN
  have lie_103 : 0 ≤ N := (sum_nonneg fun v _ => Real.log_natCast_nonneg _).trans hA
  change _ ≤ G'.val { x with y := ι ∘ x.y } + κ * N
  nlinarith [mul_le_mul_of_nonneg_right h_loc_10344 lie_103]

end Ari_102
