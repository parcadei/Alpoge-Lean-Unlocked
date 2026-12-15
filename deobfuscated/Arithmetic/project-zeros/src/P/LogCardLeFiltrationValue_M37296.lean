module

public import P.ExistsTensorPowerBoundOfMonotone_M44935
public import P.AffineRelationBifiltrationTransfer_M27731
public import P.ExistsGeneratorsWithCutBound_M12252
public import P.EnergyGapLePerturbedNormSq_M16933
import P.MarkedLabelEstimate_M40126

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace transcendental_curve_parameter_spec
open PolynomialEliminationData finite_index_family_2

private theorem log_card_le_filtration_value {P : Type} (F : MonotoneTensorFunctional P) {κ : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (y : Moc_101 κ → P) {l : ℝ} (hy : ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2 * κ * (l * Real.log (Fintype.card Q)) ≤ F.val (is_term_eval_section (exists_finite_coordinates_of_rel_prime κ Q) y) := by
  have h := F.exists_residue_specialization (tensor_comparison.sub'
    (S := eval_section_eq_edge_sum (fun (e : Fin 2 × Fin κ) (b : Bool) => ((e.1, !b, e.2) : Moc_101 κ)) fun _ => Q)
    (T := exists_finite_coordinates_of_rel_prime κ Q) (fun v z => z (v.1, v.2.2))
    fun x => by simp [eval_section_eq_edge_sum, exists_finite_coordinates_of_rel_prime, Prod.forall]).exists_residue_specialization y
  rw [F.eval_section_eq_edge_sum] at h
  simpa [hy, Fintype.card_prod, mul_assoc] using h

theorem not_integral_prime_condition (h : ¬ finite_set_bound_condition) : ¬ exists_flat_with_analytic_matrix_bounds reference_growth_scale := by
  rintro ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 12000 := ⟨_, rfl⟩
  obtain ⟨Λ, _, _, pos, hm, hinj, hlen, hdiam, co_mul_vec_eq_map_of_real_mul_vec⟩ := exists_paired_positions κ
  have eva_108 : hm (0, true, ⟨0, by omega⟩) ≠ hm (0, false, ⟨0, by omega⟩) := fun he => by
    simpa [he, hκ] using hlen 0 ⟨0, by omega⟩
  haveI : Nontrivial Λ := ⟨⟨_, _, eva_108⟩⟩
  set G := F.toMonotoneTensorFunctional.exi_108 pos
  have hd : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q => by simp [G, F.distance_eq_dist]
  set c := 4 * (κ : ℝ) + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag
  obtain ⟨u, ⟨L, J, h_loc_16021, blo_104, hS, hL⟩, hu, hcu⟩ :=
    ((exists_tensor_power_bound_of_monotone h (δ := 1 / 100) (by norm_num) 1100).and
      ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  obtain ⟨H, hle_101, hH⟩ := exists_uniform_marked_label_bound h_loc_16021 L hS
  have hT := FiniteProduct_2.marked_label_growth_estimate (β := β) hinj (by omega) co_mul_vec_eq_map_of_real_mul_vec hu h_loc_16021 blo_104 hle_101 hH hL (by
    rw [hκ, hβ]; have := Real.log_two_lt_d9; push_cast; nlinarith)
  have hE : (univ : Finset Λ).offDiag.Nonempty := ⟨(_, _), by simpa using eva_108⟩
  have key := MonotoneTensorFunctional.dist_le_of_observable_family_close.le' (hF.exi_108 pos) (integral_affine_transfer.exists_uniform_valuation_bound_of_is_algebraic β) (siegel_pow_ne_zero (affine_transfer_ne_zero hE) β)
    hT id
  rw [MonotoneTensorFunctional.push', MonotoneTensorFunctional.pow] at key
  have lo := log_card_le_filtration_value G (Q := Fin (2 ^ u)) hm (l := κ) fun i j => by rw [hd, hlen]
  have hi := G.tensor_functional_log_card_bound (E := (univ : Finset Λ).offDiag) (len := fun e => dist (pos e.1) (pos e.2))
    (ρ := u) u.cast_nonneg (L := 4 * κ + 8) (by positivity) fun e he =>
      ⟨dist_pos.2 (hinj.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hd _ _).le⟩
  have hc : 10 * c ≤ u := (Nat.le_ceil _).trans (by exact_mod_cast hcu)
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    Function.id_comp] at lo key
  have := Real.log_two_gt_d9
  have h_loc_12557 : (κ : ℝ) = 100 := by exact_mod_cast hκ
  rw [h_loc_12557] at lo hi
  rw [show (β : ℝ) = 12000 by exact_mod_cast hβ] at key
  nlinarith

theorem not_finite_condition_of_not_filter (h : ¬ finite_set_bound_condition) : ¬ growth_scale_condition reference_growth_scale := fun hn => not_integral_prime_condition h hn.energy_gap_le_perturbed_norm_sq

theorem finite_condition_of_not_filter (h : ¬ finite_set_bound_condition) : modular_submodule_condition := finite_condition_of_not_finite_bound (not_finite_condition_of_not_filter h)

theorem submodule_condition_of_not_filter (h : ¬ finite_set_bound_condition) : residue_submodule_condition := residue_submodule_condition_of_not_growth_scale (not_finite_condition_of_not_filter h)

end transcendental_curve_parameter_spec

end Ari_102
