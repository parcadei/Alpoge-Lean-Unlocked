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

private theorem log_card_le_filtration_value {P : Type} (F : MonotoneTensorFunctional P) {κ : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (y : Moc_101 κ → P) {l : ℝ} (hy : ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2 * κ * (l * Real.log (Fintype.card Q)) ≤ F.val (is_term_eval_section (exists_finite_coordinates_of_rel_prime κ Q) y) := by
  have h : tensor_comparison (eval_section_eq_edge_sum (E := Fin 2 × Fin κ) (fun w b => ((w.1, !b, w.2) : Moc_101 κ)) fun _ => Q) (exists_finite_coordinates_of_rel_prime κ Q) :=
    tensor_comparison.sub' (fun e z => z (e.1, e.2.2)) fun z => by simp [eval_section_eq_edge_sum, exists_finite_coordinates_of_rel_prime]
  refine le_trans (le_of_eq ?_) (F.exists_residue_specialization h.exists_residue_specialization y)
  simp [F.eval_section_eq_edge_sum, hy]

theorem not_integral_prime_condition (h : ¬ finite_set_bound_condition) : ¬ exists_flat_with_analytic_matrix_bounds reference_growth_scale := by
  rintro ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 12000 := ⟨_, rfl⟩
  have hκ' : (κ : ℝ) = 100 := by exact_mod_cast hκ
  have hβ' : (β : ℝ) = 12000 := by exact_mod_cast hβ
  obtain ⟨Λ, _, _, pos, hm, hpos, hlen, hdiam, co_mul_vec_eq_map_of_real_mul_vec⟩ := exists_paired_positions κ
  have hnt : Nontrivial Λ := by
    refine ⟨hm (0, true, ⟨0, by omega⟩), hm (0, false, ⟨0, by omega⟩), fun e => ?_⟩
    have := hlen 0 ⟨0, by omega⟩
    rw [e, dist_self, hκ'] at this
    norm_num at this
  let G := F.toMonotoneTensorFunctional.exi_108 pos
  have hG : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q => by rw [MonotoneTensorFunctional.pullback_distance, F.distance_eq_dist]
  set c : ℝ := 4 * κ + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag with hc
  obtain ⟨u, ⟨L, J, h_loc_16021, blo_104, h_loc_24452, hL⟩, hu, huc⟩ := ((exists_tensor_power_bound_of_monotone h (δ := 1 / 100) (by norm_num) 1100).and
    ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  replace huc : 10 * c ≤ u := Nat.ceil_le.1 huc
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨H, hle_101, hH⟩ := exists_uniform_marked_label_bound h_loc_16021 L h_loc_24452
  have exists_square_decomposition_of_quartic := Real.log_two_gt_d9
  have h_loc_14838 := Real.log_two_lt_d9
  have hle := FiniteProduct_2.marked_label_growth_estimate (β := β) hpos (by omega) co_mul_vec_eq_map_of_real_mul_vec hu h_loc_16021 blo_104 hle_101 hH hL (by rw [hκ', hβ']; linarith)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Λ
  have com_102 := MonotoneTensorFunctional.dist_le_of_observable_family_close.le' (F := G) (MonotoneTensorFunctional.dist_le_of_observable_family_close.exi_108 hF pos) (integral_affine_transfer.exists_uniform_valuation_bound_of_is_algebraic β)
    (siegel_pow_ne_zero (affine_transfer_ne_zero ⟨(p, q), by simp [hpq]⟩) β) hle id
  have hS := log_card_le_filtration_value G (Q := Fin (2 ^ u)) hm fun i j => (hG _ _).trans (hlen i j)
  have hT := G.tensor_functional_log_card_bound (E := (univ : Finset Λ).offDiag) (len := fun e => dist (pos e.1) (pos e.2)) u.cast_nonneg
    (L := 4 * κ + 8) (by positivity)
    fun e he => ⟨dist_pos.2 (hpos.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hG _ _).le⟩
  rw [G.push', G.pow, Function.id_comp] at com_102
  rw [add_assoc, ← hc] at hT
  have hcard : Real.log (Fintype.card (Fin (2 ^ u))) = u * Real.log 2 := by simp
  rw [hcard, hκ'] at hS
  rw [hβ'] at com_102
  nlinarith

theorem not_finite_condition_of_not_filter (h : ¬ finite_set_bound_condition) : ¬ growth_scale_condition reference_growth_scale := fun h' => not_integral_prime_condition h h'.energy_gap_le_perturbed_norm_sq

theorem finite_condition_of_not_filter (h : ¬ finite_set_bound_condition) : modular_submodule_condition := finite_condition_of_not_finite_bound (not_finite_condition_of_not_filter h)

theorem submodule_condition_of_not_filter (h : ¬ finite_set_bound_condition) : residue_submodule_condition := residue_submodule_condition_of_not_growth_scale (not_finite_condition_of_not_filter h)

end transcendental_curve_parameter_spec

end Ari_102
