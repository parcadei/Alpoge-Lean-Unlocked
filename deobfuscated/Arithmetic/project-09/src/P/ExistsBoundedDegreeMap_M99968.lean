module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M30984
public import P.TendstoOfFlatValuationTransfer_M89363
import P.TendstoOfFlatValuationTransfer_M22993

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {ι : Type}

namespace EquivariantPrimeFamily
open Classical in
def exists_bounded_degree_map (D : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m → List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p) → (Moc_101 Ω)ˣ
  | _, [] => 1
  | v, l :: 𝔴 => if h : l.2 = 0 then exists_bounded_degree_map D v 𝔴 else
      ((X.arithmetic_function_family_of_intertwining v).tor p D (Units.mk0 _ h))⁻¹ * (X.arithmetic_function_family_of_intertwining (v + l.1)).tor p D (Units.mk0 _ h) * exists_bounded_degree_map D (v + l.1) 𝔴
open Classical in
def _root_.Ari_102.Pri_101.norm_sum_le_homogeneous_card (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : weighted_polynomial_submodule_of_lattice_pairs p m := (𝔴.map fun l => if l.2 = 0 then 0 else l.1).sum

private theorem bounded_degree_map_cons (D : ℕ) (v : weighted_polynomial_submodule_of_lattice_pairs p m) {l : weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p} (h : l.2 = 0) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    X.exists_bounded_degree_map D v (l :: 𝔴) = X.exists_bounded_degree_map D v 𝔴 := dite_eq_left h
private theorem torsion_transport_cons (D : ℕ) (v : weighted_polynomial_submodule_of_lattice_pairs p m) {l : weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p} (h : l.2 ≠ 0) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    X.exists_bounded_degree_map D v (l :: 𝔴) = ((X.arithmetic_function_family_of_intertwining v).tor p D (Units.mk0 _ h))⁻¹ * (X.arithmetic_function_family_of_intertwining (v + l.1)).tor p D (Units.mk0 _ h) *
      X.exists_bounded_degree_map D (v + l.1) 𝔴 := dite_eq_right h
private theorem word_sum_cons_inactive {l : weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p} (h : l.2 = 0) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    norm_sum_le_homogeneous_card (l :: 𝔴) = norm_sum_le_homogeneous_card 𝔴 := by simp [norm_sum_le_homogeneous_card, h]
private theorem word_sum_cons_active {l : weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p} (h : l.2 ≠ 0) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    norm_sum_le_homogeneous_card (l :: 𝔴) = l.1 + norm_sum_le_homogeneous_card 𝔴 := by simp [norm_sum_le_homogeneous_card, h]
private theorem span_pow_cons (D : ℕ) (l : weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    X.exists_uniform_valuation_bound_of_is_algebraic D (l :: 𝔴) = X.recursive_weight_bound 0 l.1 D l.2 • X.exists_uniform_valuation_bound_of_is_algebraic D 𝔴 := by
  rw [exists_uniform_valuation_bound_of_is_algebraic, exists_uniform_valuation_bound_of_is_algebraic, ← mul_smul, exists_simultaneous_valuation_decomposition, exists_simultaneous_valuation_decomposition, List.map_cons, List.prod_cons]

private theorem torsion_translation_identity (D : ℕ) (v w : weighted_polynomial_submodule_of_lattice_pairs p m) {t : padic_matrix_set_transform p} (h : t ≠ 0) : X.a (update_index_pair 0 v) * X.recursive_weight_bound 0 w D t =
    unit_action_hom (((X.arithmetic_function_family_of_intertwining v).tor p D (Units.mk0 _ h))⁻¹ * (X.arithmetic_function_family_of_intertwining (v + w)).tor p D (Units.mk0 _ h)) * X.a (update_index_pair 0 (v + w)) := by
  rw [recursive_weight_bound, dite_eq_right h, ← map_inv ((X.padic_value_prime_zpow 0).tor p D), ← mul_assoc, ← mul_assoc, X.torsion_action_translate,
    mul_assoc _ (X.a (update_index_pair 0 v)), ← map_mul X.a, ← update_index_pair_add, mul_assoc, X.torsion_action_translate, level_set_update_zero, level_set_update_zero, map_inv,
    map_mul unit_action_hom, mul_assoc]

theorem transport_action_compatibility (D : ℕ) (v : weighted_polynomial_submodule_of_lattice_pairs p m) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    X.a (update_index_pair 0 v) • X.exists_uniform_valuation_bound_of_is_algebraic D 𝔴 = unit_action_hom (X.exists_bounded_degree_map D v 𝔴) • (X.arithmetic_function_family_of_intertwining (v + norm_sum_le_homogeneous_card 𝔴)).up := by
  induction 𝔴 generalizing v with
  | nil =>
    change X.a (update_index_pair 0 v) • (1 : lattice_automorphism_subgroup _) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) = unit_action_hom 1 • (X.arithmetic_function_family_of_intertwining (v + 0)).up
    rw [one_smul, map_one, one_smul, add_zero, transport_chart_eq]
  | cons l 𝔴 ih =>
    rw [span_pow_cons]
    by_cases h : l.2 = 0
    · rw [bounded_degree_map_cons X D v h, word_sum_cons_inactive h, h, recursive_weight_bound_zero, one_smul, ih]
    · rw [torsion_transport_cons X D v h, word_sum_cons_active h, ← mul_smul, torsion_translation_identity X D v l.1 h, mul_smul, ih, ← mul_smul,
        ← map_mul, add_assoc]

private theorem transform_eq_unit_smul_transport (D : ℕ) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    X.exists_uniform_valuation_bound_of_is_algebraic D 𝔴 = unit_action_hom (X.exists_bounded_degree_map D 0 𝔴) • (X.arithmetic_function_family_of_intertwining (norm_sum_le_homogeneous_card 𝔴)).up := by
  have h := X.transport_action_compatibility D 0 𝔴
  rwa [update_index_pair_identity, map_one, one_smul, zero_add] at h

private theorem aggregate_mem_submodule {W : WeightedIrreducibilityBounds p m} {𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : norm_sum_le_homogeneous_card 𝔴 ∈ W := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

private theorem weighted_submodule_action {𝒩 : Set (WeightedIrreducibilityBounds p m)} {W : WeightedIrreducibilityBounds p m} (hW : ∀ u ∈ W, map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ) {𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) {v : weighted_polynomial_submodule_of_lattice_pairs p m} (wed_100 : v ∈ W) :
    X.admissible_valuation_transfer 𝒩 (X.exists_bounded_degree_map D v 𝔴).1 := by
  have tor : ∀ u ∈ W, ∀ t, X.admissible_valuation_transfer 𝒩 ((X.arithmetic_function_family_of_intertwining u).tor p D t).1 := fun u hu t =>
    admissible_valuation_transfer.fif_100 (N := X.arithmetic_function_family_of_intertwining u) (Over.zeta (hW u hu)) (Over.zeta hH) _
  induction 𝔴 generalizing v with
  | nil => exact admissible_valuation_transfer.tendsto_of_flat_valuation_transfer
  | cons l 𝔴 ih =>
    have ih := @ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    have hl := add_mem wed_100 (h l List.mem_cons_self)
    by_cases h0 : l.2 = 0
    · rw [bounded_degree_map_cons X D v h0]; exact ih wed_100
    · rw [torsion_transport_cons X D v h0]; exact ((tor v wed_100 _).exi_104.mul (tor _ hl _)).mul (ih hl)

theorem word_bound_defined_over {𝒩 : Set (WeightedIrreducibilityBounds p m)} {W : WeightedIrreducibilityBounds p m} (hW : ∀ u ∈ W, map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + u.erase 0) ∈ 𝒩) (hH : hyp 1 0 ∈ 𝒩) (D : ℕ)
    {𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : X.Over 𝒩 (X.exists_uniform_valuation_bound_of_is_algebraic D 𝔴) := by
  rw [transform_eq_unit_smul_transport]
  exact Over.exists_adjoin_coeffs_of_valuation_cover (weighted_submodule_action X hW hH D h (zero_mem _)) (Over.zeta (hW _ (aggregate_mem_submodule h)))

section GeneratedFunctionAlgebra
variable {π : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m}

private theorem word_sum_map (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : norm_sum_le_homogeneous_card (𝔴.map fun l => (π l.1, l.2)) = π (norm_sum_le_homogeneous_card 𝔴) := by
  rw [norm_sum_le_homogeneous_card, norm_sum_le_homogeneous_card, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

private theorem bounded_map_comparison_under_projection (hπ : IsLieEquationProjection π) (D : ℕ) (v : weighted_polynomial_submodule_of_lattice_pairs p m) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    (X.signed_level_set_realization_2 hπ).valuation_unit_comparison_1 (X.exists_bounded_degree_map D v 𝔴) (X.exists_bounded_degree_map D (π v) (𝔴.map fun l => (π l.1, l.2))) := by
  induction 𝔴 generalizing v with
  | nil => exact .tendsto_of_flat_valuation_transfer
  | cons l 𝔴 ih =>
    rw [List.map_cons]
    by_cases h : l.2 = 0
    · rw [bounded_degree_map_cons X D v h, bounded_degree_map_cons X D _ (l := (π l.1, l.2)) h]; exact ih v
    · rw [torsion_transport_cons X D v h, torsion_transport_cons X D _ (l := (π l.1, l.2)) h, ← map_add π]
      exact ((X.transport_torsion_comparison hπ v D _).exi_104.mul (X.transport_torsion_comparison hπ _ D _)).mul (ih _)

private theorem span_power_comparison_under_projection (hπ : IsLieEquationProjection π) (D : ℕ) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    (X.signed_level_set_realization_2 hπ).measure_comparison_1 (X.exists_uniform_valuation_bound_of_is_algebraic D 𝔴) (X.exists_uniform_valuation_bound_of_is_algebraic D (𝔴.map fun l => (π l.1, l.2))) := by
  have h := bounded_map_comparison_under_projection X hπ D 0 𝔴
  rw [map_zero] at h
  rw [transform_eq_unit_smul_transport, transform_eq_unit_smul_transport, word_sum_map]
  exact .exists_adjoin_coeffs_of_valuation_cover h.1 h.2 (X.transport_measure_comparison hπ _)

private def extract_weighted_indices (z : List ((weighted_polynomial_submodule_of_lattice_pairs p m × (ι → padic_matrix_set_transform p)) × ℕ)) : List (ℕ × (ι → padic_matrix_set_transform p)) := z.map fun q => (q.2, q.1.2)

private theorem weighted_projection_comparison (hπ : IsLieEquationProjection π) {z : List ((weighted_polynomial_submodule_of_lattice_pairs p m × (ι → padic_matrix_set_transform p)) × ℕ)}
    (hz : ∀ q ∈ z, π (lie_preservation_equations q.2) = q.1.1.erase 0) (D : ℕ) (i : ι) :
    (X.signed_level_set_realization_2 hπ).measure_comparison_1 (X.bounded_comparison_of_total_degree (prime_coordinates_of_list p m (extract_weighted_indices z)) D i) (X.bounded_comparison_of_total_degree (z.map Prod.fst) D i) := by
  have e : ((prime_coordinates_of_list p m (extract_weighted_indices z)).at i).map (fun l => (π l.1, l.2)) =
      (prime_power_coordinate_family.at (z.map Prod.fst) i).map fun l => (l.1.erase 0, l.2) := by
    simp only [prime_power_coordinate_family.at, prime_coordinates_of_list, extract_weighted_indices, List.map_map]
    exact List.map_congr_left fun q hq => Prod.ext (hz q hq) rfl
  have h := span_power_comparison_under_projection X hπ D ((prime_coordinates_of_list p m (extract_weighted_indices z)).at i)
  rwa [e, erase_zero_invariant] at h
end GeneratedFunctionAlgebra

omit [Fact p.Prime] in
private theorem map_pair_fst_eq_map_snd {β : Type} (z : List ((weighted_polynomial_submodule_of_lattice_pairs p m × β) × ℕ)) :
    (z.map fun q => (q.2, q.1.2)).map Prod.fst = z.map Prod.snd := by
  rw [List.map_map]; rfl

private theorem extracted_weight_ne_zero {z : List ((weighted_polynomial_submodule_of_lattice_pairs p m × (ι → padic_matrix_set_transform p)) × ℕ)} (h : ∀ q ∈ z, q.2 ≠ 0) : ∀ l ∈ extract_weighted_indices z, l.1 ≠ 0 := by
  intro l hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact h q hq

theorem total_degree_comparison_bound {𝔴 h_arg_14494 : prime_power_coordinate_family p m ι} (h : 𝔴.Perm h_arg_14494) : con_103 p (X.bounded_comparison_of_total_degree 𝔴) (X.bounded_comparison_of_total_degree h_arg_14494) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := exists_nodup_relation_lift 𝔴
  obtain ⟨z', e, rfl⟩ := exists_perm_of_map_perm Prod.fst h z rfl
  obtain ⟨c, hc⟩ := X.degree_comparison_perm (𝔞 := extract_weighted_indices z) (h_arg_5467 := extract_weighted_indices z') (map_pair_fst_eq_map_snd z ▸ nd) (extracted_weight_ne_zero fun q hq => (hz q hq).1)
    (e.map _)
  exact ⟨c, hc.mono fun D hD i => Sig_100.square_corner_bounds_transfer_1 (weighted_projection_comparison X hπ (fun q hq => (hz q hq).2) D i)
    (weighted_projection_comparison X hπ (fun q hq => (hz q (e.mem_iff.2 hq)).2) D i) (hD i)⟩

theorem padic_bounded_level (𝔴 : prime_power_coordinate_family p m ι) : signed_level_condition (X.padic_value_prime_zpow 0) p (X.bounded_comparison_of_total_degree 𝔴) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := exists_nodup_relation_lift 𝔴
  obtain ⟨c, hc⟩ := X.signed_level_degree_bound (𝔞 := extract_weighted_indices z) (map_pair_fst_eq_map_snd z ▸ nd) (extracted_weight_ne_zero fun q hq => (hz q hq).1)
  refine ⟨c, hc.mono fun D hD i f hf hp => ?_⟩
  have hφ := X.transport_projection_comparison hπ 0 f
  rw [map_zero, X.transport_zero] at hφ
  have hx := weighted_projection_comparison X hπ (fun q hq => (hz q hq).2) D i
  exact Sig_100.matrix_norm_scaling_transfer hφ hx hx (hD i f hf hp)
end EquivariantPrimeFamily

end Ari_102.Pri_101
