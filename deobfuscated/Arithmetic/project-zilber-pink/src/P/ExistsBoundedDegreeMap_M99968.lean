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
      ((X.arithmetic_function_family_of_intertwining v).tor p D (Units.mk0 _ h))⁻¹ * (X.arithmetic_function_family_of_intertwining (v + l.1)).tor p D (Units.mk0 _ h) *
        exists_bounded_degree_map D (v + l.1) 𝔴
open Classical in
def _root_.Ari_102.Pri_101.norm_sum_le_homogeneous_card (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : weighted_polynomial_submodule_of_lattice_pairs p m :=
  (𝔴.map fun l => if l.2 = 0 then 0 else l.1).sum

private theorem bounded_degree_map_cons (D : ℕ) (v : weighted_polynomial_submodule_of_lattice_pairs p m) {l : weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p} (h : l.2 = 0)
    (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    X.exists_bounded_degree_map D v (l :: 𝔴) = X.exists_bounded_degree_map D v 𝔴 := by
  rw [exists_bounded_degree_map]; exact dite_eq_left h
private theorem torsion_transport_cons (D : ℕ) (v : weighted_polynomial_submodule_of_lattice_pairs p m) {l : weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p} (h : l.2 ≠ 0)
    (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    X.exists_bounded_degree_map D v (l :: 𝔴) =
      ((X.arithmetic_function_family_of_intertwining v).tor p D (Units.mk0 _ h))⁻¹ * (X.arithmetic_function_family_of_intertwining (v + l.1)).tor p D (Units.mk0 _ h) *
      X.exists_bounded_degree_map D (v + l.1) 𝔴 := by
  rw [exists_bounded_degree_map]; exact dite_eq_right h
private theorem word_sum_cons_inactive {l : weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p} (h : l.2 = 0) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    norm_sum_le_homogeneous_card (l :: 𝔴) = norm_sum_le_homogeneous_card 𝔴 := by
  simp [norm_sum_le_homogeneous_card, h]
private theorem word_sum_cons_active {l : weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p} (h : l.2 ≠ 0) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    norm_sum_le_homogeneous_card (l :: 𝔴) = l.1 + norm_sum_le_homogeneous_card 𝔴 := by
  simp [norm_sum_le_homogeneous_card, h]

private theorem torsion_translation_identity (D : ℕ) (v w : weighted_polynomial_submodule_of_lattice_pairs p m) {t : padic_matrix_set_transform p} (h : t ≠ 0) :
    X.a (update_index_pair 0 v) * X.recursive_weight_bound 0 w D t =
      unit_action_hom (((X.arithmetic_function_family_of_intertwining v).tor p D (Units.mk0 _ h))⁻¹ * (X.arithmetic_function_family_of_intertwining (v + w)).tor p D (Units.mk0 _ h)) *
        X.a (update_index_pair 0 (v + w)) := by
  have e := eq_mul_inv_of_mul_eq (X.torsion_action_translate (update_index_pair 0 v) (X.padic_value_prime_zpow 0) D (Units.mk0 _ h)).symm
  have e' := eq_mul_inv_of_mul_eq (X.torsion_action_translate (update_index_pair 0 (v + w)) (X.padic_value_prime_zpow 0) D (Units.mk0 _ h)).symm
  rw [level_set_update_zero] at e e'
  rw [recursive_weight_bound, dite_eq_right h, map_mul, map_inv, map_inv, e, e', update_index_pair_add, map_mul]
  group

theorem transport_action_compatibility (D : ℕ) (v : weighted_polynomial_submodule_of_lattice_pairs p m) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    X.a (update_index_pair 0 v) • X.exists_uniform_valuation_bound_of_is_algebraic D 𝔴 = unit_action_hom (X.exists_bounded_degree_map D v 𝔴) • (X.arithmetic_function_family_of_intertwining (v + norm_sum_le_homogeneous_card 𝔴)).up := by
  induction 𝔴 generalizing v with
  | nil => simp [exists_uniform_valuation_bound_of_is_algebraic, exists_simultaneous_valuation_decomposition, norm_sum_le_homogeneous_card, exists_bounded_degree_map, transport_chart_eq]
  | cons l 𝔴 ih =>
    have e : X.exists_uniform_valuation_bound_of_is_algebraic D (l :: 𝔴) = X.recursive_weight_bound 0 l.1 D l.2 • X.exists_uniform_valuation_bound_of_is_algebraic D 𝔴 := by
      simp only [exists_uniform_valuation_bound_of_is_algebraic, exists_simultaneous_valuation_decomposition, List.map_cons, List.prod_cons, mul_smul]
    rw [e]
    by_cases h : l.2 = 0
    · rw [X.bounded_degree_map_cons D v h, word_sum_cons_inactive h, h, recursive_weight_bound_zero, one_smul, ih]
    · rw [X.torsion_transport_cons D v h, word_sum_cons_active h, ← mul_smul, X.torsion_translation_identity D v l.1 h, mul_smul, ih,
        ← mul_smul, ← map_mul, add_assoc]

private theorem transform_eq_unit_smul_transport (D : ℕ) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    X.exists_uniform_valuation_bound_of_is_algebraic D 𝔴 = unit_action_hom (X.exists_bounded_degree_map D 0 𝔴) • (X.arithmetic_function_family_of_intertwining (norm_sum_le_homogeneous_card 𝔴)).up := by
  simpa [update_index_pair_identity] using X.transport_action_compatibility D 0 𝔴

private theorem weighted_submodule_action {𝒩 : Set (WeightedIrreducibilityBounds p m)} {W : WeightedIrreducibilityBounds p m} (hW : ∀ u ∈ W, map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ) {𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) {v : weighted_polynomial_submodule_of_lattice_pairs p m}
    (wed_100 : v ∈ W) :
    X.admissible_valuation_transfer 𝒩 (X.exists_bounded_degree_map D v 𝔴).1 := by
  have tor : ∀ u ∈ W, ∀ t, X.admissible_valuation_transfer 𝒩 ((X.arithmetic_function_family_of_intertwining u).tor p D t).1 := fun u hu t => by
    rw [Sig_100.tor_fst]; exact admissible_valuation_transfer.fif_100 (N := X.arithmetic_function_family_of_intertwining u) (Over.zeta (hW u hu)) (Over.zeta hH) _
  induction 𝔴 generalizing v with
  | nil => rw [exists_bounded_degree_map]; exact admissible_valuation_transfer.tendsto_of_flat_valuation_transfer
  | cons l 𝔴 ih =>
    have h' : ∀ l' ∈ 𝔴, l'.1 ∈ W := fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 = 0
    · rw [X.bounded_degree_map_cons D v hl]; exact ih h' wed_100
    · have hw : v + l.1 ∈ W := W.add_mem wed_100 (h l List.mem_cons_self)
      rw [X.torsion_transport_cons D v hl]
      exact ((tor v wed_100 _).exi_104.mul (tor _ hw _)).mul (ih h' hw)

theorem word_bound_defined_over {𝒩 : Set (WeightedIrreducibilityBounds p m)} {W : WeightedIrreducibilityBounds p m} (hW : ∀ u ∈ W, map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ)
    {𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : X.Over 𝒩 (X.exists_uniform_valuation_bound_of_is_algebraic D 𝔴) := by
  rw [transform_eq_unit_smul_transport]
  refine Over.exists_adjoin_coeffs_of_valuation_cover (X.weighted_submodule_action hW hH D h W.zero_mem)
    (Over.zeta (hW _ (list_sum_mem fun x hx => ?_)))
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [W.zero_mem, h l hl]

section GeneratedFunctionAlgebra
variable {π : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m}

private theorem word_sum_map (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    norm_sum_le_homogeneous_card (𝔴.map fun l => (π l.1, l.2)) = π (norm_sum_le_homogeneous_card 𝔴) := by
  simp only [norm_sum_le_homogeneous_card, map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun l _ => by
    simp only [Function.comp_apply]; split_ifs <;> simp

private theorem bounded_map_comparison_under_projection (hπ : IsLieEquationProjection π) (D : ℕ) (v : weighted_polynomial_submodule_of_lattice_pairs p m) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    (X.signed_level_set_realization_2 hπ).valuation_unit_comparison_1 (X.exists_bounded_degree_map D v 𝔴) (X.exists_bounded_degree_map D (π v) (𝔴.map fun l => (π l.1, l.2))) := by
  induction 𝔴 generalizing v with
  | nil => rw [List.map_nil, exists_bounded_degree_map, exists_bounded_degree_map]; exact .tendsto_of_flat_valuation_transfer
  | cons l 𝔴 ih =>
    rw [List.map_cons]
    by_cases hl : l.2 = 0
    · rw [X.bounded_degree_map_cons D v hl, X.bounded_degree_map_cons D (π v) (l := (π l.1, l.2)) hl]; exact ih v
    · rw [X.torsion_transport_cons D v hl, X.torsion_transport_cons D (π v) (l := (π l.1, l.2)) hl, ← map_add π v l.1]
      exact ((X.transport_torsion_comparison hπ v D _).exi_104.mul (X.transport_torsion_comparison hπ (v + l.1) D _)).mul (ih (v + l.1))

private theorem span_power_comparison_under_projection (hπ : IsLieEquationProjection π) (D : ℕ) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    (X.signed_level_set_realization_2 hπ).measure_comparison_1 (X.exists_uniform_valuation_bound_of_is_algebraic D 𝔴) (X.exists_uniform_valuation_bound_of_is_algebraic D (𝔴.map fun l => (π l.1, l.2))) := by
  have c := X.bounded_map_comparison_under_projection hπ D 0 𝔴
  rw [map_zero] at c
  rw [transform_eq_unit_smul_transport, transform_eq_unit_smul_transport, word_sum_map]
  exact .exists_adjoin_coeffs_of_valuation_cover c.1 c.2 (X.transport_measure_comparison hπ _)

private def extract_weighted_indices (z : List ((weighted_polynomial_submodule_of_lattice_pairs p m × (ι → padic_matrix_set_transform p)) × ℕ)) : List (ℕ × (ι → padic_matrix_set_transform p)) :=
  z.map fun q => (q.2, q.1.2)

private theorem weighted_projection_comparison (hπ : IsLieEquationProjection π) {z : List ((weighted_polynomial_submodule_of_lattice_pairs p m × (ι → padic_matrix_set_transform p)) × ℕ)}
    (hz : ∀ q ∈ z, π (lie_preservation_equations q.2) = q.1.1.erase 0) (D : ℕ) (i : ι) :
    (X.signed_level_set_realization_2 hπ).measure_comparison_1 (X.bounded_comparison_of_total_degree (prime_coordinates_of_list p m (extract_weighted_indices z)) D i) (X.bounded_comparison_of_total_degree (z.map Prod.fst) D i) := by
  have e : ((prime_coordinates_of_list p m (extract_weighted_indices z)).at i).map (fun l => (π l.1, l.2)) =
      (prime_power_coordinate_family.at (z.map Prod.fst) i).map fun l => (l.1.erase 0, l.2) := by
    simp only [prime_coordinates_of_list, extract_weighted_indices, prime_power_coordinate_family.at, List.map_map]
    exact List.map_congr_left fun q hq => by simp [hz q hq]
  have c := X.span_power_comparison_under_projection hπ D ((prime_coordinates_of_list p m (extract_weighted_indices z)).at i)
  rw [e, X.erase_zero_invariant] at c
  exact c
end GeneratedFunctionAlgebra

private theorem extracted_weight_ne_zero {z : List ((weighted_polynomial_submodule_of_lattice_pairs p m × (ι → padic_matrix_set_transform p)) × ℕ)} (h : ∀ q ∈ z, q.2 ≠ 0) :
    ∀ l ∈ extract_weighted_indices z, l.1 ≠ 0 := fun l hl => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact h q hq

theorem total_degree_comparison_bound {𝔴 h_arg_14494 : prime_power_coordinate_family p m ι} (h : 𝔴.Perm h_arg_14494) : con_103 p (X.bounded_comparison_of_total_degree 𝔴) (X.bounded_comparison_of_total_degree h_arg_14494) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := exists_nodup_relation_lift 𝔴
  obtain ⟨z', h_loc_20426, rfl⟩ := exists_perm_of_map_perm Prod.fst h z rfl
  have eq_zero_of_pairing_vanishes_1 : ((extract_weighted_indices z).map Prod.fst).Nodup := by simpa [extract_weighted_indices, Function.comp_def] using nd
  obtain ⟨c, hc⟩ := X.degree_comparison_perm eq_zero_of_pairing_vanishes_1 (extracted_weight_ne_zero fun q hq => (hz q hq).1) (h_loc_20426.map _)
  have hz' : ∀ q ∈ z', π (lie_preservation_equations q.2) = q.1.1.erase 0 := fun q hq => (hz q (h_loc_20426.mem_iff.2 hq)).2
  exact ⟨c, hc.mono fun D hD i => Sig_100.square_corner_bounds_transfer_1 (X.weighted_projection_comparison hπ (fun q hq => (hz q hq).2) D i)
    (X.weighted_projection_comparison hπ hz' D i) (hD i)⟩

theorem padic_bounded_level (𝔴 : prime_power_coordinate_family p m ι) : signed_level_condition (X.padic_value_prime_zpow 0) p (X.bounded_comparison_of_total_degree 𝔴) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := exists_nodup_relation_lift 𝔴
  have eq_zero_of_pairing_vanishes_1 : ((extract_weighted_indices z).map Prod.fst).Nodup := by simpa [extract_weighted_indices, Function.comp_def] using nd
  obtain ⟨c, hc⟩ := X.signed_level_degree_bound eq_zero_of_pairing_vanishes_1 (extracted_weight_ne_zero fun q hq => (hz q hq).1)
  have cp := X.weighted_projection_comparison hπ fun q hq => (hz q hq).2
  refine ⟨c, hc.mono fun D hD i f hf hper => ?_⟩
  have cf := X.transport_projection_comparison hπ 0 f
  rw [map_zero, X.transport_zero] at cf
  exact Sig_100.matrix_norm_scaling_transfer cf (cp D i) (cp D i) (hD i f hf hper)
end EquivariantPrimeFamily

end Ari_102.Pri_101
