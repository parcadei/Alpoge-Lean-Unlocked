module

public import P.EightLeLevel_M25942
public import P.WeightedFinsetEstimate_M72677
import P.RatioMultiplierMono_M87874

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.PolynomialMeasure_7
open Fin_101 int_102

section Cube
variable {B : Type} [Fintype B]
def mem_of_coordinate_extension (B : Type) (x y : ℝ) : Set (B → ℝ) := Set.pi Set.univ fun _ => Set.Icc x y

omit [Fintype B] in
theorem mem_integer_box_iff_1 {x y : ℝ} {v : B → ℝ} : v ∈ mem_of_coordinate_extension B x y ↔ ∀ β, x ≤ v β ∧ v β ≤ y := by
  simp only [mem_of_coordinate_extension, Set.mem_univ_pi, Set.mem_Icc]

theorem measurable_set_coordinate_extension (x y : ℝ) : MeasurableSet (mem_of_coordinate_extension B x y) := .univ_pi fun _ => measurableSet_Icc

theorem volume_coordinate_box_1 {x y : ℝ} (h : x ≤ y) : volume.real (mem_of_coordinate_extension B x y) = (y - x) ^ Fintype.card B := by
  rw [mem_of_coordinate_extension, Set.pi_univ_Icc, measureReal_def, Real.volume_Icc_pi_toReal (fun _ => h), Finset.prod_const,
    Finset.card_univ]
end Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : LocalMatrixApproximation dep)

abbrev relation_term_weight (β : PolynomialElimination_2.RelationTerm dep) : ℝ := (S.p : ℝ) ^ β.1.2

theorem one_le_relation_weight (β : PolynomialElimination_2.RelationTerm dep) : 1 ≤ relation_term_weight S β :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)

theorem ultrascale_bounds : 100 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε + 100 * S.P.ε ≤ 1 := by linarith [S.ok.epsilon_le_one_div_hundred]

theorem card_mul_bound_nonneg : 0 ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le

theorem epsilon_le_one_div_hundred : S.P.ε ≤ 1 / 100 := by linarith [ultrascale_bounds S, card_mul_bound_nonneg S]

theorem hundred_mul_delta_le : 100 * S.P.Δ ≤ S.P.N := by
  have := mul_le_mul_of_nonneg_right (epsilon_le_one_div_hundred S) S.period_index_pos.le
  linarith [S.ok.discriminant_eq]

theorem complexity_lt_weight_ratio_add_one {t d : PolynomialElimination_2.RelationTerm dep → ℕ} (h : d ∈ S.exists_uniform_bound_of_small_sq_integral t) (β : PolynomialElimination_2.RelationTerm dep) :
    t β / relation_term_weight S β ≤ S.bounded_complexity_of_uniform_implication d β ∧ S.bounded_complexity_of_uniform_implication d β < t β / relation_term_weight S β + 1 := by
  obtain ⟨low, high⟩ := S.mem_cell_iff_scaled_bounds.1 h β
  refine ⟨low, high.trans_le ?_⟩
  rw [add_div]
  exact add_le_add le_rfl ((div_le_one (one_pos.trans_le (one_le_relation_weight S β))).2 (one_le_relation_weight S β))

def modular_pairs (a : ℝ) : Set (PolynomialElimination_2.RelationTerm dep → ℕ) := ⋃ t ∈ eli_100 (relation_term_weight S) a S.P.Δ, S.exists_uniform_bound_of_small_sq_integral t

variable {S} {a : ℝ}

theorem exists_normalized_degree_in_interval {d : PolynomialElimination_2.RelationTerm dep → ℕ} : d ∈ modular_pairs S a ↔ ∀ β, ∃ t : ℕ, d β / S.p ^ S.exists_continuous_polynomial_divided_difference = t ∧
    a ≤ t / (S.p : ℝ) ^ β.1.2 ∧ t / (S.p : ℝ) ^ β.1.2 < a + S.P.Δ := by
  simp only [modular_pairs, Set.mem_iUnion, mem_combined_iff (one_le_relation_weight S), exists_prop]
  exact ⟨fun ⟨t, ht, hd⟩ β => ⟨t β, hd β, ht β⟩, fun h => by
    choose t ht using h
    exact ⟨t, fun β => (ht β).2, fun β => (ht β).1⟩⟩

theorem modular_pair_bounds {d : PolynomialElimination_2.RelationTerm dep → ℕ} (h : d ∈ modular_pairs S a) (β : PolynomialElimination_2.RelationTerm dep) :
    a ≤ S.bounded_complexity_of_uniform_implication d β ∧ S.bounded_complexity_of_uniform_implication d β < a + S.P.Δ + 1 := by
  simp only [modular_pairs, Set.mem_iUnion, mem_combined_iff (one_le_relation_weight S), exists_prop] at h
  obtain ⟨t, ht, hd⟩ := h
  have mab_100 := complexity_lt_weight_ratio_add_one S hd β
  constructor <;> linarith [(ht β).1, (ht β).2]

theorem mem_modular_pairs_of_bounds {d : PolynomialElimination_2.RelationTerm dep → ℕ} (h : ∀ β, a + 1 ≤ S.bounded_complexity_of_uniform_implication d β ∧ S.bounded_complexity_of_uniform_implication d β < a + S.P.Δ) :
    d ∈ modular_pairs S a := by
  have own : d ∈ S.exists_uniform_bound_of_small_sq_integral fun β => d β / S.p ^ S.exists_continuous_polynomial_divided_difference := fun _ => rfl
  refine exists_normalized_degree_in_interval.2 fun β => ⟨_, rfl, ?_⟩
  have mab_100 := complexity_lt_weight_ratio_add_one S own β
  constructor <;> linarith [(h β).1, (h β).2]

theorem eventual_intersection_bound {Z : S.m.N.Sub Unit} (h : S.m.a.G.GradedWittAction Z) :
    eta_100 (Z ⊓ S.m.a.G.fg_adjoin_and_is_transcendence_basis (modular_pairs S a)) = ∑ t ∈ eli_100 (relation_term_weight S) a S.P.Δ, eta_100 (Z ⊓ S.one_le_valuation_of_integral_ratios t) :=
  h.intersection_multiplier_eq_sum _ _ fun _ _ _ _ eva_108 => Set.disjoint_left.2 fun _ hd hd' =>
    eva_108 (funext fun β => (hd β).symm.trans (hd' β))

theorem cell_bound_eq_measure_real {E : Set (Ari_100 (PolynomialElimination_2.RelationTerm dep))} (hE : MeasurableSet E) :
    eta_100 (S.X.C.cell E) = (admissible_polynomial_family_estimate (transform_germ_unique dep) S.κ).real E := by
  rw [← S.X.law, ← S.X.C.val_cell E hE, val_eq_ratio_multiplier]

theorem modular_pairs_le_outer_cell : S.m.a.G.fg_adjoin_and_is_transcendence_basis (modular_pairs S a) ≤
    S.m.lift (S.X.C.cell (S.P.admissible_function_families (mem_of_coordinate_extension _ (a - 2) (a + S.P.Δ + 3)))) := by
  refine S.m.a.G.functional_sub_le_of_replacement fun d hd => (S.m.singleton_le_lift_cell d).trans (S.m.mono ?_)
  refine S.X.C.cell_mono_of_ae_le (S.P.measurable_set_bounded_product_ring.inter ?_) (S.P.measurable_set_prime_transform (measurable_set_coordinate_extension _ _))
    (LE.le.eventuallySubset fun ω hω => ⟨hω.1.1, mem_integer_box_iff_1.2 fun β => ?_⟩)
  · rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le
      (((measurable_pi_apply β).comp S.P.measurable_coordinates).sub_const _).abs measurable_const
  · have mab_100 := abs_le.1 (hω.2 β)
    have h_loc_17371 := modular_pair_bounds hd β
    constructor <;> linarith

theorem inner_cell_le_modular_pairs : S.m.lift (S.X.C.cell (S.P.admissible_function_families (mem_of_coordinate_extension _ (a + 3) (a + S.P.Δ - 3)))) ≤
    S.m.a.G.fg_adjoin_and_is_transcendence_basis (modular_pairs S a) := by
  refine (S.m.lift_cell_le _ (S.P.measurable_set_prime_transform (measurable_set_coordinate_extension _ _))).trans (S.m.a.G.span_mono_of_nonzero_mem ?_)
  rintro d ⟨ω, hω, hd⟩ -
  refine mem_modular_pairs_of_bounds fun β => ?_
  have mab_100 := abs_le.1 (hd β)
  have h_loc_10968 := mem_integer_box_iff_1.1 hω.1.2 β
  constructor <;> linarith

theorem inner_extension_subset_bounded_ring (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    S.P.admissible_function_families (mem_of_coordinate_extension (PolynomialElimination_2.RelationTerm dep) (a + 3) (a + S.P.Δ - 3)) ⊆ S.P.BoundedProductRing := by
  refine fun ω hω => ⟨hω.1, fun β => ?_⟩
  have level := hω.1 β
  have h_loc_10968 := mem_integer_box_iff_1.1 hω.2 β
  simp only [HomogeneousEliminationData.y, elliptic_quotient_parameter] at level h_loc_10968
  constructor <;> linarith [S.eight_le_delta, S.ok.five_mul_le_radius, S.period_index_pos]

theorem card_mul_bound_le_lift {E : Set (Ari_100 (PolynomialElimination_2.RelationTerm dep))} (hE : MeasurableSet E) (h : E ⊆ S.P.BoundedProductRing) :
    (admissible_polynomial_family_estimate (transform_germ_unique dep) S.κ).real E ≤ eta_100 (S.m.lift (S.X.C.cell E)) := by
  have base_field_image : E ∩ S.P.represents_uniformized_map = E := Set.inter_eq_left.2 fun ω hω β => ⟨((h hω).1 β).1, ((h hω).2 β).1⟩
  have h_loc_11699 : E ∩ (S.P.represents_uniformized_map \ S.P.BoundedProductRing) = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 (h hω.1)
  have := S.m.value_le_lift (S.X.C.cell E)
  rwa [TranslatedThresholdFamily.M, TranslatedThresholdFamily.matrix_submodule, ← S.X.C.cell_inter _ _ hE S.P.measurable_set_arithmetic_family,
    ← S.X.C.cell_inter _ _ hE (S.P.measurable_set_arithmetic_family.diff S.P.measurable_set_bounded_product_ring), base_field_image, h_loc_11699, S.X.C.cell_empty, bottom_weight_eq_zero,
    sub_zero, cell_bound_eq_measure_real hE] at this

theorem germ_error_bound {E : Set (Ari_100 (PolynomialElimination_2.RelationTerm dep))} (hE : MeasurableSet E) : eta_100 (S.m.lift (S.X.C.cell E)) ≤
    (admissible_polynomial_family_estimate (transform_germ_unique dep) S.κ).real E + S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) := by
  have h₁ := S.m.multiplier_le_cubic (S.X.C.cell E)
  have h₂ : eta_100 (S.X.C.cell E ⊓ S.X.M S.P) ≤ eta_100 (S.X.C.cell E) := ratio_multiplier_mono inf_le_left
  linarith [subspace_measure_nonneg_1 (S.X.C.cell E ⊓ S.X.matrix_submodule S.P), cell_bound_eq_measure_real (S := S) hE]

theorem relation_measure_bound (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) : eta_100 (S.m.a.G.fg_adjoin_and_is_transcendence_basis (modular_pairs S a)) ≤
    (1 + (13 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) := by
  have hΔ := S.eight_le_delta
  have hb := ultrascale_bounds S
  have hb₀ := card_mul_bound_nonneg S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.measurable_box_condition_1 (mem_of_coordinate_extension _ (a - 2) (a + S.P.Δ + 3)) (measurable_set_coordinate_extension _ _) fun x hx β => by
    constructor <;> linarith [(mem_integer_box_iff_1.1 hx β).1, (mem_integer_box_iff_1.1 hx β).2, hundred_mul_delta_le S])).2
  have side : (S.P.Δ + 5) ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) ≤ _ :=
    add_pow_le_linear_error (ε := S.P.ε) (by linarith) (by norm_num) hε.le (by linarith [S.ok.exi_138]) (by linarith)
  rw [volume_coordinate_box_1 (by linarith), show a + S.P.Δ + 3 - (a - 2) = S.P.Δ + 5 by ring] at flat
  have len := (ratio_multiplier_mono (modular_pairs_le_outer_cell (a := a))).trans (germ_error_bound (S.P.measurable_set_prime_transform (measurable_set_coordinate_extension _ _)))
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 + 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε by linarith)
  have h₂ : (1 + 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) * (1 + 2 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) + S.P.ε ^ 2 ≤
      1 + (13 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + 1) * S.P.ε := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]

theorem modular_pairs_ratio_bound_1 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    (1 - (13 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) ≤
      eta_100 (S.m.a.G.fg_adjoin_and_is_transcendence_basis (modular_pairs S a)) := by
  have hΔ := S.eight_le_delta
  have hb := ultrascale_bounds S
  have hb₀ := card_mul_bound_nonneg S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.measurable_box_condition_1 (mem_of_coordinate_extension _ (a + 3) (a + S.P.Δ - 3)) (measurable_set_coordinate_extension _ _) fun x hx β => by
    constructor <;> linarith [(mem_integer_box_iff_1.1 hx β).1, (mem_integer_box_iff_1.1 hx β).2, hundred_mul_delta_le S])).1
  have side : _ ≤ (S.P.Δ - 6) ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) :=
    linear_error_le_sub_pow (ε := S.P.ε) _ (by linarith) (by linarith) (by linarith [S.ok.exi_138])
  rw [volume_coordinate_box_1 (by linarith), show a + S.P.Δ - 3 - (a + 3) = S.P.Δ - 6 by ring] at flat
  have len := (card_mul_bound_le_lift (S.P.measurable_set_prime_transform (measurable_set_coordinate_extension _ _)) (inner_extension_subset_bounded_ring ha ha')).trans
    (ratio_multiplier_mono inner_cell_le_modular_pairs)
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 - 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε by linarith)
  have h₂ : 1 - (13 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + 1) * S.P.ε ≤
      (1 - 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) * (1 - Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]

end Ari_102.Pri_101.prime_power_bound_condition.PolynomialMeasure_7
