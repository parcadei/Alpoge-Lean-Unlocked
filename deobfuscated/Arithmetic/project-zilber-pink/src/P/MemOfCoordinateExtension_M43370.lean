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
theorem mem_integer_box_iff_1 {x y : ℝ} {v : B → ℝ} : v ∈ mem_of_coordinate_extension B x y ↔ ∀ β, x ≤ v β ∧ v β ≤ y :=
  Set.mem_univ_pi.trans <| forall_congr' fun _ => Set.mem_Icc

theorem measurable_set_coordinate_extension (x y : ℝ) : MeasurableSet (mem_of_coordinate_extension B x y) :=
  .univ_pi fun _ => measurableSet_Icc

theorem volume_coordinate_box_1 {x y : ℝ} (h : x ≤ y) : volume.real (mem_of_coordinate_extension B x y) = (y - x) ^ Fintype.card B := by
  simp [mem_of_coordinate_extension, measureReal_def, Set.pi_univ_Icc, Real.volume_Icc_pi_toReal fun _ => h]
end Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : LocalMatrixApproximation dep)

abbrev relation_term_weight (β : PolynomialElimination_2.RelationTerm dep) : ℝ := (S.p : ℝ) ^ β.1.2

theorem one_le_relation_weight (β : PolynomialElimination_2.RelationTerm dep) : 1 ≤ relation_term_weight S β :=
  one_le_pow₀ (by exact_mod_cast S.hp.out.one_lt.le)

theorem ultrascale_bounds : 100 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε + 100 * S.P.ε ≤ 1 := by
  linarith [S.ok.epsilon_le_one_div_hundred]

theorem card_mul_bound_nonneg : 0 ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε := by
  have := S.ok.ε_pos; positivity

theorem epsilon_le_one_div_hundred : S.P.ε ≤ 1 / 100 := by
  linarith [ultrascale_bounds S, card_mul_bound_nonneg S]

theorem hundred_mul_delta_le : 100 * S.P.Δ ≤ S.P.N := by
  nlinarith [epsilon_le_one_div_hundred S, S.period_index_pos, S.ok.discriminant_eq]

theorem complexity_lt_weight_ratio_add_one {t d : PolynomialElimination_2.RelationTerm dep → ℕ} (h : d ∈ S.exists_uniform_bound_of_small_sq_integral t) (β : PolynomialElimination_2.RelationTerm dep) :
    t β / relation_term_weight S β ≤ S.bounded_complexity_of_uniform_implication d β ∧ S.bounded_complexity_of_uniform_implication d β < t β / relation_term_weight S β + 1 := by
  obtain ⟨h₁, h₂⟩ := S.mem_cell_iff_scaled_bounds.1 h β
  refine ⟨h₁, h₂.trans_le ?_⟩
  rw [add_div]
  gcongr
  exact div_le_one_of_le₀ (one_le_relation_weight S β) (by positivity)

def modular_pairs (a : ℝ) : Set (PolynomialElimination_2.RelationTerm dep → ℕ) := ⋃ t ∈ eli_100 (relation_term_weight S) a S.P.Δ, S.exists_uniform_bound_of_small_sq_integral t

variable {S} {a : ℝ}

theorem modular_pair_bounds {d : PolynomialElimination_2.RelationTerm dep → ℕ} (h : d ∈ modular_pairs S a)
    (β : PolynomialElimination_2.RelationTerm dep) :
    a ≤ S.bounded_complexity_of_uniform_implication d β ∧ S.bounded_complexity_of_uniform_implication d β < a + S.P.Δ + 1 := by
  obtain ⟨t, ht, hd⟩ := Set.mem_iUnion₂.1 h
  have := (mem_combined_iff (one_le_relation_weight S)).1 ht β
  have := complexity_lt_weight_ratio_add_one S hd β
  constructor <;> linarith

theorem mem_modular_pairs_of_bounds {d : PolynomialElimination_2.RelationTerm dep → ℕ}
    (h : ∀ β, a + 1 ≤ S.bounded_complexity_of_uniform_implication d β ∧ S.bounded_complexity_of_uniform_implication d β < a + S.P.Δ) :
    d ∈ modular_pairs S a := by
  have own : d ∈ S.exists_uniform_bound_of_small_sq_integral fun β => d β / S.p ^ S.exists_continuous_polynomial_divided_difference := fun _ => rfl
  refine Set.mem_iUnion₂.2 ⟨_, (mem_combined_iff (one_le_relation_weight S)).2 fun β => ?_, own⟩
  have := complexity_lt_weight_ratio_add_one S own β
  have := h β
  constructor <;> linarith

theorem eventual_intersection_bound {Z : S.m.N.Sub Unit} (h : S.m.a.G.GradedWittAction Z) :
    eta_100 (Z ⊓ S.m.a.G.fg_adjoin_and_is_transcendence_basis (modular_pairs S a)) = ∑ t ∈ eli_100 (relation_term_weight S) a S.P.Δ, eta_100 (Z ⊓ S.one_le_valuation_of_integral_ratios t) :=
  h.intersection_multiplier_eq_sum _ _ fun _ _ _ _ ne => Set.disjoint_left.2 fun _ h₁ h₂ =>
    ne <| funext fun β => (h₁ β).symm.trans (h₂ β)

theorem cell_bound_eq_measure_real {E : Set (Ari_100 (PolynomialElimination_2.RelationTerm dep))} (hE : MeasurableSet E) :
    eta_100 (S.X.C.cell E) = (admissible_polynomial_family_estimate (transform_germ_unique dep) S.κ).real E := by
  rw [← S.X.law, ← S.X.C.val_cell E hE, val_eq_ratio_multiplier]

theorem modular_pairs_le_outer_cell : S.m.a.G.fg_adjoin_and_is_transcendence_basis (modular_pairs S a) ≤
    S.m.lift (S.X.C.cell (S.P.admissible_function_families (mem_of_coordinate_extension _ (a - 2) (a + S.P.Δ + 3)))) := by
  refine S.m.a.G.functional_sub_le_of_replacement fun d hd => (S.m.singleton_le_lift_cell d).trans <| S.m.mono <| S.X.C.cell_mono_of_ae_le ?_
    (S.P.measurable_set_prime_transform (measurable_set_coordinate_extension _ _)) <| LE.le.eventuallySubset fun ω hω =>
      ⟨hω.1.1, mem_integer_box_iff_1.2 fun β => ?_⟩
  · simp only [Set.ofPred_forall]
    exact S.P.measurable_set_bounded_product_ring.inter <| .iInter fun β => measurableSet_le
      (((measurable_pi_apply β).comp S.P.measurable_coordinates).sub_const _).abs measurable_const
  · have := abs_le.1 (hω.2 β)
    have := modular_pair_bounds hd β
    constructor <;> linarith

theorem inner_cell_le_modular_pairs : S.m.lift (S.X.C.cell (S.P.admissible_function_families (mem_of_coordinate_extension _ (a + 3) (a + S.P.Δ - 3)))) ≤
    S.m.a.G.fg_adjoin_and_is_transcendence_basis (modular_pairs S a) := by
  refine (S.m.lift_cell_le _ (S.P.measurable_set_prime_transform (measurable_set_coordinate_extension _ _))).trans <|
    S.m.a.G.span_mono_of_nonzero_mem fun d ⟨ω, hω, hd⟩ _ => mem_modular_pairs_of_bounds fun β => ?_
  have := abs_le.1 (hd β)
  have := mem_integer_box_iff_1.1 hω.1.2 β
  constructor <;> linarith

theorem inner_extension_subset_bounded_ring (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    S.P.admissible_function_families (mem_of_coordinate_extension (PolynomialElimination_2.RelationTerm dep) (a + 3) (a + S.P.Δ - 3)) ⊆ S.P.BoundedProductRing := by
  refine fun ω hω => ⟨hω.1, fun β => ?_⟩
  have := hω.1 β
  have := mem_integer_box_iff_1.1 hω.2 β
  simp only [HomogeneousEliminationData.y, elliptic_quotient_parameter] at *
  constructor <;> linarith [S.eight_le_delta, S.ok.five_mul_le_radius, S.period_index_pos]

theorem card_mul_bound_le_lift {E : Set (Ari_100 (PolynomialElimination_2.RelationTerm dep))} (hE : MeasurableSet E)
    (h : E ⊆ S.P.BoundedProductRing) :
    (admissible_polynomial_family_estimate (transform_germ_unique dep) S.κ).real E ≤ eta_100 (S.m.lift (S.X.C.cell E)) := by
  have := S.m.value_le_lift (S.X.C.cell E)
  rwa [TranslatedThresholdFamily.M, TranslatedThresholdFamily.matrix_submodule, ← S.X.C.cell_inter _ _ hE S.P.measurable_set_arithmetic_family,
    ← S.X.C.cell_inter _ _ hE (S.P.measurable_set_arithmetic_family.diff S.P.measurable_set_bounded_product_ring),
    (Set.inter_eq_left.2 fun ω hω β => ⟨((h hω).1 β).1, ((h hω).2 β).1⟩ : E ∩ S.P.represents_uniformized_map = E),
    (Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 (h hω.1) : E ∩ (S.P.represents_uniformized_map \ S.P.BoundedProductRing) = ∅),
    S.X.C.cell_empty, bottom_weight_eq_zero, sub_zero,
    cell_bound_eq_measure_real hE] at this

theorem germ_error_bound {E : Set (Ari_100 (PolynomialElimination_2.RelationTerm dep))} (hE : MeasurableSet E) :
    eta_100 (S.m.lift (S.X.C.cell E)) ≤
      (admissible_polynomial_family_estimate (transform_germ_unique dep) S.κ).real E +
        S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) := by
  linarith [S.m.multiplier_le_cubic (S.X.C.cell E), ratio_multiplier_mono (inf_le_left : S.X.C.cell E ⊓ S.X.M S.P ≤ _),
    subspace_measure_nonneg_1 (S.X.C.cell E ⊓ S.X.matrix_submodule S.P), cell_bound_eq_measure_real (S := S) hE]

theorem relation_measure_bound (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    eta_100 (S.m.a.G.fg_adjoin_and_is_transcendence_basis (modular_pairs S a)) ≤
      (1 + (13 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + 1) * S.P.ε) *
        (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) := by
  have := S.eight_le_delta
  have := S.ok.ε_pos
  have hb := ultrascale_bounds S
  have := card_mul_bound_nonneg S
  have X : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) :=
    mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have flat := (abs_le.1 (S.ok.measurable_box_condition_1 (mem_of_coordinate_extension _ (a - 2) (a + S.P.Δ + 3)) (measurable_set_coordinate_extension _ _)
    fun x hx β => by obtain ⟨h₁, h₂⟩ := mem_integer_box_iff_1.1 hx β; constructor <;> linarith [hundred_mul_delta_le S])).2
  rw [volume_coordinate_box_1 (by linarith), show a + S.P.Δ + 3 - (a - 2) = S.P.Δ + 5 by ring] at flat
  have side := add_pow_le_linear_error (Δ := S.P.Δ) (s := 5) (n := Fintype.card (PolynomialElimination_2.RelationTerm dep))
    (by linarith) (by norm_num) S.ok.ε_pos.le (by linarith [S.ok.exi_138]) (by linarith)
  have len := (ratio_multiplier_mono (modular_pairs_le_outer_cell (a := a))).trans
    (germ_error_bound (S.P.measurable_set_prime_transform (measurable_set_coordinate_extension _ _)))
  have key : (1 + 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) *
      (1 + 2 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) + S.P.ε ^ 2 ≤
      1 + (13 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + 1) * S.P.ε := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left side (by nlinarith [S.ok.r_pos] :
    0 ≤ S.P.r * (1 + 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε)),
    mul_le_mul_of_nonneg_right key X]

theorem modular_pairs_ratio_bound_1 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    (1 - (13 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + 1) * S.P.ε) *
        (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) ≤
      eta_100 (S.m.a.G.fg_adjoin_and_is_transcendence_basis (modular_pairs S a)) := by
  have := S.eight_le_delta
  have := S.ok.ε_pos
  have hb := ultrascale_bounds S
  have := card_mul_bound_nonneg S
  have X : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) :=
    mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have flat := (abs_le.1 (S.ok.measurable_box_condition_1 (mem_of_coordinate_extension _ (a + 3) (a + S.P.Δ - 3)) (measurable_set_coordinate_extension _ _)
    fun x hx β => by obtain ⟨h₁, h₂⟩ := mem_integer_box_iff_1.1 hx β; constructor <;> linarith [hundred_mul_delta_le S])).1
  rw [volume_coordinate_box_1 (by linarith), show a + S.P.Δ - 3 - (a + 3) = S.P.Δ - 6 by ring] at flat
  have side := linear_error_le_sub_pow (Δ := S.P.Δ) (s := 6) (ε := S.P.ε)
    (Fintype.card (PolynomialElimination_2.RelationTerm dep)) (by linarith) (by linarith)
    (by linarith [S.ok.exi_138])
  have len := (card_mul_bound_le_lift (S.P.measurable_set_prime_transform (measurable_set_coordinate_extension _ _))
    (inner_extension_subset_bounded_ring ha ha')).trans (ratio_multiplier_mono (inner_cell_le_modular_pairs (a := a)))
  have key : 1 - (13 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + 1) * S.P.ε ≤
      (1 - 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) *
        (1 - Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left side (by nlinarith [S.ok.r_pos] :
    0 ≤ S.P.r * (1 - 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε)),
    mul_le_mul_of_nonneg_right key X]

end Ari_102.Pri_101.prime_power_bound_condition.PolynomialMeasure_7
