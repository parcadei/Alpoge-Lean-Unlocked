module

public import P.ScaledTransferNonzero_M98607
public import P.UpZero_M03842

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.polynomial_specialization_condition

abbrev polynomial_matrix_configuration (I : Finset indexed_three_by_three_matrix) : Type := {x : configuration_space indexed_three_by_three_matrix // configuration_constraint I x}
abbrev local_measure_estimate (I : Finset indexed_three_by_three_matrix) : Type := {p : configuration_space indexed_three_by_three_matrix × ℝ // configuration_constraint I p.1 ∧ 0 < configuration_weight_3 I p.1}
abbrev mem_valuation_relation_of_basis_power (I : Finset indexed_three_by_three_matrix) : Type := polynomial_matrix_configuration I ⊕ local_measure_estimate I

open Classical in
def indexed_field_value (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) : mem_valuation_relation_of_basis_power I :=
  .inl (if h : configuration_constraint I x then ⟨x, h⟩ else ⟨configuration_space.exists_bounded_local_ideal_expansion, configuration_constraint_local_ideal_expansion I⟩)

open Classical in
def configuration_valuation (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) (b : ℝ) : mem_valuation_relation_of_basis_power I :=
  if h : configuration_constraint I x ∧ 0 < configuration_weight_3 I x then .inr ⟨(x, b), h⟩ else indexed_field_value I configuration_space.exists_bounded_local_ideal_expansion

variable {F F' : Flat} {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix}

theorem indexed_field_value_formula (hx : configuration_constraint I x) : indexed_field_value I x = .inl ⟨x, hx⟩ := by
  rw [indexed_field_value, dif_pos hx]

theorem configuration_index_of_positive_weight (hx : configuration_constraint I x) (hσ : 0 < configuration_weight_3 I x) (b : ℝ) :
    configuration_valuation I x b = .inr ⟨(x, b), hx, hσ⟩ := by
  rw [configuration_valuation, dif_pos ⟨hx, hσ⟩]

abbrev sub_100 : Type := ℕ × ℕ × ℕ
abbrev paired_bounds_of_parity_reduction : Ultrafilter sub_100 := iterated_finite_family_bound bounded_polynomial_field_transfer (iterated_finite_family_bound bounded_polynomial_field_transfer bounded_polynomial_field_transfer)
abbrev paired_bounds_of_iterate_le : Ultrafilter (ℕ × sub_100) := iterated_finite_family_bound bounded_polynomial_field_transfer paired_bounds_of_parity_reduction

theorem eventually_parity_reduction {p : sub_100 → Prop}
    (h : ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (bounded_polynomial_field_transfer : Filter ℕ), p (n, Ξ, j)) :
    ∀ᶠ σ in (paired_bounds_of_parity_reduction : Filter sub_100), p σ :=
  eventually_product_iff.2 <| h.filter_mono transfer_filter_le_at_top |>.mono fun _ hn =>
    eventually_product_iff.2 (hn.filter_mono transfer_filter_le_at_top)

theorem eventually_iterate_bound {p : ℕ × sub_100 → Prop}
    (h : ∀ m, ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (bounded_polynomial_field_transfer : Filter ℕ), p (m, n, Ξ, j)) :
    ∀ᶠ z in (paired_bounds_of_iterate_le : Filter (ℕ × sub_100)), p z :=
  eventually_product_iff.2 (.of_forall fun m => eventually_parity_reduction (h m))

theorem tendsto_parity_projection : Tendsto (fun σ : sub_100 => σ.2.2) paired_bounds_of_parity_reduction bounded_polynomial_field_transfer :=
  (tendsto_iterated_snd bounded_polynomial_field_transfer bounded_polynomial_field_transfer).comp (tendsto_iterated_snd _ _)

theorem tendsto_local_bound_projection : Tendsto (fun z : ℕ × sub_100 => z.2.2.2) paired_bounds_of_iterate_le bounded_polynomial_field_transfer :=
  tendsto_parity_projection.comp (tendsto_iterated_snd _ _)

theorem tendsto_parity_projection_at_top : Tendsto (fun σ : sub_100 => σ.2.2) paired_bounds_of_parity_reduction atTop :=
  tendsto_parity_projection.mono_right transfer_filter_le_at_top

theorem tendsto_paired_parameter_at_top : Tendsto (fun z : ℕ × sub_100 => z.2.2.2) paired_bounds_of_iterate_le atTop :=
  tendsto_local_bound_projection.mono_right transfer_filter_le_at_top

theorem eventually_card_le_local_bound (I : Finset indexed_three_by_three_matrix) :
    ∀ᶠ z in (paired_bounds_of_iterate_le : Filter (ℕ × sub_100)), #I ≤ z.2.2.2 :=
  tendsto_paired_parameter_at_top.eventually_ge_atTop _

theorem pow_mul_aeval_mem (m : ℕ) : (1 / (m + 1) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by simp)⟩

def local_valuation_transfer (F : Flat) (I : Finset indexed_three_by_three_matrix) (p : local_measure_estimate I) (σ : sub_100) : Moc_101 (CMFieldProperties_1 I σ.2.2) :=
  flat_local_transfer_1 F I p.1.1 p.1.2 (1 / (σ.1 + 1)) σ.2.1 σ.2.2

def pro_100 (F : Flat) (I : Finset indexed_three_by_three_matrix) : mem_valuation_relation_of_basis_power I → ∀ z : ℕ × sub_100, Moc_101 (CMFieldProperties_1 I z.2.2.2)
  | .inl y, z => configuration_valuation_transfer I z.2.2.2 y
  | .inr p, z => ideal_height_bound_of_extension (local_valuation_transfer F I) p z

def flat_local_transfer (F : Flat) (I : Finset indexed_three_by_three_matrix) (c : mem_valuation_relation_of_basis_power I) (z : ℕ × sub_100) : Moc_101 (CMFieldProperties_1 I z.2.2.2) :=
  (pro_100 F I c z).flat_condition_transpose

theorem indexed_value_transfer (hx : configuration_constraint I x) (z : ℕ × sub_100) : pro_100 F I (indexed_field_value I x) z = configuration_valuation_transfer I z.2.2.2 x := by
  rw [indexed_field_value_formula hx]; rfl

theorem configuration_transfer_equiv (hx : configuration_constraint I x) (z : ℕ × sub_100) :
    (flat_local_transfer F I (indexed_field_value I x) z).Eqv (configuration_valuation_transfer I z.2.2.2 x) := by
  rw [flat_local_transfer, indexed_value_transfer hx]; exact valuation_transfer_equiv_transpose

theorem integral_polynomial_data_of_expansion (z : ℕ × sub_100) : (pro_100 F I (indexed_field_value I configuration_space.exists_bounded_local_ideal_expansion) z).Int_103 := by
  rw [indexed_value_transfer (configuration_constraint_local_ideal_expansion I)]; exact configuration_integral_poly_data

theorem integral_polynomial_data_of_configuration (z : ℕ × sub_100) : (flat_local_transfer F I (indexed_field_value I configuration_space.exists_bounded_local_ideal_expansion) z).Int_103 :=
  have h := configuration_transfer_equiv (F := F) (configuration_constraint_local_ideal_expansion I) z
  ⟨h.1.trans configuration_integral_poly_data.1, configuration_integral_poly_data.2.trans h.2⟩

theorem flat_transfer_transpose (c : mem_valuation_relation_of_basis_power I) (z : ℕ × sub_100) : (flat_local_transfer F I c z).flat_condition_transpose = pro_100 F I c z :=
  edge_swap_involutive _

theorem parity_filter_finite_set_condition : transfer_filter_condition (paired_bounds_of_parity_reduction : Filter sub_100) (local_valuation_transfer F I) := fun p =>
  ⟨3, eventually_parity_reduction <| .of_forall fun n => .of_forall fun Ξ =>
    (eventually_transfer_bound (F := F) (I := I) (x := p.1.1) (b := p.1.2) (pow_mul_aeval_mem n).1.le Ξ).filter_mono
      transfer_filter_le_at_top |>.mono fun _ hj => hj.trans (by linarith [(pow_mul_aeval_mem n).2])⟩

theorem binary_lattice_criterion_holds : binary_lattice_criterion (paired_bounds_of_iterate_le : Filter (ℕ × sub_100)) (pro_100 F I)
  | .inl y => (valuation_cover_tendsto_zero I y).comp tendsto_paired_parameter_at_top
  | .inr p => parity_filter_finite_set_condition.adapted_family_of_lift p

theorem binary_lattice_transfer : binary_lattice_criterion (paired_bounds_of_iterate_le : Filter (ℕ × sub_100)) (flat_local_transfer F I) := fun c =>
  (binary_lattice_criterion_holds c).congr fun _ => (Moc_101.cover_transpose _).symm

theorem projective_generator_weight_nonpos (hF : F.finsupp_integer_weight_compatibility) (p : local_measure_estimate I) :
    ∀ᶠ z in (paired_bounds_of_iterate_le : Filter (ℕ × sub_100)), (pro_100 F I (.inr p) z).local_exponent_sum_sub_correction F ≤ 0 :=
  (eventually_card_le_local_bound I).mono fun z hz => (scaled_weight_bound_eq_zero hF (pow_mul_aeval_mem z.1).1.le _ hz).le

theorem configuration_transfer_estimate_1 (hF : F.finsupp_integer_weight_compatibility) (k : mem_valuation_relation_of_basis_power I) : ∃ y, configuration_constraint I y ∧
    ∀ᶠ z in (paired_bounds_of_iterate_le : Filter (ℕ × sub_100)),
    ∀ u, (exi_114 1 (pro_100 F I k z) u).ex F 1 ≤ (exi_114 1 (configuration_valuation_transfer I z.2.2.2 y) u).ex F 1 := by
  rcases k with y | p
  · exact ⟨y, y.2, .of_forall fun _ _ => le_rfl⟩
  · exact ⟨_, configuration_constraint_local_ideal_expansion I, (projective_generator_weight_nonpos hF p).mono fun _ hz u => (trace_ex_le_curried one_pos hz u).trans
      ((interpolate_congr configuration_integral_poly_data.2 (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix u)).ex_le_exp_mul F one_pos)⟩

theorem flat_transfer_uniform_bound (hm : flat_compatible F F') (hF : F.finsupp_integer_weight_compatibility) (hF' : F'.finsupp_integer_weight_compatibility) (c k : mem_valuation_relation_of_basis_power I) :
    ∃ B : ℝ, ∀ᶠ z in (paired_bounds_of_iterate_le : Filter (ℕ × sub_100)),
    (exi_114 1 (pro_100 F I k z) (flat_local_transfer F' I c z)).ex F 1 ≤ B := by
  obtain ⟨y, hy, hk⟩ := configuration_transfer_estimate_1 hF k
  obtain ⟨y', hy', hc⟩ := configuration_transfer_estimate_1 hF' c
  obtain ⟨B, hB⟩ := configuration_transfer_bound F' hy hy' one_pos
  refine ⟨B, ?_⟩
  filter_upwards [hk, hc, tendsto_paired_parameter_at_top.eventually hB] with z h1 h2 h3
  refine (h1 _).trans <| (trace_ex_transpose hm (configuration_valuation_transfer I z.2.2.2 y) (pro_100 F' I c z)).trans_le <|
    (h2 _).trans <| (trace_exponent_independent one_pos ⟨Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _, Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _⟩ valuation_transfer_equiv_transpose).trans_le h3

abbrev flat_relation (F F' : Flat) (I : Finset indexed_three_by_three_matrix) (r : FinitelyGeneratedRelAlgClosedBase (mem_valuation_relation_of_basis_power I) (mem_valuation_relation_of_basis_power I)) : Prop :=
  flat_valuation_transfer F (paired_bounds_of_iterate_le : Filter (ℕ × sub_100)) 1 (flat_local_transfer F' I) (pro_100 F I) r

theorem exists_flat_relation_with_norm_scaling (hm : flat_compatible F F') (hF : F.finsupp_integer_weight_compatibility) (hF' : F'.finsupp_integer_weight_compatibility) (I : Finset indexed_three_by_three_matrix) :
    ∃ r, flat_relation F F' I r ∧ r.MatrixNormScaling :=
  eventually_trace_bounded F paired_bounds_of_iterate_le one_pos _ _ binary_lattice_transfer binary_lattice_criterion_holds fun c k => flat_transfer_uniform_bound hm hF hF' c k

theorem flat_relation.flat_condition_transpose (hm : flat_compatible F F') {r : FinitelyGeneratedRelAlgClosedBase (mem_valuation_relation_of_basis_power I) (mem_valuation_relation_of_basis_power I)} (h : flat_relation F F' I r) :
    flat_relation F' F I r.flat_condition_transpose := by
  have h' : flat_valuation_transfer F' (paired_bounds_of_iterate_le : Filter (ℕ × sub_100)) 1 (flat_local_transfer F I) (fun c z => (flat_local_transfer F' I c z).flat_condition_transpose)
    r.flat_condition_transpose := flat_valuation_transfer.flat_condition_transpose hm @h
  rwa [funext₂ flat_transfer_transpose] at h'

end Ari_102.FiniteConfigurations.polynomial_specialization_condition
