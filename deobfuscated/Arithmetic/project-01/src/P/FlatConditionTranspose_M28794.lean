module

public import P.ResidueDerivationData_M85926

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.polynomial_specialization_condition

variable {F F' : Flat} {I I' : Finset indexed_three_by_three_matrix} {r : FinitelyGeneratedRelAlgClosedBase (mem_valuation_relation_of_basis_power I × mem_valuation_relation_of_basis_power I') (mem_valuation_relation_of_basis_power I × mem_valuation_relation_of_basis_power I')}

abbrev flat_map_compatible (F F' : Flat) (I I' : Finset indexed_three_by_three_matrix) (r : FinitelyGeneratedRelAlgClosedBase (mem_valuation_relation_of_basis_power I × mem_valuation_relation_of_basis_power I') (mem_valuation_relation_of_basis_power I × mem_valuation_relation_of_basis_power I')) : Prop :=
  flat_valuation_transfer F (paired_bounds_of_iterate_le : Filter (ℕ × sub_100)) 1 (fun c z => (flat_local_transfer F' I c.1 z).mul (flat_local_transfer F' I' c.2 z))
    (fun k z => (pro_100 F I k.1 z).mul (pro_100 F I' k.2 z)) r

theorem binary_lattice_criterion_prod {S C C' : Type} {𝒰 : Filter S} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)]
    {u : C → ∀ σ, Moc_101 (𝒜 σ)} {u' : C' → ∀ σ, Moc_101 (ℬ σ)} (h : binary_lattice_criterion 𝒰 u) (h' : binary_lattice_criterion 𝒰 u') :
    binary_lattice_criterion 𝒰 fun (c : C × C') σ => (u c.1 σ).mul (u' c.2 σ) := fun c => by
  simpa only [Moc_101.combined_cover_eq_max, max_self] using (h c.1).max (h' c.2)

theorem exists_compatible_norm_scaling (hm : flat_compatible F F') (hF : F.finsupp_integer_weight_compatibility) (hF' : F'.finsupp_integer_weight_compatibility) (I I' : Finset indexed_three_by_three_matrix) :
    ∃ r, flat_map_compatible F F' I I' r ∧ r.MatrixNormScaling := by
  refine eventually_trace_bounded F paired_bounds_of_iterate_le one_pos _ _ (binary_lattice_criterion_prod binary_lattice_transfer binary_lattice_transfer)
    (binary_lattice_criterion_prod binary_lattice_criterion_holds binary_lattice_criterion_holds) fun c k => ?_
  obtain ⟨B, hB⟩ := flat_transfer_uniform_bound hm hF hF' c.1 k.1
  obtain ⟨B', hB'⟩ := flat_transfer_uniform_bound hm hF hF' c.2 k.2
  refine ⟨B * B', ?_⟩
  filter_upwards [hB, hB'] with z hB hB'
  rw [trace_factor_mul]
  exact mul_le_mul hB hB' (FiniteVariableFamily.ex_nonneg F 1 _) ((FiniteVariableFamily.ex_nonneg F 1 _).trans hB)

theorem flat_map_compatible.flat_condition_transpose (hm : flat_compatible F F') (h : flat_map_compatible F F' I I' r) : flat_map_compatible F' F I I' r.flat_condition_transpose := by
  have h' : flat_valuation_transfer F' (paired_bounds_of_iterate_le : Filter (ℕ × sub_100)) 1 (fun k z => ((pro_100 F I k.1 z).mul (pro_100 F I' k.2 z)).flat_condition_transpose)
      (fun c z => ((flat_local_transfer F' I c.1 z).mul (flat_local_transfer F' I' c.2 z)).flat_condition_transpose) r.flat_condition_transpose := flat_valuation_transfer.flat_condition_transpose hm @h
  simp only [flat_condition_transpose_mul, flat_transfer_transpose] at h'
  exact @h'

theorem flat_map_compatible.product_transfer_left (hF : F.finsupp_integer_weight_compatibility) (h : flat_map_compatible F F' I I' r) {x : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I x)
    (hσ : 0 < configuration_weight_3 I x) (b : ℝ) (k : mem_valuation_relation_of_basis_power I') : r.regular_parameter_condition (configuration_valuation I x b, k) (indexed_field_value I configuration_space.exists_bounded_local_ideal_expansion, k) := by
  rw [configuration_index_of_positive_weight hx hσ]
  exact flat_valuation_transfer.product_transfer_left F one_pos @h binary_lattice_criterion_holds (Eventually.of_forall fun z => (integral_polynomial_data_of_expansion z).2) (projective_generator_weight_nonpos hF _) k

theorem flat_map_compatible.product_transfer_right (hF : F.finsupp_integer_weight_compatibility) (h : flat_map_compatible F F' I I' r) {x : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I' x)
    (hσ : 0 < configuration_weight_3 I' x) (b : ℝ) (k : mem_valuation_relation_of_basis_power I) : r.regular_parameter_condition (k, configuration_valuation I' x b) (k, indexed_field_value I' configuration_space.exists_bounded_local_ideal_expansion) := by
  rw [configuration_index_of_positive_weight hx hσ]
  exact flat_valuation_transfer.product_transfer_right F one_pos @h binary_lattice_criterion_holds (Eventually.of_forall fun z => (integral_polynomial_data_of_expansion z).2) (projective_generator_weight_nonpos hF _) k

theorem eq_of_eventually_mul_close {S : Type} {𝒰 : Filter S} [𝒰.NeBot] {P Q : S → ℝ} {p q : ℝ} (hP : Tendsto P 𝒰 (𝓝 p))
    (hQ : Tendsto Q 𝒰 (𝓝 q)) (h : ∀ η > (1 : ℝ), ∀ᶠ σ in 𝒰, P σ ≤ η * Q σ ∧ Q σ ≤ η * P σ) : p = q := by
  have key : ∀ {p q : ℝ}, (∀ η > (1 : ℝ), p ≤ η * q) → p ≤ q := fun {p q} hpq => by
    have hlim : Tendsto (fun η : ℝ => η * q) (𝓝[>] 1) (𝓝 (1 * q)) :=
      (tendsto_id.mul_const q).mono_left nhdsWithin_le_nhds
    rw [one_mul] at hlim
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hpq)
  exact le_antisymm
    (key fun η hη => le_of_tendsto_of_tendsto hP (hQ.const_mul η) ((h η hη).mono fun _ h => h.1))
    (key fun η hη => le_of_tendsto_of_tendsto hQ (hP.const_mul η) ((h η hη).mono fun _ h => h.2))

section cover
variable {ι κ : Type} [Fintype ι] [Fintype κ] {b : κ → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix)}
  {a : ι → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix)}

def flat_matrix_weight (F : Flat) (I I' : Finset indexed_three_by_three_matrix) (b : κ → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix)) (a : ι → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (homogeneous_zero_of_linear_tests 1 (fun k => (configuration_valuation_transfer (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
    (fun i => (configuration_valuation_transfer (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1

def flat_matrix_error (F : Flat) (I I' : Finset indexed_three_by_three_matrix) (b : κ → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix)) (a : ι → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (homogeneous_zero_of_linear_tests 1 (fun k => ((configuration_valuation_transfer I j (b k).c.1).mul (configuration_valuation_transfer I' j (b k).c.2)).up (-(b k).h))
    (fun i => ((configuration_valuation_transfer I j (a i).c.1).mul (configuration_valuation_transfer I' j (a i).c.2)).up (a i).h) m).ex F 1

variable (m : Matrix κ ι ℚ) (hb : ∀ k, configuration_constraint I (b k).c.1 ∧ configuration_constraint I' (b k).c.2)
  (ha : ∀ i, configuration_constraint I (a i).c.1 ∧ configuration_constraint I' (a i).c.2)
include hb ha

theorem tendsto_add_tag_norm {r₀ : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} (h₀ : preserves_flat F r₀) : Tendsto (flat_matrix_weight F I I' b a m) bounded_polynomial_field_transfer
    (𝓝 (r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m)) := by
  have h := h₀ (I ∪ I') (Tag.map (fun p : configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix => p.1.add p.2) ∘ b)
    (Tag.map (fun p : configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix => p.1.add p.2) ∘ a) m
    (fun k => (hb k).1.add (hb k).2) fun i => (ha i).1.add (ha i).2
  exact h.congr fun _ => rfl

theorem flat_map_compatible.tendsto_indexed_pair_norm (h : flat_map_compatible F F' I I' r) :
    Tendsto (fun z : ℕ × sub_100 => flat_matrix_error F I I' b a m z.2.2.2) paired_bounds_of_iterate_le
      (𝓝 (r.N (Tag.map (Prod.map (indexed_field_value I) (indexed_field_value I')) ∘ b) (Tag.map (Prod.map (indexed_field_value I) (indexed_field_value I')) ∘ a) m)) := by
  refine (h _ _ m).congr fun z => ex_congr one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, Prod.map, indexed_value_transfer (hb k).1, indexed_value_transfer (hb k).2, one_mul]
    exact valuation_transfer_equiv_refl _
  · simp only [Function.comp, Tag.map, Prod.map, one_mul]
    exact equiv_up_1 (transfer_equiv_mul (configuration_transfer_equiv (ha i).1 z) (configuration_transfer_equiv (ha i).2 z)) _

theorem relative_matrix_error_le (hd : Disjoint I I') {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    flat_matrix_weight F I I' b a m j ≤ η * flat_matrix_error F I I' b a m j ∧ flat_matrix_error F I I' b a m j ≤ η * flat_matrix_weight F I I' b a m j :=
  disjoint_configuration_matrix_bound F hd b a m hb ha hη

theorem flat_map_compatible.tag_map_of_disjoint_indices {r₀ : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} (h : flat_map_compatible F F' I I' r) (h₀ : preserves_flat F r₀)
    (hd : Disjoint I I') :
    r.N (Tag.map (Prod.map (indexed_field_value I) (indexed_field_value I')) ∘ b) (Tag.map (Prod.map (indexed_field_value I) (indexed_field_value I')) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m := by
  have hP := (tendsto_add_tag_norm m hb ha h₀).comp tendsto_local_bound_projection
  have hQ := flat_map_compatible.tendsto_indexed_pair_norm m hb ha @h
  refine NNReal.coe_injective (eq_of_eventually_mul_close hP hQ fun η hη => ?_).symm
  filter_upwards [tendsto_paired_parameter_at_top.eventually (relative_matrix_error_le (F := F) m hb ha hd hη)] with z hz
  rwa [Function.comp_apply]

end cover

theorem exists_common_cm_field_properties (I I' : Finset indexed_three_by_three_matrix) :
    ∀ᶠ z in (paired_bounds_of_iterate_le : Filter (ℕ × sub_100)), Nonempty (CMFieldProperties_1 I z.2.2.2) ∧ Nonempty (CMFieldProperties_1 I' z.2.2.2) :=
  ((eventually_card_le_local_bound I).mono fun _ => CMFieldProperties_1.nonempty_blowup_comparison).and ((eventually_card_le_local_bound I').mono fun _ => CMFieldProperties_1.nonempty_blowup_comparison)

theorem ResidueDerivationData.nonempty_product_matrix_model {r₀ : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} (S : ResidueDerivationData F F' r₀) (hd : Disjoint I I') :
    Nonempty (ProductMatrixModel r₀ I I') := by
  obtain ⟨valuation_algebra_map, hA, hsA⟩ := exists_flat_relation_with_norm_scaling S.mirror S.exists_homogeneous_substitution S.integer_weight_condition_4 I
  obtain ⟨degree_weight_3, hB, hsB⟩ := exists_flat_relation_with_norm_scaling S.mirror S.exists_homogeneous_substitution S.integer_weight_condition_4 I'
  obtain ⟨r, h, hs⟩ := exists_compatible_norm_scaling S.mirror S.exists_homogeneous_substitution S.integer_weight_condition_4 I I'
  have h' : flat_map_compatible F' F I I' r.flat_condition_transpose := flat_map_compatible.flat_condition_transpose S.mirror @h
  exact ⟨{
    A := S.exists_s_integer_to_valuation_subring @hA hsA
    B := S.exists_s_integer_to_valuation_subring @hB hsB
    r := r
    matrix_norm_scaling_smul := hs
    mul := flat_valuation_transfer.mul F one_pos @hA @hB @h binary_lattice_transfer binary_lattice_criterion_holds binary_lattice_transfer binary_lattice_criterion_holds
      (exists_common_cm_field_properties I I')
    agree := fun _ _ m hb ha => flat_map_compatible.tag_map_of_disjoint_indices m hb ha @h S.finite_matrix_condition_27 hd
    rel_base_left := fun _ b u hx hσ => FilteredMatrixGauge.regular_parameter_condition.regular_pair_of_transpose_regular (flat_map_compatible.product_transfer_left S.integer_weight_condition_4 @h' hx hσ (-b) u)
    rel_base_right := fun _ b u hx hσ => FilteredMatrixGauge.regular_parameter_condition.regular_pair_of_transpose_regular (flat_map_compatible.product_transfer_right S.integer_weight_condition_4 @h' hx hσ (-b) u)
    product_transfer_left := fun _ b τ hx hσ => flat_map_compatible.product_transfer_left S.exists_homogeneous_substitution @h hx hσ b τ
    product_transfer_right := fun _ b τ hx hσ => flat_map_compatible.product_transfer_right S.exists_homogeneous_substitution @h hx hσ b τ }⟩

end Ari_102.FiniteConfigurations.polynomial_specialization_condition
