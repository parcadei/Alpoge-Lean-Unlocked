module

public import P.ResidueDerivationData_M85926

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.polynomial_specialization_condition

variable {F F' : Flat} {I I' : Finset indexed_three_by_three_matrix} {r : FinitelyGeneratedRelAlgClosedBase (mem_valuation_relation_of_basis_power I × mem_valuation_relation_of_basis_power I') (mem_valuation_relation_of_basis_power I × mem_valuation_relation_of_basis_power I')}

abbrev flat_map_compatible (F F' : Flat) (I I' : Finset indexed_three_by_three_matrix) (r : FinitelyGeneratedRelAlgClosedBase (mem_valuation_relation_of_basis_power I × mem_valuation_relation_of_basis_power I') (mem_valuation_relation_of_basis_power I × mem_valuation_relation_of_basis_power I')) :
    Prop :=
  flat_valuation_transfer F (paired_bounds_of_iterate_le : Filter (ℕ × sub_100)) 1 (fun c z => (flat_local_transfer F' I c.1 z).mul (flat_local_transfer F' I' c.2 z))
    (fun k z => (pro_100 F I k.1 z).mul (pro_100 F I' k.2 z)) r

theorem binary_lattice_criterion_prod {S C C' : Type} {𝒰 : Filter S} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)]
    [∀ σ, Fintype (ℬ σ)]
    {u : C → ∀ σ, Moc_101 (𝒜 σ)} {u' : C' → ∀ σ, Moc_101 (ℬ σ)} (h : binary_lattice_criterion 𝒰 u) (h' : binary_lattice_criterion 𝒰 u') :
    binary_lattice_criterion 𝒰 fun (c : C × C') σ => (u c.1 σ).mul (u' c.2 σ) := fun c => by
  simpa only [Moc_101.combined_cover_eq_max, max_self] using (h c.1).max (h' c.2)

theorem exists_compatible_norm_scaling (hm : flat_compatible F F') (hF : F.finsupp_integer_weight_compatibility) (hF' : F'.finsupp_integer_weight_compatibility) (I I' : Finset indexed_three_by_three_matrix) :
    ∃ r, flat_map_compatible F F' I I' r ∧ r.MatrixNormScaling :=
  eventually_trace_bounded F paired_bounds_of_iterate_le one_pos _ _ (binary_lattice_criterion_prod binary_lattice_transfer binary_lattice_transfer)
    (binary_lattice_criterion_prod binary_lattice_criterion_holds binary_lattice_criterion_holds) fun c k => by
      obtain ⟨B, hB⟩ := flat_transfer_uniform_bound hm hF hF' c.1 k.1
      obtain ⟨B', hB'⟩ := flat_transfer_uniform_bound hm hF hF' c.2 k.2
      refine ⟨B * B', (hB.and hB').mono fun z hz => ?_⟩
      rw [trace_factor_mul]
      exact mul_le_mul hz.1 hz.2 (FiniteVariableFamily.ex_nonneg ..) ((FiniteVariableFamily.ex_nonneg ..).trans hz.1)

theorem flat_map_compatible.flat_condition_transpose (hm : flat_compatible F F') (h : flat_map_compatible F F' I I' r) :
    flat_map_compatible F' F I I' r.flat_condition_transpose := by
  intro ι κ _ _ b a m
  have h' := flat_valuation_transfer.flat_condition_transpose hm @h b a m
  simp only [flat_condition_transpose_mul, flat_transfer_transpose] at h'
  exact h'

theorem flat_map_compatible.product_transfer_left (hF : F.finsupp_integer_weight_compatibility) (h : flat_map_compatible F F' I I' r) {x : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I x)
    (hσ : 0 < configuration_weight_3 I x) (b : ℝ) (k : mem_valuation_relation_of_basis_power I') :
    r.regular_parameter_condition (configuration_valuation I x b, k) (indexed_field_value I configuration_space.exists_bounded_local_ideal_expansion, k) :=
  flat_valuation_transfer.product_transfer_left F one_pos @h binary_lattice_criterion_holds (.of_forall fun z => (integral_polynomial_data_of_expansion z).2)
    (by rw [configuration_index_of_positive_weight hx hσ]; exact projective_generator_weight_nonpos hF _) k

theorem flat_map_compatible.product_transfer_right (hF : F.finsupp_integer_weight_compatibility) (h : flat_map_compatible F F' I I' r) {x : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I' x)
    (hσ : 0 < configuration_weight_3 I' x) (b : ℝ) (k : mem_valuation_relation_of_basis_power I) :
    r.regular_parameter_condition (k, configuration_valuation I' x b) (k, indexed_field_value I' configuration_space.exists_bounded_local_ideal_expansion) :=
  flat_valuation_transfer.product_transfer_right F one_pos @h binary_lattice_criterion_holds (.of_forall fun z => (integral_polynomial_data_of_expansion z).2)
    (by rw [configuration_index_of_positive_weight hx hσ]; exact projective_generator_weight_nonpos hF _) k

section cover
variable {ι κ : Type} [Fintype ι] [Fintype κ] {b : κ → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix)}
  {a : ι → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix)}

def flat_matrix_weight (F : Flat) (I I' : Finset indexed_three_by_three_matrix) (b : κ → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix))
    (a : ι → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix)) (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (homogeneous_zero_of_linear_tests 1 (fun k => (configuration_valuation_transfer (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
    (fun i => (configuration_valuation_transfer (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1

def flat_matrix_error (F : Flat) (I I' : Finset indexed_three_by_three_matrix) (b : κ → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix))
    (a : ι → Tag (configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix)) (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (homogeneous_zero_of_linear_tests 1 (fun k => ((configuration_valuation_transfer I j (b k).c.1).mul (configuration_valuation_transfer I' j (b k).c.2)).up (-(b k).h))
    (fun i => ((configuration_valuation_transfer I j (a i).c.1).mul (configuration_valuation_transfer I' j (a i).c.2)).up (a i).h) m).ex F 1

variable (m : Matrix κ ι ℚ) (hb : ∀ k, configuration_constraint I (b k).c.1 ∧ configuration_constraint I' (b k).c.2)
  (ha : ∀ i, configuration_constraint I (a i).c.1 ∧ configuration_constraint I' (a i).c.2)
include hb ha

theorem tendsto_add_tag_norm {r₀ : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} (h₀ : preserves_flat F r₀) :
    Tendsto (flat_matrix_weight F I I' b a m) bounded_polynomial_field_transfer
      (𝓝 (r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m)) := by
  exact h₀ (I ∪ I') (Tag.map (fun p : configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix => p.1.add p.2) ∘ b)
    (Tag.map (fun p : configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix => p.1.add p.2) ∘ a) m
    (fun k => (hb k).1.add (hb k).2) fun i => (ha i).1.add (ha i).2

theorem flat_map_compatible.tendsto_indexed_pair_norm (h : flat_map_compatible F F' I I' r) :
    Tendsto (fun z : ℕ × sub_100 => flat_matrix_error F I I' b a m z.2.2.2) paired_bounds_of_iterate_le
      (𝓝 (r.N (Tag.map (Prod.map (indexed_field_value I) (indexed_field_value I')) ∘ b)
        (Tag.map (Prod.map (indexed_field_value I) (indexed_field_value I')) ∘ a) m)) := by
  refine (h _ _ m).congr fun z => ex_congr one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, Prod.map, one_mul, indexed_value_transfer (hb k).1, indexed_value_transfer (hb k).2]
    exact valuation_transfer_equiv_refl _
  · simp only [Function.comp, Tag.map, Prod.map, one_mul]
    exact equiv_up_1 (transfer_equiv_mul (configuration_transfer_equiv (ha i).1 z) (configuration_transfer_equiv (ha i).2 z)) _

theorem relative_matrix_error_le (hd : Disjoint I I') {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    flat_matrix_weight F I I' b a m j ≤ η * flat_matrix_error F I I' b a m j ∧
      flat_matrix_error F I I' b a m j ≤ η * flat_matrix_weight F I I' b a m j :=
  disjoint_configuration_matrix_bound F hd b a m hb ha hη

theorem flat_map_compatible.tag_map_of_disjoint_indices {r₀ : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} (h : flat_map_compatible F F' I I' r)
    (h₀ : preserves_flat F r₀) (hd : Disjoint I I') :
    r.N (Tag.map (Prod.map (indexed_field_value I) (indexed_field_value I')) ∘ b) (Tag.map (Prod.map (indexed_field_value I) (indexed_field_value I')) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m := by
  have hX := h.tendsto_indexed_pair_norm m hb ha
  have hY := (tendsto_add_tag_norm m hb ha h₀).comp tendsto_local_bound_projection
  have exi_115 := fun {η : ℝ} (hη : 1 < η) =>
    tendsto_paired_parameter_at_top.eventually (relative_matrix_error_le (F := F) m hb ha hd hη)
  refine NNReal.eq (le_antisymm ?_ ?_) <;>
    refine (le_iff_forall_one_lt_le_mul₀ (NNReal.coe_nonneg _)).2 fun η hη => ?_ <;>
    rw [mul_comm]
  · exact le_of_tendsto_of_tendsto hX (hY.const_mul η) ((exi_115 hη).mono fun _ h => h.2)
  · exact le_of_tendsto_of_tendsto hY (hX.const_mul η) ((exi_115 hη).mono fun _ h => h.1)

end cover

theorem ResidueDerivationData.nonempty_product_matrix_model {r₀ : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} (S : ResidueDerivationData F F' r₀)
    (hd : Disjoint I I') :
    Nonempty (ProductMatrixModel r₀ I I') := by
  obtain ⟨r₁, h₁, s₁⟩ := exists_flat_relation_with_norm_scaling S.mirror S.exists_homogeneous_substitution S.integer_weight_condition_4 I
  obtain ⟨r₂, h₂, s₂⟩ := exists_flat_relation_with_norm_scaling S.mirror S.exists_homogeneous_substitution S.integer_weight_condition_4 I'
  obtain ⟨r, h, s⟩ := exists_compatible_norm_scaling S.mirror S.exists_homogeneous_substitution S.integer_weight_condition_4 I I'
  have eva_108 : ∀ᶠ z in (paired_bounds_of_iterate_le : Filter (ℕ × sub_100)),
      Nonempty (CMFieldProperties_1 I z.2.2.2) ∧ Nonempty (CMFieldProperties_1 I' z.2.2.2) :=
    ((eventually_card_le_local_bound I).and (eventually_card_le_local_bound I')).mono fun _ h =>
      ⟨CMFieldProperties_1.nonempty_blowup_comparison h.1, CMFieldProperties_1.nonempty_blowup_comparison h.2⟩
  exact ⟨{
    A := S.exists_s_integer_to_valuation_subring h₁ s₁
    B := S.exists_s_integer_to_valuation_subring h₂ s₂
    r := r
    matrix_norm_scaling_smul := s
    mul := flat_valuation_transfer.mul F one_pos @h₁ @h₂ @h binary_lattice_transfer binary_lattice_criterion_holds binary_lattice_transfer
      binary_lattice_criterion_holds eva_108
    agree := fun b a m hb ha => flat_map_compatible.tag_map_of_disjoint_indices m hb ha @h S.finite_matrix_condition_27 hd
    rel_base_left := fun x b u' hx hσ => FilteredMatrixGauge.regular_parameter_condition.regular_pair_of_transpose_regular
      (flat_map_compatible.product_transfer_left S.integer_weight_condition_4 (flat_map_compatible.flat_condition_transpose S.mirror @h) hx hσ (-b) u')
    rel_base_right := fun x b u hx hσ => FilteredMatrixGauge.regular_parameter_condition.regular_pair_of_transpose_regular
      (flat_map_compatible.product_transfer_right S.integer_weight_condition_4 (flat_map_compatible.flat_condition_transpose S.mirror @h) hx hσ (-b) u)
    product_transfer_left := fun x b τ' hx hσ => flat_map_compatible.product_transfer_left S.exists_homogeneous_substitution @h hx hσ b τ'
    product_transfer_right := fun x b τ hx hσ => flat_map_compatible.product_transfer_right S.exists_homogeneous_substitution @h hx hσ b τ }⟩

end Ari_102.FiniteConfigurations.polynomial_specialization_condition
