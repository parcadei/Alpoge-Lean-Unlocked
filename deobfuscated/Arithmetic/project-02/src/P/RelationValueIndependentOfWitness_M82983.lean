import P.GroupConditionOfCoprime_M24306
import P.MemOfFieldGenerators_M30183
import P.MatrixComplexityEqFinrank_M23831
import P.PrimitiveRootIffExistsEmbedding_M02113
import P.IsNormalizedClassScaling_M34665

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

variable {s n g k m j ν : ℕ} {f : Fin (s + 1) → ℤ} (φ : GradedCoefficientSystem f →+* base_field) (ζ : GradedCoefficientSystem f)
  (y : paired_residue_indices (Fin g) (extension_degree_bound g k) → GradedCoefficientSystem f) (c : Finset (paired_residue_indices (Fin g) k))
  (v : Fin m → paired_residue_indices (Fin g) (16 * k * extension_degree_bound g k) → GradedCoefficientSystem f) (o : Fin m → GradedCoefficientSystem f)
  (F : Fin j → (Fin (polynomial_level_bound g (16 * k)) → Fin m) → GradedCoefficientSystem f)

noncomputable def theta_table_of_lists : The_100 g k m where
  classes := c
  table l b := φ (graded_system_of_relations k ζ y l b)
  theta_coefficient b := φ (graded_system_of_relations k ζ y (0 : paired_residue_indices (Fin g) 1) b)
  value i := φ ∘ v i
  origin := φ ∘ o
  filtered_piece_le_homogeneous_image := List.ofFn fun i => φ ∘ F i

private theorem span_masked_range {ι W : Type} [AddCommGroup W] [Module base_field W] (p : ι →
    Prop) [DecidablePred p] (u : ι → W) :
    Submodule.span base_field (Set.range fun i => if p i then u i else 0) = Submodule.span base_field
      (u '' {i | p i}) := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))
    (Submodule.span_mono (Set.image_subset_iff.2 fun i hi => ⟨i, ite_eq_left hi⟩))
  split_ifs with hi
  exacts [Submodule.subset_span ⟨i, hi, rfl⟩, zero_mem _]

private theorem algebraic_orbit_mask_iff {ι : Type} {p q : ι → Prop} [DecidablePred p] (e : ∀ i, p i ↔
    q i) {z : ι →
    GradedCoefficientSystem f} {δ u : base_field} :
    algebraic_orbit_condition δ u (Set.range fun i => φ (if p i then z i else 0)) ↔
      algebraic_orbit_condition δ u ((fun i => φ (z i)) '' {i | q i}) := by
  refine forall₄_congr fun _ _ ι _ => ⟨?_, fun ⟨_, ⟨i, hi, e'⟩, k⟩ =>
    ⟨_, ⟨i, (congrArg φ (ite_eq_left ((e i).2 hi))).trans e'⟩, k⟩⟩
  rintro ⟨_, ⟨i, rfl⟩, k⟩
  by_cases hi : p i
  · exact ⟨_, ⟨i, (e i).1 hi, (congrArg φ (ite_eq_left hi)).symm⟩, k⟩
  · simp [hi] at k

private theorem relation_index_injective {r : ℕ} :
    Function.Injective (relation_index_1 (g := g) (r := r)) :=
  Fin.val_injective.comp ((finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans
    finProdFinEquiv).injective

private theorem submodule_preorder_elimination {r : ℕ} {a l : (Fin g → ℤ) × (Fin g → ℤ)} {p : Prop} :
    (SubmodulePreorder (r * k) l (r • a) → p) ↔ ∀ t, l = r • (a + k • t) → p := by
  simp only [congruent_iff_exists_smul, forall_exists_index, smul_add, mul_smul]

private theorem relation_value_independent_of_witness {r t : ℕ} {l : paired_residue_indices (Fin g) t} (hl : integer_series_to_laurent l = 0)
    (b : paired_residue_indices (Fin g) r) :
    graded_system_of_relations k ζ y l b = graded_system_of_relations k ζ y (0 : paired_residue_indices (Fin g) 1) b := by
  rw [graded_system_of_relations, hl]
  rfl

variable {φ ζ y c v o F} {Z : Finset (GradedCoefficientSystem f)} (h : GaloisRestrictionWitness Z φ) {K : faltings_data}
    [NumberField K]
  {β : Module.Basis (Fin n) ℚ K} {κ : Fin n → GradedCoefficientSystem f} (hκ : ∀ i, φ (κ i) = β i) {δ : GradedCoefficientSystem f}
    (δ₀ : δ ≠ 0)
  (int : IsIntegral ℤ (φ δ))
include h hκ δ₀ int

theorem theta_value_span_eq (k₀ : k ≠ 0) {C : The_100 g k m} (e : C = theta_table_of_lists φ ζ y c v o F) :
    graded_configuration_bound k ζ y Z κ δ c v o F ↔ ((∃ a ∈ C.classes, integer_series_to_laurent a = 0) ∧ finite_matrix_family_condition_2 ζ y) ∧
      Submodule.span base_field (Set.range C.value) = Submodule.span base_field ((fun b l =>
        C.table l b) '' {b | C.invariant_moment_condition b}) ∧
      (∀ u, (∀ l, ∑ μ, u μ * ∏ a, C.value (μ a) l = 0) ↔
        u ∈ Submodule.span base_field {Q | Q ∈ C.filtered_piece_le_homogeneous_image}) ∧
      (∀ l, integer_series_to_laurent l = 0 → ∀ i, C.value i l = C.origin i) ∧ C.ThetaValueCompatibility K (2 * φ δ) ∧
        C.ThetaTableReduction K (3 * φ δ) := by
  classical
  subst e
  have mul (q : ℕ) [q.AtLeastTwo] : φ (OfNat.ofNat q * δ) = OfNat.ofNat q * φ δ := by
    rw [map_mul, map_ofNat]
  have ne (q : ℕ) [q.AtLeastTwo] : OfNat.ofNat q * δ ≠ 0 := fun o =>
    mul_ne_zero (OfNat.ofNat_ne_zero q) ((map_ne_zero_iff φ h.injective).2 δ₀)
      ((mul q).symm.trans (o ▸ map_zero φ))
  have it (q : ℕ) [q.AtLeastTwo] : IsIntegral ℤ (φ (OfNat.ofNat q * δ)) :=
    mul q ▸ (isIntegral_natCast q).mul int
  have : NeZero (16 * k * extension_degree_bound g k) := ⟨by
    unfold extension_degree_bound polynomial_level_bound
    positivity⟩
  refine and_congr .rfl (and_congr ((row_space_equality_iff h.injective).trans (Eq.congr_right ?_))
    (and_congr ?_
    (and_congr (forall₃_congr fun _ _ _ => h.injective.eq_iff.symm) ?_)))
  · rw [← span_masked_range]
    refine congrArg (Submodule.span base_field <| Set.range ·) (funext fun b => funext fun l => ?_)
    rw [Function.comp_apply, apply_ite φ, map_zero, ite_apply]
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  · refine Iff.trans (by simp) ((annihilator_eq_row_span h.injective (A := F)
      (A' := fun l μ => ∏ a, v (μ a) l)).trans ?_)
    simp only [theta_table_of_lists, map_prod, Function.comp_apply, List.mem_ofFn']
    rfl
  simp only [h.orbit_condition_iff_mapped_orbit relation_index_injective (ne _) (it _),
    h.integral_embedding_prime_criterion hκ (ne _) (it _), mul,
    algebraic_orbit_mask_iff φ fun _ => congruent_iff_exists_smul, submodule_preorder_elimination]
  simp only [congruent_iff_exists_smul, zero_add]
  refine ⟨fun ⟨a, b, d⟩ => ⟨⟨a, fun l x hx t e i i' => (d l x hx i i').1 t e⟩, fun l hl => ?_,
    fun l x hx t e i i' => (d l x hx i i').2 t e⟩, fun ⟨a, b⟩ => ⟨a.eventual_prime_sum_estimate, ?_, fun l x hx i i' =>
      ⟨fun t e => a.fixed l x hx t e i i', fun t e => b.fixed l x hx t e i i'⟩⟩⟩
  · simpa only [theta_table_of_lists, relation_value_independent_of_witness ζ y hl] using b
  · simpa only [theta_table_of_lists,
      relation_value_independent_of_witness ζ y (l := (0 : paired_residue_indices _ (16 * k * extension_degree_bound g k))) rfl] using
      b.eventual_prime_sum_estimate 0 rfl

theorem graded_configuration_bound.valid (a : graded_configuration_bound k ζ y Z κ δ c v o F) (k₀ : k ≠ 0) (nine : 9 ∣ k)
    (exists_bounded_rational_representation : (∀ i, φ (o i) ∈ K) ∧ ∀ i μ, φ (F i μ) ∈ K) (aeval_unramified_of_derivations_eq_zero : ∀ z ∈ K,
      place_action_condition ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : base_field →+* PadicAlgCl p), ν < p → ‖ι (2 * φ δ)‖ = 1) :
    (theta_table_of_lists φ ζ y c v o F).theta_value_entry_nonvanishing K ν ∧ (theta_table_of_lists φ ζ y c v o F).ThetaValueCompatibility K (2 * φ δ) ∧
      (theta_table_of_lists φ ζ y c v o F).ThetaTableReduction K (3 * φ δ) := by
  obtain ⟨⟨zero, null⟩, integral_solution_of_inverse_matrices, kernel, origin, two, three⟩ := (theta_value_span_eq h hκ δ₀ int k₀ rfl).1 a
  refine ⟨⟨k₀, zero, null.finite_relations_of_dvd_level (matrix_dimension_le_extension_degree g (by omega)) (Dvd.dvd.mul_right (by
    omega) _)
    (dvd_mul_right _ _) h.injective, integral_solution_of_inverse_matrices, kernel,
      ⟨exists_bounded_rational_representation.1, List.forall_mem_ofFn_iff.2 exists_bounded_rational_representation.2⟩,
    fun l hl => ⟨origin l hl, fun b b' e => congrArg φ ?_⟩, fun a b p _ ι hp =>
      two.eventual_prime_sum_estimate a b p ι (unit p ι hp),
    fun l a ha t e i i' p _ ι γ hp fr => two.fixed l a ha t e i i' p ι
      ⟨γ, fun z hz => aeval_unramified_of_derivations_eq_zero z hz p ι γ hp fr⟩ (unit p ι hp) fr⟩, two, three⟩
  rw [relation_value_independent_of_witness ζ y hl, graded_system_of_relations, graded_system_of_relations, e, smul_smul]
  congr 2
  rw [extension_degree_bound, Nat.mul_div_cancel_left _ (by omega), eq_comm, Nat.div_eq_iff_eq_mul_right (by
    decide) ⟨_, by
    rw [show 16 * k = 8 * (2 * k) by omega, mul_assoc]⟩]
  ring

theorem graded_bound_of_theta_reduction (null : finite_matrix_family_condition_2 ζ y) (valid : (theta_table_of_lists φ ζ y c v o F).theta_value_entry_nonvanishing K ν)
    (two : (theta_table_of_lists φ ζ y c v o F).ThetaValueCompatibility K (2 * φ δ))
      (three : (theta_table_of_lists φ ζ y c v o F).ThetaTableReduction K (3 * φ δ)) :
    graded_configuration_bound k ζ y Z κ δ c v o F := by
  exact (theta_value_span_eq h hκ δ₀ int valid.ne_zero rfl).2 ⟨⟨valid.zero_mem, null⟩, valid.integral_solution_of_inverse_matrices,
    valid.kernel,
    fun l hl => (valid.zero l hl).1, two, three⟩

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
