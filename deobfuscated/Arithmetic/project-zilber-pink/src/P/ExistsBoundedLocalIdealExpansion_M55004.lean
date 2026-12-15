module

public import P.TaggedMatrixPreservation_M76174

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixSpans
open int_102.Sub

variable {r₀ : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} {I I' : Finset indexed_three_by_three_matrix} (w : ProductMatrixModel r₀ I I')
  {ι κ μ ι' κ' μ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  [Fintype μ']

theorem regular_product_compatible_of_witness : regular_product_compatible w.A.r w.B.r w.r := w.mul

theorem rel_base_left {u : w.A.C} (hu : BoundedLevelPresentation w.A u) (u' : w.B.C) :
    w.r.regular_function_pair_condition (u, u') (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, u') := by
  rcases hu with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [regular_function_pair_refl _, w.rel_base_left x b u' hx hs]

theorem rel_base_right (u : w.A.C) {u' : w.B.C} (hu : BoundedLevelPresentation w.B u') :
    w.r.regular_function_pair_condition (u, u') (u, w.B.pc configuration_space.exists_bounded_local_ideal_expansion) := by
  rcases hu with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [regular_function_pair_refl _, w.rel_base_right x b u hx hs]

theorem product_transfer_left {τ : w.A.R} (hτ : admissible_matrix_parameter w.A τ) (τ' : w.B.R) :
    w.r.regular_parameter_condition (τ, τ') (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, τ') := by
  rcases hτ with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [regular_parameter_refl _, w.product_transfer_left x b τ' hx hs]

theorem product_transfer_right (τ : w.A.R) {τ' : w.B.R} (hτ : admissible_matrix_parameter w.B τ') :
    w.r.regular_parameter_condition (τ, τ') (τ, w.B.pr configuration_space.exists_bounded_local_ideal_expansion) := by
  rcases hτ with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [regular_parameter_refl _, w.product_transfer_right x b τ hx hs]

theorem unit_matrix_value {I : Finset indexed_three_by_three_matrix} (F : ConfigurationFieldModel r₀ I) :
    F.r.N (norm_kronecker_eq_mul 0 fun _ => F.pr configuration_space.exists_bounded_local_ideal_expansion) (norm_kronecker_eq_mul 0 fun _ => F.pc configuration_space.exists_bounded_local_ideal_expansion)
      (1 : Matrix Unit Unit ℚ) = 1 := by
  simpa using matrix_norm_one_eq_card F Unit

theorem tagged_matrix_preservation_left :
    TaggedMatrixPreservation w.A w.r (fun u => (u, w.B.pc configuration_space.exists_bounded_local_ideal_expansion)) fun τ => (τ, w.B.pr configuration_space.exists_bounded_local_ideal_expansion) := by
  refine ⟨w.matrix_norm_scaling_smul, fun b a m => ?_, fun u hu => rel_base_left w hu _, fun τ hτ => product_transfer_left w hτ _⟩
  have h := w.mul b a m (norm_kronecker_eq_mul 0 fun _ : Unit => w.B.pr configuration_space.exists_bounded_local_ideal_expansion)
    (norm_kronecker_eq_mul 0 fun _ => w.B.pc configuration_space.exists_bounded_local_ideal_expansion) (1 : Matrix Unit Unit ℚ)
  rw [unit_matrix_value, mul_one] at h
  refine .trans ?_ ((FilteredMatrixGauge.exists_integral_reindexing _ _ _ _ (Equiv.prodPUnit _).symm
    (Equiv.prodPUnit _).symm).trans h)
  congr 1 <;> ext <;> simp [Tag.mul, Tag.map, norm_kronecker_eq_mul]

theorem tagged_matrix_preservation_right :
    TaggedMatrixPreservation w.B w.r (fun u => (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, u)) fun τ => (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, τ) := by
  refine ⟨w.matrix_norm_scaling_smul, fun b a m => ?_, fun u hu => rel_base_right w _ hu, fun τ hτ => product_transfer_right w _ hτ⟩
  have h := w.mul (norm_kronecker_eq_mul 0 fun _ : Unit => w.A.pr configuration_space.exists_bounded_local_ideal_expansion) (norm_kronecker_eq_mul 0 fun _ => w.A.pc configuration_space.exists_bounded_local_ideal_expansion)
    (1 : Matrix Unit Unit ℚ) b a m
  rw [unit_matrix_value, one_mul] at h
  refine .trans ?_ ((FilteredMatrixGauge.exists_integral_reindexing _ _ _ _ (Equiv.punitProd _).symm
    (Equiv.punitProd _).symm).trans h)
  congr 1 <;> ext <;> simp [Tag.mul, Tag.map, norm_kronecker_eq_mul]

variable {w} {ρ : MonotoneSubspacePair w.r}
  (W : NumberFieldApproximationData ρ (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, w.B.pc configuration_space.exists_bounded_local_ideal_expansion) (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, w.B.pr configuration_space.exists_bounded_local_ideal_expansion))
  {a : ι → w.A.C} {a' : ι' → w.B.C} {b : κ → w.A.R} {b' : κ' → w.B.R}
  (ha : ∀ i, BoundedLevelPresentation w.A (a i)) (ha' : ∀ i, BoundedLevelPresentation w.B (a' i)) (hb : ∀ k, admissible_matrix_parameter w.A (b k))
  (hb' : ∀ k, admissible_matrix_parameter w.B (b' k))
  (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ)

include ha hb' in
theorem eventually_bounded_ratio_multiplier : Fin_101.eta_100 (M := W.N) ((exists_independent_test_columns q fun i => prime_degree_bounds_map_cast_int_matrix W (a i, w.B.pc configuration_space.exists_bounded_local_ideal_expansion)).sum_bilinear_columns_mul_transpose
      (exists_complementary_rank_minor p' fun k => local_bound_matrix_image W (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, b' k))) =
    Fin_101.eta_100 (M := W.N) (exists_independent_test_columns q fun i => prime_degree_bounds_map_cast_int_matrix W (a i, w.B.pc configuration_space.exists_bounded_local_ideal_expansion)) *
      Fin_101.eta_100 (M := W.N) (exists_complementary_rank_minor p' fun k => local_bound_matrix_image W (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, b' k)) := by
  classical
  rw [column_product_eq_inf, test_columns_kronecker_one, minor_one_kronecker, finite_rank_ratio_bound (fun i => rel_base_left w (ha i.1) (w.B.pc _))
    (fun k => product_transfer_right w (w.A.pr _) (hb' k.2)), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, (tagged_matrix_preservation_left w).bounded_multiplier_of_rational_matrix W ha, (tagged_matrix_preservation_right w).matrix_image_measure_bound W hb',
    regular_product_compatible.norm_kronecker_eq_mul (regular_product_compatible_of_witness w) (fun _ => w.A.pr _) a q (fun _ => w.B.pr _) (fun _ => w.B.pc _) 1,
    regular_product_compatible.norm_kronecker_eq_mul (regular_product_compatible_of_witness w) (fun _ => w.A.pr _) a q b' (fun _ => w.B.pc _) p', matrix_norm_one_eq_card w.B]
  ring

include hb ha' in
theorem eventually_matrix_ratio_multiplier : Fin_101.eta_100 (M := W.N) ((exists_complementary_rank_minor p fun k => local_bound_matrix_image W (b k, w.B.pr configuration_space.exists_bounded_local_ideal_expansion)).sum_bilinear_columns_mul_transpose
      (exists_independent_test_columns q' fun i => prime_degree_bounds_map_cast_int_matrix W (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, a' i))) =
    Fin_101.eta_100 (M := W.N) (exists_complementary_rank_minor p fun k => local_bound_matrix_image W (b k, w.B.pr configuration_space.exists_bounded_local_ideal_expansion)) *
      Fin_101.eta_100 (M := W.N) (exists_independent_test_columns q' fun i => prime_degree_bounds_map_cast_int_matrix W (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, a' i)) := by
  classical
  rw [column_product_eq_inf, minor_kronecker_one, test_columns_one_kronecker, inf_comm, finite_rank_ratio_bound
    (fun i => rel_base_right w (w.A.pc _) (ha' i.2)) (fun k => product_transfer_left w (hb k.1) (w.B.pr _)),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, (tagged_matrix_preservation_left w).matrix_image_measure_bound W hb,
    (tagged_matrix_preservation_right w).bounded_multiplier_of_rational_matrix W ha',
    regular_product_compatible.norm_kronecker_eq_mul (regular_product_compatible_of_witness w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _) a' q',
    regular_product_compatible.norm_kronecker_eq_mul (regular_product_compatible_of_witness w) b (fun _ => w.A.pc _) p (fun _ => w.B.pr _) a' q', matrix_norm_one_eq_card w.A]
  ring

include ha ha' in
theorem eventually_finite_rank_multiplier : Fin_101.eta_100 (M := W.N) ((exists_independent_test_columns q fun i => prime_degree_bounds_map_cast_int_matrix W (a i, w.B.pc configuration_space.exists_bounded_local_ideal_expansion)).sum_bilinear_columns_mul_transpose
      (exists_independent_test_columns q' fun i => prime_degree_bounds_map_cast_int_matrix W (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, a' i))) =
    Fin_101.eta_100 (M := W.N) (exists_independent_test_columns q fun i => prime_degree_bounds_map_cast_int_matrix W (a i, w.B.pc configuration_space.exists_bounded_local_ideal_expansion)) *
      Fin_101.eta_100 (M := W.N) (exists_independent_test_columns q' fun i => prime_degree_bounds_map_cast_int_matrix W (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, a' i)) := by
  classical
  have hA : ∀ i : ι × μ', w.r.regular_function_pair_condition (a i.1, w.B.pc configuration_space.exists_bounded_local_ideal_expansion) _ := fun i => rel_base_left w (ha i.1) _
  have hB : ∀ i : μ × ι', w.r.regular_function_pair_condition (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, a' i.2) _ := fun i => rel_base_right w _ (ha' i.2)
  have blo_104 := bounded_multiplier_of_rational_matrix (a := paired_coordinate_family (w.A.pc configuration_space.exists_bounded_local_ideal_expansion) (w.B.pc configuration_space.exists_bounded_local_ideal_expansion) a a' μ μ')
    (by rintro (i | i); exacts [hA i, hB i])
    (Matrix.fromCols (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ q')) W
  have hm := Fin_101.weight_sup_add_weight_inf
    (exists_independent_test_columns (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => prime_degree_bounds_map_cast_int_matrix W (a i.1, w.B.pc configuration_space.exists_bounded_local_ideal_expansion))
    (exists_independent_test_columns ((1 : Matrix μ μ ℚ) ⊗ₖ q') fun i => prime_degree_bounds_map_cast_int_matrix W (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, a' i.2))
  rw [show (fun i => prime_degree_bounds_map_cast_int_matrix W (paired_coordinate_family (w.A.pc configuration_space.exists_bounded_local_ideal_expansion) (w.B.pc configuration_space.exists_bounded_local_ideal_expansion) a a' μ μ' i)) =
      Sum.elim (fun i : ι × μ' => prime_degree_bounds_map_cast_int_matrix W (a i.1, w.B.pc configuration_space.exists_bounded_local_ideal_expansion))
        (fun i : μ × ι' => prime_degree_bounds_map_cast_int_matrix W (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, a' i.2)) from
      funext (by rintro (i | i) <;> rfl), test_columns_append_eq_sup, regular_product_norm_comparison w.matrix_norm_scaling_smul (regular_product_compatible_of_witness w)
      (matrix_bound_of_integer_weights w.A ha q) (matrix_bound_of_integer_weights w.B ha' q') (matrix_norm_one_eq_card w.A μ) (matrix_norm_one_eq_card w.B μ')
      (fun i => rel_base_left w (ha i)) fun u j => rel_base_right w u (ha' j)] at blo_104
  rw [bounded_multiplier_of_rational_matrix hA _ W, bounded_multiplier_of_rational_matrix hB _ W,
    regular_product_compatible.norm_kronecker_eq_mul (regular_product_compatible_of_witness w) (fun _ => w.A.pr _) a q (fun _ => w.B.pr _) (fun _ => w.B.pc _) 1,
    regular_product_compatible.norm_kronecker_eq_mul (regular_product_compatible_of_witness w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _) a' q',
    matrix_norm_one_eq_card w.A, matrix_norm_one_eq_card w.B] at hm
  rw [column_product_eq_inf, test_columns_kronecker_one, test_columns_one_kronecker, (tagged_matrix_preservation_left w).bounded_multiplier_of_rational_matrix W ha, (tagged_matrix_preservation_right w).bounded_multiplier_of_rational_matrix W ha']
  linarith

include hb hb' in
theorem eventually_measure_ratio_multiplier : Fin_101.eta_100 (M := W.N) ((exists_complementary_rank_minor p fun k => local_bound_matrix_image W (b k, w.B.pr configuration_space.exists_bounded_local_ideal_expansion)).sum_bilinear_columns_mul_transpose
      (exists_complementary_rank_minor p' fun k => local_bound_matrix_image W (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, b' k))) =
    Fin_101.eta_100 (M := W.N) (exists_complementary_rank_minor p fun k => local_bound_matrix_image W (b k, w.B.pr configuration_space.exists_bounded_local_ideal_expansion)) *
      Fin_101.eta_100 (M := W.N) (exists_complementary_rank_minor p' fun k => local_bound_matrix_image W (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, b' k)) := by
  classical
  have blo_104 : ∀ k, w.r.regular_parameter_condition (paired_coordinate_family (w.A.pr configuration_space.exists_bounded_local_ideal_expansion) (w.B.pr configuration_space.exists_bounded_local_ideal_expansion) b b' μ μ' k)
      (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, w.B.pr configuration_space.exists_bounded_local_ideal_expansion) := by
    rintro (k | k); exacts [product_transfer_left w (hb k.1) _, product_transfer_right w _ (hb' k.2)]
  rw [column_product_eq_inf, minor_kronecker_one, minor_one_kronecker, ← complementary_minor_inf, show Sum.elim _ _ =
      fun k => local_bound_matrix_image W (paired_coordinate_family (w.A.pr configuration_space.exists_bounded_local_ideal_expansion) (w.B.pr configuration_space.exists_bounded_local_ideal_expansion) b b' μ μ' k) from
      funext (by rintro (k | k) <;> rfl),
    matrix_image_measure_bound blo_104, ← Matrix.one_kronecker_one,
    regular_product_compatible.norm_kronecker_eq_mul (regular_product_compatible_of_witness w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _)
      (fun _ => w.B.pc _) 1,
    matrix_scaling_comparison w.matrix_norm_scaling_smul (regular_product_compatible_of_witness w) (matrix_condition_of_entrywise w.A hb p) (matrix_condition_of_entrywise w.B hb' p') (matrix_norm_one_eq_card w.A μ)
      (matrix_norm_one_eq_card w.B μ') (fun k => product_transfer_left w (hb k)) fun τ k => product_transfer_right w τ (hb' k),
    (tagged_matrix_preservation_left w).matrix_image_measure_bound W hb, (tagged_matrix_preservation_right w).matrix_image_measure_bound W hb', matrix_norm_one_eq_card w.A, matrix_norm_one_eq_card w.B]
  ring

theorem column_weight_eq_finrank_mul {U : ι → W.N.Sub Unit} {U' : ι' → W.N.Sub Unit}
    (hU : ∀ i, approximation_submodule_condition (F := w.A) (fun u => (u, w.B.pc configuration_space.exists_bounded_local_ideal_expansion))
      (fun τ => (τ, w.B.pr configuration_space.exists_bounded_local_ideal_expansion)) W (U i))
    (hU' : ∀ i, approximation_submodule_condition (F := w.B) (fun u => (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, u))
      (fun τ => (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, τ)) W (U' i))
    {S : W.N.Sub μ} {T : W.N.Sub μ'} (hS : (∃ q, S = exists_independent_test_columns q U) ∨ ∃ p, S = exists_complementary_rank_minor p U)
    (hT : (∃ q, T = exists_independent_test_columns q U') ∨ ∃ p, T = exists_complementary_rank_minor p U') :
    Fin_101.eta_100 (M := W.N) (S.sum_bilinear_columns_mul_transpose T) = Fin_101.eta_100 S * Fin_101.eta_100 T := by
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> rcases hT with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, q, ha, e⟩ := exists_rational_matrix_domain_witness hU q
    obtain ⟨a', q', ha', e'⟩ := exists_rational_matrix_domain_witness hU' q'
    rw [e, e', eventually_finite_rank_multiplier W ha ha']
  · obtain ⟨a, q, ha, e⟩ := exists_rational_matrix_domain_witness hU q
    obtain ⟨b', p', hb', e'⟩ := exists_rational_matrix_image_witness hU' p'
    rw [e, e', eventually_bounded_ratio_multiplier W ha hb']
  · obtain ⟨b, p, hb, e⟩ := exists_rational_matrix_image_witness hU p
    obtain ⟨a', q', ha', e'⟩ := exists_rational_matrix_domain_witness hU' q'
    rw [e, e', eventually_matrix_ratio_multiplier W ha' hb]
  · obtain ⟨b, p, hb, e⟩ := exists_rational_matrix_image_witness hU p
    obtain ⟨b', p', hb', e'⟩ := exists_rational_matrix_image_witness hU' p'
    rw [e, e', eventually_measure_ratio_multiplier W hb hb']

def map_tag {C C' : Type} (f : C → C') : Tag C →o Tag C' where
  toFun := Tag.map f
  monotone' _ _ h := ⟨congrArg f h.1, h.2⟩

def WeightedSequenceRelations (I I' : Finset indexed_three_by_three_matrix) : Type := {p : configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix // configuration_constraint I p.1 ∧ configuration_constraint I' p.2}

def matrix_subspace_comparison_1 (I I' : Finset indexed_three_by_three_matrix) (ρ₀ : MonotoneSubspacePair r₀) :=
  ρ₀.pull (map_tag fun p : WeightedSequenceRelations I I' => p.1.1.add p.1.2)
    (map_tag fun p : WeightedSequenceRelations I I' => p.1.1.add p.1.2)

def subspace_pair_data (ρ : MonotoneSubspacePair w.r) :=
  ρ.pull (map_tag fun p : WeightedSequenceRelations I I' => (w.A.pc p.1.1, w.B.pc p.1.2))
    (map_tag fun p : WeightedSequenceRelations I I' => (w.A.pr p.1.1, w.B.pr p.1.2))

def WeightedSequenceRelations.exists_bounded_local_ideal_expansion (I I' : Finset indexed_three_by_three_matrix) : WeightedSequenceRelations I I' :=
  ⟨(configuration_space.exists_bounded_local_ideal_expansion, configuration_space.exists_bounded_local_ideal_expansion), configuration_constraint_local_ideal_expansion I, configuration_constraint_local_ideal_expansion I'⟩

theorem matrix_relation_of_modular_compatibility (ρ₀ : MonotoneSubspacePair r₀) (ρ : MonotoneSubspacePair w.r) :
    ScaledFiltrationCompatibility (ρ := matrix_subspace_comparison_1 I I' ρ₀) (ρ' := subspace_pair_data ρ) ⟨WeightedSequenceRelations.exists_bounded_local_ideal_expansion I I', 0⟩ ⟨WeightedSequenceRelations.exists_bounded_local_ideal_expansion I I', 0⟩
      (ρ₀.U ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩ ⊔ ρ₀.K ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (ρ₀.K ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩)
      (ρ.U ⟨(w.A.pc configuration_space.exists_bounded_local_ideal_expansion, w.B.pc configuration_space.exists_bounded_local_ideal_expansion), 0⟩ ⊔
        ρ.K ⟨(w.A.pr configuration_space.exists_bounded_local_ideal_expansion, w.B.pr configuration_space.exists_bounded_local_ideal_expansion), 0⟩)
      (ρ.K ⟨(w.A.pr configuration_space.exists_bounded_local_ideal_expansion, w.B.pr configuration_space.exists_bounded_local_ideal_expansion), 0⟩) := by
  have e : configuration_space.exists_bounded_local_ideal_expansion.add configuration_space.exists_bounded_local_ideal_expansion = configuration_space.exists_bounded_local_ideal_expansion := (add_zero_and_zero_add _).1
  exact ⟨(congrArg (fun z => ρ₀.U ⟨z, 0⟩ ⊔ ρ₀.K ⟨z, 0⟩) e).symm,
    (congrArg (fun z => ρ₀.K ⟨z, 0⟩) e).symm,
    rfl, rfl, fun b a m => w.agree (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m
      (fun k => (b k).c.2) fun i => (a i).c.2⟩

variable {ρ₀ : MonotoneSubspacePair r₀} (m : ConfigurationQuotientModel ρ₀)

theorem same_power_classes_of_decomposition {x : configuration_space indexed_three_by_three_matrix} (hx : x.ProjectiveKobayashiChain) (γ : ℝ → WeightedSequenceRelations I I') (h₀ : γ 0 = WeightedSequenceRelations.exists_bounded_local_ideal_expansion I I')
    (hγ : ∀ y, (γ y).1.1.add (γ y).1.2 = configuration_condition_transform x y) (b : ℝ) :
    SamePowerClasses (ρ := matrix_subspace_comparison_1 I I' ρ₀) (ρ' := subspace_pair_data ρ) ⟨WeightedSequenceRelations.exists_bounded_local_ideal_expansion I I', 0⟩ m.W W Unit
      ((m.F x).step b)
      (W.read Unit (ρ.mat_100 ⟨(w.A.pr configuration_space.exists_bounded_local_ideal_expansion, w.B.pr configuration_space.exists_bounded_local_ideal_expansion), 0⟩
        (fun y => (w.A.pc (γ y).1.1, w.B.pc (γ y).1.2)) 0 b)) := by
  have e : (matrix_subspace_comparison_1 I I' ρ₀).mat_100 ⟨WeightedSequenceRelations.exists_bounded_local_ideal_expansion I I', 0⟩ γ 0 b = configuration_subspace ρ₀ x 0 b := by
    rw [configuration_subspace, ← funext hγ, ← (add_zero_and_zero_add configuration_space.exists_bounded_local_ideal_expansion).1]; rfl
  rw [m.step x hx b, ← e]
  exact ScaledFiltrationCompatibility.mat_100 (ρ := matrix_subspace_comparison_1 I I' ρ₀) (ρ' := subspace_pair_data ρ) (by rw [h₀]; exact matrix_relation_of_modular_compatibility ρ₀ ρ) b

theorem exists_same_power_classes_source (h : MatrixMoveCompatibility r₀) {S : m.W.N.Sub μ} (hS : GeneratedSubspace (configuration_subspaces configuration_space.ProjectiveKobayashiChain m.F I) μ S) :
    ∃ S' : W.N.Sub μ, SamePowerClasses (ρ := matrix_subspace_comparison_1 I I' ρ₀) (ρ' := subspace_pair_data ρ) ⟨WeightedSequenceRelations.exists_bounded_local_ideal_expansion I I', 0⟩
      m.W W μ S S' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, approximation_submodule_condition (F := w.A) (fun u => (u, w.B.pc configuration_space.exists_bounded_local_ideal_expansion))
          (fun τ => (τ, w.B.pr configuration_space.exists_bounded_local_ideal_expansion)) W (U k)) ∧
        ((∃ q, S' = exists_independent_test_columns q U) ∨ ∃ p, S' = exists_complementary_rank_minor p U) := by
  refine (matrix_relation_of_modular_compatibility ρ₀ ρ).exists_same_power_classes_generated (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hS
  rintro _ ⟨x, b, hx, hI, rfl⟩
  exact ⟨_, same_power_classes_of_decomposition W m hx (fun y => ⟨(configuration_condition_transform x y, configuration_space.exists_bounded_local_ideal_expansion),
    configuration_constraint.configuration_condition_transform ⟨hx, hI⟩ y, configuration_constraint_local_ideal_expansion I'⟩) (Subtype.ext (by simp
    [WeightedSequenceRelations.exists_bounded_local_ideal_expansion, configuration_condition_transform])) (fun y => (add_zero_and_zero_add _).1) b,
    (tagged_matrix_preservation_left w).transformed_profile_identity W h ⟨hx, hI⟩ b⟩

theorem exists_same_power_classes_target (h : MatrixMoveCompatibility r₀) {T : m.W.N.Sub μ} (hT : GeneratedSubspace (configuration_subspaces configuration_space.ProjectiveKobayashiChain m.F I') μ T) :
    ∃ T' : W.N.Sub μ, SamePowerClasses (ρ := matrix_subspace_comparison_1 I I' ρ₀) (ρ' := subspace_pair_data ρ) ⟨WeightedSequenceRelations.exists_bounded_local_ideal_expansion I I', 0⟩
      m.W W μ T T' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, approximation_submodule_condition (F := w.B) (fun u => (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, u))
          (fun τ => (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, τ)) W (U k)) ∧
        ((∃ q, T' = exists_independent_test_columns q U) ∨ ∃ p, T' = exists_complementary_rank_minor p U) := by
  refine (matrix_relation_of_modular_compatibility ρ₀ ρ).exists_same_power_classes_generated (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hT
  rintro _ ⟨x, b, hx, hI, rfl⟩
  exact ⟨_, same_power_classes_of_decomposition W m hx (fun y => ⟨(configuration_space.exists_bounded_local_ideal_expansion, configuration_condition_transform x y), configuration_constraint_local_ideal_expansion I,
    configuration_constraint.configuration_condition_transform ⟨hx, hI⟩ y⟩) (Subtype.ext (by simp
    [WeightedSequenceRelations.exists_bounded_local_ideal_expansion, configuration_condition_transform])) (fun y => (add_zero_and_zero_add _).2) b,
    (tagged_matrix_preservation_right w).transformed_profile_identity W h ⟨hx, hI⟩ b⟩

end Ari_102.FiniteConfigurations.MatrixSpans
