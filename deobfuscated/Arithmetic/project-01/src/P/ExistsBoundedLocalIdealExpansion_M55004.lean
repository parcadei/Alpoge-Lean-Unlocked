module

public import P.TaggedMatrixPreservation_M76174

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixSpans
open int_102.Sub

variable {r₀ : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} {I I' : Finset indexed_three_by_three_matrix} (w : ProductMatrixModel r₀ I I')
  {ι κ μ ι' κ' μ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ'] [Fintype μ']

theorem regular_product_compatible_of_witness : regular_product_compatible w.A.r w.B.r w.r := w.mul

theorem rel_base_left {u : w.A.C} (hu : BoundedLevelPresentation w.A u) (u' : w.B.C) : w.r.regular_function_pair_condition (u, u') (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, u') := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [regular_function_pair_refl _, w.rel_base_left x b u' hx hσ]

theorem rel_base_right (u : w.A.C) {u' : w.B.C} (hu : BoundedLevelPresentation w.B u') : w.r.regular_function_pair_condition (u, u') (u, w.B.pc configuration_space.exists_bounded_local_ideal_expansion) := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [regular_function_pair_refl _, w.rel_base_right x b u hx hσ]

theorem product_transfer_left {τ : w.A.R} (hτ : admissible_matrix_parameter w.A τ) (τ' : w.B.R) : w.r.regular_parameter_condition (τ, τ') (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, τ') := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [regular_parameter_refl _, w.product_transfer_left x b τ' hx hσ]

theorem product_transfer_right (τ : w.A.R) {τ' : w.B.R} (hτ : admissible_matrix_parameter w.B τ') : w.r.regular_parameter_condition (τ, τ') (τ, w.B.pr configuration_space.exists_bounded_local_ideal_expansion) := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [regular_parameter_refl _, w.product_transfer_right x b τ hx hσ]

theorem unit_matrix_value {I : Finset indexed_three_by_three_matrix} (F : ConfigurationFieldModel r₀ I) :
    F.r.N (norm_kronecker_eq_mul 0 fun _ => F.pr configuration_space.exists_bounded_local_ideal_expansion) (norm_kronecker_eq_mul 0 fun _ => F.pc configuration_space.exists_bounded_local_ideal_expansion) (1 : Matrix Unit Unit ℚ) = 1 :=
  NNReal.eq (by simpa using matrix_norm_one_eq_card F Unit)

theorem tagged_matrix_preservation_left : TaggedMatrixPreservation w.A w.r (fun u => (u, w.B.pc configuration_space.exists_bounded_local_ideal_expansion)) fun τ => (τ, w.B.pr configuration_space.exists_bounded_local_ideal_expansion) where
  matrix_norm_scaling_smul := w.matrix_norm_scaling_smul
  level_eq_mul_next {ι κ} _ _ b a m := by
    have h := w.mul b a m (norm_kronecker_eq_mul 0 fun _ : Unit => w.B.pr configuration_space.exists_bounded_local_ideal_expansion) (norm_kronecker_eq_mul 0 fun _ : Unit => w.B.pc configuration_space.exists_bounded_local_ideal_expansion) 1
    rw [unit_matrix_value, mul_one,
      ← w.r.exists_integral_reindexing _ _ _ (Equiv.prodUnique ι Unit).symm (Equiv.prodUnique κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, norm_kronecker_eq_mul]
    · funext i; simp [Tag.map, Tag.mul, norm_kronecker_eq_mul]
    · ext k i; simp
  right_index_matrix_condition _ hu := rel_base_left w hu _
  relation_of_eventually_weight_nonpos _ hτ := product_transfer_left w hτ _

theorem tagged_matrix_preservation_right : TaggedMatrixPreservation w.B w.r (fun u => (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, u)) fun τ => (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, τ) where
  matrix_norm_scaling_smul := w.matrix_norm_scaling_smul
  level_eq_mul_next {ι κ} _ _ b a m := by
    have h := w.mul (norm_kronecker_eq_mul 0 fun _ : Unit => w.A.pr configuration_space.exists_bounded_local_ideal_expansion) (norm_kronecker_eq_mul 0 fun _ : Unit => w.A.pc configuration_space.exists_bounded_local_ideal_expansion) 1 b a m
    rw [unit_matrix_value, one_mul,
      ← w.r.exists_integral_reindexing _ _ _ (Equiv.uniqueProd ι Unit).symm (Equiv.uniqueProd κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, norm_kronecker_eq_mul]
    · funext i; simp [Tag.map, Tag.mul, norm_kronecker_eq_mul]
    · ext k i; simp
  right_index_matrix_condition _ hu := rel_base_right w _ hu
  relation_of_eventually_weight_nonpos _ hτ := product_transfer_right w _ hτ

variable {w} {ρ : MonotoneSubspacePair w.r}
  (W : NumberFieldApproximationData ρ (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, w.B.pc configuration_space.exists_bounded_local_ideal_expansion) (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, w.B.pr configuration_space.exists_bounded_local_ideal_expansion))
  {a : ι → w.A.C} {a' : ι' → w.B.C} {b : κ → w.A.R} {b' : κ' → w.B.R}
  (ha : ∀ i, BoundedLevelPresentation w.A (a i)) (ha' : ∀ i, BoundedLevelPresentation w.B (a' i)) (hb : ∀ k, admissible_matrix_parameter w.A (b k)) (hb' : ∀ k, admissible_matrix_parameter w.B (b' k))
  (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ)

include ha hb' in
theorem eventually_bounded_ratio_multiplier : Fin_101.eta_100 (M := W.N) ((exists_independent_test_columns q fun i => prime_degree_bounds_map_cast_int_matrix W (a i, w.B.pc configuration_space.exists_bounded_local_ideal_expansion)).sum_bilinear_columns_mul_transpose
      (exists_complementary_rank_minor p' fun k => local_bound_matrix_image W (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, b' k))) =
    Fin_101.eta_100 (M := W.N) (exists_independent_test_columns q fun i => prime_degree_bounds_map_cast_int_matrix W (a i, w.B.pc configuration_space.exists_bounded_local_ideal_expansion)) *
      Fin_101.eta_100 (M := W.N) (exists_complementary_rank_minor p' fun k => local_bound_matrix_image W (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, b' k)) := by
  classical
  rw [(tagged_matrix_preservation_left w).bounded_multiplier_of_rational_matrix W ha, (tagged_matrix_preservation_right w).matrix_image_measure_bound W hb', column_product_eq_inf, test_columns_kronecker_one, minor_one_kronecker,
    finite_rank_ratio_bound (a := fun i : ι × μ' => (a i.1, w.B.pc configuration_space.exists_bounded_local_ideal_expansion))
      (b := fun k : μ × κ' => (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, b' k.2)) (fun i => rel_base_left w (ha i.1) _)
      (fun k => product_transfer_right w _ (hb' k.2)), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    regular_product_compatible.norm_kronecker_eq_mul (regular_product_compatible_of_witness w) (fun _ => w.A.pr configuration_space.exists_bounded_local_ideal_expansion) a q (fun _ => w.B.pr configuration_space.exists_bounded_local_ideal_expansion) (fun _ => w.B.pc configuration_space.exists_bounded_local_ideal_expansion) 1,
    regular_product_compatible.norm_kronecker_eq_mul (regular_product_compatible_of_witness w) (fun _ => w.A.pr configuration_space.exists_bounded_local_ideal_expansion) a q b' (fun _ => w.B.pc configuration_space.exists_bounded_local_ideal_expansion) p', matrix_norm_one_eq_card, mul_sub]

include hb ha' in
theorem eventually_matrix_ratio_multiplier : Fin_101.eta_100 (M := W.N) ((exists_complementary_rank_minor p fun k => local_bound_matrix_image W (b k, w.B.pr configuration_space.exists_bounded_local_ideal_expansion)).sum_bilinear_columns_mul_transpose
      (exists_independent_test_columns q' fun i => prime_degree_bounds_map_cast_int_matrix W (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, a' i))) =
    Fin_101.eta_100 (M := W.N) (exists_complementary_rank_minor p fun k => local_bound_matrix_image W (b k, w.B.pr configuration_space.exists_bounded_local_ideal_expansion)) *
      Fin_101.eta_100 (M := W.N) (exists_independent_test_columns q' fun i => prime_degree_bounds_map_cast_int_matrix W (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, a' i)) := by
  classical
  rw [(tagged_matrix_preservation_left w).matrix_image_measure_bound W hb, (tagged_matrix_preservation_right w).bounded_multiplier_of_rational_matrix W ha', column_product_eq_inf, minor_kronecker_one, test_columns_one_kronecker, inf_comm,
    finite_rank_ratio_bound (a := fun i : μ × ι' => (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, a' i.2))
      (b := fun k : κ × μ' => (b k.1, w.B.pr configuration_space.exists_bounded_local_ideal_expansion)) (fun i => rel_base_right w _ (ha' i.2))
      (fun k => product_transfer_left w (hb k.1) _), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    regular_product_compatible.norm_kronecker_eq_mul (regular_product_compatible_of_witness w) (fun _ => w.A.pr configuration_space.exists_bounded_local_ideal_expansion) (fun _ => w.A.pc configuration_space.exists_bounded_local_ideal_expansion) 1
      (fun _ => w.B.pr configuration_space.exists_bounded_local_ideal_expansion) a' q',
    regular_product_compatible.norm_kronecker_eq_mul (regular_product_compatible_of_witness w) b (fun _ => w.A.pc configuration_space.exists_bounded_local_ideal_expansion) p (fun _ => w.B.pr configuration_space.exists_bounded_local_ideal_expansion) a' q', matrix_norm_one_eq_card, sub_mul]

include ha ha' in
theorem eventually_finite_rank_multiplier : Fin_101.eta_100 (M := W.N) ((exists_independent_test_columns q fun i => prime_degree_bounds_map_cast_int_matrix W (a i, w.B.pc configuration_space.exists_bounded_local_ideal_expansion)).sum_bilinear_columns_mul_transpose
      (exists_independent_test_columns q' fun i => prime_degree_bounds_map_cast_int_matrix W (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, a' i))) =
    Fin_101.eta_100 (M := W.N) (exists_independent_test_columns q fun i => prime_degree_bounds_map_cast_int_matrix W (a i, w.B.pc configuration_space.exists_bounded_local_ideal_expansion)) *
      Fin_101.eta_100 (M := W.N) (exists_independent_test_columns q' fun i => prime_degree_bounds_map_cast_int_matrix W (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, a' i)) := by
  classical
  rw [(tagged_matrix_preservation_left w).bounded_multiplier_of_rational_matrix W ha, (tagged_matrix_preservation_right w).bounded_multiplier_of_rational_matrix W ha', column_product_eq_inf, test_columns_kronecker_one, test_columns_one_kronecker]
  have h := Fin_101.weight_sup_add_weight_inf (M := W.N)
    (exists_independent_test_columns (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => prime_degree_bounds_map_cast_int_matrix W (a i.1, w.B.pc configuration_space.exists_bounded_local_ideal_expansion))
    (exists_independent_test_columns ((1 : Matrix μ μ ℚ) ⊗ₖ q') fun i => prime_degree_bounds_map_cast_int_matrix W (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, a' i.2))
  have e : (Sum.elim (fun i : ι × μ' => prime_degree_bounds_map_cast_int_matrix W (a i.1, w.B.pc configuration_space.exists_bounded_local_ideal_expansion))
      fun i : μ × ι' => prime_degree_bounds_map_cast_int_matrix W (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, a' i.2)) =
      fun i => prime_degree_bounds_map_cast_int_matrix W (paired_coordinate_family (w.A.pc configuration_space.exists_bounded_local_ideal_expansion) (w.B.pc configuration_space.exists_bounded_local_ideal_expansion) a a' μ μ' i) := by
    funext i; cases i <;> rfl
  rw [← test_columns_append_eq_sup, e, bounded_multiplier_of_rational_matrix (by rintro (i | i); exacts [rel_base_left w (ha i.1) _, rel_base_right w _ (ha' i.2)]),
    regular_product_norm_comparison w.matrix_norm_scaling_smul (regular_product_compatible_of_witness w) (matrix_bound_of_integer_weights _ ha q) (matrix_bound_of_integer_weights _ ha' q') (matrix_norm_one_eq_card _ μ) (matrix_norm_one_eq_card _ μ')
      (fun i => rel_base_left w (ha i)) fun u j => rel_base_right w u (ha' j),
    bounded_multiplier_of_rational_matrix (a := fun i : ι × μ' => (a i.1, w.B.pc configuration_space.exists_bounded_local_ideal_expansion)) fun i => rel_base_left w (ha i.1) _,
    bounded_multiplier_of_rational_matrix (a := fun i : μ × ι' => (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, a' i.2)) fun i => rel_base_right w _ (ha' i.2),
    regular_product_compatible.norm_kronecker_eq_mul (regular_product_compatible_of_witness w) (fun _ => w.A.pr configuration_space.exists_bounded_local_ideal_expansion) a q (fun _ => w.B.pr configuration_space.exists_bounded_local_ideal_expansion) (fun _ => w.B.pc configuration_space.exists_bounded_local_ideal_expansion) 1,
    regular_product_compatible.norm_kronecker_eq_mul (regular_product_compatible_of_witness w) (fun _ => w.A.pr configuration_space.exists_bounded_local_ideal_expansion) (fun _ => w.A.pc configuration_space.exists_bounded_local_ideal_expansion) 1
      (fun _ => w.B.pr configuration_space.exists_bounded_local_ideal_expansion) a' q',
    matrix_norm_one_eq_card, matrix_norm_one_eq_card] at h
  linarith

include hb hb' in
theorem eventually_measure_ratio_multiplier : Fin_101.eta_100 (M := W.N) ((exists_complementary_rank_minor p fun k => local_bound_matrix_image W (b k, w.B.pr configuration_space.exists_bounded_local_ideal_expansion)).sum_bilinear_columns_mul_transpose
      (exists_complementary_rank_minor p' fun k => local_bound_matrix_image W (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, b' k))) =
    Fin_101.eta_100 (M := W.N) (exists_complementary_rank_minor p fun k => local_bound_matrix_image W (b k, w.B.pr configuration_space.exists_bounded_local_ideal_expansion)) *
      Fin_101.eta_100 (M := W.N) (exists_complementary_rank_minor p' fun k => local_bound_matrix_image W (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, b' k)) := by
  classical
  have e : (Sum.elim (fun k : κ × μ' => local_bound_matrix_image W (b k.1, w.B.pr configuration_space.exists_bounded_local_ideal_expansion))
      fun k : μ × κ' => local_bound_matrix_image W (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, b' k.2)) =
      fun k => local_bound_matrix_image W (paired_coordinate_family (w.A.pr configuration_space.exists_bounded_local_ideal_expansion) (w.B.pr configuration_space.exists_bounded_local_ideal_expansion) b b' μ μ' k) := by
    funext k; cases k <;> rfl
  rw [(tagged_matrix_preservation_left w).matrix_image_measure_bound W hb, (tagged_matrix_preservation_right w).matrix_image_measure_bound W hb', column_product_eq_inf, minor_kronecker_one, minor_one_kronecker, ← complementary_minor_inf, e,
    matrix_image_measure_bound (by rintro (k | k); exacts [product_transfer_left w (hb k.1) _, product_transfer_right w _ (hb' k.2)]),
    matrix_scaling_comparison w.matrix_norm_scaling_smul (regular_product_compatible_of_witness w) (matrix_condition_of_entrywise _ hb p) (matrix_condition_of_entrywise _ hb' p') (matrix_norm_one_eq_card _ μ) (matrix_norm_one_eq_card _ μ')
      (fun k => product_transfer_left w (hb k)) fun τ k => product_transfer_right w τ (hb' k), ← Matrix.one_kronecker_one,
    regular_product_compatible.norm_kronecker_eq_mul (regular_product_compatible_of_witness w) (fun _ => w.A.pr configuration_space.exists_bounded_local_ideal_expansion) (fun _ => w.A.pc configuration_space.exists_bounded_local_ideal_expansion) 1 (fun _ => w.B.pr configuration_space.exists_bounded_local_ideal_expansion)
      (fun _ => w.B.pc configuration_space.exists_bounded_local_ideal_expansion) 1, matrix_norm_one_eq_card, matrix_norm_one_eq_card]
  ring

theorem column_weight_eq_finrank_mul {U : ι → W.N.Sub Unit} {U' : ι' → W.N.Sub Unit}
    (hU : ∀ i, approximation_submodule_condition (F := w.A) (fun u => (u, w.B.pc configuration_space.exists_bounded_local_ideal_expansion)) (fun τ => (τ, w.B.pr configuration_space.exists_bounded_local_ideal_expansion)) W (U i))
    (hU' : ∀ i, approximation_submodule_condition (F := w.B) (fun u => (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, u)) (fun τ => (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, τ)) W (U' i))
    {S : W.N.Sub μ} {T : W.N.Sub μ'} (hS : (∃ q, S = exists_independent_test_columns q U) ∨ ∃ p, S = exists_complementary_rank_minor p U)
    (hT : (∃ q, T = exists_independent_test_columns q U') ∨ ∃ p, T = exists_complementary_rank_minor p U') : Fin_101.eta_100 (M := W.N) (S.sum_bilinear_columns_mul_transpose T) = Fin_101.eta_100 S * Fin_101.eta_100 T := by
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> rcases hT with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, q, ha, e⟩ := exists_rational_matrix_domain_witness hU q
    obtain ⟨a', q', ha', e'⟩ := exists_rational_matrix_domain_witness hU' q'
    rw [e, e']; exact eventually_finite_rank_multiplier W ha ha' q q'
  · obtain ⟨a, q, ha, e⟩ := exists_rational_matrix_domain_witness hU q
    obtain ⟨b', p', hb', e'⟩ := exists_rational_matrix_image_witness hU' p'
    rw [e, e']; exact eventually_bounded_ratio_multiplier W ha hb' q p'
  · obtain ⟨b, p, hb, e⟩ := exists_rational_matrix_image_witness hU p
    obtain ⟨a', q', ha', e'⟩ := exists_rational_matrix_domain_witness hU' q'
    rw [e, e']; exact eventually_matrix_ratio_multiplier W ha' hb q' p
  · obtain ⟨b, p, hb, e⟩ := exists_rational_matrix_image_witness hU p
    obtain ⟨b', p', hb', e'⟩ := exists_rational_matrix_image_witness hU' p'
    rw [e, e']; exact eventually_measure_ratio_multiplier W hb hb' p p'

def map_tag {C C' : Type} (f : C → C') : Tag C →o Tag C' where
  toFun := Tag.map f
  monotone' _ _ h := ⟨congrArg f h.1, h.2⟩

def WeightedSequenceRelations (I I' : Finset indexed_three_by_three_matrix) : Type := {p : configuration_space indexed_three_by_three_matrix × configuration_space indexed_three_by_three_matrix // configuration_constraint I p.1 ∧ configuration_constraint I' p.2}

def matrix_subspace_comparison_1 (I I' : Finset indexed_three_by_three_matrix) (ρ₀ : MonotoneSubspacePair r₀) :=
  ρ₀.pull (map_tag fun p : WeightedSequenceRelations I I' => p.1.1.add p.1.2) (map_tag fun p : WeightedSequenceRelations I I' => p.1.1.add p.1.2)

def subspace_pair_data (ρ : MonotoneSubspacePair w.r) :=
  ρ.pull (map_tag fun p : WeightedSequenceRelations I I' => (w.A.pc p.1.1, w.B.pc p.1.2))
    (map_tag fun p : WeightedSequenceRelations I I' => (w.A.pr p.1.1, w.B.pr p.1.2))

def WeightedSequenceRelations.exists_bounded_local_ideal_expansion (I I' : Finset indexed_three_by_three_matrix) : WeightedSequenceRelations I I' := ⟨(configuration_space.exists_bounded_local_ideal_expansion, configuration_space.exists_bounded_local_ideal_expansion), configuration_constraint_local_ideal_expansion I, configuration_constraint_local_ideal_expansion I'⟩

theorem matrix_relation_of_modular_compatibility (ρ₀ : MonotoneSubspacePair r₀) (ρ : MonotoneSubspacePair w.r) :
    ScaledFiltrationCompatibility (ρ := matrix_subspace_comparison_1 I I' ρ₀) (ρ' := subspace_pair_data ρ) ⟨WeightedSequenceRelations.exists_bounded_local_ideal_expansion I I', 0⟩ ⟨WeightedSequenceRelations.exists_bounded_local_ideal_expansion I I', 0⟩
      (ρ₀.U ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩ ⊔ ρ₀.K ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩) (ρ₀.K ⟨configuration_space.exists_bounded_local_ideal_expansion, 0⟩)
      (ρ.U ⟨(w.A.pc configuration_space.exists_bounded_local_ideal_expansion, w.B.pc configuration_space.exists_bounded_local_ideal_expansion), 0⟩ ⊔ ρ.K ⟨(w.A.pr configuration_space.exists_bounded_local_ideal_expansion, w.B.pr configuration_space.exists_bounded_local_ideal_expansion), 0⟩)
      (ρ.K ⟨(w.A.pr configuration_space.exists_bounded_local_ideal_expansion, w.B.pr configuration_space.exists_bounded_local_ideal_expansion), 0⟩) where
  hA := congrArg (fun x => ρ₀.U ⟨x, 0⟩ ⊔ ρ₀.K ⟨x, 0⟩) (add_zero_and_zero_add configuration_space.exists_bounded_local_ideal_expansion).1.symm
  hB := congrArg (fun x => ρ₀.K ⟨x, 0⟩) (add_zero_and_zero_add configuration_space.exists_bounded_local_ideal_expansion).1.symm
  hA' := rfl
  hB' := rfl
  hN b a m := w.agree (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m (fun k => (b k).c.2) fun i => (a i).c.2

variable {ρ₀ : MonotoneSubspacePair r₀} (m : ConfigurationQuotientModel ρ₀)

theorem same_power_classes_of_decomposition {x : configuration_space indexed_three_by_three_matrix} (hx : x.ProjectiveKobayashiChain) (γ : ℝ → WeightedSequenceRelations I I') (h₀ : γ 0 = WeightedSequenceRelations.exists_bounded_local_ideal_expansion I I')
    (hγ : ∀ y, (γ y).1.1.add (γ y).1.2 = configuration_condition_transform x y) (b : ℝ) :
    SamePowerClasses (ρ := matrix_subspace_comparison_1 I I' ρ₀) (ρ' := subspace_pair_data ρ) ⟨WeightedSequenceRelations.exists_bounded_local_ideal_expansion I I', 0⟩ m.W W Unit ((m.F x).step b)
      (W.read Unit (ρ.mat_100 ⟨(w.A.pr configuration_space.exists_bounded_local_ideal_expansion, w.B.pr configuration_space.exists_bounded_local_ideal_expansion), 0⟩
        (fun y => (w.A.pc (γ y).1.1, w.B.pc (γ y).1.2)) 0 b)) := by
  have L := matrix_relation_of_modular_compatibility ρ₀ ρ
  rw [← h₀] at L
  have e : (matrix_subspace_comparison_1 I I' ρ₀).mat_100 ⟨γ 0, 0⟩ γ 0 b = configuration_subspace ρ₀ x 0 b := by
    rw [configuration_subspace, ← funext hγ, ← (add_zero_and_zero_add configuration_space.exists_bounded_local_ideal_expansion).1, h₀]
    rfl
  have h := ScaledFiltrationCompatibility.mat_100 (ρ := matrix_subspace_comparison_1 I I' ρ₀) (ρ' := subspace_pair_data ρ) (W := m.W) (W' := W) (γ := γ) L b
  rw [e, h₀] at h
  rw [m.step x hx]
  exact h

theorem exists_same_power_classes_source (h : MatrixMoveCompatibility r₀) {S : m.W.N.Sub μ} (hS : GeneratedSubspace (configuration_subspaces configuration_space.ProjectiveKobayashiChain m.F I) μ S) :
    ∃ S' : W.N.Sub μ, SamePowerClasses (ρ := matrix_subspace_comparison_1 I I' ρ₀) (ρ' := subspace_pair_data ρ) ⟨WeightedSequenceRelations.exists_bounded_local_ideal_expansion I I', 0⟩ m.W W μ S S' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, approximation_submodule_condition (F := w.A) (fun u => (u, w.B.pc configuration_space.exists_bounded_local_ideal_expansion)) (fun τ => (τ, w.B.pr configuration_space.exists_bounded_local_ideal_expansion)) W (U k)) ∧
        ((∃ q, S' = exists_independent_test_columns q U) ∨ ∃ p, S' = exists_complementary_rank_minor p U) := by
  refine ScaledFiltrationCompatibility.exists_same_power_classes_generated (ρ := matrix_subspace_comparison_1 I I' ρ₀) (ρ' := subspace_pair_data ρ) (matrix_relation_of_modular_compatibility ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hS
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx' : configuration_constraint I x := ⟨hx, hI⟩
  exact ⟨_, same_power_classes_of_decomposition W m hx (fun y => ⟨(configuration_condition_transform x y, configuration_space.exists_bounded_local_ideal_expansion), hx'.configuration_condition_transform y, configuration_constraint_local_ideal_expansion I'⟩)
    (Subtype.ext (Prod.ext (ite_eq_left le_rfl) rfl)) (fun y => (add_zero_and_zero_add _).1) b, (tagged_matrix_preservation_left w).transformed_profile_identity W h hx' b⟩

theorem exists_same_power_classes_target (h : MatrixMoveCompatibility r₀) {T : m.W.N.Sub μ} (hT : GeneratedSubspace (configuration_subspaces configuration_space.ProjectiveKobayashiChain m.F I') μ T) :
    ∃ T' : W.N.Sub μ, SamePowerClasses (ρ := matrix_subspace_comparison_1 I I' ρ₀) (ρ' := subspace_pair_data ρ) ⟨WeightedSequenceRelations.exists_bounded_local_ideal_expansion I I', 0⟩ m.W W μ T T' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, approximation_submodule_condition (F := w.B) (fun u => (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, u)) (fun τ => (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, τ)) W (U k)) ∧
        ((∃ q, T' = exists_independent_test_columns q U) ∨ ∃ p, T' = exists_complementary_rank_minor p U) := by
  refine ScaledFiltrationCompatibility.exists_same_power_classes_generated (ρ := matrix_subspace_comparison_1 I I' ρ₀) (ρ' := subspace_pair_data ρ) (matrix_relation_of_modular_compatibility ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hT
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx' : configuration_constraint I' x := ⟨hx, hI⟩
  exact ⟨_, same_power_classes_of_decomposition W m hx (fun y => ⟨(configuration_space.exists_bounded_local_ideal_expansion, configuration_condition_transform x y), configuration_constraint_local_ideal_expansion I, hx'.configuration_condition_transform y⟩)
    (Subtype.ext (Prod.ext rfl (ite_eq_left le_rfl))) (fun y => (add_zero_and_zero_add _).2) b, (tagged_matrix_preservation_right w).transformed_profile_identity W h hx' b⟩

end Ari_102.FiniteConfigurations.MatrixSpans
