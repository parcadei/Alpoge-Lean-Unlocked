module
public import P.ImageTopEqPower_M50779
public import P.ExistsPermIffConstantOnClasses_M66127

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.FiniteMatrixWeights
open DenseRationalPlaceSystem

variable {A : DenseRationalPlaceSystem} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

section AdmissibleSubobjectAction
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

omit [Fintype κ] in
theorem binary_map_apply_eq_sum (t : Matrix κ ι R) (x : ι → W) (k : κ) : arithmeticAction_1 W t x k = ∑ i, t k i • x i := rfl

omit [Fintype μ] in
theorem matrix_mul_action_eq_comp_apply (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) : arithmeticAction_1 W (s * t) x = arithmeticAction_1 W s (arithmeticAction_1 W t x) :=
  Ari_102.matrix_mul_action_eq_comp_apply s t x

omit [Fintype κ] in
theorem permutation_matrix_action (e : ι ≃ κ) (x : ι → W) : arithmeticAction_1 W (reindexing_matrix R e) x = x ∘ e.symm := by
  funext k
  rw [Ari_102.binary_map_apply_eq_sum, Finset.sum_eq_single (e.symm k) (fun i _ hi => ?_) (by simp)]
  · simp [reindexing_matrix]
  · simp [reindexing_matrix, show e i ≠ k from fun h => hi (by rw [← h, e.symm_apply_apply])]

omit [Fintype κ] [Fintype κ'] in
theorem matrix_action_from_blocks (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (x : ι ⊕ ι' → W) :
    arithmeticAction_1 W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (arithmeticAction_1 W t (x ∘ .inl)) (arithmeticAction_1 W t' (x ∘ .inr)) := by
  rw [Ari_102.matrix_action_from_blocks]; simp; rfl

theorem projection_action_eq_comp_inl (x : ι ⊕ κ → W) : arithmeticAction_1 W (cast_int_matrix R (left_projection_matrix ι κ)) x = x ∘ .inl := by
  funext i; simp [Ari_102.binary_map_apply_eq_sum, cast_int_matrix, left_projection_matrix]

omit [Fintype ι] in
theorem right_inclusion_matrix_action (x : κ → W) : arithmeticAction_1 W (cast_int_matrix R (inr_matrix ι κ)) x = Sum.elim (fun _ => 0) x := by
  funext j
  rcases j with i | k
  · simp [Ari_102.binary_map_apply_eq_sum, cast_int_matrix, inr_matrix]
  · rw [Ari_102.binary_map_apply_eq_sum, Finset.sum_eq_single k (fun k' _ h => by simp [cast_int_matrix, inr_matrix, Ne.symm h]) (by simp)]
    simp [cast_int_matrix, inr_matrix]
end AdmissibleSubobjectAction

omit [Fintype ι] in
theorem subobject_ext {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' :=
  Subtype.ext (SetLike.ext h)

theorem variable_pow_eq_sum_iff_map {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, arithmeticAction_1 A.M.W t x = y := Submodule.mem_map

private theorem mem_matrix_preimage_iff {t : Matrix κ ι ℚ} {S : A.M.Sub κ} {y} :
    y ∈ (S.exi_108 t).1 ↔ arithmeticAction_1 A.M.W t y ∈ S.1 := Submodule.mem_comap

private theorem mem_inf_iff_1 {S S' : A.M.Sub ι} {y} : y ∈ (S ⊓ S').1 ↔ y ∈ S.1 ∧ y ∈ S'.1 := Iff.rfl

theorem mem_reindex_iff {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (exists_perm_iff_constant_on_classes e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [variable_pow_eq_sum_iff_map]
  simp only [permutation_matrix_action]
  refine ⟨fun ⟨x, hx, hxy⟩ => ?_, fun h => ⟨y ∘ e, h, by funext k; simp⟩⟩
  convert hx using 1; subst hxy; funext i; simp

theorem mem_sum_submodule_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (is_big_o_finset_sum S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem mem_right_pullback_iff {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) y ∈ S.1 := by
  rw [flat, mem_matrix_preimage_iff, right_inclusion_matrix_action]

theorem mem_left_projection_iff {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (height_bound_of_log_estimate S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [height_bound_of_log_estimate, variable_pow_eq_sum_iff_map]
  simp only [projection_action_eq_comp_inl]
  exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x ∘ .inr, by rwa [← hxy, Sum.elim_comp_inl_inr]⟩,
    fun ⟨z, hz⟩ => ⟨_, hz, Sum.elim_comp_inl y z⟩⟩

omit [Fintype κ] in
theorem mem_iinf_iff [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  rw [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => trivial
  | insert j T _ ih => rw [Finset.inf_insert]; exact ⟨h j, ih⟩

theorem mem_coordinate_product_iff {U : ι → A.M.Sub Unit} {y} : y ∈ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U).1 ↔ ∀ j, (fun _ => y j) ∈ (U j).1 := by
  classical
  rw [weighted_atlas_transform.deriv_eq_sum_of_weighted_sum, mem_iinf_iff]
  refine forall_congr' fun j => ?_
  change arithmeticAction_1 A.M.W _ y ∈ (U j).1 ↔ _
  convert Iff.rfl using 3
  change y j = ∑ i, (if i = j then (1 : ℚ) else 0) • y i
  rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp)]; simp

theorem reindex_refl_1 (S : A.M.Sub ι) : exists_perm_iff_constant_on_classes (.refl ι) S = S :=
  subobject_ext fun y => by rw [mem_reindex_iff]; rfl

theorem reindex_submodule_comp (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : exists_perm_iff_constant_on_classes f (exists_perm_iff_constant_on_classes e S) = exists_perm_iff_constant_on_classes (e.trans f) S :=
  subobject_ext fun y => by rw [mem_reindex_iff, mem_reindex_iff, mem_reindex_iff]; rfl

theorem reindex_direct_sum (e : ι ≃ ι') (f : κ ≃ κ') (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    exists_perm_iff_constant_on_classes (e.sumCongr f) (is_big_o_finset_sum S S') = is_big_o_finset_sum (exists_perm_iff_constant_on_classes e S) (exists_perm_iff_constant_on_classes f S') :=
  subobject_ext fun y => by rw [mem_reindex_iff, mem_sum_submodule_iff, mem_sum_submodule_iff, mem_reindex_iff, mem_reindex_iff]; rfl

theorem sum_comm_reindex (S : A.M.Sub ι) (S' : A.M.Sub κ) : exists_perm_iff_constant_on_classes (.sumComm ι κ) (is_big_o_finset_sum S S') = is_big_o_finset_sum S' S :=
  subobject_ext fun y => by rw [mem_reindex_iff, mem_sum_submodule_iff, mem_sum_submodule_iff]; exact and_comm

theorem sum_assoc_reindex (S : A.M.Sub ι) (S' : A.M.Sub κ) (S'' : A.M.Sub μ) :
    exists_perm_iff_constant_on_classes (.sumAssoc ι κ μ) (is_big_o_finset_sum (is_big_o_finset_sum S S') S'') = is_big_o_finset_sum S (is_big_o_finset_sum S' S'') :=
  subobject_ext fun y => by rw [mem_reindex_iff, mem_sum_submodule_iff, mem_sum_submodule_iff, mem_sum_submodule_iff, mem_sum_submodule_iff]; exact and_assoc

theorem sum_restrict_right [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : exists_perm_iff_constant_on_classes (.emptySum ι κ) (is_big_o_finset_sum S S') = S' := by
  refine subobject_ext fun y => ?_
  rw [mem_reindex_iff, mem_sum_submodule_iff, show (y ∘ Equiv.emptySum ι κ) ∘ Sum.inl = 0 from funext fun i => isEmptyElim i]
  exact (and_iff_right S.1.zero_mem).trans (iff_of_eq (congrArg (· ∈ S'.1) (funext fun k => by simp)))

theorem submodule_sum_unit (U : A.M.Sub Unit) : weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (fun _ : Unit => U) = U :=
  subobject_ext fun y => by rw [mem_coordinate_product_iff]; exact ⟨fun h => h (), fun h _ => h⟩

theorem weighted_transform_derivative_congr (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (Sum.elim U U') = is_big_o_finset_sum (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U') :=
  subobject_ext fun y => by rw [mem_coordinate_product_iff, mem_sum_submodule_iff, mem_coordinate_product_iff, mem_coordinate_product_iff, Sum.forall]; rfl

theorem arithmetic_action_mul_image (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : prime_degree_bounds_map_cast_int_matrix (s * t) S = prime_degree_bounds_map_cast_int_matrix s (prime_degree_bounds_map_cast_int_matrix t S) :=
  subobject_ext fun y => by
    have hc : cast_int_matrix ℚ (s * t) = cast_int_matrix ℚ s * cast_int_matrix ℚ t := by ext m i; simp [cast_int_matrix, Matrix.mul_apply]
    simp only [prime_degree_bounds_map_cast_int_matrix, variable_pow_eq_sum_iff_map, hc, Ari_102.matrix_mul_action_eq_comp_apply]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨_, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, hz⟩, h⟩ => ⟨x, hx, hz ▸ h⟩⟩

theorem auxiliary_space_one [DecidableEq ι] (S : A.M.Sub ι) : prime_degree_bounds_map_cast_int_matrix (1 : Matrix ι ι ℤ) S = S := by
  have hc : cast_int_matrix ℚ (1 : Matrix ι ι ℤ) = 1 := by ext i j; simp [cast_int_matrix, Matrix.one_apply]
  refine subobject_ext fun y => ?_
  rw [prime_degree_bounds_map_cast_int_matrix, hc, variable_pow_eq_sum_iff_map]
  simp only [Ari_102.one_matrix_action]
  exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun h => ⟨y, h, rfl⟩⟩

omit [Fintype ι] [Fintype κ] in
private theorem cast_int_matrix_smul (q : ℤ) (t : Matrix κ ι ℤ) : cast_int_matrix ℚ (q • t) = (q : ℚ) • cast_int_matrix ℚ t := by
  ext k i; simp [cast_int_matrix]

theorem auxiliary_space_smul {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : prime_degree_bounds_map_cast_int_matrix (q • t) S = prime_degree_bounds_map_cast_int_matrix t S := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine subobject_ext fun y => ?_
  simp only [prime_degree_bounds_map_cast_int_matrix, variable_pow_eq_sum_iff_map, cast_int_matrix_smul, Ari_102.matrix_action_smul]
  refine ⟨fun ⟨x, hx, h⟩ => ⟨(q : ℚ) • x, S.1.smul_mem _ hx, by rw [← h, LinearMap.map_smul]⟩,
    fun ⟨x, hx, h⟩ => ⟨(q : ℚ)⁻¹ • x, S.1.smul_mem _ hx, ?_⟩⟩
  rw [← h, LinearMap.map_smul, smul_smul, mul_inv_cancel₀ hq', one_smul]

theorem auxiliary_space_reindex (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    prime_degree_bounds_map_cast_int_matrix (t.submatrix f.symm id) S = exists_perm_iff_constant_on_classes f (prime_degree_bounds_map_cast_int_matrix t S) := by
  refine subobject_ext fun y => ?_
  rw [mem_reindex_iff, prime_degree_bounds_map_cast_int_matrix, prime_degree_bounds_map_cast_int_matrix, variable_pow_eq_sum_iff_map, variable_pow_eq_sum_iff_map]
  have hact (x : ι → A.M.W) : arithmeticAction_1 A.M.W (cast_int_matrix ℚ (t.submatrix f.symm id)) x = arithmeticAction_1 A.M.W (cast_int_matrix ℚ t) x ∘ f.symm :=
    funext fun k => by simp [Ari_102.binary_map_apply_eq_sum, cast_int_matrix]
  simp only [hact]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, by rw [← h]; funext k; simp⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, by rw [h]; funext k; simp⟩⟩

theorem auxiliary_space_pairing_eq (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    prime_degree_bounds_map_cast_int_matrix (Matrix.fromBlocks t 0 0 t') (is_big_o_finset_sum S S') = is_big_o_finset_sum (prime_degree_bounds_map_cast_int_matrix t S) (prime_degree_bounds_map_cast_int_matrix t' S') := by
  refine subobject_ext fun y => ?_
  have hc : cast_int_matrix ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (cast_int_matrix ℚ t) 0 0 (cast_int_matrix ℚ t') := by
    simp [cast_int_matrix, Matrix.fromBlocks_map]
  simp only [prime_degree_bounds_map_cast_int_matrix, hc, variable_pow_eq_sum_iff_map, mem_sum_submodule_iff, matrix_action_from_blocks]
  refine ⟨fun ⟨x, ⟨hx, hx'⟩, h⟩ => ⟨⟨_, hx, by rw [← h]; rfl⟩, _, hx', by rw [← h]; rfl⟩, ?_⟩
  rintro ⟨⟨a, ha, hay⟩, b, hb, hby⟩
  refine ⟨Sum.elim a b, ⟨ha, hb⟩, funext fun k => ?_⟩
  rcases k with k | k
  exacts [congrFun hay k, congrFun hby k]

theorem height_bound_sum_reindex (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    height_bound_of_log_estimate (exists_perm_iff_constant_on_classes (.sumSumSumComm ι κ ι' κ') (is_big_o_finset_sum X Y)) = is_big_o_finset_sum (height_bound_of_log_estimate X) (height_bound_of_log_estimate Y) := by
  refine subobject_ext fun y => ?_
  simp only [mem_left_projection_iff, mem_reindex_iff, mem_sum_submodule_iff]
  constructor
  · rintro ⟨z, hX, hY⟩
    refine ⟨⟨z ∘ .inl, ?_⟩, z ∘ .inr, ?_⟩
    exacts [by convert hX using 1; funext a; rcases a with a | a <;> rfl,
      by convert hY using 1; funext a; rcases a with a | a <;> rfl]
  · rintro ⟨⟨z, hz⟩, z', hz'⟩
    refine ⟨Sum.elim z z', ?_, ?_⟩
    exacts [by convert hz using 1; funext a; rcases a with a | a <;> rfl,
      by convert hz' using 1; funext a; rcases a with a | a <;> rfl]

theorem flat_sum_reindex (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (exists_perm_iff_constant_on_classes (.sumSumSumComm ι κ ι' κ') (is_big_o_finset_sum X Y)) = is_big_o_finset_sum (flat X) (flat Y) := by
  refine subobject_ext fun y => ?_
  simp only [mem_right_pullback_iff, mem_reindex_iff, mem_sum_submodule_iff]
  refine and_congr (iff_of_eq (congrArg (· ∈ X.1) ?_)) (iff_of_eq (congrArg (· ∈ Y.1) ?_)) <;>
    funext a <;> rcases a with a | a <;> rfl

theorem projection_comap_sum_comm (S : A.M.Sub ι) (S' : A.M.Sub κ) : is_big_o_finset_sum S S' =
    S.exi_108 (cast_int_matrix ℚ (left_projection_matrix ι κ)) ⊓ S'.exi_108 (cast_int_matrix ℚ (left_projection_matrix κ ι) * reindexing_matrix ℚ (.sumComm ι κ)) := by
  refine subobject_ext fun y => ?_
  rw [mem_sum_submodule_iff, mem_inf_iff_1, mem_matrix_preimage_iff, mem_matrix_preimage_iff, matrix_mul_action_eq_comp_apply, permutation_matrix_action, projection_action_eq_comp_inl, projection_action_eq_comp_inl]
  rfl

theorem map_finset_sum_3 (φ : A.M.toint_102.Hom A.M.toint_102) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    φ.app (ι ⊕ κ) (is_big_o_finset_sum S S') = is_big_o_finset_sum (φ.app ι S) (φ.app κ S') := by
  rw [projection_comap_sum_comm, projection_comap_sum_comm, map_inf, φ.matrix_identity_2, φ.matrix_identity_2]

theorem local_component_lifting_nonneg_1 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.GeneratedSublattice S) : 0 ≤ A.local_component_lifting t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem local_lift_equivariant (g : configuration_permutation_subgroup prime_measure_index) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.local_component_lifting t ((A.act.hom g).app ι S) = A.local_component_lifting t S := by
  simp only [DenseRationalPlaceSystem.local_component_lifting, DenseRationalPlaceSystem.matrix_weight_eq_to_real, DenseRationalPlaceSystem.local_matrix_error_invariant]

theorem local_lift_reindex (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.local_component_lifting (t.submatrix f.symm e.symm) (exists_perm_iff_constant_on_classes e S) = A.local_component_lifting t S := by
  simp only [DenseRationalPlaceSystem.local_component_lifting, DenseRationalPlaceSystem.matrix_weight_eq_to_real, DenseRationalPlaceSystem.local_matrix_error_reindex]

theorem local_component_lifting_block_diag (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S : A.M.Sub ι} {S' : A.M.Sub ι'} (h : A.GeneratedSublattice S)
    (h' : A.GeneratedSublattice S') : A.local_component_lifting (Matrix.fromBlocks t 0 0 t') (is_big_o_finset_sum S S') = A.local_component_lifting t S + A.local_component_lifting t' S' := by
  have h₁ := DenseRationalPlaceSystem.matrix_index_ne_top t h; have h₂ := DenseRationalPlaceSystem.matrix_index_ne_top t' h'
  rw [DenseRationalPlaceSystem.local_component_lifting, DenseRationalPlaceSystem.local_component_lifting, DenseRationalPlaceSystem.local_component_lifting, ← (DenseRationalPlaceSystem.summable_log_prime_matrix_measure h₁).tsum_add (DenseRationalPlaceSystem.summable_log_prime_matrix_measure h₂)]
  refine tsum_congr fun ℓ => ?_
  rw [DenseRationalPlaceSystem.matrix_weight_eq_to_real, DenseRationalPlaceSystem.matrix_weight_eq_to_real, DenseRationalPlaceSystem.matrix_weight_eq_to_real, DenseRationalPlaceSystem.local_matrix_error_block_add,
    ENNReal.toReal_add (DenseRationalPlaceSystem.prime_bound_sum_ne_top ℓ h₁) (DenseRationalPlaceSystem.prime_bound_sum_ne_top ℓ h₂), mul_add]

theorem local_lifting_bound (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.GeneratedSublattice S) :
    A.local_component_lifting (s * t) S ≤ A.local_component_lifting s (prime_degree_bounds_map_cast_int_matrix t S) + A.local_component_lifting t S := by
  have h₁ := DenseRationalPlaceSystem.matrix_index_ne_top t h; have h₂ := DenseRationalPlaceSystem.matrix_index_ne_top s (generated_sublattice_map_2 (cast_int_matrix ℚ t) h)
  have h₃ := DenseRationalPlaceSystem.matrix_index_ne_top (s * t) h
  have hle : A.matrix_subspace_measure (s * t) S ≤ A.matrix_subspace_measure s (prime_degree_bounds_map_cast_int_matrix t S) + A.matrix_subspace_measure t S := by
    rw [DenseRationalPlaceSystem.matrix_subspace_measure, DenseRationalPlaceSystem.matrix_subspace_measure, DenseRationalPlaceSystem.matrix_subspace_measure, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun ℓ => by rw [← mul_add]; gcongr; exact DenseRationalPlaceSystem.local_matrix_error_mul_le ℓ s t S
  rw [DenseRationalPlaceSystem.local_component_eq_to_real h₁, DenseRationalPlaceSystem.local_component_eq_to_real h₂, DenseRationalPlaceSystem.local_component_eq_to_real h₃, ← ENNReal.toReal_add h₂ h₁]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₂, h₁⟩) hle

private theorem lie_realization_matrix [DecidableEq ι] {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    ∃ s : Matrix ι κ ℤ, s * t = (t.transpose * t).det • (1 : Matrix ι ι ℤ) ∧ (t.transpose * t).det ≠ 0 := by
  refine ⟨(t.transpose * t).adjugate * t.transpose, by rw [Matrix.mul_assoc, Matrix.adjugate_mul], fun h0 => ?_⟩
  obtain ⟨v, wed_100, h_loc_10308⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have htv : t.mulVec v = 0 := by
    have h := congrArg (dotProduct v) h_loc_10308
    rw [dotProduct_zero, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
    exact dotProduct_self_eq_zero.1 h
  exact wed_100 (ht (by rw [htv, Matrix.mulVec_zero]))

theorem auxiliary_space_measure_eq {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) = Fin_101.eta_100 S := by
  classical
  obtain ⟨s, hst, hq⟩ := lie_realization_matrix ht
  set q := (t.transpose * t).det
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hinv : ((q : ℚ)⁻¹ • cast_int_matrix ℚ s) * cast_int_matrix ℚ t = 1 := by
    have h1 : cast_int_matrix ℚ s * cast_int_matrix ℚ t = (q : ℚ) • 1 := by
      ext i j; simpa [cast_int_matrix, Matrix.mul_apply, Matrix.one_apply] using congrArg (fun m => (m i j : ℚ)) hst
    rw [Matrix.smul_mul, h1, smul_smul, inv_mul_cancel₀ hq', one_smul]
  have exists_det_difference_representation : (int_102.Sub.exi_108 (cast_int_matrix ℚ t) ⊥ : A.M.Sub ι) = ⊥ := subobject_ext fun x => by
    rw [mem_matrix_preimage_iff]
    refine ⟨fun h => (Submodule.mem_bot ℚ).2 ?_, fun h => by rw [(Submodule.mem_bot ℚ).1 h, map_zero]; exact zero_mem _⟩
    rw [← Ari_102.one_matrix_action (R := ℚ) x, ← hinv, Ari_102.matrix_mul_action_eq_comp_apply, (Submodule.mem_bot ℚ).1 h, map_zero]
  conv_rhs => rw [Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ t) S]
  rw [exists_det_difference_representation, inf_bot_eq, Fin_101.bottom_weight_eq_zero, add_zero]

theorem local_lift_scale {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S : A.M.Sub ι}
    (h : A.GeneratedSublattice S) : A.local_component_lifting ((q : ℤ) • t) S = A.local_component_lifting t S + Fin_101.eta_100 S * Real.log q := by
  have tan_101 : (q : ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hq)
  have h₁ := DenseRationalPlaceSystem.matrix_index_ne_top t h; have h₂ := DenseRationalPlaceSystem.matrix_index_ne_top ((q : ℤ) • t) h
  have hpos : 0 ≤ Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) * Real.log |((q : ℤ) : ℝ)| :=
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by simp; exact_mod_cast hq))
  rw [DenseRationalPlaceSystem.local_component_eq_to_real h₁, DenseRationalPlaceSystem.local_component_eq_to_real h₂, DenseRationalPlaceSystem.auxiliary_space_log_estimate tan_101, ENNReal.toReal_add h₁ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hpos, auxiliary_space_measure_eq ht]
  simp

end Ari_102.FiniteMatrixWeights
