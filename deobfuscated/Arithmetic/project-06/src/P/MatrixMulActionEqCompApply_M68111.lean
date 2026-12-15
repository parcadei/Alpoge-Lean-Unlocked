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
theorem matrix_mul_action_eq_comp_apply (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) : arithmeticAction_1 W (s * t) x = arithmeticAction_1 W s (arithmeticAction_1 W t x) := by
  ext m
  simp only [binary_map_apply_eq_sum, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

omit [Fintype κ] in
theorem permutation_matrix_action (e : ι ≃ κ) (x : ι → W) : arithmeticAction_1 W (reindexing_matrix R e) x = x ∘ e.symm := by
  ext k
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single (e.symm k)]
  · simp [reindexing_matrix]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, e.symm_apply_apply])
    simp [reindexing_matrix, this]
  · simp

omit [Fintype κ] [Fintype κ'] in
theorem matrix_action_from_blocks (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (x : ι ⊕ ι' → W) :
    arithmeticAction_1 W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (arithmeticAction_1 W t (x ∘ .inl)) (arithmeticAction_1 W t' (x ∘ .inr)) := by
  ext (k | k) <;> simp [binary_map_apply_eq_sum]

theorem projection_action_eq_comp_inl (x : ι ⊕ κ → W) : arithmeticAction_1 W (cast_int_matrix R (left_projection_matrix ι κ)) x = x ∘ .inl := by
  ext i
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single (.inl i)]
  · simp [left_projection_matrix]
  · intro j _ hj
    simp [left_projection_matrix, hj]
  · simp

omit [Fintype ι] in
theorem right_inclusion_matrix_action (x : κ → W) : arithmeticAction_1 W (cast_int_matrix R (inr_matrix ι κ)) x = Sum.elim (fun _ => 0) x := by
  ext (i | k)
  · simp [binary_map_apply_eq_sum, inr_matrix]
  · rw [binary_map_apply_eq_sum, Finset.sum_eq_single k]
    · simp [inr_matrix]
    · intro j _ hj
      simp [inr_matrix, hj.symm]
    · simp
end AdmissibleSubobjectAction

omit [Fintype ι] in
theorem subobject_ext {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem variable_pow_eq_sum_iff_map {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, arithmeticAction_1 A.M.W t x = y := Submodule.mem_map

theorem mem_reindex_iff {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (exists_perm_iff_constant_on_classes e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [variable_pow_eq_sum_iff_map]
  refine ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [permutation_matrix_action]
    convert hx using 1
    ext i; simp
  · rw [permutation_matrix_action]
    ext k; simp

theorem mem_sum_submodule_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (is_big_o_finset_sum S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem mem_right_pullback_iff {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) y ∈ S.1 := by
  rw [← right_inclusion_matrix_action (R := ℚ)]; rfl

theorem mem_left_projection_iff {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (height_bound_of_log_estimate S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [variable_pow_eq_sum_iff_map]
  refine ⟨?_, fun ⟨z, h⟩ => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ .inr, ?_⟩
    rwa [projection_action_eq_comp_inl, Sum.elim_comp_inl_inr]
  · rw [projection_action_eq_comp_inl]; rfl

omit [Fintype κ] in
theorem mem_iinf_iff [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : A.M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem mem_coordinate_product_iff {U : ι → A.M.Sub Unit} {y} : y ∈ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U).1 ↔ ∀ j, (fun _ => y j) ∈ (U j).1 := by
  rw [weighted_atlas_transform.deriv_eq_sum_of_weighted_sum, mem_iinf_iff]
  refine forall_congr' fun j => ?_
  have : arithmeticAction_1 A.M.W (fun (_ : Unit) i => open Classical in if i = j then (1 : ℚ) else 0) y = fun _ => y j := by
    funext u
    refine (binary_map_apply_eq_sum _ y u).trans ?_
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  rw [← this]; rfl

theorem reindex_refl_1 (S : A.M.Sub ι) : exists_perm_iff_constant_on_classes (.refl ι) S = S := subobject_ext fun _ => mem_reindex_iff

theorem reindex_submodule_comp (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : exists_perm_iff_constant_on_classes f (exists_perm_iff_constant_on_classes e S) = exists_perm_iff_constant_on_classes (e.trans f) S :=
  subobject_ext fun _ => by simp only [mem_reindex_iff]; rfl

theorem reindex_direct_sum (e : ι ≃ ι') (f : κ ≃ κ') (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    exists_perm_iff_constant_on_classes (e.sumCongr f) (is_big_o_finset_sum S S') = is_big_o_finset_sum (exists_perm_iff_constant_on_classes e S) (exists_perm_iff_constant_on_classes f S') :=
  subobject_ext fun _ => by simp only [mem_reindex_iff, mem_sum_submodule_iff]; rfl

theorem sum_comm_reindex (S : A.M.Sub ι) (S' : A.M.Sub κ) : exists_perm_iff_constant_on_classes (.sumComm ι κ) (is_big_o_finset_sum S S') = is_big_o_finset_sum S' S :=
  subobject_ext fun _ => by simp only [mem_reindex_iff, mem_sum_submodule_iff]; exact and_comm

theorem sum_assoc_reindex (S : A.M.Sub ι) (S' : A.M.Sub κ) (S'' : A.M.Sub μ) :
    exists_perm_iff_constant_on_classes (.sumAssoc ι κ μ) (is_big_o_finset_sum (is_big_o_finset_sum S S') S'') = is_big_o_finset_sum S (is_big_o_finset_sum S' S'') :=
  subobject_ext fun _ => by simp only [mem_reindex_iff, mem_sum_submodule_iff]; exact and_assoc

theorem sum_restrict_right [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : exists_perm_iff_constant_on_classes (.emptySum ι κ) (is_big_o_finset_sum S S') = S' :=
  subobject_ext fun y => by
    simp only [mem_reindex_iff, mem_sum_submodule_iff]
    refine and_iff_right_of_imp fun _ => ?_
    convert S.1.zero_mem using 1

theorem submodule_sum_unit (U : A.M.Sub Unit) : weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (fun _ : Unit => U) = U :=
  subobject_ext fun y => by rw [mem_coordinate_product_iff]; exact ⟨fun h => h (), fun h _ => h⟩

theorem weighted_transform_derivative_congr (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    weighted_atlas_transform.deriv_eq_sum_of_weighted_sum (Sum.elim U U') = is_big_o_finset_sum (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U') :=
  subobject_ext fun y => by simp only [mem_coordinate_product_iff, mem_sum_submodule_iff, Sum.forall]; rfl

theorem arithmetic_action_mul_image (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : prime_degree_bounds_map_cast_int_matrix (s * t) S = prime_degree_bounds_map_cast_int_matrix s (prime_degree_bounds_map_cast_int_matrix t S) := by
  have h : cast_int_matrix ℚ (s * t) = cast_int_matrix ℚ s * cast_int_matrix ℚ t := Matrix.map_mul (f := Int.castRingHom ℚ)
  refine subobject_ext fun y => ?_
  simp only [variable_pow_eq_sum_iff_map, h, matrix_mul_action_eq_comp_apply]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩⟩

theorem auxiliary_space_one [DecidableEq ι] (S : A.M.Sub ι) : prime_degree_bounds_map_cast_int_matrix (1 : Matrix ι ι ℤ) S = S := by
  have h (x : ι → A.M.W) : arithmeticAction_1 A.M.W (cast_int_matrix ℚ (1 : Matrix ι ι ℤ)) x = x := by
    ext i; simp [binary_map_apply_eq_sum, Matrix.one_apply]
  exact subobject_ext fun y => by simp only [variable_pow_eq_sum_iff_map, h, exists_eq_right]

theorem auxiliary_space_smul {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : prime_degree_bounds_map_cast_int_matrix (q • t) S = prime_degree_bounds_map_cast_int_matrix t S := by
  have h (x : ι → A.M.W) : arithmeticAction_1 A.M.W (cast_int_matrix ℚ (q • t)) x = arithmeticAction_1 A.M.W (cast_int_matrix ℚ t) ((q : ℚ) • x) := by
    ext k; simp [binary_map_apply_eq_sum, smul_smul, mul_comm]
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine subobject_ext fun y => ?_
  simp only [variable_pow_eq_sum_iff_map, h]
  refine ⟨fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem _ hx, e⟩, fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem (q : ℚ)⁻¹ hx, ?_⟩⟩
  rwa [smul_inv_smul₀ hq']

theorem auxiliary_space_reindex (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    prime_degree_bounds_map_cast_int_matrix (t.submatrix f.symm id) S = exists_perm_iff_constant_on_classes f (prime_degree_bounds_map_cast_int_matrix t S) := by
  refine subobject_ext fun y => ?_
  rw [mem_reindex_iff, variable_pow_eq_sum_iff_map, variable_pow_eq_sum_iff_map]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  change arithmeticAction_1 A.M.W (cast_int_matrix ℚ t) x ∘ f.symm = y ↔ _
  rw [Equiv.comp_symm_eq]

theorem auxiliary_space_pairing_eq (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    prime_degree_bounds_map_cast_int_matrix (Matrix.fromBlocks t 0 0 t') (is_big_o_finset_sum S S') = is_big_o_finset_sum (prime_degree_bounds_map_cast_int_matrix t S) (prime_degree_bounds_map_cast_int_matrix t' S') := by
  have h : cast_int_matrix ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (cast_int_matrix ℚ t) 0 0 (cast_int_matrix ℚ t') := by
    simp [Matrix.fromBlocks_map]
  refine subobject_ext fun y => ?_
  simp only [variable_pow_eq_sum_iff_map, mem_sum_submodule_iff, h, matrix_action_from_blocks]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨⟨_, h₁, rfl⟩, _, h₂, rfl⟩
  · rintro ⟨⟨x, hx, e⟩, x', hx', e'⟩
    refine ⟨Sum.elim x x', ⟨hx, hx'⟩, ?_⟩
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, e, e', Sum.elim_comp_inl_inr]

theorem height_bound_sum_reindex (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    height_bound_of_log_estimate (exists_perm_iff_constant_on_classes (.sumSumSumComm ι κ ι' κ') (is_big_o_finset_sum X Y)) = is_big_o_finset_sum (height_bound_of_log_estimate X) (height_bound_of_log_estimate Y) := by
  refine subobject_ext fun y => ?_
  simp only [mem_left_projection_iff, mem_reindex_iff, mem_sum_submodule_iff]
  have e₁ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (y ∘ .inl) (z ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (y ∘ .inr) (z ∘ .inr) := by ext (i | i) <;> rfl
  simp only [e₁, e₂]
  exact ⟨fun ⟨z, h, h'⟩ => ⟨⟨_, h⟩, _, h'⟩, fun ⟨⟨z, h⟩, z', h'⟩ => ⟨Sum.elim z z', h, h'⟩⟩

theorem flat_sum_reindex (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (exists_perm_iff_constant_on_classes (.sumSumSumComm ι κ ι' κ') (is_big_o_finset_sum X Y)) = is_big_o_finset_sum (flat X) (flat Y) := by
  refine subobject_ext fun y => ?_
  simp only [mem_right_pullback_iff, mem_reindex_iff, mem_sum_submodule_iff]
  have e₁ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (fun _ => 0) (y ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (fun _ => 0) (y ∘ .inr) := by ext (i | i) <;> rfl
  rw [e₁, e₂]

theorem projection_comap_sum_comm (S : A.M.Sub ι) (S' : A.M.Sub κ) : is_big_o_finset_sum S S' =
    S.exi_108 (cast_int_matrix ℚ (left_projection_matrix ι κ)) ⊓ S'.exi_108 (cast_int_matrix ℚ (left_projection_matrix κ ι) * reindexing_matrix ℚ (.sumComm ι κ)) := by
  refine subobject_ext fun y => ?_
  change _ ↔ arithmeticAction_1 A.M.W _ y ∈ S.1 ∧ arithmeticAction_1 A.M.W _ y ∈ S'.1
  rw [matrix_mul_action_eq_comp_apply, permutation_matrix_action, projection_action_eq_comp_inl, projection_action_eq_comp_inl]
  rfl

theorem map_finset_sum_3 (φ : A.M.toint_102.Hom A.M.toint_102) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    φ.app (ι ⊕ κ) (is_big_o_finset_sum S S') = is_big_o_finset_sum (φ.app ι S) (φ.app κ S') := by
  rw [projection_comap_sum_comm, projection_comap_sum_comm, map_inf, φ.matrix_identity_2, φ.matrix_identity_2]

theorem local_component_lifting_nonneg_1 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.GeneratedSublattice S) : 0 ≤ A.local_component_lifting t S := by
  rw [local_component_eq_to_real (matrix_index_ne_top t h)]; exact ENNReal.toReal_nonneg

theorem local_lift_equivariant (g : configuration_permutation_subgroup prime_measure_index) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.local_component_lifting t ((A.act.hom g).app ι S) = A.local_component_lifting t S := by
  simp only [local_component_lifting, matrix_weight_eq_to_real, local_matrix_error_invariant]

theorem local_lift_reindex (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.local_component_lifting (t.submatrix f.symm e.symm) (exists_perm_iff_constant_on_classes e S) = A.local_component_lifting t S := by
  simp only [local_component_lifting, matrix_weight_eq_to_real, local_matrix_error_reindex]

theorem local_component_lifting_block_diag (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S : A.M.Sub ι} {S' : A.M.Sub ι'} (h : A.GeneratedSublattice S)
    (h' : A.GeneratedSublattice S') : A.local_component_lifting (Matrix.fromBlocks t 0 0 t') (is_big_o_finset_sum S S') = A.local_component_lifting t S + A.local_component_lifting t' S' := by
  rw [local_component_eq_to_real (matrix_index_ne_top _ (generated_sublattice_combine h h')), local_component_eq_to_real (matrix_index_ne_top _ h), local_component_eq_to_real (matrix_index_ne_top _ h'),
    ← ENNReal.toReal_add (matrix_index_ne_top _ h) (matrix_index_ne_top _ h')]
  simp only [matrix_subspace_measure, local_matrix_error_block_add, mul_add, ENNReal.tsum_add]

theorem local_lifting_bound (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.GeneratedSublattice S) :
    A.local_component_lifting (s * t) S ≤ A.local_component_lifting s (prime_degree_bounds_map_cast_int_matrix t S) + A.local_component_lifting t S := by
  have h' : A.GeneratedSublattice (prime_degree_bounds_map_cast_int_matrix t S) := generated_sublattice_map_2 _ h
  rw [local_component_eq_to_real (matrix_index_ne_top _ h), local_component_eq_to_real (matrix_index_ne_top _ h), local_component_eq_to_real (matrix_index_ne_top _ h'),
    ← ENNReal.toReal_add (matrix_index_ne_top _ h') (matrix_index_ne_top _ h)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨matrix_index_ne_top _ h', matrix_index_ne_top _ h⟩) ?_
  simp only [matrix_subspace_measure, ← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact local_matrix_error_mul_le ℓ s t S

theorem auxiliary_space_measure_eq {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) = Fin_101.eta_100 S := by
  classical
  have le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
      Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) ≤ Fin_101.eta_100 S := by
    rw [Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ t) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have dif_105 : (t.conjTranspose * t).det ≠ 0 := fun h => by
    obtain ⟨v, wed_100, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    rw [Matrix.conjTranspose_mul_self_mulVec_eq_zero] at h0
    exact wed_100 (ht (h0.trans (Matrix.mulVec_zero t).symm))
  have hS : prime_degree_bounds_map_cast_int_matrix ((t.conjTranspose * t).adjugate * t.conjTranspose) (prime_degree_bounds_map_cast_int_matrix t S) = S := by
    rw [← arithmetic_action_mul_image, Matrix.mul_assoc, Matrix.adjugate_mul, auxiliary_space_smul dif_105, auxiliary_space_one]
  have h := le ((t.conjTranspose * t).adjugate * t.conjTranspose) (prime_degree_bounds_map_cast_int_matrix t S)
  rw [hS] at h
  exact (le t S).antisymm h

theorem local_lift_scale {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S : A.M.Sub ι}
    (h : A.GeneratedSublattice S) : A.local_component_lifting ((q : ℤ) • t) S = A.local_component_lifting t S + Fin_101.eta_100 S * Real.log q := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have h0 : 0 ≤ Fin_101.eta_100 S * Real.log q :=
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by exact_mod_cast hq))
  rw [local_component_eq_to_real (matrix_index_ne_top _ h), local_component_eq_to_real (matrix_index_ne_top _ h), auxiliary_space_log_estimate hq', auxiliary_space_measure_eq ht,
    ENNReal.toReal_add (matrix_index_ne_top _ h) ENNReal.ofReal_ne_top, Int.cast_natCast, Nat.abs_cast,
    ENNReal.toReal_ofReal h0]

end Ari_102.FiniteMatrixWeights
