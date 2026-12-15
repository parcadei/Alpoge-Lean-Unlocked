import P.DistLeOfRareResidueError_M67198
import P.MemReindexIff_M97536
import P.MatrixMulActionEqCompApply_M68111

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

namespace NumberFieldIntegrality_1

section h_arg_1413
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ n : Type} [DecidableEq n]

theorem integer_tensor_action_apply [Fintype ι] [Fintype n] (t : Matrix κ ι ℤ) (y : ι × n → W) :
    arithmeticAction_1 W (cast_int_matrix R (matrix_tensor_identity n t)) y = fun p => arithmeticAction_1 W (cast_int_matrix R t) (fun i => y (i, p.2)) p.1 := by
  funext p
  rw [binary_map_apply_eq_sum, binary_map_apply_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun c _ hc => by simp [cast_int_matrix, matrix_tensor_identity, Ne.symm hc]) (by simp)]
  simp [cast_int_matrix, matrix_tensor_identity]

theorem select_option_prod_map (f : κ → ι) : matrix_tensor_identity n (complexity_select_option ℤ f) = complexity_select_option ℤ (Prod.map f id : κ × n → ι × n) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrix_tensor_identity, complexity_select_option, Matrix.of_apply, Prod.map_apply, id, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : i = f k <;> simp [h₁, h₂, eq_comm]

theorem tensor_identity_reindexing_matrix (e : ι ≃ κ) : matrix_tensor_identity n (reindexing_matrix ℤ e) = reindexing_matrix ℤ (e.prodCongr (Equiv.refl n)) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrix_tensor_identity, reindexing_matrix, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : e i = k <;> simp_all [eq_comm]
end h_arg_1413

section Regular
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) {ι κ : Type}

theorem cast_tensor_identity (t : Matrix κ ι ℤ) : exists_lift_of_reduction b (cast_int_matrix 𝔽 t) = cast_int_matrix ℚ (matrix_tensor_identity n t) := by
  funext k i
  have h : ((t k.1 i.1 : ℤ) : 𝔽) = algebraMap ℚ 𝔽 (t k.1 i.1) := by simp
  simp only [exists_lift_of_reduction, cast_int_matrix, Matrix.of_apply, Matrix.map_apply, matrix_tensor_identity]
  rw [h, AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  by_cases hk : k.2 = i.2 <;> simp [hk]

theorem cast_int_selection_matrix (R : Type) [CommRing R] (f : κ → ι) : cast_int_matrix R (complexity_select_option ℤ f) = complexity_select_option R f := modular_condition_map (Int.castRingHom R) f

theorem cast_reindexing_matrix (R : Type) [CommRing R] (e : ι ≃ κ) : cast_int_matrix R (reindexing_matrix ℤ e) = reindexing_matrix R e := by
  funext k i; simp [cast_int_matrix, reindexing_matrix, apply_ite (Int.cast : ℤ → R)]

theorem complexity_select_product (f : κ → ι) : exists_lift_of_reduction b (complexity_select_option 𝔽 f) = complexity_select_option ℚ (Prod.map f id : κ × n → ι × n) := by
  rw [← cast_int_selection_matrix, cast_tensor_identity, select_option_prod_map, cast_int_selection_matrix]

theorem reindexing_matrix_base_change (e : ι ≃ κ) : exists_lift_of_reduction b (reindexing_matrix 𝔽 e) = reindexing_matrix ℚ (e.prodCongr (Equiv.refl n)) := by
  rw [← cast_reindexing_matrix, cast_tensor_identity, tensor_identity_reindexing_matrix, cast_reindexing_matrix]
end Regular

section Stable
variable {A : DenseRationalPlaceSystem} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : Fin_101.{0} 𝔽} (st : RestrictionOfScalarsMeasure b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st

theorem transport_matrix_tensor_identity (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (cast_int_matrix 𝔽 t)) = DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (matrix_tensor_identity n t) (st.e ι S) := by
  rw [st.map, cast_tensor_identity]

theorem permutation_reindexing_eq (e : ι ≃ κ) (S : N.Sub ι) :
    st.e κ (S.map (reindexing_matrix 𝔽 e)) = DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (e.prodCongr (Equiv.refl n)) (st.e ι S) := by
  rw [st.map, reindexing_matrix_base_change]

theorem extension_sum_index_submodule (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.sum_index_submodule S') =
      DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (Equiv.sumProdDistrib ι κ n).symm (DenseRationalPlaceSystem.is_big_o_finset_sum (st.e ι S) (st.e κ S')) := by
  have h : (S.sum_index_submodule S' : N.Sub (ι ⊕ κ)) = S.exi_108 (complexity_select_option 𝔽 Sum.inl) ⊓ S'.exi_108 (complexity_select_option 𝔽 Sum.inr) :=
    int_102.Sub.ext_apply_of_mem fun x => by
      simp only [int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.mem_inf_iff_1, int_102.Sub.mem_matrix_preimage_iff, action_select_eq_comp]; rfl
  rw [h, map_inf, st.comap, st.comap, complexity_select_product, complexity_select_product]
  refine int_102.Sub.ext_apply_of_mem fun x => ?_
  simp only [int_102.Sub.mem_inf_iff_1, int_102.Sub.mem_matrix_preimage_iff, action_select_eq_comp, has_hilbert_growth.mem_reindex_iff, int_102.Sub.mem_sum_index_submodule_iff]
  rfl

theorem permutation_sum_left (S : N.Sub (ι ⊕ κ)) :
    st.e κ (S.exi_108 (cast_int_matrix 𝔽 (inr_matrix ι κ))) = DenseRationalPlaceSystem.flat (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (Equiv.sumProdDistrib ι κ n) (st.e (ι ⊕ κ) S)) := by
  rw [st.comap, cast_tensor_identity]
  refine int_102.Sub.ext_apply_of_mem fun y => ?_
  simp only [int_102.Sub.mem_matrix_preimage_iff, integer_tensor_action_apply, has_hilbert_growth.right_inclusion_matrix_action, has_hilbert_growth.mem_reindex_iff]
  refine Iff.of_eq (congrArg (fun z => z ∈ (st.e (ι ⊕ κ) S).1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl

theorem permutation_sum_right (S : N.Sub (ι ⊕ κ)) :
    st.e ι (S.map (cast_int_matrix 𝔽 (left_projection_matrix ι κ))) = DenseRationalPlaceSystem.height_bound_of_log_estimate (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (Equiv.sumProdDistrib ι κ n) (st.e (ι ⊕ κ) S)) := by
  rw [st.map, cast_tensor_identity]
  refine int_102.Sub.ext_apply_of_mem fun y => ?_
  rw [int_102.Sub.variable_pow_eq_sum_iff_map, int_102.Sub.variable_pow_eq_sum_iff_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), has_hilbert_growth.mem_reindex_iff.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [integer_tensor_action_apply, has_hilbert_growth.projection_action_eq_comp_inl]
  · rintro ⟨x, hx, rfl⟩
    rw [has_hilbert_growth.mem_reindex_iff] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [integer_tensor_action_apply, has_hilbert_growth.projection_action_eq_comp_inl]
end Stable

theorem local_lifting_sum_prod_distrib {A : DenseRationalPlaceSystem} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
    (X : A.M.Sub ((ι ⊕ κ) × n)) :
    A.local_component_lifting (left_projection_matrix (ι × n) (κ × n)) (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (Equiv.sumProdDistrib ι κ n) X) = A.local_component_lifting (matrix_tensor_identity n (left_projection_matrix ι κ)) X := by
  have h : (matrix_tensor_identity n (left_projection_matrix ι κ)).submatrix (Equiv.refl (ι × n)).symm (Equiv.sumProdDistrib ι κ n).symm =
      left_projection_matrix (ι × n) (κ × n) := by
    funext ⟨i, a⟩ q
    rcases q with ⟨i', c⟩ | ⟨k, c⟩
    · by_cases h₁ : a = c <;> by_cases h₂ : i' = i <;> simp_all [matrix_tensor_identity, left_projection_matrix, eq_comm]
    · simp [matrix_tensor_identity, left_projection_matrix]
  rw [← h]
  exact FiniteMatrixWeights.local_lift_reindex _ _ _ _

section RankLevelSizeBounds
variable {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

theorem valued_linear_size_tensor_identity [Nonempty n] (g : Matrix κ ι ℤ) : valued_linear_size (matrix_tensor_identity n g) = valued_linear_size g := by
  refine le_antisymm (Finset.sup_le fun p _ => ?_) (Finset.sup_le fun p _ => ?_)
  · simp only [matrix_tensor_identity, Matrix.of_apply]
    split_ifs
    · exact Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (p.1.1, p.2.1))
    · simp
  · obtain ⟨c⟩ := ‹Nonempty n›
    refine Finset.le_sup_of_le (f := fun p : (κ × n) × (ι × n) => (matrix_tensor_identity n g p.1 p.2).natAbs)
      (Finset.mem_univ ((p.1, c), (p.2, c))) ?_
    simp [matrix_tensor_identity]

omit [Fintype κ] in
theorem matrix_tensor_identity_mul_vec (g : Matrix κ ι ℤ) (v : ι × n → ℤ) (k : κ) (a : n) :
    (matrix_tensor_identity n g).mulVec v (k, a) = g.mulVec (fun i => v (i, a)) k := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matrix_tensor_identity, ite_mul]

omit [Fintype κ] in
theorem mul_vec_injective_tensor_identity {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrix_tensor_identity n g).mulVec := by
  intro v w h
  funext ⟨i, a⟩
  have h' : g.mulVec (fun i => v (i, a)) = g.mulVec (fun i => w (i, a)) := funext fun k => by
    rw [← matrix_tensor_identity_mul_vec, ← matrix_tensor_identity_mul_vec, h]
  exact congrFun (hg h') i

theorem integer_matrix_height_tensor_identity (g : Matrix κ ι ℤ) : integer_matrix_height (matrix_tensor_identity n g) = Fintype.card n * integer_matrix_height g := by
  classical
  have hc : ∀ k a, (Finset.univ.filter fun q : ι × n => matrix_tensor_identity n g (k, a) q ≠ 0).card =
      (Finset.univ.filter fun i => g k i ≠ 0).card := by
    intro k a
    refine Finset.card_nbij' Prod.fst (fun i => (i, a)) ?_ ?_ ?_ ?_
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrix_tensor_identity]
    · intro i h
      simp_all [matrix_tensor_identity]
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrix_tensor_identity]
    · intro i _
      rfl
  unfold integer_matrix_height
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end RankLevelSizeBounds

section NormalizedValuedFrame
variable {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : PrimeLocalModels A 𝔽} (valuation_extension_data_2 : IntegralBasisRealization (ω := ω) B) {ι κ : Type} [Fintype ι] [Fintype κ]
include valuation_extension_data_2

theorem local_lifting_eq_finrank_mul (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.local_component_lifting (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t) (valuation_extension_data_2.st.e ι S) = finrank ℚ 𝔽 * B.local_component_lifting t S := by
  simp only [DenseRationalPlaceSystem.local_component_lifting, DenseRationalPlaceSystem.matrix_weight_eq_to_real, ← valuation_extension_data_2.tau, ENNReal.toReal_mul, ENNReal.toReal_natCast, PrimeLocalModels.local_component_lifting,
    ← tsum_mul_left]
  congr 1
  funext ℓ
  ring

theorem matrix_index_ne_top (d : SubspaceDegree A) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) (hS : B.GeneratedSublattice S) : B.matrix_subspace_measure t S ≠ ∞ := by
  have h := d.summable (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t) (valuation_extension_data_2.st.e ι S) (valuation_extension_data_2.word ι S hS)
  have hd : (finrank ℚ 𝔽 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  have e : A.matrix_subspace_measure (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t) (valuation_extension_data_2.st.e ι S) = finrank ℚ 𝔽 * B.matrix_subspace_measure t S := by
    simp only [DenseRationalPlaceSystem.matrix_subspace_measure, ← valuation_extension_data_2.tau, PrimeLocalModels.matrix_subspace_measure, ← ENNReal.tsum_mul_left]
    congr 1
    funext ℓ
    ring
  intro htop
  rw [e, htop, ENNReal.mul_top hd] at h
  exact h rfl
end NormalizedValuedFrame

section Integral
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽))
  {ι κ : Type} [Fintype ι]

def restrict_scalars_matrix (g : Matrix κ ι (𝓞 𝔽)) : Matrix (κ × n) (ι × n) ℤ :=
  Matrix.of fun k i => Algebra.leftMulMatrix ω (g k.1 i.1) k.2 i.2

omit [Fintype ι] [DecidableEq n] in
theorem integral_basis_coordinates {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (z : 𝓞 𝔽) (a : n) :
    b.repr (z : 𝔽) a = ω.repr z a := by
  have h : (z : 𝔽) = ∑ j, (ω.repr z j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr z]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [h, b.repr_sum_self]

omit [Fintype ι] in
theorem lift_integer_matrix_eq_cast {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (g : Matrix κ ι (𝓞 𝔽)) :
    exists_lift_of_reduction b (integer_matrix_to_field g) = cast_int_matrix ℚ (restrict_scalars_matrix ω g) := by
  funext k i
  simp only [exists_lift_of_reduction, integer_matrix_to_field, cast_int_matrix, restrict_scalars_matrix, Matrix.of_apply, Matrix.map_apply]
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb,
    show algebraMap (𝓞 𝔽) 𝔽 (g k.1 i.1) * ((ω i.2 : 𝓞 𝔽) : 𝔽) = ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) by simp,
    integral_basis_coordinates ω hb]

omit [NumberField 𝔽] in
theorem basis_matrix_mul_vec (g : Matrix κ ι (𝓞 𝔽)) (v : ι × n → ℤ) (k : κ) (a : n) :
    (restrict_scalars_matrix ω g).mulVec v (k, a) = ω.repr (g.mulVec (fun i => ∑ c, v (i, c) • ω c) k) a := by
  have wed_100 : ∀ i, ⇑(ω.repr (∑ c, v (i, c) • ω c)) = fun c => v (i, c) := fun i => ω.repr_sum_self _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (Algebra.leftMulMatrix_mulVec_repr ω (g k i) (∑ c, v (i, c) • ω c)) a
  rw [wed_100] at h
  rw [← h]
  simp [Matrix.mulVec, dotProduct, restrict_scalars_matrix]

omit [NumberField 𝔽] in
theorem mul_vec_injective_restrict_scalars {g : Matrix κ ι (𝓞 𝔽)} (hg : Function.Injective g.mulVec) :
    Function.Injective (restrict_scalars_matrix ω g).mulVec := by
  intro v w h
  have hu : (fun i => ∑ c, v (i, c) • ω c) = fun i => ∑ c, w (i, c) • ω c := by
    apply hg
    funext k
    apply ω.repr.injective
    ext a
    rw [← basis_matrix_mul_vec, ← basis_matrix_mul_vec, h]
  funext ⟨i, c⟩
  have := congrArg (fun x => ω.repr x c) (congrFun hu i)
  simpa only [ω.repr_sum_self] using this
end Integral

section Bounds

theorem matrix_bound_le_of_row_sparse {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) :
    integer_matrix_height g ≤ Fintype.card κ * Real.log (1 + Fintype.card ι) := by
  classical
  unfold integer_matrix_height
  calc _ ≤ ∑ _k : κ, Real.log (1 + Fintype.card ι) := Finset.sum_le_sum fun k _ =>
        Real.log_le_log (by positivity) (by gcongr; exact_mod_cast Finset.card_le_univ _)
    _ = _ := by simp

theorem integer_ring_measure_nonneg {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (x : 𝓞 𝔽) : 0 ≤ lie_hom_of_commutator x :=
  Real.log_nonneg (le_max_left _ _)

theorem log_discriminant_nonneg_1 (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : 0 ≤ log_discriminant 𝔽 := by
  have h : (1 : ℝ) ≤ |(discr 𝔽 : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero 𝔽)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (good : SmallIntegralBasis 𝔽 ω)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include good

omit [Fintype ι] [Fintype κ] in
theorem discriminant_exponential_identity (g : Matrix κ ι (𝓞 𝔽)) (k : κ × Fin (finrank ℚ 𝔽)) (i : ι × Fin (finrank ℚ 𝔽)) :
    |(restrict_scalars_matrix ω g k i : ℝ)| ≤ independence_constant 𝔽 ^ 2 * Real.exp (log_discriminant 𝔽) * Real.exp (lie_hom_of_commutator (g k.1 i.1)) := by
  simp only [restrict_scalars_matrix, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul]
  refine (good.abs_repr_le_mul_house _ _).trans ?_
  have h1 : house ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) ≤ house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) * house ((ω i.2 : 𝓞 𝔽) : 𝔽) := by
    push_cast
    exact house_mul_le _ _
  have h2 := good.norm_embedding_le_mul_height_of_ne_zero i.2
  have h3 : house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) ≤ Real.exp (lie_hom_of_commutator (g k.1 i.1)) := by
    rw [lie_hom_of_commutator, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have hB : 0 ≤ independence_constant 𝔽 := (Real.exp_pos _).le
  calc independence_constant 𝔽 * house ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽)
      ≤ independence_constant 𝔽 * (house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) * house ((ω i.2 : 𝓞 𝔽) : 𝔽)) :=
        mul_le_mul_of_nonneg_left h1 hB
    _ ≤ independence_constant 𝔽 * (Real.exp (lie_hom_of_commutator (g k.1 i.1)) * (independence_constant 𝔽 * Real.exp (log_discriminant 𝔽))) := by
        gcongr
        exact house_nonneg _
    _ = _ := by ring

theorem log_linear_size_le [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 𝔽)) (c : ℝ) (hc : ∀ k i, lie_hom_of_commutator (g k i) ≤ c) :
    Real.log (valued_linear_size (restrict_scalars_matrix ω g)) ≤ c + 8 * (1 + Real.log (finrank ℚ 𝔽)) ^ 2 + log_discriminant 𝔽 := by
  have hD : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (integer_ring_measure_nonneg _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ 𝔽)) ^ 2 + log_discriminant 𝔽 := by
    have := log_discriminant_nonneg_1 𝔽
    positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × Fin (finrank ℚ 𝔽)) × (ι × Fin (finrank ℚ 𝔽)) => (restrict_scalars_matrix ω g p.1 p.2).natAbs)
  rw [valued_linear_size, hp]
  rcases Nat.eq_zero_or_pos (restrict_scalars_matrix ω g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (discriminant_exponential_identity good g p.1 p.2).trans ?_
  rw [independence_constant, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [hc p.1.1 p.2.1])
end Bounds

section Main
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : PrimeLocalModels A 𝔽} (good : SmallIntegralBasis 𝔽 ω) (valuation_extension_data_2 : IntegralBasisRealization (ω := ω) B)

theorem finrank_rat_pos : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))

include valuation_extension_data_2 in
theorem auxiliary_space_reindexing_eq {ι : Type} [Fintype ι] (g : Matrix ι ι (𝓞 𝔽)) (S : B.M.Sub ι) :
    valuation_extension_data_2.st.e ι (S.map (integer_matrix_to_field g)) = DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (restrict_scalars_matrix ω g) (valuation_extension_data_2.st.e ι S) := by
  rw [valuation_extension_data_2.st.map, lift_integer_matrix_eq_cast ω valuation_extension_data_2.b_eq]

include d good valuation_extension_data_2 in
theorem normalized_degree_lower_bound {ι : Type} [Fintype ι] (g : Matrix ι ι (𝓞 𝔽)) (S : B.M.Sub ι) (c : ℝ) (hS : B.GeneratedSublattice S)
    (hg : Function.Injective g.mulVec) (hc : ∀ k i, lie_hom_of_commutator (g k i) ≤ c) :
    d.deg (valuation_extension_data_2.st.e ι S) / finrank ℚ 𝔽 - Fintype.card ι * (c + number_field_prime_constant 𝔽 + Real.log (1 + Fintype.card ι)) ≤
      d.deg (valuation_extension_data_2.st.e ι (S.map (integer_matrix_to_field g))) / finrank ℚ 𝔽 := by
  have hD := finrank_rat_pos (𝔽 := 𝔽)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (integer_matrix_to_field g) : B.M.Sub ι) = S := int_102.Sub.ext_apply_of_mem fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set X := valuation_extension_data_2.st.e ι S
  set D : ℝ := (finrank ℚ 𝔽 : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ 𝔽)) ^ 2
  have hX := valuation_extension_data_2.word ι S hS
  have h := d.prime_degree_bounds_map_cast_int_matrix (restrict_scalars_matrix ω g) X hX (mul_vec_injective_restrict_scalars ω hg)
  rw [← auxiliary_space_reindexing_eq valuation_extension_data_2] at h
  have h_loc_6126 := FiniteMatrixWeights.local_component_lifting_nonneg_1 (restrict_scalars_matrix ω g) hX
  have hlg : Fin_101.eta_100 X ≤ m * D := by
    refine (Fin_101.subspace_measure_strict_mono.monotone le_top).trans_eq ?_
    rw [Fin_101.rank_top_eq_card, A.mass, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hle_124 : 0 ≤ Real.log (valued_linear_size (restrict_scalars_matrix ω g)) := Real.log_natCast_nonneg _
  have exh_100 := log_linear_size_le good g c hc
  have exists_homogeneous_specialization := matrix_bound_le_of_row_sparse (restrict_scalars_matrix ω g)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at exists_homogeneous_specialization
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := 𝔽))
  have hsplit : Real.log (1 + m * D) ≤ Real.log (1 + m) + Real.log D := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hs : Real.log D ≤ s := by nlinarith [sq_nonneg (Real.log D + 1 / 2)]
  have height_bound_prod : Fin_101.eta_100 X * Real.log (valued_linear_size (restrict_scalars_matrix ω g)) ≤
      m * D * (c + 8 * s + log_discriminant 𝔽) :=
    mul_le_mul hlg exh_100 hle_124 (by positivity)
  have h_le_3673 : 0 ≤ m * D := by positivity
  have h_le_7226 : integer_matrix_height (restrict_scalars_matrix ω g) ≤ m * D * (Real.log (1 + m) + s) := by
    have h2 : Real.log (1 + m) + Real.log D ≤ Real.log (1 + m) + s := by linarith
    exact exists_homogeneous_specialization.trans (mul_le_mul_of_nonneg_left (hsplit.trans h2) h_le_3673)
  rw [div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
  unfold number_field_prime_constant
  nlinarith

include d good valuation_extension_data_2 in
def local_model_degree : LocalModelDegree d B where
  deg S := d.deg (valuation_extension_data_2.st.e _ S) / finrank ℚ 𝔽
  summable t S hS := matrix_index_ne_top valuation_extension_data_2 d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (valuation_extension_data_2.word _ S hS)) (Nat.cast_nonneg _)
  sum_index_submodule S S' hS hS' := by
    rw [extension_sum_index_submodule valuation_extension_data_2.st, d.reindex _ _ (DenseRationalPlaceSystem.generated_sublattice_combine (valuation_extension_data_2.word _ S hS) (valuation_extension_data_2.word _ S' hS')),
      d.sum_index_submodule _ _ (valuation_extension_data_2.word _ S hS) (valuation_extension_data_2.word _ S' hS'), add_div]
  reindex e S hS := by
    rw [permutation_reindexing_eq valuation_extension_data_2.st, d.reindex _ _ (valuation_extension_data_2.word _ S hS)]
  act g := fun S hS => by
    rw [valuation_extension_data_2.act, d.act _ _ (valuation_extension_data_2.word _ S hS)]
  prime_degree_bounds_map_cast_int_matrix g S hS hg := by
    have hD := finrank_rat_pos (𝔽 := 𝔽)
    have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
    have h := d.prime_degree_bounds_map_cast_int_matrix (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) g) (valuation_extension_data_2.st.e _ S) (valuation_extension_data_2.word _ S hS) (mul_vec_injective_tensor_identity hg)
    rw [← transport_matrix_tensor_identity valuation_extension_data_2.st, valued_linear_size_tensor_identity, integer_matrix_height_tensor_identity, local_lifting_eq_finrank_mul valuation_extension_data_2, valuation_extension_data_2.st.eta_100, Fintype.card_fin] at h
    rw [div_add' _ _ _ hD.ne', div_sub' hD.ne', div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  cut S hS := by
    have hD := finrank_rat_pos (𝔽 := 𝔽)
    have hX := valuation_extension_data_2.word _ S hS
    have h := d.cut _ (DenseRationalPlaceSystem.generated_sublattice_map_2 (reindexing_matrix ℚ (Equiv.sumProdDistrib _ _ (Fin (finrank ℚ 𝔽)))) hX)
    rw [d.reindex _ _ hX, local_lifting_sum_prod_distrib, local_lifting_eq_finrank_mul valuation_extension_data_2, ← permutation_sum_left valuation_extension_data_2.st, ← permutation_sum_right valuation_extension_data_2.st] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ hD.ne', div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  generated_sublattice_map_bound g S c hS hg hc := normalized_degree_lower_bound d good valuation_extension_data_2 g S c hS hg hc
  degree_ext_eq U hU := by
    rw [valuation_extension_data_2.ext_of_sum_coordinates, has_hilbert_growth.degree_product_eq_sum d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(finrank_rat_pos (𝔽 := 𝔽)).ne']
end Main

end NumberFieldIntegrality_1

theorem number_field_integral_criterion : local_model_degree_of_integral_basis := fun _A d h_arg_2972 _ _ _ω _B good valuation_extension_data_2 =>
  ⟨NumberFieldIntegrality_1.local_model_degree d good valuation_extension_data_2⟩

end w_arith.AllDegreesForm_1
