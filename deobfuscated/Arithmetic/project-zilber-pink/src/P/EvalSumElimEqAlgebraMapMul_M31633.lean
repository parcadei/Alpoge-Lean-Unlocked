module

public import P.ExistsBoundAfterMatrixMap_M75375
public import P.RatioMultiplierMono_M87874

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.FiniteMatrices_1
universe u
open int_102 int_102.Sub
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι ι' κ J : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]

open Classical in
abbrev exists_pos_of_local_eval_bounds (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)

omit [Fintype ι'] in
theorem arithmetic_action_product_apply (t : Matrix ι' ι R) (x : ι × κ → M.W) :
    arithmeticAction_1 M.W (exists_pos_of_local_eval_bounds κ t) x = fun p => arithmeticAction_1 M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  funext p
  simp [binary_map_apply_eq_sum, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_ite_eq]

theorem map_kronecker_product_eq_product (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (Sub.wei_100 Y).map (exists_pos_of_local_eval_bounds J t) = Sub.wei_100 fun j => (Y j).map t := by
  ext x
  simp only [variable_pow_eq_sum_iff_map, mem_weighted_product_iff, arithmetic_action_product_apply]
  refine ⟨fun ⟨y, hy, e⟩ j => ⟨_, hy j, e ▸ rfl⟩, fun h => ?_⟩
  choose y hy hyx using h
  exact ⟨fun p => y p.2 p.1, hy, funext fun p => congrFun (hyx p.2) p.1⟩

theorem matrix_map_weighted_product (t : Matrix ι' ι R) (Y : J → M.Sub ι') :
    (Sub.wei_100 Y).exi_108 (exists_pos_of_local_eval_bounds J t) = Sub.wei_100 fun j => (Y j).exi_108 t := by
  ext x
  simp only [mem_matrix_preimage_iff, mem_weighted_product_iff, arithmetic_action_product_apply]

theorem complementary_minor_mono {A B : M.Sub κ} (h : B ≤ A) : B.exists_complementary_rank_minor ι ≤ A.exists_complementary_rank_minor ι :=
  Sub.monotone_setoid_comap _ (Sub.weighted_product_mono fun _ => h)

theorem pow_sum_index (U : M.Sub Unit) : U.pow (ι ⊕ κ) = (U.pow ι).sum_index_submodule (U.pow κ) := by
  ext x
  simp only [aeval_mem_submodule_pow, mem_sum_index_submodule_iff, Sum.forall]

omit [Fintype ι] in
theorem selection_matrix_mul_symm [DecidableEq ι] (e : ι ≃ κ) : complexity_select_option R e * complexity_select_option R e.symm = 1 := by
  rw [selection_matrix_mul_1, Equiv.symm_comp_self, selection_complexity_id]

theorem pullback_reindex_eq_map_symm (e : ι ≃ κ) (A : M.Sub ι) : A.exi_108 (complexity_select_option R e) = A.map (complexity_select_option R e.symm) := by
  classical
  exact (Sub.map_eq_comap_of_inverse_2 (by simpa using selection_matrix_mul_symm (R := R) e.symm) (selection_matrix_mul_symm e) A).symm

theorem matrix_reindex_inverse (e : ι ≃ κ) (A : M.Sub ι) :
    (A.exi_108 (complexity_select_option R e)).exi_108 (complexity_select_option R e.symm) = A := by
  classical
  simp [Sub.matrix_pullback_comp, selection_matrix_mul_symm]

theorem permutation_matrix_map_le_iff (e : ι ≃ κ) {A B : M.Sub ι} : A.exi_108 (complexity_select_option R e) ≤ B.exi_108 (complexity_select_option R e) ↔ A ≤ B :=
  ⟨fun h => by simpa [matrix_reindex_inverse] using Sub.monotone_setoid_comap (complexity_select_option R e.symm) h, Sub.monotone_setoid_comap _⟩

def exists_polynomial_lift_with_support (e : ι ≃ κ) : M.Sub ι ≃o M.Sub κ where
  toFun A := A.exi_108 (complexity_select_option R e)
  invFun B := B.exi_108 (complexity_select_option R e.symm)
  left_inv := fun A => matrix_reindex_inverse e A
  right_inv := fun B => by simpa using matrix_reindex_inverse e.symm B
  map_rel_iff' := permutation_matrix_map_le_iff e

theorem mem_reindex_submodule_iff {e : ι ≃ κ} {A : M.Sub ι} {x} : x ∈ (exists_polynomial_lift_with_support e A).1 ↔ (fun i => x (e i)) ∈ A.1 :=
  Sub.mem_selection_preimage_iff
theorem mem_reindex_symm_iff {e : ι ≃ κ} {A : M.Sub κ} {x} :
    x ∈ ((exists_polynomial_lift_with_support e).symm A).1 ↔ (fun i => x (e.symm i)) ∈ A.1 :=
  Sub.mem_selection_preimage_iff

theorem relative_measure_reindex (N : RelativeSubmoduleMeasure.{u} R) (e : ι ≃ κ) (A B : N.toint_102.Sub ι) :
    N.rel (exists_polynomial_lift_with_support e A) (exists_polynomial_lift_with_support e B) = N.rel A B := by
  classical
  simpa [exists_polynomial_lift_with_support, pullback_reindex_eq_map_symm] using N.mapped_relation_eq_base (selection_matrix_mul_symm e) A B

def up (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub (ι × Unit) := exists_polynomial_lift_with_support (Equiv.prodPUnit ι).symm
theorem map_mem_up_iff {A : M.Sub ι} {x} : x ∈ (up ι A).1 ↔ (fun i => x (i, ())) ∈ A.1 := mem_reindex_submodule_iff
theorem up_eq_unit_product (A : M.Sub ι) : up ι A = Sub.wei_100 fun _ : Unit => A := by
  ext x
  rw [map_mem_up_iff, mem_weighted_product_iff]
  exact ⟨fun h _ => h, fun h => h ()⟩
theorem pow_le_next_growth (U : M.Sub Unit) : up ι (U.pow ι) = U.exists_complementary_rank_minor ι := by
  ext x
  rw [map_mem_up_iff, aeval_mem_submodule_pow, Sub.mem_swapped_product_iff]
theorem map_matrix_up (t : Matrix ι' ι R) (A : M.Sub ι) :
    up ι' (A.map t) = (up ι A).map (exists_pos_of_local_eval_bounds Unit t) := by
  rw [up_eq_unit_product, up_eq_unit_product, map_kronecker_product_eq_product]
theorem lift_matrix_map_commutes (t : Matrix ι' ι R) (A : M.Sub ι') :
    up ι (A.exi_108 t) = (up ι' A).exi_108 (exists_pos_of_local_eval_bounds Unit t) := by
  rw [up_eq_unit_product, up_eq_unit_product, matrix_map_weighted_product]
theorem relative_measure_up (N : RelativeSubmoduleMeasure.{u} R) (A B : N.toint_102.Sub ι) : N.rel (up ι A) (up ι B) = N.rel A B :=
  relative_measure_reindex N _ A B

def eval_sum_elim_eq_algebra_map_mul (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  exists_polynomial_lift_with_support ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) (Sub.wei_100 Y)
theorem mem_product_iff {Y : J → M.Sub ι} {x} : x ∈ (eval_sum_elim_eq_algebra_map_mul Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  mem_reindex_submodule_iff.trans mem_weighted_product_iff
theorem block_det_bound_mono {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : eval_sum_elim_eq_algebra_map_mul Y ≤ eval_sum_elim_eq_algebra_map_mul Z :=
  (exists_polynomial_lift_with_support _).monotone (Sub.weighted_product_mono h)
theorem product_pow_eq_pow_product (U : J → M.Sub Unit) : (eval_sum_elim_eq_algebra_map_mul fun j => (U j).pow ι) = (Sub.wei_100 U).exists_complementary_rank_minor ι := by
  ext x
  simp only [mem_product_iff, Sub.mem_swapped_product_iff, aeval_mem_submodule_pow, mem_weighted_product_iff]
  exact forall_comm
theorem rel_blocks_eq_sum (N : RelativeSubmoduleMeasure.{u} R) (Y Z : J → N.toint_102.Sub ι) :
    N.rel (eval_sum_elim_eq_algebra_map_mul Y) (eval_sum_elim_eq_algebra_map_mul Z) = ∑ j, N.rel (Y j) (Z j) := by
  rw [eval_sum_elim_eq_algebra_map_mul, eval_sum_elim_eq_algebra_map_mul, relative_measure_reindex, RelativeSubmoduleMeasure.rel_product_eq_sum]
theorem det_minor_map_le (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (eval_sum_elim_eq_algebra_map_mul Y).map (exists_pos_of_local_eval_bounds (Unit × J) t) ≤ eval_sum_elim_eq_algebra_map_mul fun j => (Y j).map t := by
  refine Sub.le_iff_pointwise.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := variable_pow_eq_sum_iff_map.1 hy
  exact mem_product_iff.2 fun j => variable_pow_eq_sum_iff_map.2 ⟨_, mem_product_iff.1 hx j, by rw [arithmetic_action_product_apply]⟩

private theorem map_pow_le_pow_1 (t : Matrix ι' ι R) (U : M.Sub Unit) : (U.pow ι).map t ≤ U.pow ι' := by
  refine Sub.le_iff_pointwise.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := variable_pow_eq_sum_iff_map.1 hy
  refine aeval_mem_submodule_pow.2 fun k => ?_
  have e : (fun _ : Unit => arithmeticAction_1 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [binary_map_apply_eq_sum, Finset.sum_apply]
  exact e ▸ U.1.sum_mem fun i _ => U.1.smul_mem _ (aeval_mem_submodule_pow.1 hx i)

theorem map_inf_sup_le (t : Matrix ι' ι R) (S : M.Sub ι) (a b : M.Sub Unit) :
    (S ⊓ a.pow ι ⊔ b.pow ι).map t ≤ S.map t ⊓ a.pow ι' ⊔ b.pow ι' := by
  rw [Sub.subspace_correspondence_map_sup]
  exact sup_le_sup
    (le_inf (map_monomial_1 _ inf_le_left) ((map_monomial_1 _ inf_le_right).trans (map_pow_le_pow_1 t a)))
    (map_pow_le_pow_1 t b)

theorem sum_index_interval_eq (S : M.Sub ι) (T : M.Sub κ) (a b : M.Sub Unit) : S.sum_index_submodule T ⊓ a.pow _ ⊔ b.pow _ =
    (S ⊓ a.pow ι ⊔ b.pow ι).sum_index_submodule (T ⊓ a.pow κ ⊔ b.pow κ) := by
  rw [pow_sum_index, pow_sum_index, sum_index_submodule_inf, ← sum_index_submodule_sup]

theorem inf_measure_difference {N : Fin_101.{u} R} (S : N.Sub ι) {a b : N.Sub ι} (h : b ≤ a) :
    (N.rel (S ⊓ a ⊔ b) b).toReal = Fin_101.eta_100 (S ⊓ a) - Fin_101.eta_100 (S ⊓ b) := by
  have e : S ⊓ a ⊓ b = S ⊓ a ⊓ (S ⊓ b) := by rw [inf_inf_inf_comm, inf_idem, inf_assoc]
  rw [RelativeSubmoduleMeasure.rel_sup_right_1, RelativeSubmoduleMeasure.rel_eq_of_inf_eq _ e, Fin_101.relative_rank_eq_sub (inf_le_inf_left _ h)]

section IteratedIdealBounds
variable {A B : M.Sub κ} {hBA : B ≤ A}
theorem product_submodule_le_complement (S : (int_102.sq_le_sum_norm_pow_sq A B hBA).Sub ι) : product_index_submodule S ≤ A.exists_complementary_rank_minor ι :=
  (subobject_map_le_iff.2 le_top).trans_eq subspace_minor_left
theorem rank_minor_le_product_submodule (S : (int_102.sq_le_sum_norm_pow_sq A B hBA).Sub ι) : B.exists_complementary_rank_minor ι ≤ product_index_submodule S :=
  subspace_minor_right.symm.trans_le (subobject_map_le_iff.2 bot_le)
theorem product_index_induced_eq_self {X : M.Sub (ι × κ)} (h₁ : B.exists_complementary_rank_minor ι ≤ X) (h₂ : X ≤ A.exists_complementary_rank_minor ι) :
    product_index_submodule (induced_submodule_of_product hBA X) = X := by
  rw [complementary_projection_eq_inf_sup, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem mem_product_index_submodule {S : (int_102.sq_le_sum_norm_pow_sq A B hBA).Sub ι} {T : (int_102.sq_le_sum_norm_pow_sq A B hBA).Sub ι'} {x} :
    x ∈ (product_index_submodule (S.sum_index_submodule T)).1 ↔
      (fun p => x (.inl p.1, p.2)) ∈ (product_index_submodule S).1 ∧
        (fun p => x (.inr p.1, p.2)) ∈ (product_index_submodule T).1 := by
  refine ⟨fun ⟨h, hS⟩ => ?_, fun ⟨⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩⟩ =>
    ⟨Sum.forall.2 ⟨h₁, h₂⟩, Sub.mem_sum_index_submodule_iff.2 ⟨h₁', h₂'⟩⟩⟩
  have hS' := Sub.mem_sum_index_submodule_iff.1 hS
  exact ⟨⟨fun i => h (.inl i), hS'.1⟩, ⟨fun i => h (.inr i), hS'.2⟩⟩
end IteratedIdealBounds

theorem product_index_induced_up {a b : M.Sub Unit} (h : b ≤ a) (S : M.Sub ι) :
    product_index_submodule (induced_submodule_of_product h (up ι S)) = up ι (S ⊓ a.pow ι ⊔ b.pow ι) := by
  rw [complementary_projection_eq_inf_sup, OrderIso.map_sup, OrderIso.map_inf, pow_le_next_growth, pow_le_next_growth]

end Ari_102.FiniteMatrices_1
