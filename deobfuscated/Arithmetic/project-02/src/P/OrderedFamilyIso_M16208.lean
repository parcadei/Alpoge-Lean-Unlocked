module

public import P.BinaryMapApplyEqSum_M05498

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace DenseRationalPlaceSystem
namespace FiniteCoordinateOrbit
variable {A : DenseRationalPlaceSystem} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def OrderedFamilyIso (S : A.M.Sub ι) (S' : A.M.Sub κ) : Prop := ∃ e : ι ≃ κ, exists_perm_iff_constant_on_classes e S = S'

theorem reindex_eq_of_mem_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} (e : ι ≃ κ)
    (h : ∀ x : κ → A.M.W, (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1) : exists_perm_iff_constant_on_classes e S = S' :=
  subobject_ext fun x => (mem_reindex_iff e S x).trans (h x)

theorem reindex_mem_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} {e : ι ≃ κ} (h : exists_perm_iff_constant_on_classes e S = S') (x : κ → A.M.W) :
    (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1 := by
  rw [← h, mem_reindex_iff]

theorem OrderedFamilyIso.exists_root_reflection_matrix (S : A.M.Sub ι) : OrderedFamilyIso S S := ⟨.refl ι, reindex_eq_of_mem_iff _ fun _ => Iff.rfl⟩

theorem OrderedFamilyIso.symm {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : OrderedFamilyIso S S') : OrderedFamilyIso S' S := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.symm, reindex_eq_of_mem_iff _ fun x => ?_⟩
  rw [← reindex_mem_iff h]
  simp

theorem OrderedFamilyIso.trans {S : A.M.Sub ι} {S' : A.M.Sub κ} {S'' : A.M.Sub μ} (h : OrderedFamilyIso S S') (h' : OrderedFamilyIso S' S'') :
    OrderedFamilyIso S S'' := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.trans e', reindex_eq_of_mem_iff _ fun x => ?_⟩
  rw [← reindex_mem_iff h', ← reindex_mem_iff h]
  rfl

theorem OrderedFamilyIso.is_big_o_finset_sum {S : A.M.Sub ι} {S' : A.M.Sub κ} {T : A.M.Sub μ} {T' : A.M.Sub ν} (h : OrderedFamilyIso S S') (h' : OrderedFamilyIso T T') :
    OrderedFamilyIso (is_big_o_finset_sum S T) (is_big_o_finset_sum S' T') := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.sumCongr e', reindex_eq_of_mem_iff _ fun x => ?_⟩
  rw [mem_sum_submodule_iff, mem_sum_submodule_iff, ← reindex_mem_iff h', ← reindex_mem_iff h]
  rfl

theorem OrderedFamilyIso.weighted_product_bound_2 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : OrderedFamilyIso S S') (n : ℕ) : OrderedFamilyIso (weighted_product_bound_2 n S) (weighted_product_bound_2 n S') := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.prodCongr (.refl _), reindex_eq_of_mem_iff _ fun x => ?_⟩
  rw [mem_weighted_product_iff, mem_weighted_product_iff]
  refine forall_congr' fun j => ?_
  rw [← reindex_mem_iff h]
  rfl

theorem ordered_family_iso_sum_comm (S : A.M.Sub ι) (T : A.M.Sub κ) : OrderedFamilyIso (is_big_o_finset_sum S T) (is_big_o_finset_sum T S) :=
  ⟨Equiv.sumComm ι κ, reindex_eq_of_mem_iff _ fun x => by rw [mem_sum_submodule_iff, mem_sum_submodule_iff, and_comm]; rfl⟩

theorem sum_assoc_equiv (S : A.M.Sub ι) (T : A.M.Sub κ) (V : A.M.Sub μ) :
    OrderedFamilyIso (is_big_o_finset_sum (is_big_o_finset_sum S T) V) (is_big_o_finset_sum S (is_big_o_finset_sum T V)) :=
  ⟨Equiv.sumAssoc ι κ μ, reindex_eq_of_mem_iff _ fun x => by simp only [mem_sum_submodule_iff, and_assoc]; rfl⟩

theorem sum_empty_iso [IsEmpty κ] (S : A.M.Sub ι) (T : A.M.Sub κ) : OrderedFamilyIso (is_big_o_finset_sum S T) S := by
  refine ⟨Equiv.sumEmpty ι κ, reindex_eq_of_mem_iff _ fun x => ?_⟩
  rw [mem_sum_submodule_iff, Subsingleton.elim (fun k => x (Equiv.sumEmpty ι κ (.inr k))) 0]
  exact and_iff_left T.1.zero_mem

theorem weighted_product_sum_iso (n : ℕ) (S : A.M.Sub ι) (T : A.M.Sub κ) :
    OrderedFamilyIso (weighted_product_bound_2 n (is_big_o_finset_sum S T)) (is_big_o_finset_sum (weighted_product_bound_2 n S) (weighted_product_bound_2 n T)) :=
  ⟨Equiv.sumProdDistrib ι κ _, reindex_eq_of_mem_iff _ fun x => by simp only [mem_sum_submodule_iff, mem_weighted_product_iff, forall_and]; rfl⟩

theorem weighted_product_family (n : ℕ) (U : ι → A.M.Sub Unit) :
    weighted_product_bound_2 n (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun p : ι × Fin n => U p.1 :=
  subobject_ext fun x => by
    simp only [mem_weighted_product_iff, mem_coordinate_product_iff, Prod.forall]
    exact forall_comm

theorem weighted_product_mul (m n : ℕ) (S : A.M.Sub ι) : OrderedFamilyIso (weighted_product_bound_2 m (weighted_product_bound_2 n S)) (weighted_product_bound_2 (n * m) S) := by
  refine ⟨(Equiv.prodAssoc _ _ _).trans ((Equiv.refl ι).prodCongr finProdFinEquiv), reindex_eq_of_mem_iff _ fun x => ?_⟩
  simp only [mem_weighted_product_iff]
  rw [forall_comm, ← finProdFinEquiv.forall_congr_right, Prod.forall]
  rfl

def sum_prod_fin_succ_equiv (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv := by rintro (i | ⟨i, j⟩) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    induction j using Fin.cases <;> simp

theorem weighted_product_fin_succ {n : ℕ} (S : Fin (n + 1) → A.M.Sub ι) :
    exists_perm_iff_constant_on_classes (sum_prod_fin_succ_equiv ι n) (is_big_o_finset_sum (S 0) (int_102.Sub.wei_100 fun j : Fin n => S j.succ)) = int_102.Sub.wei_100 S :=
  reindex_eq_of_mem_iff _ fun x => by
    rw [mem_sum_submodule_iff, mem_weighted_product_iff, mem_weighted_product_iff, Fin.forall_fin_succ]
    rfl

theorem ordered_family_iso_weighted_succ (n : ℕ) (S : A.M.Sub ι) : OrderedFamilyIso (is_big_o_finset_sum S (weighted_product_bound_2 n S)) (weighted_product_bound_2 (n + 1) S) :=
  ⟨sum_prod_fin_succ_equiv ι n, weighted_product_fin_succ fun _ => S⟩

theorem measure_map_of_injective {t : Matrix κ ι ℚ} (ht : Function.Injective (arithmeticAction_1 A.M.W t)) (S : A.M.Sub ι) :
    Fin_101.eta_100 (int_102.Sub.map t S : A.M.Sub κ) = Fin_101.eta_100 S := by
  have hk : S ⊓ int_102.Sub.exi_108 t ⊥ = ⊥ := subobject_ext fun x => by
    rw [mem_inf_iff_1, mem_matrix_preimage_iff, mem_bot_of_empty_variables, mem_bot_of_empty_variables, map_eq_zero_iff _ ht]
    exact and_iff_right_of_imp fun h => h ▸ S.1.zero_mem
  rw [Fin_101.weight_eq_map_add_inf_ker t S, hk, Fin_101.bottom_weight_eq_zero, add_zero]

theorem OrderedFamilyIso.relation_eq_of_same_power_classes {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : OrderedFamilyIso S S') : Fin_101.eta_100 S = Fin_101.eta_100 S' := by
  obtain ⟨e, rfl⟩ := h
  refine (measure_map_of_injective (fun x y h => ?_) S).symm
  rw [permutation_matrix_action, permutation_matrix_action] at h
  ext i
  simpa using congrFun h (e i)

theorem rank_measure_eq_zero_of_empty [IsEmpty ι] (S : A.M.Sub ι) : Fin_101.eta_100 S = 0 := by
  have : S = ⊥ := subobject_ext fun x => by
    rw [Subsingleton.elim x 0]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  rw [this, Fin_101.bottom_weight_eq_zero]

theorem rank_product_eq_sum {n : ℕ} (S : Fin n → A.M.Sub ι) :
    Fin_101.eta_100 (int_102.Sub.wei_100 S : A.M.Sub (ι × Fin n)) = ∑ j, Fin_101.eta_100 (S j) := by
  induction n with
  | zero => simp [rank_measure_eq_zero_of_empty]
  | succ n ih => rw [← OrderedFamilyIso.relation_eq_of_same_power_classes ⟨_, weighted_product_fin_succ S⟩, Fin_101.measure_sum_index_submodule, ih, Fin.sum_univ_succ]

theorem rank_weighted_product (n : ℕ) (S : A.M.Sub ι) : Fin_101.eta_100 (weighted_product_bound_2 n S) = n * Fin_101.eta_100 S := by
  simp [rank_product_eq_sum]

theorem rank_direct_sum_eq_sum (U : ι → A.M.Sub Unit) : Fin_101.eta_100 (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = ∑ j, Fin_101.eta_100 (U j) := by
  let e := (Fintype.equivFin ι).symm
  have : OrderedFamilyIso (int_102.Sub.wei_100 (fun j => U (e j)) : A.M.Sub (Unit × Fin _)) (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) :=
    ⟨(Equiv.uniqueProd _ _).trans e, reindex_eq_of_mem_iff _ fun x => by
      rw [mem_weighted_product_iff, mem_coordinate_product_iff, ← e.forall_congr_right]
      rfl⟩
  rw [← this.relation_eq_of_same_power_classes, rank_product_eq_sum, e.sum_comp fun j => Fin_101.eta_100 (U j)]

theorem rank_measure_multiplier_eq (S : A.M.Sub (ι ⊕ κ)) : Fin_101.eta_100 (flat S) + Fin_101.eta_100 (height_bound_of_log_estimate S) = Fin_101.eta_100 S := by
  have hk : S ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ (left_projection_matrix ι κ)) ⊥ = prime_degree_bounds_map_cast_int_matrix (inr_matrix ι κ) (flat S) := subobject_ext fun x => by
    rw [mem_inf_iff_1, mem_matrix_preimage_iff, mem_bot_of_empty_variables, variable_pow_eq_sum_iff_map, projection_action_eq_comp_inl]
    constructor
    · rintro ⟨hx, h0⟩
      have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
        ext (i | k)
        · exact (congrFun h0 i).symm
        · rfl
      exact ⟨fun k => x (.inr k), by rwa [mem_right_pullback_iff, e], by rwa [right_inclusion_matrix_action]⟩
    · rintro ⟨y, hy, rfl⟩
      rw [right_inclusion_matrix_action]
      exact ⟨(mem_right_pullback_iff S y).1 hy, rfl⟩
  have hi : Function.Injective (arithmeticAction_1 A.M.W (cast_int_matrix ℚ (inr_matrix ι κ))) := fun x y h => by
    rw [right_inclusion_matrix_action, right_inclusion_matrix_action] at h
    ext k
    exact congrFun h (.inr k)
  rw [Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ (left_projection_matrix ι κ)) S, hk, measure_map_of_injective hi, add_comm]

omit [Fintype κ] in
theorem matrix_mul_action_eq_comp_apply (s : Matrix κ μ ℚ) (t : Matrix μ ι ℚ) (x : ι → A.M.W) :
    arithmeticAction_1 A.M.W (s * t) x = arithmeticAction_1 A.M.W s (arithmeticAction_1 A.M.W t x) := by
  ext k
  simp only [binary_map_apply_eq_sum, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem arithmetic_action_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (arithmeticAction_1 A.M.W (cast_int_matrix ℚ g)) := by
  classical
  have hq : Function.Injective (cast_int_matrix ℚ g).mulVec := by
    rw [Matrix.mulVec_injective_iff] at hg ⊢
    have e : (cast_int_matrix ℚ g).col = fun i => algebraMap ℤ ℚ ∘ g.col i := by
      ext i k
      simp
    rw [e]
    exact linearIndependent_algebraMap_comp_iff.2 hg
  obtain ⟨s, hs⟩ := (Matrix.toLin' (cast_int_matrix ℚ g)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hq)
  have h1 : LinearMap.toMatrix' s * cast_int_matrix ℚ g = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hs, Matrix.toLin'_one]
  have h2 (x : ι → A.M.W) : arithmeticAction_1 A.M.W (LinearMap.toMatrix' s) (arithmeticAction_1 A.M.W (cast_int_matrix ℚ g) x) = x := by
    rw [← matrix_mul_action_eq_comp_apply, h1]
    ext i
    simp [binary_map_apply_eq_sum, Matrix.one_apply]
  exact Function.LeftInverse.injective h2

theorem auxiliary_space_measure_eq {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix g S) = Fin_101.eta_100 S := measure_map_of_injective (arithmetic_action_injective hg) S

theorem bin_entropy_rank_nonneg (U : A.M.Sub Unit) : 0 ≤ Real.binEntropy (Fin_101.eta_100 U) :=
  Real.binEntropy_nonneg ENNReal.toReal_nonneg ((Fin_101.subspace_measure_strict_mono.monotone le_top).trans A.mass.le)

end FiniteCoordinateOrbit
end DenseRationalPlaceSystem
end Ari_102
