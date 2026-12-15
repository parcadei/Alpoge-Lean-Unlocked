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
    (h : ∀ x : κ → A.M.W, (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1) : exists_perm_iff_constant_on_classes e S = S' := by
  refine subobject_ext fun x => ?_
  rw [mem_reindex_iff]
  exact h x

theorem reindex_mem_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} {e : ι ≃ κ} (h : exists_perm_iff_constant_on_classes e S = S') (x : κ → A.M.W) :
    (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1 := by
  subst h
  exact (mem_reindex_iff e S x).symm

theorem OrderedFamilyIso.exists_root_reflection_matrix (S : A.M.Sub ι) : OrderedFamilyIso S S := ⟨Equiv.refl ι, reindex_eq_of_mem_iff _ fun _ => Iff.rfl⟩

theorem OrderedFamilyIso.symm {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : OrderedFamilyIso S S') : OrderedFamilyIso S' S := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, reindex_eq_of_mem_iff _ fun x => ?_⟩
  have key := reindex_mem_iff he (fun k => x (e.symm k))
  simp only [Equiv.symm_apply_apply] at key
  exact key.symm

theorem OrderedFamilyIso.trans {S : A.M.Sub ι} {S' : A.M.Sub κ} {S'' : A.M.Sub μ} (h : OrderedFamilyIso S S') (h' : OrderedFamilyIso S' S'') :
    OrderedFamilyIso S S'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, reindex_eq_of_mem_iff _ fun x => (reindex_mem_iff he fun k => x (f k)).trans (reindex_mem_iff hf x)⟩

theorem OrderedFamilyIso.is_big_o_finset_sum {S : A.M.Sub ι} {S' : A.M.Sub κ} {T : A.M.Sub μ} {T' : A.M.Sub ν} (h : OrderedFamilyIso S S') (h' : OrderedFamilyIso T T') :
    OrderedFamilyIso (is_big_o_finset_sum S T) (is_big_o_finset_sum S' T') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨e.sumCongr f, reindex_eq_of_mem_iff _ fun x => ?_⟩
  simp only [mem_sum_submodule_iff, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
  exact and_congr (reindex_mem_iff he fun k => x (.inl k)) (reindex_mem_iff hf fun k => x (.inr k))

theorem OrderedFamilyIso.weighted_product_bound_2 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : OrderedFamilyIso S S') (n : ℕ) : OrderedFamilyIso (weighted_product_bound_2 n S) (weighted_product_bound_2 n S') := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.prodCongr (Equiv.refl _), reindex_eq_of_mem_iff _ fun x => ?_⟩
  simp only [mem_weighted_product_iff, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  exact forall_congr' fun j => reindex_mem_iff he fun k => x (k, j)

theorem ordered_family_iso_sum_comm (S : A.M.Sub ι) (T : A.M.Sub κ) : OrderedFamilyIso (is_big_o_finset_sum S T) (is_big_o_finset_sum T S) := ⟨Equiv.sumComm ι κ, reindex_eq_of_mem_iff _ fun x => by simp [mem_sum_submodule_iff, and_comm]⟩

theorem sum_assoc_equiv (S : A.M.Sub ι) (T : A.M.Sub κ) (V : A.M.Sub μ) :
    OrderedFamilyIso (is_big_o_finset_sum (is_big_o_finset_sum S T) V) (is_big_o_finset_sum S (is_big_o_finset_sum T V)) := ⟨Equiv.sumAssoc ι κ μ, reindex_eq_of_mem_iff _ fun x => by simp [mem_sum_submodule_iff, and_assoc]⟩

theorem sum_empty_iso [IsEmpty κ] (S : A.M.Sub ι) (T : A.M.Sub κ) : OrderedFamilyIso (is_big_o_finset_sum S T) S := by
  refine ⟨Equiv.sumEmpty ι κ, reindex_eq_of_mem_iff _ fun x => ?_⟩
  have h0 : (fun k : κ => x (Equiv.sumEmpty ι κ (.inr k))) = 0 := funext fun k => isEmptyElim k
  rw [mem_sum_submodule_iff, h0]
  simp only [Equiv.sumEmpty_apply_inl]
  exact and_iff_left T.1.zero_mem

theorem weighted_product_sum_iso (n : ℕ) (S : A.M.Sub ι) (T : A.M.Sub κ) :
    OrderedFamilyIso (weighted_product_bound_2 n (is_big_o_finset_sum S T)) (is_big_o_finset_sum (weighted_product_bound_2 n S) (weighted_product_bound_2 n T)) := ⟨Equiv.sumProdDistrib ι κ (Fin n), reindex_eq_of_mem_iff _ fun x => by
  simp [weighted_product_bound_2, mem_weighted_product_iff, mem_sum_submodule_iff, forall_and]⟩

theorem weighted_product_family (n : ℕ) (U : ι → A.M.Sub Unit) :
    weighted_product_bound_2 n (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun p : ι × Fin n => U p.1 := by
  refine subobject_ext fun x => ?_
  simp only [weighted_product_bound_2, mem_weighted_product_iff, mem_coordinate_product_iff, Prod.forall]
  exact forall_comm

theorem weighted_product_mul (m n : ℕ) (S : A.M.Sub ι) : OrderedFamilyIso (weighted_product_bound_2 m (weighted_product_bound_2 n S)) (weighted_product_bound_2 (n * m) S) := by
  refine ⟨(Equiv.prodAssoc ι (Fin n) (Fin m)).trans ((Equiv.refl ι).prodCongr finProdFinEquiv),
    reindex_eq_of_mem_iff _ fun x => ?_⟩
  simp only [weighted_product_bound_2, mem_weighted_product_iff, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply]
  constructor
  · intro hx k
    have hk := hx (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
    simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hk
    exact hk
  · intro hx j j'
    exact hx _

def sum_prod_fin_succ_equiv (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv := by rintro (i | ⟨i, j⟩) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    induction j using Fin.cases <;> simp

theorem weighted_product_fin_succ {n : ℕ} (S : Fin (n + 1) → A.M.Sub ι) :
    exists_perm_iff_constant_on_classes (sum_prod_fin_succ_equiv ι n) (is_big_o_finset_sum (S 0) (int_102.Sub.wei_100 fun j : Fin n => S j.succ)) = int_102.Sub.wei_100 S := by
  refine subobject_ext fun x => ?_
  simp only [mem_reindex_iff, mem_sum_submodule_iff, mem_weighted_product_iff, Fin.forall_fin_succ (P := fun j => (fun i => x (i, j)) ∈ (S j).1)]
  rfl

theorem ordered_family_iso_weighted_succ (n : ℕ) (S : A.M.Sub ι) : OrderedFamilyIso (is_big_o_finset_sum S (weighted_product_bound_2 n S)) (weighted_product_bound_2 (n + 1) S) := ⟨sum_prod_fin_succ_equiv ι n, weighted_product_fin_succ fun _ => S⟩

theorem measure_map_of_injective {t : Matrix κ ι ℚ} (ht : Function.Injective (arithmeticAction_1 A.M.W t)) (S : A.M.Sub ι) :
    Fin_101.eta_100 (int_102.Sub.map t S : A.M.Sub κ) = Fin_101.eta_100 S := by
  have hk : int_102.Sub.exi_108 t (⊥ : A.M.Sub κ) = ⊥ := subobject_ext fun x => by
    rw [mem_matrix_preimage_iff, mem_bot_of_empty_variables, mem_bot_of_empty_variables]
    exact ⟨fun hx => ht (hx.trans (map_zero _).symm), fun hx => hx ▸ map_zero _⟩
  rw [Fin_101.weight_eq_map_add_inf_ker t S, hk, inf_bot_eq, Fin_101.bottom_weight_eq_zero, add_zero]

theorem OrderedFamilyIso.relation_eq_of_same_power_classes {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : OrderedFamilyIso S S') : Fin_101.eta_100 S = Fin_101.eta_100 S' := by
  obtain ⟨e, rfl⟩ := h
  refine (measure_map_of_injective (fun x y hxy => ?_) S).symm
  rw [permutation_matrix_action, permutation_matrix_action] at hxy
  funext i
  simpa using congrFun hxy (e i)

theorem rank_measure_eq_zero_of_empty [IsEmpty ι] (S : A.M.Sub ι) : Fin_101.eta_100 S = 0 := by
  have hS : S = ⊥ := subobject_ext fun x => by
    have hx : x = 0 := funext fun i => isEmptyElim i
    subst hx
    exact iff_of_true S.1.zero_mem (⊥ : A.M.Sub ι).1.zero_mem
  rw [hS, Fin_101.bottom_weight_eq_zero]

theorem rank_product_eq_sum {n : ℕ} (S : Fin n → A.M.Sub ι) :
    Fin_101.eta_100 (int_102.Sub.wei_100 S : A.M.Sub (ι × Fin n)) = ∑ j, Fin_101.eta_100 (S j) := Fin_101.product_dimension_eq_sum S

theorem rank_weighted_product (n : ℕ) (S : A.M.Sub ι) : Fin_101.eta_100 (weighted_product_bound_2 n S) = n * Fin_101.eta_100 S := by
  rw [weighted_product_bound_2, Fin_101.product_dimension_eq_sum]
  simp

theorem rank_direct_sum_eq_sum (U : ι → A.M.Sub Unit) : Fin_101.eta_100 (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = ∑ j, Fin_101.eta_100 (U j) := by
  rw [weighted_transform_eq_inf, ← OrderedFamilyIso.relation_eq_of_same_power_classes ⟨Equiv.uniqueProd ι Unit, rfl⟩, Fin_101.product_dimension_eq_sum]

theorem rank_measure_multiplier_eq (S : A.M.Sub (ι ⊕ κ)) : Fin_101.eta_100 (flat S) + Fin_101.eta_100 (height_bound_of_log_estimate S) = Fin_101.eta_100 S := by
  have exists_det_difference_representation : S ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ (left_projection_matrix ι κ)) ⊥ = int_102.Sub.map (cast_int_matrix ℚ (inr_matrix ι κ)) (flat S) := by
    refine subobject_ext fun x => ?_
    rw [mem_inf_iff_1, mem_matrix_preimage_iff, projection_action_eq_comp_inl, mem_bot_of_empty_variables, variable_pow_eq_sum_iff_map]
    constructor
    · rintro ⟨hx, h0⟩
      have hx' : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
        funext z
        cases z with
        | inl i => exact (congrFun h0 i).symm
        | inr k => rfl
      refine ⟨fun k => x (.inr k), ?_, ?_⟩
      · rw [mem_right_pullback_iff, hx']
        exact hx
      · rw [right_inclusion_matrix_action, hx']
    · rintro ⟨y, hy, rfl⟩
      rw [mem_right_pullback_iff] at hy
      rw [right_inclusion_matrix_action]
      exact ⟨hy, rfl⟩
  have hinj : Function.Injective (arithmeticAction_1 A.M.W (cast_int_matrix ℚ (inr_matrix ι κ))) := fun y y' h_loc_7969 => by
    rw [right_inclusion_matrix_action, right_inclusion_matrix_action] at h_loc_7969
    funext k
    exact congrFun h_loc_7969 (.inr k)
  rw [Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ (left_projection_matrix ι κ)) S, exists_det_difference_representation, measure_map_of_injective hinj, add_comm]

omit [Fintype κ] in
theorem matrix_mul_action_eq_comp_apply (s : Matrix κ μ ℚ) (t : Matrix μ ι ℚ) (x : ι → A.M.W) :
    arithmeticAction_1 A.M.W (s * t) x = arithmeticAction_1 A.M.W s (arithmeticAction_1 A.M.W t x) := Ari_102.matrix_mul_action_eq_comp_apply s t x

theorem arithmetic_action_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (arithmeticAction_1 A.M.W (cast_int_matrix ℚ g)) := by
  classical
  have hq : ∀ u : ι → ℚ, (cast_int_matrix ℚ g).mulVec u = 0 → u = 0 := by
    intro u hu
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ u
    choose z hz using fun i => hb i (Finset.mem_univ i)
    have h_ne_zero_105 : g.mulVec z = 0 := by
      funext k
      have hk := congrFun hu k
      apply Int.cast_injective (α := ℚ)
      simp only [Matrix.mulVec, dotProduct, cast_int_matrix, Matrix.map_apply, Pi.zero_apply] at hk ⊢
      push_cast
      simp only [algebraMap_int_eq, eq_intCast] at hz
      simp only [hz, zsmul_eq_mul]
      rw [← mul_zero ((b : ℤ) : ℚ), ← hk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h_loc_8439 : z = 0 := hg (h_ne_zero_105.trans (Matrix.mulVec_zero g).symm)
    funext i
    have hi := hz i
    rw [h_loc_8439, Pi.zero_apply, map_zero, zsmul_eq_mul] at hi
    have analytic_polynomial_condition_of_special_linear : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
    exact (mul_eq_zero.mp hi.symm).resolve_left analytic_polynomial_condition_of_special_linear
  have hinj : Function.Injective (Matrix.toLin' (cast_int_matrix ℚ g)) := fun v w hvw => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at hvw
    exact sub_eq_zero.mp (hq _ (by rw [Matrix.mulVec_sub, hvw, sub_self]))
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hinj)
  have hs : LinearMap.toMatrix' h * cast_int_matrix ℚ g = 1 := by
    rw [← LinearMap.toMatrix'_toLin' (cast_int_matrix ℚ g), ← LinearMap.toMatrix'_comp, hh, LinearMap.toMatrix'_id]
  intro x y hxy
  have key := congrArg (arithmeticAction_1 A.M.W (LinearMap.toMatrix' h)) hxy
  rwa [← Ari_102.matrix_mul_action_eq_comp_apply, ← Ari_102.matrix_mul_action_eq_comp_apply, hs, Ari_102.one_matrix_action, Ari_102.one_matrix_action] at key

theorem auxiliary_space_measure_eq {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix g S) = Fin_101.eta_100 S := measure_map_of_injective (arithmetic_action_injective hg) S

theorem bin_entropy_rank_nonneg (U : A.M.Sub Unit) : 0 ≤ Real.binEntropy (Fin_101.eta_100 U) := by
  have h0 : 0 ≤ Fin_101.eta_100 U := ENNReal.toReal_nonneg
  refine Real.binEntropy_nonneg h0 ((Fin_101.subspace_measure_strict_mono.monotone (le_top : U ≤ ⊤)).trans ?_)
  rw [Fin_101.rank_top_eq_card, A.mass]
  simp

end FiniteCoordinateOrbit
end DenseRationalPlaceSystem
end Ari_102
