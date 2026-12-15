module

public import P.FiniteRankMeasure_M03434
public import P.TenVariableDegreeInduction_M84607
public import P.PowUnit_M60539

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace Ari_102.MatrixSubspaces_1
universe u
open int_102 int_102.Sub

variable {R : Type} [CommRing R] (M : RelativeSubmoduleMeasure.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_self (A : M.toint_102.Sub ι) : M.rel A A = 0 := M.ree_100 le_rfl

theorem rel_sup_right_1 (A B : M.toint_102.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have h := M.rel_map (1 : Matrix ι ι R) A B
  rwa [Sub.map_one_1, Sub.comap_valuation_eq_one_iff_3] at h

theorem rel_eq_of_inf_eq {A B B' : M.toint_102.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_inf_right A B, h, M.rel_inf_right]

theorem rel_monotone_left {A A' : M.toint_102.Sub ι} (h : A ≤ A') (B : M.toint_102.Sub ι) :
    M.rel A B ≤ M.rel A' B := by
  rw [← rel_sup_right_1 M A B, ← rel_sup_right_1 M A' B, M.rel_add le_sup_right (sup_le_sup_right h B)]
  exact le_add_self

theorem rel_antitone_right_1 (A : M.toint_102.Sub ι) {B B' : M.toint_102.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_inf_right A B, ← M.rel_inf_right A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem integral_criterion_of_unit_scaling {A A' B B' : M.toint_102.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) :
    M.rel A B ≤ M.rel A' B' :=
  (rel_monotone_left M hA B).trans (rel_antitone_right_1 M A' hB)

theorem rel_triangle_1 (A B C : M.toint_102.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := by
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := rel_antitone_right_1 M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.rel_inf_right, M.rel_inf_right]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (rel_monotone_left M inf_le_right C)

theorem rel_inf_le_2 (A B C : M.toint_102.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := by
  rw [rel_eq_of_inf_eq M (by rw [← inf_inf_distrib_right, inf_right_comm] : A ⊓ C ⊓ (B ⊓ C) = A ⊓ C ⊓ B)]
  exact rel_monotone_left M inf_le_left B

theorem rel_finset_sup_le_integral (A B C : M.toint_102.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := by
  calc _ ≤ M.rel (A ⊔ (B ⊔ C)) (B ⊔ C) := rel_monotone_left M (sup_le_sup_left le_sup_right A) _
    _ = M.rel A (B ⊔ C) := rel_sup_right_1 M _ _
    _ ≤ M.rel A B := rel_antitone_right_1 M A le_sup_left

theorem rel_sup_le_add (A A' B B' : M.toint_102.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_triangle_1 M _ (A' ⊔ B) _).trans (add_le_add (rel_finset_sup_le_integral M A A' B) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact rel_finset_sup_le_integral M B B' A'

theorem relation_inf_le_add (A A' B B' : M.toint_102.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_triangle_1 M _ (A' ⊓ B) _).trans (add_le_add (rel_inf_le_2 M A A' B) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact rel_inf_le_2 M B B' A'

theorem rel_map_eq_rel_preimage (t : Matrix κ ι R) (A : M.toint_102.Sub ι) (B : M.toint_102.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.exi_108 t) :=
  (rel_sup_right_1 M _ _).symm.trans (M.rel_map t A B)

theorem rel_map_le (t : Matrix κ ι R) (A B : M.toint_102.Sub ι) :
    M.rel (A.map t) (B.map t) ≤ M.rel A B := by
  rw [rel_map_eq_rel_preimage]
  exact rel_antitone_right_1 M A (Sub.le_comap_map_1 t B)

theorem rel_comap_le (t : Matrix κ ι R) (A B : M.toint_102.Sub κ) :
    M.rel (A.exi_108 t) (B.exi_108 t) ≤ M.rel A B := by
  rw [← rel_map_eq_rel_preimage]
  exact rel_monotone_left M (Sub.map_comap_le_1 t A) B

theorem rel_comap_equiv (e : κ ≃ ι) (A B : M.toint_102.Sub κ) :
    M.rel (A.exi_108 (complexity_select_option R e)) (B.exi_108 (complexity_select_option R e)) = M.rel A B := by
  have key : ∀ C : M.toint_102.Sub κ, (C.exi_108 (complexity_select_option R e)).exi_108 (complexity_select_option R e.symm) = C := fun C => by
    ext x
    rw [Sub.mem_selection_preimage_iff, Sub.mem_selection_preimage_iff, Function.comp_assoc, e.symm_comp_self,
      Function.comp_id]
  refine le_antisymm (rel_comap_le M _ A B) ?_
  have h := rel_comap_le M (complexity_select_option R e.symm) (A.exi_108 (complexity_select_option R e)) (B.exi_108 (complexity_select_option R e))
  rwa [key, key] at h

theorem map_matrix_preserves_product {J : Type} [Fintype J] {N : int_102.{u} R} (C : J → N.Sub ι) (j : J) :
    (Sub.wei_100 C).map (complexity_select_option R fun i => (i, j)) = C j := by
  classical
  ext y
  rw [Sub.mem_map_reindex_iff]
  refine ⟨fun ⟨x, hx, e⟩ => e ▸ Sub.mem_weighted_product_iff.1 hx j, fun hy => ⟨fun p => if p.2 = j then y p.1 else 0,
    Sub.mem_weighted_product_iff.2 fun j' => ?_, by ext; simp⟩⟩
  by_cases h : j' = j
  · subst h
    simpa using hy
  · simp only [h, ↓reduceIte]
    exact (C j').1.zero_mem

theorem mem_coordinate_product_iff_2 {J : Type} [Fintype J] [DecidableEq J] {N : int_102.{u} R}
    {A B : J → N.Sub ι} {s : Finset J} {x} :
    x ∈ (Sub.wei_100 fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.wei_100 A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  simp only [Sub.mem_weighted_product_iff, ← forall_and]
  refine forall_congr' fun j => ?_
  split_ifs with hs <;> simp [hs]

theorem relative_measure_coordinate_inf {J : Type} [Fintype J] [DecidableEq J] (A B : J → M.toint_102.Sub ι)
    (s : Finset J) :
    M.rel (Sub.wei_100 A) (Sub.wei_100 fun j => if j ∈ s then A j ⊓ B j else A j) =
      ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simp [rel_self]
  | @insert a s ha ih =>
    set P : M.toint_102.Sub (ι × J) := Sub.wei_100 fun j => if j ∈ s then A j ⊓ B j else A j with hP
    have h_loc_11894 : (Sub.wei_100 fun j => if j ∈ insert a s then A j ⊓ B j else A j) =
        P ⊓ (B a).exi_108 (complexity_select_option R fun i => (i, a)) := by
      ext x
      rw [hP]
      simp only [Sub.mem_inf_iff_1, mem_coordinate_product_iff_2, Sub.mem_selection_preimage_iff, Finset.forall_mem_insert,
        Function.comp_def]
      tauto
    have h_loc_6093 : P ≤ Sub.wei_100 A := Sub.weighted_product_mono fun j => by split_ifs <;> simp
    have is_unit_of_matrix_base_change : P.map (complexity_select_option R fun i => (i, a)) = A a := by
      rw [hP, map_matrix_preserves_product]
      simp [ha]
    rw [Finset.sum_insert ha, h_loc_11894, M.rel_add inf_le_left h_loc_6093, ih, M.rel_inf_right, ← rel_map_eq_rel_preimage, is_unit_of_matrix_base_change,
      add_comm]

theorem rel_product_eq_sum {J : Type} [Fintype J] (A B : J → M.toint_102.Sub ι) :
    M.rel (Sub.wei_100 A) (Sub.wei_100 B) = ∑ j, M.rel (A j) (B j) := by
  classical
  simpa [Sub.weighted_product_inf, M.rel_inf_right] using relative_measure_coordinate_inf M A B Finset.univ

theorem relation_replicate_eq_card_mul (A B : M.toint_102.Sub κ) :
    M.rel (A.exists_complementary_rank_minor ι) (B.exists_complementary_rank_minor ι) = Fintype.card ι * M.rel A B := by
  refine (rel_comap_equiv M (Equiv.prodComm κ ι) _ _).trans ((rel_product_eq_sum M _ _).trans ?_)
  simp

theorem rel_pow_eq_card_mul (ι : Type) [Fintype ι] (U V : M.toint_102.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have hp : ∀ X : M.toint_102.Sub Unit,
      X.pow ι = (Sub.wei_100 fun _ : ι => X).exi_108 (complexity_select_option R (Equiv.punitProd ι)) := fun X => by
    ext x
    simp [Sub.mem_weighted_product_iff, Sub.aeval_mem_submodule_pow]
  rw [hp, hp, rel_comap_equiv, rel_product_eq_sum]
  simp

private theorem map_sum_index_inl {N : int_102.{u} R} (A : N.Sub ι) (B : N.Sub κ) :
    (A.sum_index_submodule B).map (complexity_select_option R (Sum.inl : ι → ι ⊕ κ)) = A := by
  ext y
  rw [Sub.mem_map_reindex_iff]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ (Sub.mem_sum_index_submodule_iff.1 hx).1,
    fun hy => ⟨Sum.elim y 0, Sub.mem_sum_index_submodule_iff.2 ⟨hy, B.1.zero_mem⟩, rfl⟩⟩

private theorem map_sum_index_inr {N : int_102.{u} R} (A : N.Sub ι) (B : N.Sub κ) :
    (A.sum_index_submodule B).map (complexity_select_option R (Sum.inr : κ → ι ⊕ κ)) = B := by
  ext y
  rw [Sub.mem_map_reindex_iff]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ (Sub.mem_sum_index_submodule_iff.1 hx).2,
    fun hy => ⟨Sum.elim 0 y, Sub.mem_sum_index_submodule_iff.2 ⟨A.1.zero_mem, hy⟩, rfl⟩⟩

private theorem preimage_bot_inl {N : int_102.{u} R} :
    (⊥ : N.Sub ι).exi_108 (complexity_select_option R (Sum.inl : ι → ι ⊕ κ)) = (⊥ : N.Sub ι).sum_index_submodule (⊤ : N.Sub κ) := by
  rw [Sub.sum_index_submodule_eq_inf, Sub.matrix_comap_top, inf_top_eq]

private theorem preimage_bot_inr {N : int_102.{u} R} :
    (⊥ : N.Sub κ).exi_108 (complexity_select_option R (Sum.inr : κ → ι ⊕ κ)) = (⊤ : N.Sub ι).sum_index_submodule (⊥ : N.Sub κ) := by
  rw [Sub.sum_index_submodule_eq_inf, Sub.matrix_comap_top, top_inf_eq]

theorem rank_sum_index_eq_add (A : M.toint_102.Sub ι) (B : M.toint_102.Sub κ) :
    M.rel (A.sum_index_submodule B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have h1 : M.rel (A.sum_index_submodule B) ((⊥ : M.toint_102.Sub ι).sum_index_submodule B) = M.rel A ⊥ := by
    rw [rel_eq_of_inf_eq M (B' := (⊥ : M.toint_102.Sub ι).exi_108 (complexity_select_option R Sum.inl))
      (by rw [preimage_bot_inl, Sub.sum_index_submodule_inf, Sub.sum_index_submodule_inf]; simp), ← rel_map_eq_rel_preimage, map_sum_index_inl]
  have h2 : M.rel ((⊥ : M.toint_102.Sub ι).sum_index_submodule B) ⊥ = M.rel B ⊥ := by
    rw [rel_eq_of_inf_eq M (B' := (⊥ : M.toint_102.Sub κ).exi_108 (complexity_select_option R Sum.inr))
      (by rw [preimage_bot_inr, Sub.sum_index_submodule_inf]; simp), ← rel_map_eq_rel_preimage, map_sum_index_inr]
  rw [M.rel_add bot_le (Sub.sum_index_submodule_mono bot_le le_rfl), h1, h2]

theorem rel_map_comap_graph {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.toint_102.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i))
    {A B' : M.toint_102.Sub ι} {A' B : M.toint_102.Sub κ} (hA : A'.1 = A.1.map g)
    (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  obtain ⟨G, hG⟩ : ∃ G : M.toint_102.Sub (ι ⊕ κ),
      G = Γ ⊓ A.exi_108 (complexity_select_option R (Sum.inl : ι → ι ⊕ κ)) := ⟨_, rfl⟩
  have h1 : A' = G.map (complexity_select_option R (Sum.inr : κ → ι ⊕ κ)) := by
    ext y
    rw [hA, Submodule.mem_map, Sub.mem_map_reindex_iff, hG]
    exact ⟨fun ⟨x, hx, e⟩ =>
        ⟨Sum.elim x (g x), Sub.mem_inf_iff_1.2 ⟨(hΓ _).2 rfl, Sub.mem_selection_preimage_iff.2 hx⟩, e⟩,
      fun ⟨z, hz, e⟩ => ⟨_, Sub.mem_selection_preimage_iff.1 (Sub.mem_inf_iff_1.1 hz).2,
        ((hΓ z).1 (Sub.mem_inf_iff_1.1 hz).1).symm.trans e⟩⟩
  have h2 : A = G.map (complexity_select_option R (Sum.inl : ι → ι ⊕ κ)) := by
    ext y
    rw [Sub.mem_map_reindex_iff, hG]
    exact ⟨fun hy => ⟨Sum.elim y (g y), Sub.mem_inf_iff_1.2 ⟨(hΓ _).2 rfl, Sub.mem_selection_preimage_iff.2 hy⟩, rfl⟩,
      fun ⟨z, hz, e⟩ => e ▸ Sub.mem_selection_preimage_iff.1 (Sub.mem_inf_iff_1.1 hz).2⟩
  have h3 : G ⊓ B'.exi_108 (complexity_select_option R (Sum.inl : ι → ι ⊕ κ)) =
      G ⊓ B.exi_108 (complexity_select_option R (Sum.inr : κ → ι ⊕ κ)) := by
    ext z
    rw [hG]
    simp only [Sub.mem_inf_iff_1, Sub.mem_selection_preimage_iff, hB, Submodule.mem_comap]
    exact and_congr_right fun h => by rw [show z ∘ Sum.inr = g (z ∘ Sum.inl) from (hΓ z).1 h.1]
  calc M.rel A' B = M.rel (G.map (complexity_select_option R (Sum.inr : κ → ι ⊕ κ))) B := by rw [h1]
    _ = M.rel G (B.exi_108 (complexity_select_option R (Sum.inr : κ → ι ⊕ κ))) := rel_map_eq_rel_preimage M   _ _ _
    _ = M.rel G (B'.exi_108 (complexity_select_option R (Sum.inl : ι → ι ⊕ κ))) := rel_eq_of_inf_eq M h3.symm
    _ = M.rel (G.map (complexity_select_option R (Sum.inl : ι → ι ⊕ κ))) B' := (rel_map_eq_rel_preimage M     _ _ _).symm
    _ = M.rel A B' := by rw [← h2]

theorem rel_matrix_image_eq_rel_preimage (t : Matrix κ ι M.toint_102.admissible_endomorphisms) (A : M.toint_102.Sub ι) (B : M.toint_102.Sub κ) :
    M.rel (A.matrix_image_submodule t) B = M.rel A (B.transform_submodule_1 t) := by
  obtain ⟨Γ, h_arg_11286, hΓ⟩ := exists_graph_submodule (M := M.toint_102) t
  exact rel_map_comap_graph M (Γ := ⟨Γ, h_arg_11286⟩) hΓ rfl rfl

private theorem diagonal_action_eq_comp_left [DecidableEq ι] (f : M.toint_102.admissible_endomorphisms) :
    endomorphism_matrix_action (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [endomorphism_matrix_apply, Matrix.diagonal_apply, apply_ite, ite_apply]

theorem rel_transform_eq_rel_pullback (f : M.toint_102.admissible_endomorphisms) (A B : M.toint_102.Sub ι) :
    M.rel (A.transform_submodule f) B = M.rel A (B.transform_submodule_2 f) := by
  classical
  obtain ⟨Γ, h_arg_11286, hΓ⟩ := exists_graph_submodule (M := M.toint_102) (Matrix.diagonal fun _ : ι => f)
  refine rel_map_comap_graph M (Γ := ⟨Γ, h_arg_11286⟩) (g := LinearMap.compLeft f.1 ι) (fun x => ?_) rfl rfl
  rw [← diagonal_action_eq_comp_left M f]
  exact hΓ x

end Ari_102.MatrixSubspaces_1
