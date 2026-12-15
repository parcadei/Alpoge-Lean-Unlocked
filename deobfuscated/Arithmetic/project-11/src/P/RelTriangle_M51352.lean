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
  simpa only [Sub.map_one_1, comap_valuation_eq_one_iff_3] using M.rel_map 1 A B

theorem rel_eq_of_inf_eq {A B B' : M.toint_102.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_inf_right, h, M.rel_inf_right]

theorem rel_monotone_left {A A' : M.toint_102.Sub ι} (h : A ≤ A') (B : M.toint_102.Sub ι) : M.rel A B ≤ M.rel A' B :=
  calc M.rel A B = M.rel A (A' ⊓ B) := rel_eq_of_inf_eq M (by rw [← inf_assoc, inf_eq_left.2 h])
    _ = M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := (rel_sup_right_1 M _ _).symm
    _ ≤ M.rel A' (A ⊔ A' ⊓ B) + M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := le_add_self
    _ = M.rel A' (A' ⊓ B) := (M.rel_add le_sup_right (sup_le h inf_le_left)).symm
    _ = M.rel A' B := M.rel_inf_right _ _

theorem rel_antitone_right_1 (A : M.toint_102.Sub ι) {B B' : M.toint_102.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_inf_right A B, ← M.rel_inf_right A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem integral_criterion_of_unit_scaling {A A' B B' : M.toint_102.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (rel_monotone_left M hA B).trans (rel_antitone_right_1 M A' hB)

theorem rel_triangle_1 (A B C : M.toint_102.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C :=
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := rel_antitone_right_1 M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.rel_inf_right, M.rel_inf_right]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (rel_monotone_left M inf_le_right C)

theorem rel_inf_le_2 (A B C : M.toint_102.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B :=
  (rel_eq_of_inf_eq M (B' := B) (by rw [← inf_inf_distrib_right, inf_right_comm])).trans_le (rel_monotone_left M inf_le_left B)

theorem rel_finset_sup_le_integral (A B C : M.toint_102.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B :=
  (rel_monotone_left M (sup_le_sup_left le_sup_right A) _).trans
    ((rel_sup_right_1 M A (B ⊔ C)).trans_le (rel_antitone_right_1 M A le_sup_left))

theorem rel_sup_le_add (A A' B B' : M.toint_102.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_triangle_1 M _ (A' ⊔ B) _).trans (add_le_add (rel_finset_sup_le_integral M _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact rel_finset_sup_le_integral M _ _ _

theorem relation_inf_le_add (A A' B B' : M.toint_102.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_triangle_1 M _ (A' ⊓ B) _).trans (add_le_add (rel_inf_le_2 M _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact rel_inf_le_2 M _ _ _

theorem rel_map_eq_rel_preimage (t : Matrix κ ι R) (A : M.toint_102.Sub ι) (B : M.toint_102.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.exi_108 t) := by rw [← M.rel_map, rel_sup_right_1]

theorem rel_map_le (t : Matrix κ ι R) (A B : M.toint_102.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  (rel_map_eq_rel_preimage M t A _).trans_le (rel_antitone_right_1 M A (le_comap_map_1 t B))

theorem rel_comap_le (t : Matrix κ ι R) (A B : M.toint_102.Sub κ) : M.rel (A.exi_108 t) (B.exi_108 t) ≤ M.rel A B :=
  (rel_map_eq_rel_preimage M t _ B).ge.trans (rel_monotone_left M (map_comap_le_1 t A) B)

theorem rel_comap_equiv (e : κ ≃ ι) (A B : M.toint_102.Sub κ) :
    M.rel (A.exi_108 (complexity_select_option R e)) (B.exi_108 (complexity_select_option R e)) = M.rel A B := by
  have top : (⊤ : M.toint_102.Sub ι).map (complexity_select_option R e) = ⊤ :=
    top_unique fun y _ => mem_map_reindex_iff.2 ⟨y ∘ e.symm, trivial, funext fun k => by simp⟩
  rw [← rel_map_eq_rel_preimage, map_inf_preimage_eq, top, top_inf_eq]

theorem map_matrix_preserves_product {J : Type} [Fintype J] {N : int_102.{u} R} (C : J → N.Sub ι) (j : J) :
    (Sub.wei_100 C).map (complexity_select_option R fun i => (i, j)) = C j := by
  classical
  refine Sub.ext fun y => mem_map_reindex_iff.trans ⟨fun ⟨x, hx, e⟩ => e ▸ mem_weighted_product_iff.1 hx j, fun hy => ?_⟩
  refine ⟨fun p => if p.2 = j then y p.1 else 0, mem_weighted_product_iff.2 fun j' => ?_, funext fun i => by simp⟩
  by_cases h : j' = j
  · simpa [h] using hy
  · simp only [h, ite_false]
    exact (C j').1.zero_mem

theorem mem_coordinate_product_iff_2 {J : Type} [Fintype J] [DecidableEq J] {N : int_102.{u} R} {A B : J → N.Sub ι} {s : Finset J}
    {x} : x ∈ (Sub.wei_100 fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.wei_100 A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  rw [mem_weighted_product_iff, mem_weighted_product_iff, ← forall_and]
  refine forall_congr' fun j => ?_
  by_cases h : j ∈ s <;> simp [h]

theorem relative_measure_coordinate_inf {J : Type} [Fintype J] [DecidableEq J] (A B : J → M.toint_102.Sub ι) (s : Finset J) :
    M.rel (Sub.wei_100 A) (Sub.wei_100 fun j => if j ∈ s then A j ⊓ B j else A j) = ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simpa using rel_self M _
  | insert j s hj ih =>
    have cut : (Sub.wei_100 fun k => if k ∈ insert j s then A k ⊓ B k else A k) =
        (Sub.wei_100 fun k => if k ∈ s then A k ⊓ B k else A k) ⊓ (B j).exi_108 (complexity_select_option R fun i => (i, j)) :=
      Sub.ext fun x => by
        rw [mem_inf_iff_1, mem_coordinate_product_iff_2, mem_coordinate_product_iff_2, Finset.forall_mem_insert, mem_selection_preimage_iff]
        exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    have le : (Sub.wei_100 fun k => if k ∈ s then A k ⊓ B k else A k) ≤ Sub.wei_100 A :=
      fun x hx => (mem_coordinate_product_iff_2.1 hx).1
    rw [cut, M.rel_add inf_le_left le, ih, M.rel_inf_right, ← rel_map_eq_rel_preimage, map_matrix_preserves_product, Finset.sum_insert hj, add_comm]
    simp [hj]

theorem rel_product_eq_sum {J : Type} [Fintype J] (A B : J → M.toint_102.Sub ι) :
    M.rel (Sub.wei_100 A) (Sub.wei_100 B) = ∑ j, M.rel (A j) (B j) := by
  classical
  rw [← relative_measure_coordinate_inf, ← M.rel_inf_right, ← weighted_product_inf]
  simp

theorem relation_replicate_eq_card_mul (A B : M.toint_102.Sub κ) : M.rel (A.exists_complementary_rank_minor ι) (B.exists_complementary_rank_minor ι) = Fintype.card ι * M.rel A B := by
  refine (rel_comap_equiv M (Equiv.prodComm κ ι) _ _).trans ?_
  rw [rel_product_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem rel_pow_eq_card_mul (ι : Type) [Fintype ι] (U V : M.toint_102.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have pow : ∀ X : M.toint_102.Sub Unit, X.pow ι = (Sub.wei_100 fun _ : ι => X).exi_108 (complexity_select_option R (Equiv.uniqueProd ι Unit)) :=
    fun X => Sub.ext fun x => by rw [aeval_mem_submodule_pow, mem_selection_preimage_iff, mem_weighted_product_iff]; rfl
  rw [pow, pow, rel_comap_equiv, rel_product_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem rank_sum_index_eq_add (A : M.toint_102.Sub ι) (B : M.toint_102.Sub κ) : M.rel (A.sum_index_submodule B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have left : (A.sum_index_submodule B).map (complexity_select_option R Sum.inl) = A := Sub.ext fun y => mem_map_reindex_iff.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, B.1.zero_mem⟩, rfl⟩⟩
  have right : ((⊥ : M.toint_102.Sub ι).sum_index_submodule B).map (complexity_select_option R Sum.inr) = B := Sub.ext fun y => mem_map_reindex_iff.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨(⊥ : M.toint_102.Sub ι).1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.sum_index_submodule B) ((⊥ : M.toint_102.Sub ι).sum_index_submodule B) = M.rel A ⊥ := by
    conv_rhs => rw [← left, rel_map_eq_rel_preimage]
    refine rel_eq_of_inf_eq M ?_
    simp only [sum_index_submodule_eq_inf]
    ac_rfl
  have h₂ : M.rel ((⊥ : M.toint_102.Sub ι).sum_index_submodule B) ⊥ = M.rel B ⊥ := by
    conv_rhs => rw [← right, rel_map_eq_rel_preimage]
    refine rel_eq_of_inf_eq M ?_
    rw [← sum_index_submodule_bot, sum_index_submodule_inf]
    simp only [sum_index_submodule_eq_inf, inf_idem, comap_inf_1, inf_assoc]
  rw [M.rel_add bot_le (sum_index_submodule_mono bot_le le_rfl), h₁, h₂]

theorem rel_map_comap_graph {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.toint_102.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i)) {A B' : M.toint_102.Sub ι}
    {A' B : M.toint_102.Sub κ} (hA : A'.1 = A.1.map g) (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  let G := Γ ⊓ A.exi_108 (complexity_select_option R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ (x ∘ .inr = g (x ∘ .inl)) ∧ x ∘ .inl ∈ A.1 := fun x => and_congr (hΓ x) mem_selection_preimage_iff
  have left : G.map (complexity_select_option R Sum.inl) = A := Sub.ext fun y => mem_map_reindex_iff.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y (g y), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (complexity_select_option R Sum.inr) = A' := Sub.ext fun y => by
    rw [mem_map_reindex_iff, hA]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, ((hG x).1 hx).1.symm.trans e⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨e.symm, hz⟩, rfl⟩⟩
  rw [← left, ← right, rel_map_eq_rel_preimage, rel_map_eq_rel_preimage]
  refine rel_eq_of_inf_eq M (Sub.ext fun x => and_congr_right fun hx => ?_)
  refine mem_selection_preimage_iff.trans (Iff.trans ?_ mem_selection_preimage_iff.symm)
  rw [hB, ((hG x).1 hx).1, Submodule.mem_comap]

theorem rel_matrix_image_eq_rel_preimage (t : Matrix κ ι M.toint_102.admissible_endomorphisms) (A : M.toint_102.Sub ι) (B : M.toint_102.Sub κ) :
    M.rel (A.matrix_image_submodule t) B = M.rel A (B.transform_submodule_1 t) := by
  obtain ⟨Γ, hΓ, mem⟩ := exists_graph_submodule t
  exact rel_map_comap_graph M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

theorem rel_transform_eq_rel_pullback (f : M.toint_102.admissible_endomorphisms) (A B : M.toint_102.Sub ι) :
    M.rel (A.transform_submodule f) B = M.rel A (B.transform_submodule_2 f) := by
  classical
  obtain ⟨Γ, hΓ, mem⟩ := exists_graph_submodule (Matrix.diagonal fun _ : ι => f)
  have diag : endomorphism_matrix_action (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι :=
    LinearMap.ext fun x => funext fun k => by
      rw [endomorphism_matrix_apply, Finset.sum_eq_single k (fun i _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp)]
      simp
  rw [diag] at mem
  exact rel_map_comap_graph M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

end Ari_102.MatrixSubspaces_1
