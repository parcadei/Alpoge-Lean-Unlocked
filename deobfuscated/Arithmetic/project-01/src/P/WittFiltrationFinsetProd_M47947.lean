module
public import P.LiftOfValuationAndNonresonance_M38405

noncomputable section
namespace w_arith.AbelianHeights_1.Dual

namespace padic_subfield_polynomial_continuity

variable {E F : Type} [Field E] [Field F] [Algebra base_field E] [Algebra base_field F] {g : ℕ}

theorem homogenize_mul_1 (b φ : F) (x : Fin g → F) : gram_form_eq_quadratic_of_sum base_field (b * φ) x = b • gram_form_eq_quadratic_of_sum base_field φ x := by
  simp [gram_form_eq_quadratic_of_sum, mul_smul]

theorem transpose_mul_block_diagonal {ι : Type} (s : Finset ι) (φ : ι → F) (x : Fin g → F) :
    gram_form_eq_quadratic_of_sum base_field (∑ k ∈ s, φ k) x = ∑ k ∈ s, gram_form_eq_quadratic_of_sum base_field (φ k) x := by
  simp [gram_form_eq_quadratic_of_sum, Finset.sum_smul]

theorem map_form_eq_sum (h : gram_sum_zero_base_change) (i : E →ₐ[base_field] F) {n : ℕ} (φ : E) (x : Fin g → E) (a : Fin n → E)
    (f : Fin n → Fin g → E) (e : gram_form_eq_quadratic_of_sum base_field φ x = ∑ j, gram_form_eq_quadratic_of_sum base_field (a j) (f j)) :
    gram_form_eq_quadratic_of_sum base_field (i φ) (i ∘ x) = ∑ j, gram_form_eq_quadratic_of_sum base_field (i (a j)) (i ∘ f j) := by
  have := (h base_field E base_field F (RingHom.id _) (i : E →+* F) g (n + 1) (Fin.cons φ fun j => -a j) (Fin.cons x f)
    (RingHom.ext i.commutes)).1 (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [e, ← Finset.sum_add_distrib]
      simp [gram_form_eq_quadratic_of_sum, neg_smul])
  rw [Fin.sum_univ_succ] at this
  simp only [Fin.cons_zero, Fin.cons_succ] at this
  rw [← sub_eq_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simpa [gram_form_eq_quadratic_of_sum, neg_smul] using this

theorem map (h : gram_sum_zero_base_change) (i : E →ₐ[base_field] F) {φ : E} {x : Fin g → E} {φ' : F} {x' : Fin g → F} {c : base_field}
    (hc : lattice_matrix_condition φ x) (e : gram_form_eq_quadratic_of_sum base_field φ' x' = gram_form_eq_quadratic_of_sum base_field (algebraMap base_field F c * i φ) (i ∘ x)) :
    lattice_matrix_condition φ' x' := by
  classical
  obtain ⟨c₀, 𝒮, hc₀, hO, hS⟩ := hc
  by_cases hc0 : c = 0
  · refine ⟨1, {∅}, one_ne_zero, fun O => ⟨∅, Finset.mem_singleton_self _, by simp⟩,
      fun S _ => ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_⟩⟩
    rw [homogenize_mul_1, e, hc0]
    simp [gram_form_eq_quadratic_of_sum]
  · refine ⟨c₀ * c⁻¹, 𝒮.image (Finset.image i), mul_ne_zero hc₀ (inv_ne_zero hc0), fun O => ?_, ?_⟩
    · obtain ⟨S, h_arg_12149, h_mem_2040⟩ := hO (O.comap (i : E →+* F))
      refine ⟨S.image i, Finset.mem_image_of_mem _ h_arg_12149, fun z hz => ?_⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      exact ValuationSubring.mem_comap.1 (h_mem_2040 w hw)
    · intro S' hS'
      obtain ⟨S, h_arg_12149, rfl⟩ := Finset.mem_image.1 hS'
      obtain ⟨n, a, f, hmem, hf⟩ := hS S h_arg_12149
      refine ⟨n, fun j => i (a j), fun j => i ∘ f j, fun j => ⟨?_, fun k => ?_⟩, ?_⟩
      · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 (hmem j).1))
      · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 ((hmem j).2 k)))
      · have key := map_form_eq_sum h i _ x a f hf
        have : gram_form_eq_quadratic_of_sum base_field (algebraMap base_field F (c₀ * c⁻¹) * φ') x' = gram_form_eq_quadratic_of_sum base_field (i (algebraMap base_field E c₀ * φ)) (i ∘ x) := by
          rw [homogenize_mul_1, e, ← homogenize_mul_1]
          congr 1
          simp only [map_mul, AlgHom.commutes]
          rw [← mul_assoc, mul_assoc (algebraMap base_field F c₀), ← map_mul, inv_mul_cancel₀ hc0, map_one, mul_one]
        rw [this, key]
        rfl

theorem product_field_evaluation (hB : intermediate_valuation_restriction) (hP : product_evaluation_congr) {J : Type} [Fintype J] [DecidableEq J] {E : J → Type}
    [∀ j, Field (E j)] [∀ j, Algebra base_field (E j)] (i : ∀ j, E j →ₐ[base_field] F) {G : ℕ}
    (e : Fin G ≃ J × Fin g) (x : ∀ j, Fin g → E j) (hx : ∀ j, Dua_100 base_field (x j)) (b : ∀ j, E j) (n : J → ℕ)
    (a : ∀ j, Fin (n j) → E j) (f : ∀ j, Fin (n j) → Fin g → E j)
    (hb : ∀ j, gram_form_eq_quadratic_of_sum base_field (b j) (x j) = ∑ k, gram_form_eq_quadratic_of_sum base_field (a j k) (f j k)) :
    gram_form_eq_quadratic_of_sum base_field (∏ j, i j (b j)) (fun m => i _ (x (e m).1 (e m).2)) =
      ∑ κ : (∀ j, Fin (n j)), gram_form_eq_quadratic_of_sum base_field (∏ j, i j (a j (κ j))) fun m => i _ (f (e m).1 (κ (e m).1) (e m).2) := by
  classical
  have key : ∀ j k, ∃ β : E j, gram_form_eq_quadratic_of_sum base_field β (x j) = gram_form_eq_quadratic_of_sum base_field (a j k) (f j k) := by
    intro j k
    obtain ⟨-, -, D, hD⟩ := (hB base_field (E j) g (x j)).2.2 (hx j)
    exact ⟨_, ((hB base_field (E j) g (x j)).1 (a j k) (f j k) (Matrix.of fun r l => D l (f j k r)) fun r => hD _).symm⟩
  choose β hβ using key
  have hsum : ∀ j, b j = ∑ k, β j k := by
    intro j
    refine (((hB base_field (E j) g (x j)).2.2 (hx j)).1 (gram_form_eq_quadratic_of_sum base_field (b j) (x j))).unique rfl ?_
    rw [hb j, transpose_mul_block_diagonal]
    exact Finset.sum_congr rfl fun k _ => (hβ j k).symm
  calc gram_form_eq_quadratic_of_sum base_field (∏ j, i j (b j)) (fun m => i _ (x (e m).1 (e m).2))
      = gram_form_eq_quadratic_of_sum base_field (∏ j, ∑ k, i j (β j k)) (fun m => i _ (x (e m).1 (e m).2)) := by
        simp_rw [hsum, map_sum]
    _ = gram_form_eq_quadratic_of_sum base_field (∑ κ : (∀ j, Fin (n j)), ∏ j, i j (β j (κ j))) (fun m => i _ (x (e m).1 (e m).2)) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = ∑ κ : (∀ j, Fin (n j)), gram_form_eq_quadratic_of_sum base_field (∏ j, i j (β j (κ j))) (fun m => i _ (x (e m).1 (e m).2)) :=
        transpose_mul_block_diagonal _ _ _
    _ = _ := Finset.sum_congr rfl fun κ _ =>
        hP J E F i g G e (fun j => β j (κ j)) (fun j => a j (κ j)) x (fun j => f j (κ j)) hx fun j => hβ j (κ j)

theorem witt_filtration_finset_prod (hB : intermediate_valuation_restriction) (hP : product_evaluation_congr) :
    field_tuple_criterion fun _ _ _ _ _ _ _ _ _ _ φ x ψ y => (∀ j, lattice_matrix_condition (φ j) (x j)) → lattice_matrix_condition ψ y := by
  classical
  intro J _ E _ _ F _ _ i g G e φ x _ _ hx _ hc
  choose c 𝒮 hc0 hO hS using hc
  choose n a f hmem hf using hS
  let A : ∀ s : (∀ j, {S // S ∈ 𝒮 j}), (∀ j, Fin (n j (s j).1 (s j).2)) → F :=
    fun s κ => ∏ j, i j (a j (s j).1 (s j).2 (κ j))
  let B : ∀ s : (∀ j, {S // S ∈ 𝒮 j}), (∀ j, Fin (n j (s j).1 (s j).2)) → Fin G → F :=
    fun s κ m => i (e m).1 (f (e m).1 (s (e m).1).1 (s (e m).1).2 (κ (e m).1) (e m).2)
  let T : (∀ j, {S // S ∈ 𝒮 j}) → Finset F :=
    fun s => Finset.univ.image (A s) ∪ Finset.univ.biUnion fun κ => Finset.univ.image (B s κ)
  have hA : ∀ s κ, A s κ ∈ T s := fun s κ =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ κ))
  have hB' : ∀ s κ m, B s κ m ∈ T s := fun s κ m =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨κ, Finset.mem_univ κ, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩)
  refine ⟨∏ j, c j, Finset.univ.image T, Finset.prod_ne_zero_iff.2 fun j _ => hc0 j, fun O => ?_, ?_⟩
  · have h_loc_12522 := fun j => hO j (O.comap (i j : E j →+* F))
    choose S h_arg_12149 h_mem_2040 using h_loc_12522
    refine ⟨T fun j => ⟨S j, h_arg_12149 j⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z hz => ?_⟩
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 hz
      exact prod_mem fun j _ => ValuationSubring.mem_comap.1 (h_mem_2040 j _ (Finset.mem_coe.1 (hmem j _ _ (κ j)).1))
    · obtain ⟨κ, -, hz⟩ := Finset.mem_biUnion.1 hz
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hz
      exact ValuationSubring.mem_comap.1 (h_mem_2040 _ _ (Finset.mem_coe.1 ((hmem _ _ _ _).2 _)))
  · intro S' hS'
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hS'
    let eq := Fintype.equivFin (∀ j, Fin (n j (s j).1 (s j).2))
    refine ⟨Fintype.card (∀ j, Fin (n j (s j).1 (s j).2)), fun t => A s (eq.symm t), fun t => B s (eq.symm t),
      fun t => ⟨Finset.mem_coe.2 (hA _ _), fun m => Finset.mem_coe.2 (hB' _ _ _)⟩, ?_⟩
    have h1 : algebraMap base_field F (∏ j, c j) * ∏ j, i j (φ j) = ∏ j, i j (algebraMap base_field (E j) (c j) * φ j) := by
      simp only [map_prod, map_mul, AlgHom.commutes, Finset.prod_mul_distrib]
    rw [h1, product_field_evaluation hB hP i e x hx _ (fun j => n j (s j).1 (s j).2) (fun j => a j (s j).1 (s j).2)
      (fun j => f j (s j).1 (s j).2) fun j => hf j _ _]
    exact (eq.symm.sum_comp fun κ => gram_form_eq_quadratic_of_sum base_field (A s κ) (B s κ)).symm

end padic_subfield_polynomial_continuity

public theorem valued_matrix_criterion_2 : polynomial_continuity_of_product_eval_congr := fun hB hM hP =>
  ⟨fun _ _ _ _ _ _ i _ _ _ _ _ _ hc e => padic_subfield_polynomial_continuity.map hM i hc e, padic_subfield_polynomial_continuity.witt_filtration_finset_prod hB hP⟩

end w_arith.AbelianHeights_1.Dual
