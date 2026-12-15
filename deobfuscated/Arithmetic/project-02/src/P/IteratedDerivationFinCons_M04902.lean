import P.ModelLiftingPrinciples_M40020

noncomputable section

open Filter Equiv

namespace w_arith.PolynomialLinearAlgebra_1.Order

variable {d : ℕ}

private abbrev degree_index_1 (d j : ℕ) : Type := {l : List (Fin d) // CompatibleValuationFamily l ∧ l.length ≤ j}

private lemma finite_bounded_words (d j : ℕ) : Finite (degree_index_1 d j) :=
  Set.Finite.to_subtype (s := {l : List (Fin d) | CompatibleValuationFamily l ∧ l.length ≤ j})
    ((List.finite_length_le (Fin d) j).subset fun _ hl => hl.2)

private def cancel_or_cons (j : ℕ) (i : Fin d) (l : List (Fin d)) : List (Fin d) :=
  if l.head? = some i then l.tail else if l.length < j then i :: l else l

private lemma cancel_or_cons_spec {j : ℕ} (i : Fin d) {l : List (Fin d)} (h : CompatibleValuationFamily l ∧ l.length ≤ j) :
    CompatibleValuationFamily (cancel_or_cons j i l) ∧ (cancel_or_cons j i l).length ≤ j := by
  unfold cancel_or_cons
  split_ifs with h1 h2
  · exact ⟨h.1.tail, by simp; omega⟩
  · refine ⟨List.isChain_cons.2 ⟨?_, h.1⟩, by simp; omega⟩
    intro y hy h_lt_331
    subst h_lt_331
    exact h1 hy
  · exact h

private lemma cancel_or_cons_involutive {j : ℕ} (i : Fin d) {l : List (Fin d)} (h : CompatibleValuationFamily l ∧ l.length ≤ j) :
    cancel_or_cons j i (cancel_or_cons j i l) = l := by
  rcases l with _ | ⟨a, l⟩
  · by_cases hj : 0 < j <;> simp [cancel_or_cons, hj]
  · by_cases ha : a = i
    · subst ha
      have hl : l.head? ≠ some a := by
        intro hl
        exact (List.isChain_cons.1 h.1).1 a hl rfl
      have hlen := h.2
      simp only [List.length_cons] at hlen
      simp [cancel_or_cons, hl, show l.length < j by omega]
    · by_cases hj : l.length + 1 < j <;> simp [cancel_or_cons, ha, hj]

private def compatible_list_perm (j : ℕ) (i : Fin d) : Perm (degree_index_1 d j) :=
  Function.Involutive.toPerm (fun l => ⟨cancel_or_cons j i l.1, cancel_or_cons_spec i l.2⟩)
    fun l => Subtype.ext (cancel_or_cons_involutive i l.2)

private def valuation_list_action (d j : ℕ) : DirectionalValuationData d →* Perm (degree_index_1 d j) :=
  PresentedGroup.toGroup (f := compatible_list_perm j) (by
    rintro _ ⟨i, rfl⟩
    ext l : 1
    simp [compatible_list_perm]
    exact Subtype.ext (cancel_or_cons_involutive i l.2))

private lemma generator_action_eq_cancel_or_cons (j : ℕ) (i : Fin d) : valuation_list_action d j (gen i) = compatible_list_perm j i :=
  PresentedGroup.toGroup.of _

private lemma iterated_derivation_fin_cons (a : Fin d) (w : List (Fin d)) : exists_eventual_affine_exponent (a :: w) = gen a * exists_eventual_affine_exponent w := by
  simp [exists_eventual_affine_exponent]

private def canonical_index_list (d j : ℕ) : degree_index_1 d j := ⟨[], by simp [CompatibleValuationFamily], by simp⟩

private lemma short_reduced_word_action {j : ℕ} :
    ∀ w : List (Fin d), CompatibleValuationFamily w → w.length ≤ j → (valuation_list_action d j (exists_eventual_affine_exponent w) (canonical_index_list d j)).1 = w
  | [], _, _ => by simp [exists_eventual_affine_exponent, canonical_index_list]
  | a :: w, hw, hj => by
    have hlen : w.length < j := by simp only [List.length_cons] at hj; omega
    have ih := short_reduced_word_action w hw.tail hlen.le
    rw [iterated_derivation_fin_cons, map_mul, Perm.mul_apply, generator_action_eq_cancel_or_cons]
    have hhead : w.head? ≠ some a := fun hl => (List.isChain_cons.1 hw).1 a hl rfl
    simp only [compatible_list_perm, Function.Involutive.coe_toPerm, cancel_or_cons, ih]
    simp [hhead, hlen]

private lemma finite_unramified_algebra_homs (L : Type) [Finite L] : Finite (DirectionalValuationData d →* Perm L) :=
  Finite.of_injective (fun f i => f (gen i)) fun _ _ h => PresentedGroup.ext fun i => congrFun h i

private def automorphism_action_on_representations (L : Type) : MulAut (DirectionalValuationData d) →* Perm (DirectionalValuationData d →* Perm L) where
  toFun φ :=
    { toFun := fun f => f.comp φ.symm.toMonoidHom
      invFun := fun f => f.comp φ.toMonoidHom
      left_inv := fun f => MonoidHom.ext fun g => by simp
      right_inv := fun f => MonoidHom.ext fun g => by simp }
  map_one' := Equiv.ext fun f => MonoidHom.ext fun g => rfl
  map_mul' _ _ := Equiv.ext fun f => MonoidHom.ext fun g => rfl

theorem permutation_action_reduction : structural_hypothesis_11 := by
  intro exists_bounded_lattice_generators_1 d
  refine ⟨fun j => (automorphism_action_on_representations (d := d) (degree_index_1 d j)).ker, fun j => ?_, ?_⟩
  · have := finite_bounded_words d j
    have := finite_unramified_algebra_homs (d := d) (degree_index_1 d j)
    exact ⟨inferInstance, inferInstance⟩
  intro φ hφ
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ g := by
    by_contra! h
    exact hφ (MulEquiv.ext h)
  obtain ⟨w, ⟨hw, h_loc_7995⟩, -⟩ := exists_bounded_lattice_generators_1 d (g⁻¹ * φ g)
  have eva_108 : w ≠ [] := by
    rintro rfl
    rw [exists_eventual_affine_exponent, List.map_nil, List.prod_nil] at h_loc_7995
    exact hg (inv_mul_eq_one.1 h_loc_7995.symm).symm
  refine eventually_atTop.2 ⟨w.length, fun j hj hmem => eva_108 ?_⟩
  have hfix : (valuation_list_action d j).comp φ.symm.toMonoidHom = valuation_list_action d j :=
    congrArg (· (valuation_list_action d j)) (MonoidHom.mem_ker.1 hmem)
  have hφg : valuation_list_action d j (φ g) = valuation_list_action d j g := by
    simpa using (DFunLike.congr_fun hfix (φ g)).symm
  have h := short_reduced_word_action w hw hj
  rw [h_loc_7995, map_mul, hφg, map_inv, inv_mul_cancel, Perm.one_apply] at h
  exact h.symm

end w_arith.PolynomialLinearAlgebra_1.Order
