import P.ModelLiftingPrinciples_M72197

noncomputable section

open Filter Equiv

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
open _root_.w_arith.PolynomialLinearAlgebra_1.Order

section h_arg_4702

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

private def valuation_list_action (d j : ℕ) : Order.DirectionalValuationData d →* Perm (degree_index_1 d j) :=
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

private lemma eq_one_of_all_projections_eq_one (exists_bounded_lattice_generators_1 : BoundedIntegralPolynomialData) {x : Order.DirectionalValuationData d}
    (hx : ∀ j, valuation_list_action d j x = 1) : x = 1 := by
  obtain ⟨w, ⟨hw, rfl⟩, -⟩ := exists_bounded_lattice_generators_1 d x
  have h := short_reduced_word_action w hw le_rfl
  rw [hx, Perm.one_apply] at h
  rw [← h]
  rfl

end h_arg_4702

section Cocycle

variable {d : ℕ} {V : Type} [DecidableEq V]

private def edge_permutation_families (ε : Fin d → Sym2 V) (L : Type) : Set (V → Order.DirectionalValuationData d → Perm L) :=
  {c | (∀ v g h, c v (g * h) = c v g * c (paired_branch_step ε v g) h) ∧ ∀ v g h, exists_real_invertible_intertwiner ε v g = exists_real_invertible_intertwiner ε v h → c v g = c v h}

private lemma cocycle_precomp [Fintype V] (carry : polynomial_atlas_index_condition) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {ψ : MulAut (Order.DirectionalValuationData (d + 2))} (hψ : PrescribedLocalFactors ψ ε ε) {c : V → Order.DirectionalValuationData (d + 2) → Perm L} (hc : c ∈ edge_permutation_families ε L) :
    (fun v g => c v (ψ g)) ∈ edge_permutation_families ε L := by
  refine ⟨fun v g h => ?_, fun v g h hgh => hc.2 v _ _ ?_⟩
  · dsimp only
    rw [map_mul, hc.1, (hψ.2 v g).1]
  · exact ((((carry d V ε).2.1 ψ ε hψ).2.2 v g).1 h).2 hgh

private lemma cocycle_one [Fintype V] (compatibility_condition_15 : finite_norm_bound_2) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {c : V → Order.DirectionalValuationData (d + 2) → Perm L} (hc : c ∈ edge_permutation_families ε L) (v : V) : c v 1 = 1 := by
  have h := hc.1 v 1 1
  rw [mul_one, (compatibility_condition_15 d V ε v).2.1] at h
  exact mul_eq_left.1 h.symm

private lemma cocycle_ext_on_generators [Fintype V] (compatibility_condition_15 : finite_norm_bound_2) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {c c' : V → Order.DirectionalValuationData (d + 2) → Perm L} (hc : c ∈ edge_permutation_families ε L) (hc' : c' ∈ edge_permutation_families ε L)
    (h : ∀ v i, c v (gen i) = c' v (gen i)) : ∀ (l : List (Fin (d + 2))) v, c v (exists_eventual_affine_exponent l) = c' v (exists_eventual_affine_exponent l)
  | [], v => by
    rw [show exists_eventual_affine_exponent ([] : List (Fin (d + 2))) = 1 by simp [exists_eventual_affine_exponent], cocycle_one compatibility_condition_15 hc, cocycle_one compatibility_condition_15 hc']
  | i :: l, v => by rw [iterated_derivation_fin_cons, hc.1, hc'.1, h, cocycle_ext_on_generators compatibility_condition_15 hc hc' h l]

private lemma finite_edge_labelings [Fintype V] (exists_bounded_lattice_generators_1 : BoundedIntegralPolynomialData) (compatibility_condition_15 : finite_norm_bound_2) {d : ℕ}
    (ε : Fin (d + 2) → Sym2 V) (L : Type) [Finite L] : Finite (edge_permutation_families ε L) := by
  refine Finite.of_injective (fun c : edge_permutation_families ε L => fun v i => c.1 v (gen i)) fun c c' h_loc_15872 => ?_
  refine Subtype.ext (funext fun v => funext fun g => ?_)
  obtain ⟨l, ⟨-, rfl⟩, -⟩ := exists_bounded_lattice_generators_1 (d + 2) g
  exact cocycle_ext_on_generators compatibility_condition_15 c.2 c'.2 (fun v i => congrFun (congrFun h_loc_15872 v) i) l v

private def local_factor_action [Fintype V] (carry : polynomial_atlas_index_condition) {d : ℕ} (ε : Fin (d + 2) → Sym2 V)
    (H : Subgroup (MulAut (Order.DirectionalValuationData (d + 2)))) (hH : ∀ φ ∈ H, PrescribedLocalFactors φ ε ε) (L : Type) :
    H →* Perm (edge_permutation_families ε L) where
  toFun φ :=
    { toFun := fun c => ⟨fun v g => c.1 v (φ.1⁻¹ g), cocycle_precomp carry (hH _ (H.inv_mem φ.2)) c.2⟩
      invFun := fun c => ⟨fun v g => c.1 v (φ.1 g), cocycle_precomp carry (hH _ φ.2) c.2⟩
      left_inv := fun c => Subtype.ext (funext fun v => funext fun g => by simp)
      right_inv := fun c => Subtype.ext (funext fun v => funext fun g => by simp) }
  map_one' := Equiv.ext fun c => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun c => Subtype.ext rfl

end Cocycle

theorem finite_norm_criterion : effective_bound_condition_7 := by
  intro exists_bounded_lattice_generators_1 compatibility_condition_15 carry d V _ _ ε H hH
  let K : ℕ → Subgroup H := fun j => (local_factor_action carry ε H hH (degree_index_1 (d + 2) j)).ker
  have hK : ∀ j, (K j).Normal ∧ (K j).FiniteIndex := fun j => by
    have := finite_bounded_words (d + 2) j
    have := finite_edge_labelings exists_bounded_lattice_generators_1 compatibility_condition_15 ε (degree_index_1 (d + 2) j)
    exact ⟨(local_factor_action carry ε H hH (degree_index_1 (d + 2) j)).normal_ker,
      inferInstanceAs (local_factor_action carry ε H hH (degree_index_1 (d + 2) j)).ker.FiniteIndex⟩
  refine ⟨fun j => ⨅ k : Fin (j + 1), K k, fun j j' hjj' => ?_, fun j => ?_, fun φ => ?_⟩
  · exact le_iInf fun k => iInf_le (fun k : Fin (j' + 1) => K k) ⟨k, by omega⟩
  · exact ⟨Subgroup.normal_iInf_normal fun k => (hK k).1, Subgroup.finiteIndex_iInf fun k => (hK k).2⟩
  constructor
  · intro hfix j
    refine Subgroup.mem_iInf.2 fun k => MonoidHom.mem_ker.2 (Equiv.ext fun c => Subtype.ext ?_)
    funext v g
    refine c.2.2 v _ _ ?_
    simpa [MulAut.apply_inv_self] using (hfix v (φ.1⁻¹ g)).symm
  · intro hmem v g
    have h_loc_20504 : ∀ j, (fun v g => valuation_list_action (d + 2) j (exists_real_invertible_intertwiner ε v g)) ∈ edge_permutation_families ε (degree_index_1 (d + 2) j) :=
      fun j => ⟨fun v g h => by dsimp only; rw [(((compatibility_condition_15 d V ε v).2.2.2.2 g).1 h).2, map_mul],
        fun v g h hgh => by dsimp only; rw [hgh]⟩
    have key : ∀ j, valuation_list_action (d + 2) j (exists_real_invertible_intertwiner ε v g) = valuation_list_action (d + 2) j (exists_real_invertible_intertwiner ε v (φ.1 g)) := by
      intro j
      have hj : φ ∈ K j := Subgroup.mem_iInf.1 (hmem j) ⟨j, Nat.lt_succ_self j⟩
      have := congrArg (fun c : edge_permutation_families ε (degree_index_1 (d + 2) j) => c.1 v (φ.1 g))
        (DFunLike.congr_fun (MonoidHom.mem_ker.1 hj) ⟨_, h_loc_20504 j⟩)
      simpa [local_factor_action, MulAut.inv_apply_self] using this
    have h1 := eq_one_of_all_projections_eq_one exists_bounded_lattice_generators_1 (x := (exists_real_invertible_intertwiner ε v (φ.1 g))⁻¹ * exists_real_invertible_intertwiner ε v g) fun j => by
      rw [map_mul, map_inv, key, inv_mul_cancel]
    exact inv_mul_eq_one.1 h1

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
