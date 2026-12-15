module
public import P.AevalSmulOfIsHomogeneous_M01468

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace local_valuation_condition_6
open MvPolynomial HomogeneousCoefficientSystem
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}

theorem trdeg_adjoin_range_le (E : Type) {L : Type} [Field E] [Field L] [Algebra E L] (y : Fin (r + 1) → L) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range y)) ≤ ((r + 1 : ℕ) : Cardinal) := by
  let F := IntermediateField.adjoin E (Set.range y)
  let y' : Fin (r + 1) → F := fun l => ⟨y l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
  have htop : IntermediateField.adjoin E (Set.range y') = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range y')) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun a => ?_⟩
    exact isAlgebraic_algebraMap (⟨a, htop ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin E (Set.range y'))
  calc Algebra.trdeg E F ≤ Cardinal.mk (Set.range y') := Algebra.IsAlgebraic.trdeg_le_cardinalMk E (Set.range y')
    _ ≤ Cardinal.mk (Fin (r + 1)) := Cardinal.mk_range_le
    _ = ((r + 1 : ℕ) : Cardinal) := Cardinal.mk_fin _

theorem exists_generic_evaluation (G : ω.CompleteProjectiveAdditionLaws) (hρ : Homogeneous_1 ρ) (E : Type) [Field E] [Algebra k E] :
    ∃ (d : ℕ) (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : IsScalarTower k E L)
      (W : G.FieldValuedPoint L) (b : Fin (r + 1)) (y : Fin (r + 1) → L), ω.projective_chart_condition_1 b y ∧ W.BaseChangeCompatibility y ∧
      (d : Cardinal) ≤ Algebra.trdeg E (IntermediateField.adjoin E (Set.range y)) ∧
      ∀ (L' : Type) [Field L'] [Algebra k L'] [Algebra E L'] [IsScalarTower k E L'] (W' : G.FieldValuedPoint L')
        (b' : Fin (r + 1)) (y' : Fin (r + 1) → L'), W'.BaseChangeCompatibility y' → ω.projective_chart_condition_1 b' y' →
        Algebra.trdeg E (IntermediateField.adjoin E (Set.range y')) ≤ d := by
  classical
  let S : ℕ → Prop := fun n => ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L)
    (_ : IsScalarTower k E L) (W : G.FieldValuedPoint L) (b : Fin (r + 1)) (y : Fin (r + 1) → L), ω.projective_chart_condition_1 b y ∧ W.BaseChangeCompatibility y ∧
      (n : Cardinal) ≤ Algebra.trdeg E (IntermediateField.adjoin E (Set.range y))
  have hS0 : S 0 := by
    obtain ⟨b, y, hy, hW⟩ := FieldValuedPoint.exists_compatible_coordinates hρ (0 : G.FieldValuedPoint E)
    exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, 0, b, y, hy, hW, by simp⟩
  have h_le_7875 : ∀ n, S n → n ≤ r + 1 := by
    rintro n ⟨L, _, _, _, _, W, b, y, -, -, hn⟩
    exact_mod_cast hn.trans (trdeg_adjoin_range_le E y)
  have hSd : S (Nat.findGreatest S (r + 1)) := Nat.findGreatest_spec (P := S) (Nat.zero_le _) hS0
  obtain ⟨L, _, _, _, _, W, b, y, hy, hW, hd⟩ := hSd
  refine ⟨Nat.findGreatest S (r + 1), L, inferInstance, inferInstance, inferInstance, inferInstance, W, b, y, hy, hW,
    hd, ?_⟩
  intro L' _ _ _ _ W' b' y' hW' hc'
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 ((trdeg_adjoin_range_le E y').trans_lt Cardinal.natCast_lt_aleph0)
  rw [hm] at hlt
  have hdm : Nat.findGreatest S (r + 1) < m := by exact_mod_cast hlt
  have hS1 : S (Nat.findGreatest S (r + 1) + 1) :=
    ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, W', b', y', hc', hW', by
      rw [hm]; exact_mod_cast hdm⟩
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h_le_7875 _ hS1) hS1

theorem base_change_at_field_point (G : ω.CompleteProjectiveAdditionLaws) (hρ : Homogeneous_1 ρ) {E L : Type} [Field E] [Field L] [Algebra k E]
    [Algebra k L] [Algebra E L] [IsScalarTower k E L] {W : G.FieldValuedPoint L} {x : Fin (r + 1) → L} (hW : W.BaseChangeCompatibility x)
    (c : G.FieldValuedPoint E) {y : Fin (r + 1) → L} {b : Fin (r + 1)}
    (hy : (G.map hρ (IsScalarTower.toAlgHom k E L) c - W).BaseChangeCompatibility y) (hb : y b = 1) (l : Fin (r + 1)) :
    y l ∈ IntermediateField.adjoin E (Set.range x) := by
  let F := IntermediateField.adjoin E (Set.range x)
  let modular_invariant_identity : Fin (r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
  let cF : Fin (r + 1) → F := fun l => algebraMap E F (c.1.rep l)
  have extension_size_le : (G.map hρ (IsScalarTower.toAlgHom k E L) c).BaseChangeCompatibility fun l => (F.val.restrictScalars k) (cF l) :=
    G.base_change_compatibility_map hρ (IsScalarTower.toAlgHom k E L) (FieldValuedPoint.base_change_compatible_rep c)
  have hWx : W.BaseChangeCompatibility fun l => (F.val.restrictScalars k) (modular_invariant_identity l) := hW
  obtain ⟨z, hz, -⟩ := G.base_change_compatibility_1 (F.val.restrictScalars k) Subtype.val_injective
    (F.val.restrictScalars k) cF modular_invariant_identity extension_size_le hWx extension_size_le hWx
  obtain ⟨u, -, hyz⟩ := hz.exists_nonzero_smul_of_common_image hy
  have hb' : u * ((z b : F) : L) = 1 := by
    have := congrFun hyz b
    rw [hb] at this
    simpa using this.symm
  have huF : u ∈ F := by
    rw [eq_inv_of_mul_eq_one_left hb']
    exact inv_mem (z b).2
  rw [congrFun hyz l]
  exact mul_mem huF (z l).2

theorem base_change_of_field_point (G : ω.CompleteProjectiveAdditionLaws) (hρ : Homogeneous_1 ρ) {E L : Type} [Field E] [Field L] [Algebra k E]
    [Algebra k L] [Algebra E L] [IsScalarTower k E L] {W : G.FieldValuedPoint L} {x : Fin (r + 1) → L} (hW : W.BaseChangeCompatibility x)
    (c : G.FieldValuedPoint E) {y : Fin (r + 1) → L} {b : Fin (r + 1)}
    (hy : (G.map hρ (IsScalarTower.toAlgHom k E L) c - W).BaseChangeCompatibility y) (hb : y b = 1) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range y)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) :=
  trdeg_le_of_injective (IntermediateField.inclusion (IntermediateField.adjoin_le_iff.2
    (Set.range_subset_iff.2 fun l => base_change_at_field_point G hρ hW c hy hb l)))
    (IntermediateField.inclusion_injective _)

end local_valuation_condition_6
end Corollaries_1.LogCotangent_1
