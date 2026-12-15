import P.RecursiveBoundWithFourfoldIterate_M63639

namespace w_arith.FixedDegree_1
open w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.RelativeForm_1

namespace exists_normalized_presentation

private noncomputable def standard_pointed_extension (d : ℕ) : PointedFieldExtension (Fin d) 0 :=
  PointedFieldExtension.mk Empty Empty.elim d (Function.Embedding.refl _) (fun _ => 0) Fin.elim0

private theorem mem_map_standard_extension (d : ℕ) (i : Fin d) :
    i ∈ Finset.map (standard_pointed_extension d).e Finset.univ := by
  simp only [standard_pointed_extension, Finset.mem_map]
  exact ⟨i, Finset.mem_univ i, rfl⟩

private theorem separated_basis_of_nonvanishing (d : ℕ) : (standard_pointed_extension d).Pol_100 0 := by
  refine ⟨(Fintype.card_eq_zero : Fintype.card Empty = 0).le, fun _ => ?_, fun i => Fin.elim0 i⟩
  simp [standard_pointed_extension, Bounded_1]

private theorem height_empty (k : Type) [Field k] [NumberField k] (c : Empty → k) :
    height_1 c = 1 := by
  simp [height_1]

private theorem standard_extension_satisfies_relations (k : Type) [Field k] (d : ℕ) (c : (standard_pointed_extension d).γ → k)
    (a : Fin d → k) : coordinate_polynomial_relations (standard_pointed_extension d) c a := by
  refine ⟨fun i hi => absurd (mem_map_standard_extension d i) hi, fun v wed_100 _ => funext fun l => wed_100 l (mem_map_standard_extension d l)⟩

end exists_normalized_presentation

open exists_normalized_presentation in
theorem normalized_presentation_exists : exists_normalized_presentation := fun k _ _ d =>
  ⟨standard_pointed_extension d, Empty.elim, rfl, separated_basis_of_nonvanishing d, height_empty k _, standard_extension_satisfies_relations k d _⟩

end w_arith.FixedDegree_1
