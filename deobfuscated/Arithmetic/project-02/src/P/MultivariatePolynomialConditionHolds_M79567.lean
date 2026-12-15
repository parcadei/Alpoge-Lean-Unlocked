import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem multivariate_polynomial_condition_holds_8 : multivariate_polynomial_condition_11 := by
  intro T hb hI h1 h2 h3 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM E μ hE f hf blo_104
  obtain ⟨s, hs, t, ht, hP⟩ := h1 L Ω F t₀ hB hg X b S M hM hE.submodule_valuation_law E hE.mat_110.1
  have subgroup_image_eq_orbit := h2 L Ω F t₀ hB X b S M hM.pre E μ 15 s t hE hP
  have nd : ∀ β ∈ E, β ∈ S.filtration_data_of_injective_cast := fun β h => (Finset.mem_filter.mp (hE.mat_110.1 h)).1
  obtain ⟨u, hu, v, wed_100, e⟩ := h3 L Ω F t₀ hB X b S M hM.pre hE.submodule_valuation_law 15 17 le_rfl s hP.mem.1 t hP.mem.2.1 hP.mem.2.2 μ
    hE.small.2.le (fun γ h => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact subgroup_image_eq_orbit γ 1 (M.ring T.exists_map_of_projective_relations.has_100 γ).one_mem fun h' =>
        (h (h'.elim (nd γ) fun h' => S.adjoint_mem_iff.mp (nd _ h'))).elim) (μ • f) fun γ => by
      rw [smul_mul_assoc]
      refine subgroup_image_eq_orbit γ _ (((hb L Ω F t₀ hB X b S M hM.pre 32).1 f).mp hf γ) fun h => h.elim (blo_104 γ) fun h => ?_
      have := blo_104 _ h
      rwa [(hI L Ω F t₀ hB X b S M hM.pre γ).1, (T.loc.finite_valuation_condition_8 L Ω F t₀ hB X b S M hM.pre γ
        (S.adjoint_mem_iff.mp (nd _ h))).1, Even.neg_pow (by decide)] at this
  rw [sq, mul_smul, e]
  exact weierstrass_operator_add (map_mem_valuation_witness (.mulRight Ω u) (fun a h => mem_valuation_witness (by exact ⟨a, h, u, hu, rfl⟩)) hs)
    (map_mem_valuation_witness (.mulRight Ω v) (fun a h => mem_valuation_witness (by exact ⟨a, h, v, wed_100, rfl⟩)) ht)

end w_arith.ValuedFieldExtensions_5.Loc
