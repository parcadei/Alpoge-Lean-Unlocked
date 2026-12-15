module
public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1.NumberFieldExtensions_2
open w_arith.AbelianHeights_1.Neron_1 w_arith.AbelianHeights_1.Dual w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39 NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra base_field ℂ] {K L : Ground_1} {A : AbelianVariety_1 K} {W ι : Type} [AddCommGroup W] [Fintype ι] {G δ n : ℕ}

theorem tangent_minor_relation (𝒞 : SeparatingFormFamily A L W ι G δ n) {b : W} (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent base_field (exists_embedding_transcendental_image 𝒞.p 𝒞.f b)) (i : ι) : bounded_algebraic_relation_1 (exists_embedding_transcendental_image 𝒞.p 𝒞.f b) (tangent_minor_cross_identity 𝒞.p 𝒞.f b i) := by
  obtain ⟨u₀, l, Φ, hE⟩ := 𝒞.equations
  obtain ⟨h_loc_5482, scaled_root_bound⟩ := hE i
  set u := exists_embedding_transcendental_image 𝒞.p 𝒞.f b
  set F : IntermediateField base_field ℂ := adjoin base_field (Set.range u)
  let v : Fin G → F := fun j => ⟨u j, subset_adjoin base_field _ ⟨j, rfl⟩⟩
  have com_102 : ∀ P : MvPolynomial (Fin G) base_field,
      MvPolynomial.aeval u P = algebraMap F ℂ (MvPolynomial.aeval v P) := fun P =>
    MvPolynomial.aeval_algebraMap_apply ℂ v P
  have hl : l i ≠ 0 := by
    intro h
    obtain ⟨c, -, hc⟩ := h_loc_5482.leading
    rw [h, map_zero, zero_mul] at hc
    exact 𝒞.ne (Nat.cast_eq_zero.mp hc.symm)
  have hc : MvPolynomial.aeval u (l i) ≠ 0 := fun h =>
    hl (algebraicIndependent_iff_injective_aeval.mp hu (h.trans (map_zero _).symm))
  have hcomp : (algebraMap F ℂ).comp (MvPolynomial.aeval v).toRingHom = (MvPolynomial.aeval u).toRingHom :=
    RingHom.ext fun P => (com_102 P).symm
  have hz : IsIntegral F (MvPolynomial.aeval u (l i) * tangent_minor_cross_identity 𝒞.p 𝒞.f b i) := by
    refine ⟨(Φ i).map (MvPolynomial.aeval v).toRingHom, h_loc_5482.monic.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact scaled_root_bound b hb
  have hA : MvPolynomial.aeval u (l i) ∈ algebraicClosure F ℂ := by
    rw [com_102]
    exact (algebraicClosure F ℂ).algebraMap_mem _
  have hr : tangent_minor_cross_identity 𝒞.p 𝒞.f b i = MvPolynomial.aeval u (l i) * tangent_minor_cross_identity 𝒞.p 𝒞.f b i / MvPolynomial.aeval u (l i) :=
    (mul_div_cancel_left₀ _ hc).symm
  change IsAlgebraic F _
  rw [← mem_algebraicClosure_iff, hr]
  exact div_mem (mem_algebraicClosure_iff'.mpr hz) hA

theorem bounded_relation_of_coordinate_ratios (𝒞 : SeparatingFormFamily A L W ι G δ n) {b : W} (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent base_field (exists_embedding_transcendental_image 𝒞.p 𝒞.f b)) :
    ∀ y ∈ adjoin base_field (Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2), bounded_algebraic_relation_1 (exists_embedding_transcendental_image 𝒞.p 𝒞.f b) y := by
  set F : IntermediateField base_field ℂ := adjoin base_field (Set.range (exists_embedding_transcendental_image 𝒞.p 𝒞.f b))
  have hle : adjoin base_field (Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2) ≤
      (algebraicClosure F ℂ).restrictScalars base_field := by
    rw [adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    simp only [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
    rw [← div_div_div_cancel_right₀ hb (𝒞.p b a.1) (𝒞.p b a.2)]
    exact div_mem (mem_algebraicClosure_iff.mpr (tangent_minor_relation 𝒞 hb hu a.1))
      (mem_algebraicClosure_iff.mpr (tangent_minor_relation 𝒞 hb hu a.2))
  intro y hy
  have h := hle hy
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at h
  exact h

end w_arith.AbelianHeights_1.RelativeForm_1.NumberFieldExtensions_2
