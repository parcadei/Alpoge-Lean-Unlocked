import P.TranslatedFrame_M84806

namespace NumberFieldEmbeddings_1.ComplexTorusAction

open ComplexArithmetic.K is_dependent_over_set Matrix

variable {g k g' k' g'' k'' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {Y : ComplexTorusAction g' k' Γ}
  {W : ComplexTorusAction g'' k'' Γ}

theorem mem_period_lattice_iff {x : V (Fin g)} : x ∈ X.period_subgroup_locus ↔ ∃ a ∈ X.lattice, chain_of_injective_reindexing a = x := Iff.rfl

theorem Hom.real_map_mem_period_subgroup_1 (φ : Hom Y X) {x : V (Fin g')} (h : x ∈ Y.period_subgroup_locus) : φ.real x ∈ X.period_subgroup_locus := by
  obtain ⟨a, ha, rfl⟩ := mem_period_lattice_iff.1 h
  exact ⟨_, φ.lattice a ha, (φ.real_reindex a).symm⟩

def Hom.comp (χ : Hom X W) (φ : Hom Y X) : Hom Y W where
  exists_bounded_rational_representation := χ.exists_bounded_rational_representation ∘ₗ φ.exists_bounded_rational_representation
  real := χ.real ∘ₗ φ.real
  real_reindex a := by simp [φ.real_reindex, χ.real_reindex]
  linear := by
    obtain ⟨M, hM⟩ := χ.linear
    obtain ⟨N, hN⟩ := φ.linear
    exact ⟨M * N, fun a => by rw [LinearMap.comp_apply, hM, hN, mulVec_mulVec]⟩
  lattice a h := χ.lattice _ (φ.lattice a h)
  action σ a a' h := χ.action σ _ _ (φ.action σ a a' h)

theorem Hom.PolarizedTorusEmbedding.comp {χ : Hom X W} {φ : Hom Y X} (h : χ.PolarizedTorusEmbedding) (h' : φ.PolarizedTorusEmbedding) :
    (χ.comp φ).PolarizedTorusEmbedding :=
  ⟨fun a b => (h.isometry _ _).trans (h'.isometry a b), fun a o => h'.reflects a (h.reflects _ o)⟩

variable (X) in
def Hom.analytic_at_matrix_of : Hom X X := ⟨.id, .id, fun _ => rfl, ⟨1, fun _ => (one_mulVec _).symm⟩, fun _ h => h, fun _ _ _ h => h⟩

theorem Hom.polarized_torus_embedding_of_matrix : (Hom.analytic_at_matrix_of X).PolarizedTorusEmbedding := ⟨fun _ _ => rfl, fun _ h => h⟩

end NumberFieldEmbeddings_1.ComplexTorusAction
