import P.BoundedMultiIndices_M82585

noncomputable section

namespace w_arith.witt_homogeneous_certificate.PrimitiveElementPresentation

open MvPolynomial Module

namespace homogeneous_span_criterion

def map_coefficients_additive (F : Type) [Field F] (q D : ℕ) : MvPolynomial (Fin q) F →ₗ[F] (bounded_multi_indices q D → F) :=
  LinearMap.pi fun ν => lcoeff F ν.1

theorem degree_eq_of_mem_homogeneous_support {q D : ℕ} {ν : Fin q →₀ ℕ} (h : ν ∈ bounded_multi_indices q D) : ν.degree = D := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp h
  rw [Finset.Nat.mem_antidiagonalTuple] at ht
  rw [Finsupp.degree_eq_sum]
  simpa using ht

theorem span_mapped_coefficients {F : Type} [Field F] {q D : ℕ} {β : Type} (e : β → MvPolynomial (Fin q) F)
    (hlo_136 : ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D → g ∈ Submodule.span F (Set.range e)) :
    Submodule.span F (Set.range (map_coefficients_additive F q D ∘ e)) = ⊤ := by
  rw [Set.range_comp, Submodule.span_image, eq_top_iff, ← (Pi.basisFun F (bounded_multi_indices q D)).span_eq,
    Submodule.span_le]
  rintro _ ⟨ν, rfl⟩
  refine ⟨monomial ν.1 1, hlo_136 _ (isHomogeneous_monomial _ (degree_eq_of_mem_homogeneous_support ν.2)), ?_⟩
  ext ν'
  change (monomial ν.1 (1 : F)).coeff ν'.1 = Pi.basisFun F (bounded_multi_indices q D) ν ν'
  rw [coeff_monomial, Pi.basisFun_apply, Pi.single_apply]
  split_ifs with com_102 hsub hsub
  · rfl
  · exact absurd (Subtype.ext com_102.symm) hsub
  · exact absurd (congrArg Subtype.val hsub).symm com_102
  · rfl

end homogeneous_span_criterion

open homogeneous_span_criterion in
theorem homogeneous_span_condition : homogeneous_span_criterion := by
  intro F _ q D β e _ hlo_136
  obtain ⟨κ, a, -, commuting_matrix_polynomial_relation, hli⟩ := exists_linearIndependent' F (map_coefficients_additive F q D ∘ e)
  have htop : Submodule.span F (Set.range ((map_coefficients_additive F q D ∘ e) ∘ a)) = ⊤ :=
    commuting_matrix_polynomial_relation.trans (span_mapped_coefficients e hlo_136)
  let σ := (Pi.basisFun F (bounded_multi_indices q D)).indexEquiv (Basis.mk hli htop.ge)
  refine ⟨a ∘ σ, ?_⟩
  have hrows : LinearIndependent F (Matrix.of fun μ ν : bounded_multi_indices q D => (e ((a ∘ σ) μ)).coeff ν).row :=
    hli.comp σ σ.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hrows
  exact hrows

end w_arith.witt_homogeneous_certificate.PrimitiveElementPresentation
