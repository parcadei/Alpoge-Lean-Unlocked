import P.ExistsRightInverseMinorBound_M05224

noncomputable section

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2 IntermediateField Module Set
open scoped NNReal

variable {F M E : Type} [Field F] [Field M] [Field E] [Algebra F M] [Algebra F E]

theorem is_algebraic_of_adjoin_algebraic {F' : Type} [Field F'] [Algebra F' E] (h : ∀ c, IsAlgebraic F' (algebraMap F E c))
    {S : Set E} (hS : ∀ z ∈ S, IsAlgebraic F' z) {z : E} (hz : IsAlgebraic (adjoin F S) z) : IsAlgebraic F' z :=
  algebraic_over_adjoin_1 (fun c => is_algebraic_of_mem_adjoin h hS c.2) hz

theorem algebra_map_mem_adjoin (f : M →ₐ[F] E) {S : Set M} {z : M} (hz : z ∈ adjoin F S) : f z ∈ adjoin F (f '' S) := by
  rw [← adjoin_map]
  exact ⟨z, hz, rfl⟩

theorem equivariant_orbit_linear_map (f : M →ₐ[F] E) {S : Set M} {z : M} (hz : IsAlgebraic (adjoin F S) z) :
    IsAlgebraic (adjoin F (f '' S)) (f z) :=
  hz.ringHom_of_comp_eq (((f : M →+* E).comp (algebraMap (adjoin F S) M)).codRestrict (adjoin F (f '' S))
    fun c => algebra_map_mem_adjoin f c.2) (f : M →+* E) (RingHom.injective _) rfl

theorem is_algebraic_of_subalgebra_inclusion {S T : Set E} (h : S ⊆ T) {z : E} (hz : IsAlgebraic (adjoin F S) z) : IsAlgebraic (adjoin F T) z :=
  algebraic_over_adjoin_1 (fun c => is_algebraic_of_mem_intermediate_field (adjoin.mono F S T h c.2)) hz

theorem range_option_elim {σ : Type} (u : E) (z : σ → E) : range (fun o : Option σ => o.elim u z) = range z ∪ {u} := by
  ext w
  simp [Option.exists, eq_comm]

theorem algebraic_independent_option {σ : Type} {z : σ → E} (hz : AlgebraicIndependent F z) {u : E}
    (hu : ¬IsAlgebraic (adjoin F (range z)) u) : AlgebraicIndependent F fun o : Option σ => o.elim u z :=
  (hz.option_iff_transcendental u).2 (IntermediateField.transcendental_adjoin_iff.1 hu)

theorem coeff_eq_zero_of_monomial_sum {σ τ : Type} {x : σ → E} {y : τ → E} (hx : AlgebraicIndependent F x)
    (hy : AlgebraicIndependent (adjoin F (range x)) y) : AlgebraicIndependent F (Sum.elim x y) := by
  convert (hx.sumElim (algebraicIndependent_adjoin_iff.1 hy)).comp Sum.swap Sum.swap_leftInverse.injective using 1
  funext p
  cases p <;> rfl

theorem Equ_100.hypersurface_bound_of_jacobian {σ : Type} {x : σ → M} (h : Equ_100 F x) (z : M) : IsAlgebraic (adjoin F (range x)) z :=
  have := h.fin
  Algebra.IsAlgebraic.isAlgebraic z

theorem finite_dimensional_of_finite_adjoin {S : Set E} (hS : S.Finite) (top : adjoin F S = ⊤) (h : ∀ z ∈ S, IsAlgebraic F z) :
    FiniteDimensional F E := by
  have := hS.to_subtype
  have := finiteDimensional_adjoin fun z hz => (h z hz).isIntegral
  rw [top] at this
  exact topEquiv.toLinearEquiv.finiteDimensional

theorem Equ_100.exists_finite_bihomogeneous_relations {σ : Type} {x : σ → M} (h : Equ_100 F x) : ∃ T : Finset M, adjoin F (range x ∪ T) = ⊤ := by
  have := h.fin
  obtain ⟨T, hT⟩ := IntermediateField.fg_of_noetherian (⊤ : IntermediateField (adjoin F (range x)) M)
  exact ⟨T, eq_top_iff.2 fun z _ => (mem_adjoin_adjoin_iff _ _ z).1 (hT ▸ mem_top)⟩

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition
