import P.ExplicitInequalities_M86570

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.field_bound_of_weighted_order

open Eff_100

theorem exists_complex_hom_of_ker_eq {F : Type} [Field F] [NumberField F] (ψ : F →+* ℂ) (e : Alg_100 →+* ℂ) :
    ∃ φ : F →+* Alg_100, e.comp φ = ψ := by
  let : Algebra Alg_100 ℂ := e.toAlgebra
  have hmem : ∀ x : F, ψ x ∈ e.range := by
    intro x
    have hx : IsIntegral ℚ (ψ x) :=
      (Algebra.IsIntegral.isIntegral (R := ℚ) x).map ψ.toRatAlgHom
    have hx' : IsIntegral Alg_100 (ψ x) := hx.tower_top
    exact minpoly.mem_range_of_degree_eq_one Alg_100 (ψ x)
      (IsAlgClosed.degree_eq_one_of_irreducible Alg_100 (minpoly.irreducible hx'))
  let σ : Alg_100 ≃+* e.range :=
    RingEquiv.ofBijective e.rangeRestrict
      ⟨fun a b h => e.injective (congrArg Subtype.val h), e.rangeRestrict_surjective⟩
  refine ⟨σ.symm.toRingHom.comp (ψ.codRestrict e.range hmem), ?_⟩
  ext x
  exact congrArg Subtype.val (σ.apply_symm_apply ⟨ψ x, hmem x⟩)

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.field_bound_of_weighted_order
