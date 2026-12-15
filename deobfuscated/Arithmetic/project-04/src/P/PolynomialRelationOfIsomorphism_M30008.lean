import P.DefinableCoordinateBounds_M63038
import P.AlgebraicIndependentOfAdjoinEqTop_M43426

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.PolynomialSpan_2.S
open MvPolynomial Set

theorem polynomial_relation_of_isomorphism (iso : UniformPoints_1.S.square_corner_polynomial_hypothesis) : UniformPoints_1.S.bounded_irreducible_cover_of_zero_set := by
  intro k _ _ _ ι _ δ T h
  classical
  refine ⟨_, (encard_image_le _ _).trans ?_, local_orbit_comparison T, ?_⟩
  · obtain ⟨Ω, _, _, _, t, ht⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (t : ι → Ω), AlgebraicIndependent k t := ⟨_, _, _, inferInstance, _, algebraic_independent_of_adjoin_eq_top⟩
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
    choose T' a b using fun I : Set ι => exists_polynomial_relations_of_integral T I t h
    refine (encard_le_encard fun p m => ?_).trans ((lie_102 Finset.univ _ _ fun I : Set ι =>
      (encard_image_le (fun x : ι → Ω => RingHom.ker (aeval x : MvPolynomial ι k →ₐ[k] Ω)) _).trans (iso Ω ι (δ + 1) (T' I) (a I))).trans_eq ?_)
    · obtain ⟨I, x, e, q⟩ := minimal_prime_eq_ker_aeval ht m
      refine mem_iUnion₂.2 ⟨I, Finset.mem_univ I, x, ?_, e.symm⟩
      rw [b I]
      exact q
    · rw [Finset.card_univ, Fintype.card_set, ← Nat.cast_mul, ← mul_pow]
      rfl
  · rintro _ ⟨p, m, rfl⟩
    have := m.1.1
    refine ⟨⟨p, Set.ext fun x => ⟨fun a => ⟨trivial, a⟩, fun a => a.2⟩⟩, nonempty_iff_ne_empty.2 fun e => this.one_notMem ((aeval_eq_zero_of_vanishing p 1).1 (by simp [e])), fun A B z => ?_⟩
    exact (this.mem_or_mem ((aeval_eq_zero_of_vanishing p _).1 z)).imp (aeval_eq_zero_of_vanishing p A).2 (aeval_eq_zero_of_vanishing p B).2
end UniformPoints_1.PolynomialSpan_2.S
