import P.ExistsFactorialUnitThresholdOfStd_M57789
import P.AlgebraicRelationOfCofiniteSpecializat_M09956

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.Z.ValuedSubfields_1
open MvPolynomial finite_scale_index.Z PolynomialMethods.AckermannBounds_1
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding Indep)

theorem matrix_condition_of_theta_tower (weighted_projectors_mul_inverse : SiegelGeometry.F.zilber_pink_height_bound_13) : exists_compatible_level_operators := by
  classical
  intro κ _ x f R g al hf
  obtain ⟨i, hi, I, p, m⟩ := ArithmeticCoordinates_1.finite_type_criterion_1 κ x f R g fun n => (refinement_le_initial_bound n).trans (hf n)
  let e := I.equivFin
  obtain ⟨t, ht⟩ := (weighted_projectors_mul_inverse Alg_100 ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u)).2 I.card
  have definable_of_reindexed_polynomials : ∀ j, x j ∈ Alg_100 := fun j => mem_algebraicClosure_iff.2 (al j)
  obtain ⟨S, G, s, H⟩ := gen Alg_100 (ht.comp e e.injective) fun i => ⟨x i, definable_of_reindexed_polynomials i⟩
  have o : ∀ {a b}, (a, b) ∈ S → ∀ P : MvPolynomial (Option I) ℤ, (aeval (fun o : Option I => o.elim a (t ∘ e)) P,
      aeval (fun o : Option I => o.elim b fun i => x i) P) ∈ S := fun u => exists_factorial_unit_threshold_of_std (Option.forall.2 ⟨u, s⟩)
  have v : ∀ (P : MvPolynomial (Option I) ℤ) a, ((optionEquivLeft ℤ I P).map (aeval (R := ℤ) (t ∘ e)).toRingHom).eval a =
      aeval (fun o : Option I => o.elim a (t ∘ e)) P := fun P a => by
    rw [Polynomial.eval_map, (opt _ a P).1]
    exact congrArg (fun w => aeval (fun o : Option I => o.elim a w) P) (funext (aeval_X _))
  choose η r1 r2 using fun j => H ((optionEquivLeft ℤ I (p j)).map (aeval (R := ℤ) (t ∘ e)).toRingHom) _ (definable_of_reindexed_polynomials j) _
    (by rw [v, ← (m.root j).1]; exact o (G.2 _ (definable_of_reindexed_polynomials j)) _)
    (by rw [Polynomial.derivative_map, (opt (RingHom.id _) 0 _).2, v]; exact o (G.2 _ (definable_of_reindexed_polynomials j)) _) (m.root j).2
  simp only [v] at r1
  have q : η ∘ (fun a => (e.symm a).1) = t := funext fun a => by simpa [m.bas, sub_eq_zero] using r1 (e.symm a)
  have w : ∀ (P : MvPolynomial (Option I) ℤ) a, aeval (fun o : Option _ => o.elim a t) (rename (Option.map e) P) =
      aeval (fun o : Option I => o.elim a (t ∘ e)) P := fun P a => by
    rw [aeval_rename]; exact congrArg (aeval · P) (funext (Option.forall.2 ⟨rfl, fun _ => rfl⟩))
  have l : PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images 1 (f^[i] R) ≤ A 1 (f^[i] R) := (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le).trans (refinement_le_initial_bound _)
  refine ⟨i, hi, _, fun a => (e.symm a).1, η, ⟨q ▸ ht.restrictScalars (algebraMap ℚ Alg_100).injective, fun j => q ▸
    ⟨rename (Option.map e) (p j), closed_projective_embedding_mono_1 (zero_free_polydisc_rename_2 (m.sz j) _) l (pow_le_pow_right₀ one_le_two l) (by positivity), (w _ _).trans (r1 j),
      fun z => (m.root j).2 (G.1 _ ?_)⟩⟩, integer_constraint_entry G r2, fun P u z => rename_injective _ e.symm.injective
        ((m.ind _ (zero_free_polydisc_rename_2 u _) ((aeval_rename _ _ _).trans z)).trans (map_zero _).symm)⟩
  rw [show pderiv none (rename (Option.map e) (p j)) = _ from pderiv_rename (Option.map_injective e.injective) none _, w] at z
  exact z ▸ o (r2 j) _

end PolynomialMethods.Z.ValuedSubfields_1
