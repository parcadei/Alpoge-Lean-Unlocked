import P.FiniteRelationWitnesses_M99403
import P.ExistsColumnChoiceForDetProduct_M95846

namespace SmoothHypersurfaces_1.EffectiveForm_1
open MvPolynomial

theorem polynomial_bound_of_arithmetic_condition_1 : dedekind_arithmetic_condition_11 → specialized_root_height_bound := by
  intro _ b ι K _ _ _ τ u v ⟨R, ⟨a, ha, e⟩, z, n, _⟩
  obtain ⟨p, q⟩ := polynomial_elimination_condition_11.ev τ u R
  refine polynomial_elimination_condition_11.prime_specialization_of_uniformizer (aeval fun o : Option ι => o.elim Polynomial.X (Polynomial.C ∘ τ) : MvPolynomial (Option ι) ℤ →ₐ[ℤ] Polynomial K).toRingHom C (fun o => o.elim 1 X) τ u
    (map_one _) (aeval_X _ _) (fun i => aeval_X _ _) a ha e (fun r => n (q.symm.trans ?_)) (p.trans z)
  rw [show aeval (fun o : Option ι => o.elim Polynomial.X (Polynomial.C ∘ τ)) R = 0 from r, Polynomial.derivative_zero, Polynomial.eval_zero]

end SmoothHypersurfaces_1.EffectiveForm_1
