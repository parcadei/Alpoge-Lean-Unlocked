import P.AffineRelationSystem_M16502
import P.IsIntegralOfPrimeLocalTests_M21220

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.DirectSumDecomposition
open Matrix MvPolynomial finite_scale_index PolynomialMethods.B.PolynomialIntegrals_2
variable {A κ : Type} [Fintype κ] (Y : Set A) (θ : A → κ → ℂ)
variable {Y θ} {b d : ℕ} {u : A → ℂ}
def MonicPlaneModel (S : Matrix (Fin d) κ ℂ) (Y : Set A) (θ : A → κ → ℂ) (b : ℕ) (u : A → ℂ) (Q : Polynomial (MvPolynomial (Fin d) ℂ)) : Prop :=
  Q.Monic ∧ (∀ j, (Q.coeff j).IsHomogeneous ((Q.natDegree - j) * b)) ∧ ∀ x ∈ Y, Q.eval₂ (eval (S *ᵥ θ x)) (u x) = 0
variable {S : Matrix (Fin d) κ ℂ} {Q : Polynomial (MvPolynomial (Fin d) ℂ)}
theorem MonicPlaneModel.scaled_from_cols_weight_le (h : MonicPlaneModel S Y θ b u Q) {x} (m : x ∈ Y) (s : ℂ) : Q.eval₂ (eval (S *ᵥ (s • θ x))) (s ^ b * u x) = 0 := by
  rw [← mul_zero (s ^ (Q.natDegree * b)), ← h.2.2 x m, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, mulVec_smul]
  refine Finset.sum_congr rfl fun j l => ?_
  rw [exists_polynomial_of_unit_derivative (h.2.1 j), ← Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 l)), Nat.add_sub_cancel]
  ring
def homogeneous_gluing_base_change (S : Matrix (Fin d) κ ℂ) : MvPolynomial (Fin d) ℂ →+* MvPolynomial κ ℂ :=
  (aeval fun i => ∑ c, C (S i c) * X c : MvPolynomial (Fin d) ℂ →ₐ[ℂ] _).toRingHom
theorem eval_linear_combination (z : κ → ℂ) : (eval z).comp (homogeneous_gluing_base_change S) = eval (S *ᵥ z) :=
  (prime_power_condition_of_eigenvalue_bound _ z).trans (congrArg eval (funext fun i => by simp [mulVec, dotProduct]))
theorem eval_homogeneous_base_change (z : κ ⊕ Unit → ℂ) (R : MvPolynomial (κ ⊕ Unit) ℂ) :
    eval z (Q.eval₂ ((rename Sum.inl).toRingHom.comp (homogeneous_gluing_base_change S)) R) = Q.eval₂ (eval (S *ᵥ (z ∘ Sum.inl))) (eval z R) := by
  rw [Polynomial.hom_eval₂, ← eval_linear_combination, ← RingHom.comp_assoc]
  exact congrArg (fun f => Q.eval₂ (RingHom.comp f _) _) (RingHom.ext fun p => eval_rename _ _ _)
theorem exists_monic_annihilator {B : Type} [CommRing B] [IsDomain B] (φ : MvPolynomial (Fin d) ℂ →+* B) (inj : Function.Injective φ) (hi : φ.IsIntegral)
    (u : B) : ∃ m : Polynomial (MvPolynomial (Fin d) ℂ), m.Monic ∧ m.eval₂ φ u = 0 ∧ (∀ p : Polynomial _, p.eval₂ φ u = 0 → m ∣ p) ∧
      ∀ w t, m.eval₂ (eval w) t = 0 → ∃ ψ : B →+* ℂ, (∀ p, ψ (φ p) = eval w p) ∧ ψ u = t := by
  let _ := φ.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin d) ℂ) B := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have valuation_int_eq_one_of_not_dvd_1 : IsIntegral (MvPolynomial (Fin d) ℂ) u := hi u
  have exists_monic_division_degree_bound : ∀ p : Polynomial (MvPolynomial (Fin d) ℂ), p.eval₂ φ u = 0 → minpoly _ u ∣ p := fun p z =>
    minpoly.isIntegrallyClosed_dvd valuation_int_eq_one_of_not_dvd_1 z
  refine ⟨_, minpoly.monic valuation_int_eq_one_of_not_dvd_1, minpoly.aeval _ u, exists_monic_division_degree_bound, fun w t r => ?_⟩
  have c : (Polynomial.eval₂RingHom φ u).comp Polynomial.C = φ := RingHom.ext fun p => by simp
  obtain ⟨ψ, e⟩ := exists_ring_hom_extension_of_integral (Polynomial.eval₂RingHom φ u) (RingHom.IsIntegral.tower_top Polynomial.C _ (c.symm ▸ hi))
    (Polynomial.eval₂RingHom (eval w) t) (fun a => ⟨Polynomial.C (C a), by simp⟩) fun p m => by
      obtain ⟨q, rfl⟩ := exists_monic_division_degree_bound p m
      rw [RingHom.mem_ker, map_mul, Polynomial.coe_eval₂RingHom, r, zero_mul]
  exact ⟨ψ, fun p => by simpa using RingHom.congr_fun e (.C p), by simpa using RingHom.congr_fun e .X⟩
theorem exists_local_analytic_factorization (ind : ∀ k (P : MvPolynomial (Fin d) ℂ), P.IsHomogeneous k → (∀ x ∈ Y, eval (S *ᵥ θ x) P = 0) → P = 0)
    (pr : (vanishingIdeal ℂ (phase_coefficient_condition Y θ b u)).IsPrime) (q : MonicPlaneModel S Y θ b u Q) (hc : ∀ c, ∃ R, MonicPlaneModel S Y θ 1 (θ · c) R) :
    ∃ Q', MonicPlaneModel S Y θ b u Q' ∧ Q'.natDegree ≤ Q.natDegree ∧ ∀ w t, Q'.eval₂ (eval w) t = 0 →
      ∃ z ∈ zeroLocus ℂ (vanishingIdeal ℂ (phase_coefficient_condition Y θ b u)), S *ᵥ (z ∘ Sum.inl) = w ∧ z (Sum.inr ()) = t := by
  let π := Ideal.Quotient.mk (vanishingIdeal ℂ (phase_coefficient_condition Y θ b u))
  let φ := π.comp ((rename Sum.inl).toRingHom.comp (homogeneous_gluing_base_change S))
  have ev : ∀ (R : Polynomial (MvPolynomial (Fin d) ℂ)) p, R.eval₂ φ (π p) = 0 ↔ ∀ x ∈ Y, ∀ s : ℂ, s ≠ 0 →
      R.eval₂ (eval (S *ᵥ (s • θ x))) (eval (Sum.elim (s • θ x) fun _ => s ^ b * u x) p) = 0 := fun R p => by
    rw [← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun a x m s n => (eval_homogeneous_base_change (Sum.elim (s • θ x) _) p).symm.trans (a _ (coefficient_condition_iff_scaled.2 ⟨s, n, x, m, rfl⟩)), fun a z m => by
      obtain ⟨s, n, x, m', rfl⟩ := coefficient_condition_iff_scaled.1 m
      exact (eval_homogeneous_base_change _ p).trans (a x m' s n)⟩
  have iX : ∀ j, φ.IsIntegralElem (π (X j)) := Sum.rec
    (fun c => (hc c).imp fun R r => ⟨r.1, (ev R _).2 fun x m s _ => by simpa using r.scaled_from_cols_weight_le m s⟩)
    fun _ => ⟨Q, q.1, (ev Q _).2 fun x m s _ => by simpa using q.scaled_from_cols_weight_le m s⟩
  obtain ⟨m, local_congruence_of_intertwining, m0, exists_monic_division_degree_bound, affine_lie_morphism_of_torsion_fixed⟩ := exists_monic_annihilator φ ((injective_iff_map_eq_zero φ).2 fun p z => is_adjoint_weight_basis.PolynomialRelations_8.eq_zero_of_vanish_on_rays (Y := Y) (z := fun x => S *ᵥ θ x) ind
    fun x m s n => by simpa [mulVec_smul] using (ev (.C p) 0).1 ((Polynomial.eval₂_C _ _).trans z) x m s n) (fun p => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
      change φ.IsIntegralElem (π p)
      induction p using MvPolynomial.induction_on with
      | C a => exact (show φ (C a) = π (C a) by simp [φ, homogeneous_gluing_base_change]) ▸ φ.isIntegralElem_map
      | add p q a b => rw [map_add]; exact a.add φ b
      | mul_X p j a => rw [map_mul]; exact a.mul φ (iX j)) (π (X (.inr ())))
  obtain ⟨Q', p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := exists_weighted_homogeneous_monic_relation (Y := Y) (z := fun x => S *ᵥ θ x) (f := u) (k := b) local_congruence_of_intertwining fun x m s n => by
    simpa [mulVec_smul] using (ev _ _).1 m0 x m s n
  have automorphic_relation_bound := fun R (r : MonicPlaneModel S Y θ b u R) => exists_monic_division_degree_bound R ((ev R _).2 fun x m s _ => by simpa using r.scaled_from_cols_weight_le m s)
  obtain rfl := Polynomial.eq_of_monic_of_dvd_of_natDegree_le local_congruence_of_intertwining p1 (automorphic_relation_bound _ ⟨p1, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩) p2
  refine ⟨Q', ⟨p1, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩, Polynomial.natDegree_le_of_dvd (automorphic_relation_bound Q q) q.1.ne_zero, fun w t r => ?_⟩
  obtain ⟨ψ, e1, e⟩ := affine_lie_morphism_of_torsion_fixed w t r
  have e2 : ψ.comp π = eval fun j => ψ (π (X j)) := ringHom_ext (fun a => by simpa [φ, homogeneous_gluing_base_change] using e1 (C a)) fun _ => by simp
  refine ⟨fun j => ψ (π (X j)), fun p m => (RingHom.congr_fun e2 p).symm.trans ((congrArg ψ (Ideal.Quotient.eq_zero_iff_mem.2 m)).trans
    (map_zero _)), funext fun i => ?_, e⟩
  have := (RingHom.congr_fun e2 _).symm.trans (e1 (X i))
  simpa [homogeneous_gluing_base_change, mulVec, dotProduct] using this

end ArithmeticAlgebra.DirectSumDecomposition
