import P.ExistsAlgEquivOfFixedValues_M76435
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace AlgebraicCoordinates_1.MarkedFrame
open MvPolynomial hiding funext
open IntermediateField Matrix ValuedFieldExtensions_6
noncomputable section

variable {k ι Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
theorem DifferentialLieComparison.derivation_on_vacuum_solutions (h : DifferentialLieComparison d F) (D : DualDerivationBasis k) (η : ι → MvPolynomial ι k) (m : Matrix ι ι k) (hm : ∀ i, η i = ∑ l, m i l • X l)
    (e : ∀ i, smooth_transition_chain_rule D (F i) + (wei_130 F *ᵥ η) i = bind₁ F (η i)) : ∀ p, FermionicVacuumRelations F p → ∀ i, D (p i) = (m *ᵥ p) i := by
  obtain ⟨Δ, bounded_relation_complexity_of_projection, dX⟩ : ∃ Δ : DualDerivationBasis (MvPolynomial ι k), (∀ c, Δ (C c) = C (D c)) ∧ ∀ i, Δ (X i) = η i :=
    ⟨smooth_transition_chain_rule D + (mkDerivation k η).restrictScalars ℤ, fun c => (congrArg₂ (· + ·) (coefficient_derivation_apply_const D c) (derivation_C (mkDerivation k η) c)).trans (add_zero _),
      fun i => (congrArg₂ (· + ·) (coefficient_derivation_apply_var D i) (mkDerivation_X k η i)).trans (zero_add _)⟩
  have c1 : ∀ P, Δ (bind₁ F P) = bind₁ F (Δ P) := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp only [bind₁_C_right, bounded_relation_complexity_of_projection]
    | add P Q a b => simp only [map_add, a, b]
    | mul_X P i a =>
      have := value_direct_sum_ge_log_card (E := Δ) bounded_relation_complexity_of_projection X (F i)
      simp only [aeval_X_left_apply, dX] at this
      simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul, bind₁_X_right, a, dX, this.trans (e i)]
  have c2 : ∀ n P, Δ ((bind₁ F ^ n) P) = (bind₁ F ^ n) (Δ P) := fun n P => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', AlgHom.mul_apply, AlgHom.mul_apply, c1, ih]
  rintro p ⟨a, b, lt, f670928⟩ i
  obtain ⟨χ, x1, deformed_anticommutator⟩ := (MarkedFrame.fin (homogeneous_iterate h.hom a) (homogeneous_iterate h.hom b) (Nat.pow_lt_pow_right h.two lt) (h.nz.valuation_le_aeval_pow a)).1 (X i)
  obtain ⟨s, s1, s2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (x1.map constantCoeff).ne_zero (p i)
  let I := Ideal.span (Set.range (valuation_le_aeval_pow F a - valuation_le_aeval_pow F b))
  have := derivation_vanishes_mod_kernel (E := Δ) (I := I) (fun z hz => by
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        rw [Pi.sub_apply, map_sub, valuation_le_aeval_pow, valuation_le_aeval_pow, c2, c2, dX, hm, map_sum, map_sum, ← Finset.sum_sub_distrib]
        exact I.sum_mem fun l _ => by
          rw [map_smul, map_smul, ← smul_sub]; exact I.smul_of_tower_mem _ (Ideal.subset_span ⟨l, rfl⟩)
      | zero => rw [map_zero]; exact I.zero_mem
      | add x y _ _ a b => rw [map_add]; exact I.add_mem a b
      | smul c x hx a => rw [smul_eq_mul, Δ.leibniz]; exact I.add_mem (I.mul_mem_left _ a) (I.mul_mem_right _ hx))
    (eval p) (Ideal.span_le (I := RingHom.ker (eval p)).2 (by
      rintro _ ⟨j, rfl⟩
      exact (map_sub _ _ _).trans (sub_eq_zero.2 ((eval_iterate F _ a p j).trans ((congrFun f670928 j).trans (eval_iterate F _ b p j).symm)))))
    (l := X i - C (p i)) (by simp) (Polynomial.rootMultiplicity (p i) (χ.map constantCoeff)) (s.eval₂ C (X i)) (by
      have := congrArg (Polynomial.eval₂ C (X i : MvPolynomial ι k)) s1
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C] at this
      have hq : (Ideal.Quotient.mk I).comp (C.comp constantCoeff) =
          (Ideal.Quotient.mk I).comp (bind₁ (valuation_le_aeval_pow F a - valuation_le_aeval_pow F b)).toRingHom := ringHom_ext (by simp) fun j => by
        have z : Ideal.Quotient.mk I ((valuation_le_aeval_pow F a - valuation_le_aeval_pow F b) j) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨j, rfl⟩)
        show Ideal.Quotient.mk I (C (constantCoeff (X j : MvPolynomial ι k))) =
          Ideal.Quotient.mk I (bind₁ (valuation_le_aeval_pow F a - valuation_le_aeval_pow F b) (X j))
        rw [bind₁_X_right, z, constantCoeff_X, map_zero, map_zero]
      rw [← this]
      refine (Ideal.Quotient.eq_zero_iff_mem (I := I)).1 ?_
      rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, hq, ← Polynomial.hom_eval₂, deformed_anticommutator, map_zero])
    (fun z => s2 (Polynomial.dvd_iff_isRoot.2 (by
      rwa [Polynomial.hom_eval₂, eval_X, show (eval p).comp C = RingHom.id k from RingHom.ext fun c => eval_C c] at z)))
  rw [map_sub, dX, bounded_relation_complexity_of_projection, map_sub, eval_C, sub_eq_zero, hm] at this
  simpa [mulVec, dotProduct] using this.symm
theorem DifferentialLieComparison.derivation_eq_zero_of_vacuum_relations (h : DifferentialLieComparison d F) (D : DualDerivationBasis k) (e : ∀ i, smooth_transition_chain_rule D (F i) = 0) (p) (hp : FermionicVacuumRelations F p) (i) : D (p i) = 0 := by
  simpa using h.derivation_on_vacuum_solutions D 0 0 (by simp) (by simp [e]) p hp i
theorem DifferentialLieComparison.exists_linear_derivation_matrix (h : DifferentialLieComparison d F) (D : DualDerivationBasis k) (η : ι → MvPolynomial ι k) (h1 : ∀ i, (η i).IsHomogeneous 1)
    (e : ∀ i, smooth_transition_chain_rule D (F i) + (wei_130 F *ᵥ η) i = bind₁ F (η i)) : ∃ m : Matrix ι ι k, ∀ p, FermionicVacuumRelations F p → ∀ i, D (p i) = (m *ᵥ p) i :=
  ⟨_, h.derivation_on_vacuum_solutions D η (of fun i l => (pderiv l (η i)).coeff 0) (fun i =>
    ((h1 i).sum_X_mul_pderiv.trans (one_smul _ _)).symm.trans (Finset.sum_congr rfl fun l _ => by
      rw [smul_eq_C_mul, mul_comm, of_apply, ← totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (h1 i).pderiv.totalDegree_le)])) e⟩

end
end AlgebraicCoordinates_1.MarkedFrame
