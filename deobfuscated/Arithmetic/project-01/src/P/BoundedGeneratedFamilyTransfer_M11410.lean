import P.ExistsAlgEquivOfFixedValues_M76435
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace AlgebraicCoordinates_1.MarkedFrame
open MvPolynomial hiding funext
open IntermediateField Matrix ValuedFieldExtensions_6
noncomputable section

variable {k ι : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
  {k₀ : Subfield k}
omit [IsAlgClosed k] [CharZero k] in
theorem FermionicVacuumRelations.conj {G : ι → MvPolynomial ι k} {g : Matrix ι ι k} (hg : g.det ≠ 0) (h : ∀ y, exists_ball_eventually_regular F (g *ᵥ y) = g *ᵥ exists_ball_eventually_regular G y) (c : ι → k) :
    FermionicVacuumRelations F (g *ᵥ c) ↔ FermionicVacuumRelations G c := exists₂_congr fun a b => and_congr_right fun _ => by
  have s : ∀ n, (exists_ball_eventually_regular F)^[n] (g *ᵥ c) = g *ᵥ (exists_ball_eventually_regular G)^[n] c := fun n =>
    ((Function.Semiconj.iterate_right (f := (g *ᵥ ·)) (fun y => (h y).symm) n).eq c).symm
  rw [s, s]
  exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det g).2 hg.isUnit)).eq_iff
theorem DifferentialLieComparison.bounded_generated_family_transfer (h : DifferentialLieComparison d F) (hc : filtered_span_condition k₀) {g : Matrix ι ι k} (hg : g.det ≠ 0) (H : ∀ c, FermionicVacuumRelations F (g *ᵥ c) → ∀ i, c i ∈ k₀) :
    polynomial_system_over_subfield k₀ d F := by
  obtain ⟨G, g1, g2⟩ : ∃ G : ι → MvPolynomial ι k, (∀ i, (G i).IsHomogeneous d) ∧ ∀ y, exists_ball_eventually_regular G y = g⁻¹ *ᵥ exists_ball_eventually_regular F (g *ᵥ y) := by
    refine ⟨fun i => ∑ j, C (g⁻¹ i j) * bind₁ (fun a => ∑ b, C (g a b) * X b) (F j),
      fun i => IsHomogeneous.sum _ _ _ fun j _ => ?_, fun y => funext fun i => ?_⟩
    · have := (h.hom j).aeval (fun a => ∑ b, C (g a b) * X b : ι → MvPolynomial ι k) fun a =>
        IsHomogeneous.sum _ _ 1 fun b _ => isHomogeneous_C_mul_X _ _
      rw [one_mul] at this
      exact this.C_mul _
    · have : ∀ j, eval y (bind₁ (fun a => ∑ b, C (g a b) * X b) (F j)) = eval (g *ᵥ y) (F j) := fun j =>
        (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (fun t => eval t (F j)) (funext fun a => by simp [mulVec, dotProduct]))
      show eval y (∑ j, C (g⁻¹ i j) * bind₁ (fun a => ∑ b, C (g a b) * X b) (F j)) = ∑ j, g⁻¹ i j * eval (g *ᵥ y) (F j)
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, eval_C, this]
  have lift_compatibility_of_intertwining : ∀ y, exists_ball_eventually_regular F (g *ᵥ y) = g *ᵥ exists_ball_eventually_regular G y := fun y => by rw [g2, mulVec_mulVec, mul_nonsing_inv _ hg.isUnit, one_mulVec]
  have level_subgroup_of_matrix_and_polynomial : DifferentialLieComparison d G := ⟨h.two, g1, fun y e => by
    have : exists_ball_eventually_regular F (g *ᵥ y) = 0 := by rw [lift_compatibility_of_intertwining, show exists_ball_eventually_regular G y = 0 from funext e, mulVec_zero]
    exact eq_zero_of_mulVec_eq_zero hg (h.common_zero_eq_zero _ (congrFun this))⟩
  refine ⟨g, G, hg, level_subgroup_of_matrix_and_polynomial, fun i α => hc.pow_mul_mem_of_span_mul_le fun D hD => ?_, lift_compatibility_of_intertwining⟩
  have z : smooth_transition_chain_rule D (G i) = 0 := by_contra fun n => by
    obtain ⟨y, a, b, lt, e, z⟩ := intermediate_field_polynomial_condition_holds_5 k ι d G level_subgroup_of_matrix_and_polynomial _ n
    have p : FermionicVacuumRelations G (exists_ball_eventually_regular G y) := ⟨a, b, lt, by
      rw [← Function.iterate_succ_apply (exists_ball_eventually_regular G) a, ← Function.iterate_succ_apply (exists_ball_eventually_regular G) b, Function.iterate_succ_apply',
        Function.iterate_succ_apply', e]⟩
    exact z ((derivation_aeval_of_constants (E := D) (fun _ => rfl) (fun j => hD _ (H y ((FermionicVacuumRelations.conj hg lift_compatibility_of_intertwining y).2 ⟨a, b, lt, e⟩) j)) (G i)).symm.trans
      (hD _ (H (exists_ball_eventually_regular G y) ((FermionicVacuumRelations.conj hg lift_compatibility_of_intertwining _).2 p) i)))
  exact (coeff_derivation_map D (G i) α).symm.trans (congrArg (fun P : MvPolynomial ι k => P.coeff α) z)
theorem DifferentialLieComparison.desc' (h : DifferentialLieComparison d F) (hc : filtered_span_condition k₀)
    (H : ∀ D, LocalAutomorphismCompatibility k₀ D → ∃ m : Matrix ι ι k, ∀ p, FermionicVacuumRelations F p → ∀ i, D (p i) = (m *ᵥ p) i) : polynomial_system_over_subfield k₀ d F := by
  have : ∀ s : Finset ι, ∃ g : Matrix ι ι k, g.det ≠ 0 ∧ ∀ j ∈ s, FermionicVacuumRelations F fun i => g i j := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp, by simp⟩
    | insert j s _ ih =>
      obtain ⟨g, symmetric_shear_conjugation, hg⟩ := ih
      have e : ∀ y, eval y (∑ i, C (g.adjugate j i) * X i : MvPolynomial ι k) = (g.updateCol j y).det := fun y => by
        rw [← cramer_apply, cramer_eq_adjugate_mulVec]; simp [mulVec, dotProduct]
      obtain ⟨y, a, b, lt, p, z⟩ := intermediate_field_polynomial_condition_holds_5 k ι d F h (∑ i, C (g.adjugate j i) * X i) fun z => symmetric_shear_conjugation (by
        rw [← updateCol_eq_self g j, ← e, z, map_zero])
      refine ⟨g.updateCol j y, (e y).symm.trans_ne z, fun l hl => ?_⟩
      by_cases c : l = j
      · simp only [c, updateCol_self]
        exact ⟨a, b, lt, p⟩
      · simpa only [updateCol_ne c] using hg l ((Finset.mem_insert.1 hl).resolve_left c)
  obtain ⟨g, symmetric_shear_conjugation, hg⟩ := this Finset.univ
  refine h.bounded_generated_family_transfer hc symmetric_shear_conjugation fun c p i => hc.pow_mul_mem_of_span_mul_le fun D hD => congrFun (eq_zero_of_mulVec_eq_zero symmetric_shear_conjugation (v := fun j => D (c j))
    (funext fun l => ?_)) i
  obtain ⟨m, hm⟩ := H D hD
  have := hm _ p l
  rw [mulVec_mulVec] at this
  simp only [mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib,
    show ∀ j, D (g l j) = (m * g) l j from fun j => hm _ (hg j (Finset.mem_univ j)) l, mul_comm (c _)] at this
  exact add_eq_right.1 this

end
end AlgebraicCoordinates_1.MarkedFrame
