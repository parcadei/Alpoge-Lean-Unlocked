import P.ArithmeticFunctionFamily_M02216
import P.AevalRenameOption_M50168

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.U
open SiegelGeometry MvPolynomial

theorem exists_finite_relation_witnesses (shifted_commutator_sandwich_eq_zero : F.coordinate_field) (mul_106 : F.projective_image_homogenization_principle) (exists_bounded_integer_kernel_generators : F.zilber_pink_height_conjecture) (dyadic_quadratic_valuation_bound : uniform_valuative_condition) {g M : ℕ} {V : Set (WittCoordinateLift g)} (lv : Ari_100 g M) (hV : Sub M V) :
    ∃ J : Fin (mollify_support_and_fderiv M V + 1) → FiniteRelationWitnesses g M, ∀ (k : ℕ) (Q : MvPolynomial (Fin (mollify_support_and_fderiv M V + 1)) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ V, eval (number_field_evaluation_estimate M τ ∘ J) Q = 0) → Q = 0 := by
  classical
  have local_congruence_of_intertwining := dyadic_quadratic_valuation_bound g M _ lv.1
  obtain ⟨τ₀, h₀⟩ := hV.2.1
  have sub : V ⊆ exi_130 g := by obtain ⟨T, -, e⟩ := hV.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (local_congruence_of_intertwining.ne τ₀ (sub h₀))
  obtain ⟨pr, -, -⟩ := ((mul_106 _ _ _ _ _ local_congruence_of_intertwining).2 c₀).1 V hV ⟨τ₀, h₀, hc⟩
  have h_loc_9589 : mollify_support_and_fderiv M V = _ := (exists_bounded_integer_kernel_generators _ _ _ _ _ local_congruence_of_intertwining).2 V c₀ hV ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, -⟩ := shifted_commutator_sandwich_eq_zero _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 h_loc_9589.le
  have mem : ∀ P, (∀ τ ∈ V, number_field_evaluation_estimate M τ c₀ ≠ 0 → aeval (F.exists_intermediate_field_with_indep_generators (number_field_evaluation_estimate M) c₀ τ) P = 0) → P ∈ F.vanishing_of_homogeneous_saturation (number_field_evaluation_estimate M) c₀ V :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  clear h_loc_9589 a1
  generalize mollify_support_and_fderiv M V = w at j hj
  refine ⟨Fin.cons c₀ j, fun k Q hQ h => by_contra fun h0 => ?_⟩
  have key : ∀ z : Fin w → ℂ, aeval z (aeval (Fin.cons 1 X : Fin (w + 1) → MvPolynomial (Fin w) ℂ) Q) =
      aeval (Fin.cons 1 z : Fin (w + 1) → ℂ) Q := fun z => by
    rw [comp_aeval_apply]
    congr 2
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have local_pair_relation := hj (aeval (Fin.cons 1 X : Fin (w + 1) → MvPolynomial (Fin w) ℂ) Q) (mem _ fun τ a b => by
    have e := X.eval_homogeneous_mul_2 hQ (number_field_evaluation_estimate M τ c₀)⁻¹ (number_field_evaluation_estimate M τ ∘ (Fin.cons c₀ j : Fin (w + 1) → FiniteRelationWitnesses g M))
    rw [show aeval (number_field_evaluation_estimate M τ ∘ _) Q = 0 from h τ a, mul_zero] at e
    rw [aeval_rename, key, ← e]
    congr 2
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [b]
    · simpa [F.exists_intermediate_field_with_indep_generators] using div_eq_inv_mul _ _)
  obtain ⟨x, x0, hx⟩ := X.exists_basic_open_in_neighborhood hQ h0 0
  have e := key (Fin.tail x)
  rw [local_pair_relation, map_zero, ← x0, Fin.cons_self_tail] at e
  exact hx e.symm

theorem alg_100 (fx : ThetaLevelHypotheses) {g M : ℕ} {V : Set (WittCoordinateLift g)} (lv : Ari_100 g M) (hV : Sub M V) :
    ∃ J : Fin (mollify_support_and_fderiv M V + 1) → FiniteRelationWitnesses g M, ∀ (k : ℕ) (Q : MvPolynomial (Fin (mollify_support_and_fderiv M V + 1)) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ V, eval (number_field_evaluation_estimate M τ ∘ J) Q = 0) → Q = 0 :=
  exists_finite_relation_witnesses fx.complex_norm_data fx.siegel_field fx.siegel_finiteness fx.siegel_finite_family lv hV

end PolynomialMatrix_4.U
