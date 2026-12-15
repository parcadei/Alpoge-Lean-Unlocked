import P.FiniteRelationWitnesses_M99403
import P.FinrankAdjoinLeCardOfGaloisLabels_M21621
set_option autoImplicit false

noncomputable section
open MvPolynomial Finset
namespace SmoothHypersurfaces_1.EffectiveForm_1

theorem ValuationRing_1.lie_102 (n d : ℕ) : ((univ : Finset (Fin n)).finsuppAntidiag d).card ≤ (d + 1) ^ n := by
  have := card_le_card_of_injOn (s := (univ : Finset (Fin n)).finsuppAntidiag d) (t := Fintype.piFinset fun _ : Fin n => range (d + 1)) (fun β => (β : Fin n → ℕ))
    (fun β m => mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le
      ((single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq (mem_finsuppAntidiag.1 (mem_coe.1 m)).1)))) fun _ _ _ _ e => Finsupp.ext (congrFun e)
  simpa using this

theorem matrix_bound_of_valuation_extension : primrec_computable_arithmetic_closure → substitution_and_coefficient_derivation_laws → place_sum_condition := by
  intro arithmetic_analytic_parametrization_base_change exists_subst_hom_preserving_constant
  have exists_uniform_valuation_bound_of_is_algebraic : Primrec fun σ : ℕ => (σ + 1) ^ σ := ((arithmetic_analytic_parametrization_base_change _ _).1 Primrec.succ Primrec.id).2.2.1
  refine ⟨fun σ => σ * (σ + 1) ^ σ * σ + (σ + 1) ^ σ * (σ + 1) ^ σ + 1, (((arithmetic_analytic_parametrization_base_change _ _).1 ((arithmetic_analytic_parametrization_base_change _ _).1 ((arithmetic_analytic_parametrization_base_change _ _).1 ((arithmetic_analytic_parametrization_base_change _ _).1 Primrec.id exists_uniform_valuation_bound_of_is_algebraic).2.1 Primrec.id).2.1 ((arithmetic_analytic_parametrization_base_change _ _).1 exists_uniform_valuation_bound_of_is_algebraic exists_uniform_valuation_bound_of_is_algebraic).2.1).1
    (Primrec.const 1)).1).to_comp, fun σ n hn d hd F H hF H1 => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ((univ : Finset (Fin n)).finsuppAntidiag d).card := ⟨_, rfl⟩
  have p : ∀ a ≤ σ + 1, ∀ b ≤ σ, a ^ b ≤ (σ + 1) ^ σ := fun a u b w => (Nat.pow_le_pow_left u b).trans (Nat.pow_le_pow_right σ.succ_pos w)
  have m := (hM.trans_le (ValuationRing_1.lie_102 n d)).trans (p _ (Nat.succ_le_succ hd) n hn)
  have c1 := Nat.mul_le_mul (Nat.mul_le_mul hn m) hd
  have c2 := Nat.mul_le_mul m (p n (hn.trans σ.le_succ) d hd)
  refine ⟨fun g d3 r r' i j => ?_, fun g B b vector_submodule_of_matrix hg α => (SmoothHypersurfaces_1.finite_prime_condition.fg_adjoin_and_is_transcendence_basis hF b (by linarith) hg α).trans ?_⟩
  · have one : ∀ (g : GL (Fin n) ℂ) (G : SmoothHypersurfaces_1.GeneratedDegreeBound n) (μ : ℝ), G.IsHomogeneous d → SmoothHypersurfaces_1.degree_height_condition d H G → SmoothHypersurfaces_1.degree_height_condition d H (SmoothHypersurfaces_1.subst g⁻¹.val G) → (∀ i j, ‖g⁻¹.val i j‖ ≤ μ) →
        ∀ i j, ‖g.val i j‖ ^ (d - 1) ≤ (n * M * d : ℕ) * H ^ 2 * μ := fun g G μ h p q m i j => by
      have := SmoothHypersurfaces_1.finite_prime_condition.homogeneous_gradient_estimate h p.1 q.2 (y := g.val.mulVec (Pi.single j 1)) m j (fun l => by
        rw [(exists_subst_hom_preserving_constant n ℂ G).2.2.2.2.2.2.2.1, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]) i
      rw [Matrix.mulVec_single_one, ← hM] at this
      exact this
    have : Nonempty (Fin n) := ⟨i⟩
    obtain ⟨⟨s, p, q⟩, homogeneous_relation_matrix⟩ := Finite.exists_max fun z : Bool × Fin n × Fin n => ‖(bif z.1 then g else g⁻¹).val z.2.1 z.2.2‖
    refine (homogeneous_relation_matrix (true, i, j)).trans (SmoothHypersurfaces_1.finite_prime_condition.fin (K := (n * M * d : ℕ)) d3 ?_ H1 (Nat.one_le_cast.2 (Nat.le_add_left _ _)) (Nat.cast_le.2 (c1.trans ((Nat.le_add_right _ _).trans (Nat.le_succ _)))))
    cases s
    · exact one g⁻¹ F _ hF r r' (fun a b => homogeneous_relation_matrix (true, a, b)) p q
    · exact one g _ _ ((exists_subst_hom_preserving_constant n ℂ F).2.2.1 _ d hF) r' (by rwa [(exists_subst_hom_preserving_constant n ℂ F).2.1, Units.mul_inv, (exists_subst_hom_preserving_constant n ℂ F).1]) (fun a b => homogeneous_relation_matrix (false, a, b)) p q
  · rw [← hM, mul_pow, mul_assoc _ H, show (M : ℝ) * (n ^ d * B ^ d * H) = (M * n ^ d : ℕ) * (H * B ^ d) by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (c2.trans ((Nat.le_add_left _ _).trans (Nat.le_succ _)))) (by positivity)

end SmoothHypersurfaces_1.EffectiveForm_1
