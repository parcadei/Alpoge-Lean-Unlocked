import P.ThetaCoefficientBoundOfUnitShifts_M36303
import P.Poly_Matrix_M01085
import P.IntegralSeriesOfDerivativeUnit_M09020

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module

noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100}

theorem padic_automorphism_condition_pow {L : Equ_100} {p q : ℕ} [Fact p.Prime] {ι : Alg_100 →+* PadicAlgCl p} {γ : compatible_group_actions L} (f : padic_automorphism_condition ι q γ.1)
    (r : ℕ) : padic_automorphism_condition ι (q ^ r) (γ ^ r).1 := fun z m => by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := IntegralPolynomials_4.exists_alg_closed_valuation_extension ι
  obtain ⟨x, rfl⟩ : ∃ x : R, x = z := ⟨⟨z, (hR _).2 m⟩, rfl⟩
  obtain ⟨y', a, b⟩ : ∃ y' : R, (γ ^ r).1 x = y' ∧ ρ y' = ρ x ^ q ^ r := by
    induction r with
    | zero => exact ⟨x, by simp, by simp⟩
    | succ r k =>
      obtain ⟨y, a, b⟩ := k
      obtain ⟨y', a', b'⟩ := K.exists_frobenius_lift_2 hR hρ f y
      exact ⟨y', by rw [pow_succ', Subgroup.coe_mul, RingAut.mul_apply, a, a'],
        by rw [b', b, ← pow_mul, pow_succ]⟩
  have := (hρ (y' - x ^ q ^ r)).1 (by rw [map_sub, map_pow, b, sub_self])
  rwa [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, ← a] at this

theorem coprime_condition_two_pow {n : Type} [Fintype n] [DecidableEq n] {L : Equ_100} [NumberField L] (Y : Ab L e ε n) {p : ℕ}
    [Fact p.Prime] {ι : Alg_100 →+* PadicAlgCl p} (t : p ≠ 2)
    (u : ∀ γ : compatible_group_actions L, padic_automorphism_condition ι 1 γ.1 → ∀ j, group_condition_of_coprime Y.Φ γ (2 ^ j)) : ∃ (F : Type) (_ : Field F) (E : ℚ → F)
      (θ : auxiliary_index_type n → F), finite_place_sum.K.ThetaAdditionLaw E θ ∧ (2 : F) ≠ 0 ∧ coefficient_order_condition 2 θ ∧ ∀ (τ : compatible_group_actions L) q, q ≠ 0 → padic_automorphism_condition ι q τ.1 →
        group_condition_of_coprime Y.Φ τ (2 * 4 ^ 2) → ∀ a a' : auxiliary_index_type n, Y.Φ τ a = a' →
          ∃ c, ∀ b, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra 4 E θ a b ^ q = c * is_dependent_over_set.exists_homogeneous_polynomial_over_algebra 4 E θ a' b := by
  have h := K.period_matrix_intertwining_2 Y.dyadic_quadratic_valuation_bound
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := IntegralPolynomials_4.exists_alg_closed_valuation_extension ι
  obtain ⟨a₀, -, m₀, homogeneous_relation_matrix⟩ := exists_nonvanishing_doubled_torsion_point Y.measure_estimate_of_continuous_graph Y.dyadic_quadratic_valuation_bound (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d))
    ι u
  have p₀ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  obtain ⟨ϑ, hθ⟩ : ∃ ϑ : auxiliary_index_type n → R, ∀ a, Y.θ a = Y.θ a₀ * ϑ a := ⟨fun a => ⟨Y.θ a / Y.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div, div_le_one p₀]; exact (homogeneous_relation_matrix a).1)⟩, fun a => (mul_div_cancel₀ _ m₀).symm⟩
  obtain ⟨w, hw⟩ : ∃ w : ℚ → R, ∀ s, ε s = w s := ⟨fun s => ⟨ε s, (hR _).2 (K.theta_character_norm_eq_one h s).le⟩, fun _ => rfl⟩
  have k := K.theta_addition_of_rescaling ρ h m₀ hw hθ
  have s : coefficient_order_condition 2 fun a => ρ (ϑ a) := fun a => (homogeneous_relation_matrix a).2.imp fun b o => ⟨o.1, fun z => by
    have := o.2
    rw [hθ (a + b), map_mul, norm_mul, mul_eq_left₀ p₀.ne'] at this
    exact ((hρ _).1 z).ne this⟩
  refine ⟨F, _, _, _, k, K.two_ne_zero_2 (p := p) t, s, fun τ q q₀ f fx a a' v => ?_⟩
  obtain ⟨x, v₁, v₂⟩ : ∃ x : auxiliary_index_type n → FiniteRelationWitnesses n 4 → R,
      (∀ a b, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧
        ∀ a b, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra 4 ε Y.θ a b = Y.θ a₀ * x a b :=
    ⟨fun a b => w (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (4 • a)) * ϑ (4 • a + exists_coordinate_slice_degree_lt_three b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [is_dependent_over_set.exists_homogeneous_polynomial_over_algebra, hw, hθ (4 • a + exists_coordinate_slice_degree_lt_three b), mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := embedding_substitution_identity Y fx v
  simp only [v₁]
  refine (K.exists_nonzero_proportionality_factor hR hρ q₀ f (κ := y * Y.θ a₀ / τ.1 (Y.θ a₀)) (fun b => ?_)
    (by simpa only [v₁] using K.BoundedCentralizerWitness.exists_nonzero_homogeneous_substitution k s a) (by simpa only [v₁] using K.BoundedCentralizerWitness.exists_nonzero_homogeneous_substitution k s a')).imp
    fun _ => And.right
  have := hy b
  rw [v₂, v₂, map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero _).2 m₀), mul_comm, this, mul_assoc]

end finite_place_sum.ControlledFiberMap
