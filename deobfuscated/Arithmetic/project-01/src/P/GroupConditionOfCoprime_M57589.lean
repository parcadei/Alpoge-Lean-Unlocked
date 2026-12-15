import P.UltrametricThetaTorsionCriterion_M07700
import P.ExistsBoundedConjugateCocharacter_M03077
import P.WeightedSumOnCountFibre_M19919
import P.PadicComplexRealization_M04784
import P.ExistsSmulEqOfNeZero_M17088

namespace PlaneCurveParametrizationData

open int_106 DualLieFrames is_dependent_over_set ComplexArithmetic.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : Equ_100} [NumberField M] {E : ℚ → Alg_100} {θ : auxiliary_index_type n → Alg_100}
  {Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n ⧸ NondegenerateAdjointRepresentation n)} {e : Alg_100 →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (auxiliary_index_type n)} {R : Finset (auxiliary_index_type n)} {F : V n → ℂ}
set_option linter.unusedSectionVars false

def group_condition_of_coprime (Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n ⧸ NondegenerateAdjointRepresentation n)) (g : compatible_group_actions M) (A : ℕ) : Prop :=
  ∀ y, A • y = 0 → Φ g y = y

theorem subspace_action_sub_mem (h : TorsionActionCompatibility E θ Φ) (g : compatible_group_actions M) {N : ℕ} (hN : N ≠ 0) : ∃ U, ContinuousAutomorphismLift E θ g.1 N U ∧
    (∀ a : auxiliary_index_type n, N • a ∈ NondegenerateAdjointRepresentation n → Φ g a = U a) ∧
      ∀ A, A ∣ N → group_condition_of_coprime Φ g A → ∀ a, A • a ∈ NondegenerateAdjointRepresentation n → U a - a ∈ NondegenerateAdjointRepresentation n := by
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence⟩ := h.law g N hN
  refine ⟨U, u1, mem_subfield_of_algebraic_sequence, ?_⟩
  rintro A ⟨c, rfl⟩ f a ha
  rw [← QuotientAddGroup.eq_iff_sub_mem, ← mem_subfield_of_algebraic_sequence a (by
    rw [mul_comm, mul_smul]; exact nsmul_mem ha c)]
  exact f _ ((QuotientAddGroup.eq_zero_iff (A • a)).2 ha)

theorem adjoint_mem_of_dvd {A B : ℕ} (h : A ∣ B) {a : auxiliary_index_type n} (ha : A • a ∈ NondegenerateAdjointRepresentation n) : B • a ∈ NondegenerateAdjointRepresentation n :=
  MultivariatePolynomialMaps.cubic_splitting_bound h ha

theorem theta_fixed_of_multiple (h : TorsionActionCompatibility E θ Φ) {g : compatible_group_actions M} {m : ℕ} (hm : m ≠ 0) (f : group_condition_of_coprime Φ g (2 * m ^ 2))
    {a : auxiliary_index_type n} (ha : m • a ∈ NondegenerateAdjointRepresentation n) : g.1 (θ a) = θ a := by
  obtain ⟨U, u1, -, triple_sub_one_mul_eq_zero⟩ := subspace_action_sub_mem h g (N := 2 * m ^ 2) (by positivity)
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := exists_adjoint_correction (h.affine_map_intertwines 2 le_rfl) hm (triple_sub_one_mul_eq_zero _ dvd_rfl f) ha
  rw [(u1.2 a (adjoint_mem_of_dvd ⟨2 * m, by ring⟩ ha)).1, y2, (h.affine_map_intertwines 2 le_rfl).eve_101 _ _ mixed_anticommutator_eq_scaled_delta, h_le_4472, one_mul]

theorem coprime_condition_mul_dyadic_power {g : compatible_group_actions M} {A : ℕ} (hA : A ≠ 0) (h₁ : group_condition_of_coprime Φ g A)
    (h₂ : ∀ j, group_condition_of_coprime Φ g (2 ^ j)) (j : ℕ) : group_condition_of_coprime Φ g (A * 2 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, e, he⟩ := T.UnivariateReduction.weighted_sum_on_count_fibre (r := 2) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have e1 : D = x • c • D + y • 2 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [e1, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 2 ^ (k + j) * c = e * (A * 2 ^ j) by
      rw [pow_add]; linear_combination 2 ^ j * he, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 2 ^ (k + j) = 2 ^ k * (A * 2 ^ j) by ring, mul_smul, h, smul_zero])]

theorem coprime_action_of_torsion_compatibility (h : TorsionActionCompatibility E θ Φ) {A : ℕ} (hA : A ≠ 0) : ∃ (K : Equ_100) (_ : NumberField K) (le : M ≤ K),
    ∀ g : compatible_group_actions K, group_condition_of_coprime Φ (exists_residue_specialization le g) A := by
  obtain ⟨S, hS⟩ := h.cont A hA
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set Alg_100)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  exact ⟨M ⊔ IntermediateField.adjoin ℚ (S : Set Alg_100), ⟨⟩, le_sup_left, fun g => hS _ fun t ht =>
    g.2 t (le_sup_right (a := M) (IntermediateField.subset_adjoin _ _ ht))⟩

theorem exists_nonvanishing_doubled_torsion_point (h : TorsionActionCompatibility E θ Φ) (k : PadicComplexRealization e Ω c E θ) [Fact l.Prime] (h2 : ¬ l ∣ 2)
    (ι : Alg_100 →+* PadicAlgCl l) (u : ∀ g : compatible_group_actions M, padic_automorphism_condition ι 1 g.1 → ∀ j, group_condition_of_coprime Φ g (2 ^ j)) :
    ∃ a₀, 2 • a₀ ∈ NondegenerateAdjointRepresentation n ∧ θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧
      ∃ b, 2 • b ∈ NondegenerateAdjointRepresentation n ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖ := by
  obtain ⟨a₀, z0, homogeneous_relation_matrix⟩ := (even_theta_character_map (h.affine_map_intertwines 2 le_rfl) ι).ultrametric_theta_torsion_criterion le_rfl (padic_norm_nat_eq_one h2)
    (polynomial_subspace_of_embedding k.sg le_rfl e k.exists_rational_intertwiner_of_weight_vanishing ι) fun N is_compatible_lie_extension => by
      obtain ⟨K, _, le, hK⟩ := coprime_action_of_torsion_compatibility h (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, h_loc_7310, hρ⟩ := IntegralPolynomials_4.scaled_ball_mean_le_integral ι K
      refine ⟨ρ, h_loc_7310, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := Int_102.base_intermediate_field K l ι (θ a) fun g hg =>
        theta_fixed_of_multiple h (g := exists_residue_specialization le g) (m := N * 2 ^ j) (by positivity) (by
          rw [show 2 * (N * 2 ^ j) ^ 2 = 2 * N ^ 2 * 2 ^ (2 * j) by ring]
          exact coprime_condition_mul_dyadic_power (by positivity) (hK g) (u _ hg) _) ha
      by_cases wei_121 : w = 0
      · left
        simpa [wei_121] using hw
      · exact Or.inr (hw ▸ hρ w wei_121)
  obtain ⟨b, evr_100, blm_100⟩ := (homogeneous_relation_matrix 0).2
  rw [zero_add] at blm_100
  refine ⟨b, evr_100, fun d => z0 (norm_eq_zero.1 (by rw [← blm_100, d, map_zero, norm_zero])), ?_⟩
  rwa [blm_100]

end PlaneCurveParametrizationData
