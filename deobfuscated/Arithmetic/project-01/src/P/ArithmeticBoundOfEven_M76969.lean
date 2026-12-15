import P.Core_M83141
import P.DetImaginaryPartTransform_M46570
import P.SizedPolynomialCoordinateBound_M68857

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1 MvPolynomial MeasureTheory

variable {g M : ℕ}

theorem even_level_matrix_estimate (hL : matrix_dimension_bound_1 g ≤ M) (h₂ : Even M) :
    dedekind_height_threshold g M (1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g) :=
  fun _ h => theta_sup_det_lower_bound hL h₂ h

theorem exists_level_parameter (hM : 0 < M) (hL : matrix_dimension_bound_1 g ≤ M) (h₄ : 4 ∣ M) :
    ∃ δ, theta_degree_condition_2 g M hM δ := by
  obtain ⟨δ, h⟩ := theta_coordinate_field_extension hM hL h₄
  refine ⟨δ, fun τ hτ L _ _ i y hy F _ _ ρ hρ L'' _ _ K'' _ _ _ _ _ _ a => ?_⟩
  exact h τ hτ L i y hy F ρ hρ L'' K'' a (fun j => specialized_rank_value hM ρ (a j)) fun _ => rfl

section
variable {L F : Type} [Field L] [Field F] [Algebra L F] {s : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
  {σ : Der_100 g M ≃ Der_100 g M} {ε : Der_100 g M → ℂ}
  {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F}

private theorem differentiable_twisted_theta_eval_1 (h : Siegel_1 τ) (P : MvPolynomial (Der_100 g M) L) :
    Differentiable ℂ (twisted_theta_evaluation s τ σ ε P) := by
  unfold twisted_theta_evaluation
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simpa only [eval₂_add] using hP.fun_add hQ
  | mul_X P c hP =>
    simpa only [eval₂_mul, eval₂_X] using hP.fun_mul ((differentiable_theta_value h (σ c)).const_mul (ε c))

private theorem mapped_evaluation_zero_iff (ker : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    (P : MvPolynomial (Der_100 g M) L) : ρ P = 0 ↔ twisted_theta_evaluation s τ σ ε P = 0 := by
  rw [← RingHom.mem_ker, ker, twisted_theta_relation_ideal, RingHom.mem_ker]
  refine Eq.congr_left (funext fun z => ?_)
  exact eval₂_comp_left (Pi.evalRingHom (fun _ => ℂ) z) _ _ P

private theorem twisted_period_eval_off_null (h : Siegel_1 τ) (ker : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    {o : Der_100 g M} (ho : ρ (X o) ≠ 0) (c : Der_100 g M) : ∃ Z : Set (Fin g → ℂ), volume Z = 0 ∧
      ∀ z ∉ Z, ε o * the_102 M τ z (σ o) ≠ 0 → twisted_period_evaluation s τ σ ε ρ (ρ (X c) / ρ (X o)) z =
        ε c * the_102 M τ z (σ c) / (ε o * the_102 M τ z (σ o)) := by
  have e : ∃ PQ : MvPolynomial (Der_100 g M) L × MvPolynomial (Der_100 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ (X c) / ρ (X o) = ρ PQ.1 / ρ PQ.2 := ⟨(X c, X o), ho, rfl⟩
  obtain ⟨p, q⟩ := e.choose_spec
  refine ⟨_, volume_zero_set_eq_zero_of_differentiable (differentiable_twisted_theta_eval_1 h e.choose.2) (mt (mapped_evaluation_zero_iff ker _).2 p),
    fun z hz n => ?_⟩
  have := congrFun ((mapped_evaluation_zero_iff ker (e.choose.1 * X o - X c * e.choose.2)).1 (by
    rw [map_sub, map_mul, map_mul, (div_eq_div_iff ho p).1 q, sub_self])) z
  rw [twisted_period_evaluation, dite_eq_left e, div_eq_div_iff hz n, ← sub_eq_zero]
  simpa only [twisted_theta_evaluation, eval₂_sub, eval₂_mul, eval₂_X, Pi.zero_apply] using this

end

theorem arithmetic_bound_of_even (hM : 0 < M) (h₂ : Even M) : positive_level_condition_1 g M hM := by
  intro _ _ L _ _ _ _ _ F _ _ ρ _ s τ σ ε hτ hε ker
  have ε₀ (c) : ε c ≠ 0 := norm_ne_zero_iff.1 ((hε c).trans_ne one_ne_zero)
  obtain ⟨Z, int_109, ne, sep⟩ := exists_exceptional_set_for_theta hτ hM.ne' h₂ (σ (standard_derivation_conditions hM))
  have ho : ρ (X (standard_derivation_conditions hM)) ≠ 0 := fun e => theta_value_ne_zero_2 hτ (σ (standard_derivation_conditions hM))
    (funext fun z => by simpa [twisted_theta_evaluation, ε₀] using congrFun ((mapped_evaluation_zero_iff ker _).1 e) z)
  choose W hW k using twisted_period_eval_off_null hτ ker ho
  refine ⟨Z ∪ ⋃ c, W c, measure_union_null int_109 (measure_iUnion_null hW), ?_⟩
  rintro z ⟨⟨p, q, b, e⟩, m⟩ z' ⟨⟨p', q', b', e'⟩, m'⟩ o
  rw [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at m m'
  obtain ⟨c, hc⟩ := sep p q p' q' b b' z m.1 z' m'.1 e e' o
  obtain ⟨c, rfl⟩ := σ.surjective c
  refine ⟨c, fun f => hc ?_⟩
  rw [k c z (m.2 c) (mul_ne_zero (ε₀ _) (ne z m.1)), k c z' (m'.2 c) (mul_ne_zero (ε₀ _) (ne z' m'.1)),
    mul_div_mul_comm, mul_div_mul_comm] at f
  exact mul_left_cancel₀ (div_ne_zero (ε₀ _) (ε₀ _)) f

theorem exists_simultaneous_analytic_bounds (g : ℕ) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ (δ : ℕ) (b₀ : ℝ), 0 < b₀ ∧
    dedekind_height_threshold g M b₀ ∧ theta_degree_condition_2 g M hM δ ∧ positive_level_condition_1 g M hM := by
  refine ⟨4 * matrix_dimension_bound_1 g, by unfold matrix_dimension_bound_1; positivity, fun M hM hd => ?_⟩
  have hL : matrix_dimension_bound_1 g ≤ M := Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)
  have h₄ : 4 ∣ M := (dvd_mul_right _ _).trans hd
  have h₂ : Even M := even_iff_two_dvd.2 (.trans (by decide) h₄)
  obtain ⟨δ, h⟩ := exists_level_parameter hM hL h₄
  exact ⟨δ, _, by positivity, even_level_matrix_estimate hL h₂, h, arithmetic_bound_of_even hM h₂⟩

end NumberFieldEmbeddings_1
