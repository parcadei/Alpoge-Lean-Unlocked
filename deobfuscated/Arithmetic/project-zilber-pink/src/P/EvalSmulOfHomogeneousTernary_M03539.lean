import Mathlib
import P.EventuallyAndOfFieldExtensions_M17692
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false

noncomputable section

namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma eval_smul_of_homogeneous_ternary {σ : Type} {n : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous n) (t : ℂ) (x : σ → ℂ) : eval (t • x) P = t ^ n * eval x P := by
  classical
  simp only [eval_eq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← hP.degree_eq_sum_deg_support hd]
  ring

private lemma homogeneous_component_vanishes_1 {σ : Type} (C : Set (σ → ℂ))
    (hC : ∀ x ∈ C, ∀ t : ℂ, t ≠ 0 → t • x ∈ C) {P : MvPolynomial σ ℂ}
    (hP : ∀ x ∈ C, eval x P = 0) (k : ℕ) : ∀ x ∈ C, eval x (homogeneousComponent k P) = 0 := by
  classical
  intro x hx
  let p : Polynomial ℂ := ∑ i ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent i P)) * Polynomial.X ^ i
  have hp : ∀ t : ℂ, p.eval t = eval (t • x) P := by
    intro t
    conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum,
      eval_smul_of_homogeneous_ternary (homogeneousComponent_isHomogeneous _ _), mul_comm]
  have house_zero_2 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := ({0} : Set ℂ)ᶜ) ?_ (Set.finite_singleton 0).infinite_compl
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hp, hP _ (hC x hx t ht)]
  by_cases hk : k ≤ P.totalDegree
  · have h := congrArg (fun q => q.coeff k) house_zero_2
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      Finset.sum_ite_eq, Finset.mem_range] at h
    simpa [Nat.lt_succ_of_le hk] using h
  · rw [homogeneousComponent_eq_zero _ _ (by omega)]
    simp

private lemma exists_dehomogenization {n k : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P.IsHomogeneous k) (h0 : P ≠ 0) :
    ∃ S : MvPolynomial (Fin n) ℂ, S ≠ 0 ∧
      ∀ y : Fin n → ℂ, eval y S = eval (Fin.cons 1 y : Fin (n + 1) → ℂ) P := by
  have h_loc_15145 : ∀ (Q : MvPolynomial (Fin (n + 1)) ℂ) (y : Fin n → ℂ),
      eval y (aeval (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) Q) =
        eval (Fin.cons 1 y : Fin (n + 1) → ℂ) Q := by
    intro Q y
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, map_mul, aeval_X, eval_X]
      congr 1
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have exi_115 := h_loc_15145 P
  refine ⟨_, fun hS => h0 ?_, exi_115⟩
  have szp_100 : ∀ y : Fin n → ℂ, eval (Fin.cons 1 y : Fin (n + 1) → ℂ) P = 0 := fun y => by
    rw [← exi_115, hS, map_zero]
  have h_le_8345 : X 0 * P = 0 := by
    apply MvPolynomial.funext
    intro z
    by_cases hz : z 0 = 0
    · simp [hz]
    · have hzs : z = z 0 • (Fin.cons 1 (fun i => z i.succ / z 0) : Fin (n + 1) → ℂ) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simp [mul_div_cancel₀ _ hz]
      rw [map_mul, map_zero, hzs, eval_smul_of_homogeneous_ternary hP, szp_100, mul_zero, mul_zero]
  rcases mul_eq_zero.mp h_le_8345 with h | h
  · exact absurd h (X_ne_zero _)
  · exact h

private lemma exists_homogenization_eval {n : ℕ} {R : MvPolynomial (Fin n) ℂ} (h0 : R ≠ 0) :
    ∃ H : MvPolynomial (Fin (n + 1)) ℂ, H ≠ 0 ∧ ∀ z : Fin (n + 1) → ℂ,
      (z 0 ≠ 0 → eval (fun i => z i.succ / z 0) R = 0) → eval z H = 0 := by
  classical
  set D := R.totalDegree
  let H₀ : MvPolynomial (Fin (n + 1)) ℂ := ∑ k ∈ Finset.range (D + 1),
    X 0 ^ (D - k) * rename Fin.succ (homogeneousComponent k R)
  have exi_115 : ∀ z : Fin (n + 1) → ℂ, z 0 ≠ 0 →
      eval z H₀ = z 0 ^ D * eval (fun i => z i.succ / z 0) R := by
    intro z hz
    have hz' : z ∘ Fin.succ = z 0 • (fun i => z i.succ / z 0) := by
      funext i
      simp [mul_div_cancel₀ _ hz]
    conv_rhs => rw [← sum_homogeneousComponent R]
    simp only [H₀, map_sum, map_mul, map_pow, eval_X, eval_rename, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hz', eval_smul_of_homogeneous_ternary (homogeneousComponent_isHomogeneous k R), ← mul_assoc,
      ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  refine ⟨X 0 * H₀, fun h => h0 ?_, fun z hz => ?_⟩
  · have hH : H₀ = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd h1 (X_ne_zero _)
      · exact h1
    apply MvPolynomial.funext
    intro y
    have h1 := exi_115 (Fin.cons 1 y) (by simp)
    rw [hH, map_zero] at h1
    simpa using h1.symm
  · by_cases h : z 0 = 0
    · simp [h]
    · rw [map_mul, exi_115 z h, hz h]
      simp

variable {g M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}

private lemma arithmetic_action_mem_cone (hL2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 γ.1 τ ∈ exi_130 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private lemma subset_iterate_smul_closure (hL2 : nondegenerate_matrix_conditions) (Γ : Subgroup (GermExpressionBound g)) (X : Set (WittCoordinateLift g)) :
    X ⊆ mem_of_iterate_smul_relation Γ X := by
  intro x hx
  refine ⟨1, Γ.one_mem, x, hx, ?_⟩
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  have bounded_field_representation_one : exists_derivation_over_algebraic_extension ((1 : GermExpressionBound g) : upper_half_plane_relation g ℤ) = 1 := by
    simp [exists_derivation_over_algebraic_extension]
  rw [h1, bounded_field_representation_one, (h3 x).1]

private lemma vanish_on_trace_span (hA2 : binary_lie_comparison_property) (hL : Sig_100 g M 𝒯) {X : Set (WittCoordinateLift g)} (hX : X ⊆ exi_130 g)
    {f : WittCoordinateLift g → ℂ} (hf : f ∈ level_function_space M) (h : ∀ x ∈ X, f x = 0) :
    ∀ x ∈ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) X, f x = 0 := by
  rintro x ⟨γ, hγ, τ', hτ', rfl⟩
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, -, hs⟩ := ((hA2 g M 𝒯 hL).1 γ).1 hγ τ' (hX hτ')
  have h' : eval (number_field_evaluation_estimate M τ') P = 0 := h τ' hτ'
  change eval (number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ')) P = 0
  rw [hs, eval_smul_of_homogeneous_ternary hP, h', mul_zero]

private lemma zero_product_on_auxiliary_sequence (hA2 : binary_lie_comparison_property) (complex_derivative_eq : root_pairing_trichotomy_2) (matrix_differential_eq : derivative_independence) (h_loc_20418 : differential_regularity_6) (hL : Sig_100 g M 𝒯)
    {𝔩 : Lie g} {τ : WittCoordinateLift g} (hN : lie_subspace_compatible 𝔩 τ) :
    ∀ f ∈ level_function_space M, ∀ f' ∈ level_function_space M, (∀ x ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ, f x * f' x = 0) →
      (∀ x ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ, f x = 0) ∨ ∀ x ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ, f' x = 0 := by
  intro f hf f' hf' height_bound_prod
  obtain ⟨D, Φ, hΦ⟩ := complex_derivative_eq g 𝔩 τ hN
  have hws : analytic_sequence_of_auxiliary_hypotheses 𝔩 τ ⊆ exi_130 g := fun x hx => hx.1
  have h_loc_9582 := (h_loc_20418 g M 𝒯 hL (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ) τ (dyadic_quadratic_valuation_bound 𝔩 τ) D Φ hws hΦ).1
  have hdiff : ∀ f ∈ level_function_space M, DifferentiableOn ℂ (fun w => f (Φ w)) D := by
    rintro f ⟨k, P, hP, -, rfl⟩
    exact h_loc_9582 _ ((hA2 g M 𝒯 hL).2.2.2.2.2.2.2 k P hP).integral_of_derivation_valuation_bounds
  have hmem : ∀ w ∈ D, Φ w ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ := fun w hw => hΦ.prime_degree_bounds_map_cast_int_matrix ▸ Set.mem_image_of_mem Φ hw
  have szp_100 : ∀ (h : WittCoordinateLift g → ℂ), (∀ w ∈ D, h (Φ w) = 0) → ∀ x ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ, h x = 0 := by
    intro h hD x hx
    rw [← hΦ.prime_degree_bounds_map_cast_int_matrix] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact hD w hw
  rcases (matrix_differential_eq (dyadic_quadratic_valuation_bound 𝔩 τ) D (fun w => f (Φ w)) hΦ.op hΦ.conv (hdiff f hf)).2 (fun w => f' (Φ w))
      (hdiff f' hf') (fun w hw => height_bound_prod _ (hmem w hw)) with h | h
  · exact Or.inl (szp_100 f h)
  · exact Or.inr (szp_100 f' h)

private lemma trace_span_of_signed_level_set (hL2 : nondegenerate_matrix_conditions) (hA2 : binary_lie_comparison_property) (h_loc_18327 : smooth_continuity_condition_2) (hL : Sig_100 g M 𝒯) {𝔩 : Lie g}
    {τ : WittCoordinateLift g} (hN : lie_subspace_compatible 𝔩 τ) : Closed_1 (level_function_space M) (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ)) := by
  have hws : analytic_sequence_of_auxiliary_hypotheses 𝔩 τ ⊆ exi_130 g := fun x hx => hx.1
  have hL' := hL
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL'
  refine ⟨{f | f ∈ level_function_space M ∧ ∀ x ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ, f x = 0}, fun f hf => hf.1, ?_⟩
  ext x
  constructor
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨arithmetic_action_mem_cone hL2 γ (hws hτ'),
      fun f hf => vanish_on_trace_span hA2 hL hws hf.1 hf.2 _ ⟨γ, hγ, τ', hτ', rfl⟩⟩
  · rintro ⟨hx, hxf⟩
    have hC := h_loc_18327 g M 𝒯 hL 𝔩 τ hN Empty (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    simp only at hC
    set A := con_100 (Sum.elim (fun _ => 1) (fun e : Empty => e.elim))
      (Sum.elim (fun i τ => number_field_evaluation_estimate M τ i) (fun e : Empty => e.elim)) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ)
    have hAs : ∀ z ∈ A, ∀ t : ℂ, t ≠ 0 → t • z ∈ A := by
      rintro z ⟨s, hs, τ', hτ', hz⟩ t ht
      refine ⟨t * s, mul_ne_zero ht hs, τ', hτ', fun i => ?_⟩
      cases i with
      | inl i => simp only [Pi.smul_apply, hz, smul_eq_mul, Sum.elim_inl, pow_one]; ring
      | inr e => exact e.elim
    let y : FiniteRelationWitnesses g M ⊕ Empty → ℂ := Sum.elim (number_field_evaluation_estimate M x) (fun e => e.elim)
    have hy : y ∈ zeroLocus ℂ (vanishingIdeal ℂ A) := by
      rw [mem_zeroLocus_iff]
      intro R hR
      rw [mem_vanishingIdeal_iff] at hR
      have hcomp : ∀ k, eval y (homogeneousComponent k R) = 0 := by
        intro k
        set P : MvPolynomial (FiniteRelationWitnesses g M) ℂ :=
          rename (Sum.elim id (fun e : Empty => e.elim)) (homogeneousComponent k R) with hP
        have h_loc_15897 : P.IsHomogeneous k := (homogeneousComponent_isHomogeneous k R).rename_isHomogeneous
        have h_loc_21056 : ∀ z : FiniteRelationWitnesses g M → ℂ,
            eval z P = eval (Sum.elim z (fun e : Empty => e.elim)) (homogeneousComponent k R) := by
          intro z
          rw [hP, eval_rename]
          have hz : z ∘ Sum.elim id (fun e : Empty => e.elim) = Sum.elim z (fun e : Empty => e.elim) := by
            funext i
            cases i with
            | inl i => rfl
            | inr e => exact e.elim
          rw [hz]
        have hf : (fun τ => eval (number_field_evaluation_estimate M τ) P) ∈ level_function_space M := ⟨k, P, h_loc_15897, fun _ => Set.mem_univ _, rfl⟩
        have h_mem_816 : ∀ x' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ, eval (number_field_evaluation_estimate M x') P = 0 := by
          intro x' hx'
          rw [h_loc_21056]
          refine homogeneous_component_vanishes_1 A hAs (fun z hz => ?_) k _ ⟨1, one_ne_zero, x', hx', fun i => ?_⟩
          · exact hR z hz
          · cases i with
            | inl i => simp
            | inr e => exact e.elim
        have h := hxf _ ⟨hf, h_mem_816⟩
        rw [h_loc_21056] at h
        exact h
      show eval y R = 0
      rw [← sum_homogeneousComponent R, map_sum]
      exact Finset.sum_eq_zero fun k _ => hcomp k
    obtain ⟨T, hT, h_ne_zero_192⟩ := hB.exists_bounded_eliminant_of_invariant_family x hx
    obtain ⟨s, hs, τ', hτ', hyx⟩ := hC y hy ⟨T, hT, by simpa [y] using h_ne_zero_192⟩
    have to_homogeneous_elimination_data : HomogeneousEliminationData (number_field_evaluation_estimate M τ') (number_field_evaluation_estimate M x) := ⟨s, hs, funext fun i => by simpa [y] using hyx (.inl i)⟩
    obtain ⟨γ, hγ, h_mem_852⟩ := hB.sep τ' (hws hτ') x hx to_homogeneous_elimination_data
    exact ⟨γ, hγ, τ', hτ', h_mem_852⟩

private lemma matrix_domain_of_lie_compatibility (hL2 : nondegenerate_matrix_conditions) (polynomial_continuity_10 : polynomial_continuity_condition_17) (hA2 : binary_lie_comparison_property) (complex_derivative_eq : root_pairing_trichotomy_2) (matrix_differential_eq : derivative_independence) (h_loc_20418 : differential_regularity_6)
    (h_loc_18327 : smooth_continuity_condition_2) (hL : Sig_100 g M 𝒯) {𝔩 : Lie g} {τ : WittCoordinateLift g} (hN : lie_subspace_compatible 𝔩 τ) :
    matrix_domain_condition (level_function_space M) (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ)) := by
  have hws : analytic_sequence_of_auxiliary_hypotheses 𝔩 τ ⊆ exi_130 g := fun x hx => hx.1
  have hsub := subset_iterate_smul_closure hL2 (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ)
  have h_mem_1775 : ∀ x ∈ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ), x ∈ exi_130 g := by
    rintro x ⟨γ, -, τ', hτ', rfl⟩
    exact arithmetic_action_mem_cone hL2 γ (hws hτ')
  refine ⟨trace_span_of_signed_level_set hL2 hA2 h_loc_18327 hL hN, ⟨τ, hsub (polynomial_continuity_10 g 𝔩 τ hN).1⟩, ?_⟩
  rintro Y Z ⟨ranked_value_intermediate_field_condition, hTY, rfl⟩ ⟨measure_coordinate_condition, h_le_5885, rfl⟩ h_loc_1991
  by_contra hcon
  rw [not_or, Set.not_subset, Set.not_subset] at hcon
  obtain ⟨⟨x₁, hx₁, h_loc_17242⟩, ⟨x₂, hx₂, hx₂'⟩⟩ := hcon
  simp only [Set.mem_ofPred_eq, not_and, not_forall] at h_loc_17242 hx₂'
  obtain ⟨f, h_loc_21073, hf₁⟩ := h_loc_17242 (h_mem_1775 x₁ hx₁)
  obtain ⟨f', h_linIndep_9, hf₂⟩ := hx₂' (h_mem_1775 x₂ hx₂)
  have height_bound_prod : ∀ x ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ, f x * f' x = 0 := by
    intro x hx
    rcases h_loc_1991 (hsub hx) with h | h
    · rw [h.2 f h_loc_21073, zero_mul]
    · rw [h.2 f' h_linIndep_9, mul_zero]
  rcases zero_product_on_auxiliary_sequence hA2 complex_derivative_eq matrix_differential_eq h_loc_20418 hL hN f (hTY h_loc_21073) f' (h_le_5885 h_linIndep_9) height_bound_prod with h | h
  · exact hf₁ (vanish_on_trace_span hA2 hL hws (hTY h_loc_21073) h x₁ hx₁)
  · exact hf₂ (vanish_on_trace_span hA2 hL hws (h_le_5885 h_linIndep_9) h x₂ hx₂)

private lemma homogeneous_saturation_of_signed_level_set (hA2 : binary_lie_comparison_property) (h_loc_7128 : local_section_differentiability_condition) (hL : Sig_100 g M 𝒯) {𝔩 : Lie g} {τ : WittCoordinateLift g}
    (hN : lie_subspace_compatible 𝔩 τ) (c₀ : FiniteRelationWitnesses g M) (j : Fin (dyadic_quadratic_valuation_bound 𝔩 τ + 1) → FiniteRelationWitnesses g M) :
    ¬ F.ideal_coordinate_condition_1 (F.vanishing_of_homogeneous_saturation (number_field_evaluation_estimate M) c₀ (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ))) j := by
  intro hind
  have hA := hA2 g M 𝒯 hL
  have complex_function_pairing : ∀ i : FiniteRelationWitnesses g M, InvariantPeriodFunction M 1 (fun x => number_field_evaluation_estimate M x i) := by
    intro i
    have h := hA.2.2.2.2.2.2.2 1 (X i) (isHomogeneous_X ℂ i)
    simpa using h
  obtain ⟨-, hrel⟩ := h_loc_7128 g M 𝒯 hL 𝔩 τ hN (FiniteRelationWitnesses g M) (fun _ => 1) (fun i x => number_field_evaluation_estimate M x i) complex_function_pairing
  let q : Fin (dyadic_quadratic_valuation_bound 𝔩 τ + 1 + 1) → MvPolynomial (FiniteRelationWitnesses g M) ℂ := Fin.cons (X c₀) (fun i => X (j i))
  obtain ⟨R, hlo_118, hR⟩ := hrel q
  let C' : Set (Fin (dyadic_quadratic_valuation_bound 𝔩 τ + 1 + 1) → ℂ) :=
    (fun x i => eval x (q i)) '' con_100 (fun _ : FiniteRelationWitnesses g M => 1) (fun i x => number_field_evaluation_estimate M x i) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ)
  have hq : ∀ (t : ℂ) (x : FiniteRelationWitnesses g M → ℂ) i, eval (t • x) (q i) = t * eval x (q i) := by
    intro t x i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [q]
  have aeval_smul_of_homogeneous_2 : ∀ y ∈ C', ∀ t : ℂ, t ≠ 0 → t • y ∈ C' := by
    rintro _ ⟨x, ⟨s, hs, x', hx', hx⟩, rfl⟩ t ht
    refine ⟨t • x, ⟨t * s, mul_ne_zero ht hs, x', hx', fun i => ?_⟩, ?_⟩
    · simp [hx i, mul_assoc]
    · funext i
      simp [hq]
  have h_mem_2328 : ∀ y ∈ C', eval y R = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    have h := (mem_vanishingIdeal_iff.1 hR) x hx
    rw [comp_aeval_apply] at h
    simpa using h
  obtain ⟨k, hk⟩ : ∃ k, homogeneousComponent k R ≠ 0 := by
    by_contra h
    push Not at h
    apply hlo_118
    rw [← sum_homogeneousComponent R]
    simp [h]
  obtain ⟨S, hS0, hS⟩ := exists_dehomogenization (homogeneousComponent_isHomogeneous k R) hk
  apply hS0
  apply hind S
  rw [F.vanishing_of_homogeneous_saturation, mem_vanishingIdeal_iff]
  rintro _ ⟨x, ⟨h_loc_13692, hx0⟩, rfl⟩
  rw [aeval_eq_eval, eval_rename, hS]
  apply homogeneous_component_vanishes_1 C' aeval_smul_of_homogeneous_2 h_mem_2328 k
  refine ⟨(number_field_evaluation_estimate M x c₀)⁻¹ • number_field_evaluation_estimate M x, ?_, ?_⟩
  · obtain ⟨γ, hγ, x', hx', rfl⟩ := h_loc_13692
    obtain ⟨s, hs, hs'⟩ := (hA.1 γ).1 hγ x' hx'.1
    refine ⟨(number_field_evaluation_estimate M (arithmeticAction_1 γ.1 x') c₀)⁻¹ * s, mul_ne_zero (inv_ne_zero hx0) hs, x', hx', fun i => ?_⟩
    simp [hs', mul_assoc]
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [q, hx0]
    · simp [q, F.exists_intermediate_field_with_indep_generators, div_eq_inv_mul]

private lemma finite_relation_witness_bound_1 (hL2 : nondegenerate_matrix_conditions) (hA2 : binary_lie_comparison_property) (complex_derivative_eq : root_pairing_trichotomy_2) (h_loc_20418 : differential_regularity_6) (h_le_5034 : object_condition)
    (hL : Sig_100 g M 𝒯) {𝔩 : Lie g} {τ : WittCoordinateLift g} (hN : lie_subspace_compatible 𝔩 τ) :
    ∃ (c₀ : FiniteRelationWitnesses g M) (j : Fin (dyadic_quadratic_valuation_bound 𝔩 τ) → FiniteRelationWitnesses g M),
      (∃ x ∈ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ), number_field_evaluation_estimate M x c₀ ≠ 0) ∧
        F.ideal_coordinate_condition_1 (F.vanishing_of_homogeneous_saturation (number_field_evaluation_estimate M) c₀ (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ))) j := by
  obtain ⟨D, Φ, hch⟩ := complex_derivative_eq g 𝔩 τ hN
  obtain ⟨h_loc_23680, h_loc_14159⟩ := h_loc_20418 g M 𝒯 hL (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ) τ (dyadic_quadratic_valuation_bound 𝔩 τ) D Φ (fun x hx => hx.1) hch
  have hsub : analytic_sequence_of_auxiliary_hypotheses 𝔩 τ ⊆ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ) := subset_iterate_smul_closure hL2 (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ)
  obtain ⟨r, hr, h_loc_7313⟩ := Metric.isOpen_iff.1 hch.op 0 hch.zero
  have htail : ∀ w ∈ Metric.ball (0 : Fin (dyadic_quadratic_valuation_bound 𝔩 τ + 1) → ℂ) r, Fin.tail w ∈ D := by
    intro w hw
    apply h_loc_7313
    rw [mem_ball_zero_iff] at hw ⊢
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
      fun i => norm_le_pi_norm w i.succ) hw
  have hmem : ∀ w ∈ Metric.ball (0 : Fin (dyadic_quadratic_valuation_bound 𝔩 τ + 1) → ℂ) r, Φ (Fin.tail w) ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ := fun w hw =>
    hch.prime_degree_bounds_map_cast_int_matrix ▸ Set.mem_image_of_mem Φ (htail w hw)
  have h_loc_21932 : ∀ i : FiniteRelationWitnesses g M, DifferentiableOn ℂ (fun v => number_field_evaluation_estimate M (Φ v) i) D := by
    intro i
    have h := ((hA2 g M 𝒯 hL).2.2.2.2.2.2.2 1 (X i) (isHomogeneous_X ℂ i)).integral_of_derivation_valuation_bounds
    have h' : witt_function_condition (fun τ' : WittCoordinateLift g => number_field_evaluation_estimate M τ' i) := by simpa only [eval_X] using h
    exact h_loc_23680 _ h'
  have h_diff_41 : Differentiable ℂ (fun w : Fin (dyadic_quadratic_valuation_bound 𝔩 τ + 1) → ℂ => Fin.tail w) :=
    differentiable_pi.2 fun i => differentiable_apply i.succ
  have hdiff : DifferentiableOn ℂ
      (fun w : Fin (dyadic_quadratic_valuation_bound 𝔩 τ + 1) → ℂ => (1 + w 0) • number_field_evaluation_estimate M (Φ (Fin.tail w))) (Metric.ball 0 r) := by
    refine differentiableOn_pi.2 fun i => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    refine DifferentiableOn.mul ((differentiable_apply 0).const_add 1).differentiableOn ?_
    exact (h_loc_21932 i).comp h_diff_41.differentiableOn htail
  obtain ⟨j, hj⟩ := h_le_5034 (dyadic_quadratic_valuation_bound 𝔩 τ + 1) (FiniteRelationWitnesses g M) _ r hr hdiff (h_loc_14159 1 one_ne_zero)
  refine ⟨j 0, fun i => j i.succ, ?_, ?_⟩
  · by_contra h
    push Not at h
    refine X_ne_zero (R := ℂ) (0 : Fin (dyadic_quadratic_valuation_bound 𝔩 τ + 1)) (hj _ fun w hw => ?_)
    simp only [eval_X, Pi.smul_apply, smul_eq_mul]
    rw [h _ (hsub (hmem w hw)), mul_zero]
  · intro R hR
    by_contra h0
    obtain ⟨H, h_ne_zero_173, hH⟩ := exists_homogenization_eval h0
    refine h_ne_zero_173 (hj H fun w hw => hH _ fun hz => ?_)
    simp only [Pi.smul_apply, smul_eq_mul] at hz ⊢
    have hw0 : 1 + w 0 ≠ 0 := left_ne_zero_of_mul hz
    have hx0 : number_field_evaluation_estimate M (Φ (Fin.tail w)) (j 0) ≠ 0 := right_ne_zero_of_mul hz
    have wed_100 := (MvPolynomial.mem_vanishingIdeal_iff.1 hR) _
      ⟨Φ (Fin.tail w), ⟨hsub (hmem w hw), hx0⟩, rfl⟩
    have hv' : eval (F.exists_intermediate_field_with_indep_generators (number_field_evaluation_estimate M) (j 0) (Φ (Fin.tail w)) ∘ fun i => j i.succ) R = 0 := by
      rw [← eval_rename]
      exact wed_100
    refine Eq.trans (congrArg (fun y => eval y R) (funext fun i => ?_)) hv'
    simp only [Function.comp_apply, F.exists_intermediate_field_with_indep_generators]
    exact mul_div_mul_left _ _ hw0

private lemma coordinate_field_of_root_pairing (hL2 : nondegenerate_matrix_conditions) (polynomial_continuity_10 : polynomial_continuity_condition_17) (hA2 : binary_lie_comparison_property) (complex_derivative_eq : root_pairing_trichotomy_2) (matrix_differential_eq : derivative_independence) (h_loc_7128 : local_section_differentiability_condition)
    (h_loc_20418 : differential_regularity_6) (h_le_5034 : object_condition) (h_loc_18327 : smooth_continuity_condition_2) (finite_index_condition_24 : uniform_valuative_condition) (hK1 : F.coordinate_field) (hK2 : F.projective_image_homogenization_principle) (h_loc_5254 : F.zilber_pink_height_conjecture)
    (hL : Sig_100 g M 𝒯) {𝔩 : Lie g} {τ : WittCoordinateLift g} (hN : lie_subspace_compatible 𝔩 τ) :
    dim (level_function_space M) (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ)) = dyadic_quadratic_valuation_bound 𝔩 τ := by
  have hsub := matrix_domain_of_lie_compatibility hL2 polynomial_continuity_10 hA2 complex_derivative_eq matrix_differential_eq h_loc_20418 h_loc_18327 hL hN
  have h_loc_2927 : F.matrix_domain_condition (exi_130 g) (F.exists_valuation_comparison_family (number_field_evaluation_estimate M)) (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ)) := hsub
  have orbit_height := finite_index_condition_24 g M 𝒯 hL
  obtain ⟨c₀, j, hx, hind⟩ := finite_relation_witness_bound_1 hL2 hA2 complex_derivative_eq h_loc_20418 h_le_5034 hL hN
  have hdim := (h_loc_5254 (WittCoordinateLift g) (FiniteRelationWitnesses g M) (exi_130 g) (number_field_evaluation_estimate M) 𝒯 orbit_height).2 _ c₀ h_loc_2927 hx
  have hprime := (((hK2 (WittCoordinateLift g) (FiniteRelationWitnesses g M) (exi_130 g) (number_field_evaluation_estimate M) 𝒯 orbit_height).2 c₀).1 _ h_loc_2927 hx).1
  have hrank := (hK1 (FiniteRelationWitnesses g M) _ hprime).1
  change F.dim (exi_130 g) (F.exists_valuation_comparison_family (number_field_evaluation_estimate M)) _ = _
  rw [hdim]
  refine le_antisymm ?_ ((hrank _).2 ⟨j, hind⟩)
  by_contra hlt
  obtain ⟨j', hj'⟩ := (hrank (dyadic_quadratic_valuation_bound 𝔩 τ + 1)).1 (Nat.succ_le_of_lt (not_le.1 hlt))
  exact homogeneous_saturation_of_signed_level_set hA2 h_loc_7128 hL hN c₀ j' hj'

end SiegelGeometry

theorem SiegelGeometry.DifferentialMatrices.siegel_height_bound : SiegelGeometry.nondegenerate_matrix_conditions → SiegelGeometry.polynomial_continuity_condition_17 → SiegelGeometry.binary_lie_comparison_property → SiegelGeometry.root_pairing_trichotomy_2 → SiegelGeometry.derivative_independence → SiegelGeometry.local_section_differentiability_condition → SiegelGeometry.differential_regularity_6 → SiegelGeometry.object_condition → SiegelGeometry.smooth_continuity_condition_2 → SiegelGeometry.uniform_valuative_condition → SiegelGeometry.F.coordinate_field → SiegelGeometry.F.projective_image_homogenization_principle → SiegelGeometry.F.zilber_pink_height_conjecture → SiegelGeometry.multivariate_polynomial_system_condition := by
  intro hL2 polynomial_continuity_10 hA2 complex_derivative_eq matrix_differential_eq h_loc_7128 h_loc_20418 h_le_5034 h_loc_18327 finite_index_condition_24 hK1 hK2 h_loc_5254 g M 𝒯 hL
  exact ⟨fun 𝔩 τ hN => ⟨SiegelGeometry.matrix_domain_of_lie_compatibility hL2 polynomial_continuity_10 hA2 complex_derivative_eq matrix_differential_eq h_loc_20418 h_loc_18327 hL hN,
      SiegelGeometry.coordinate_field_of_root_pairing hL2 polynomial_continuity_10 hA2 complex_derivative_eq matrix_differential_eq h_loc_7128 h_loc_20418 h_le_5034 h_loc_18327 finite_index_condition_24 hK1 hK2 h_loc_5254 hL hN⟩,
    fun 𝔩 τ hN => SiegelGeometry.zero_product_on_auxiliary_sequence hA2 complex_derivative_eq matrix_differential_eq h_loc_20418 hL hN⟩
