import P.PowMulMemOfSpanMulLe_M21442
import P.WittCoordinateLift_M64239
import P.ExistsBaseCoordinatesOfGaloisStableLin_M86430
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial IntermediateField Filter E291425
noncomputable section
variable {k Ψ Ω L ι : Type} [Field k] [Field Ψ] [Field Ω] [Field L] [Fintype ι]

theorem exists_finite_valuation_test [IsAlgClosed k] [Algebra k Ω] (E : IntermediateField k Ω) [PerfectField E] (y : ι → Ω) (n : ℕ)
    (hn : trdeg_of_independent_coordinate_polynomials k ((E : Set Ω) ∪ Set.range y) = (n + 1 : ℕ)) : ∃ s : Finset Ω, (∀ a ∈ s, a ∈ E ∧ a ≠ 0) ∧
    ∀ (y' : ι → Ω) (O : ValuationSubring Ω) (D), eval_eq_zero_of_mapped_theta_vanishing E y' = eval_eq_zero_of_mapped_theta_vanishing E y → valuation_relation_condition O y' D →
      Algebra.trdeg k (MvPolynomial ι k ⧸ D) = n → (∀ a ∈ s, O.valuation a = 1) →
      (∃ a ∈ E, a ≠ 0 ∧ O.valuation a ≠ 1) → ∀ a ∈ E ⊔ adjoin k (Set.range y'),
        ∃ (r : ℕ) (b : Ω), b ∈ E ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b :=
  ValuationRestriction_13.exists_finite_valuation_test E y n hn

variable [IsAlgClosed k] [CharZero k]

theorem bound_of_linear_weight [Algebra k Ω] (φ : Ω →ₐ[k] Ω) (a : ι → Ω) (ha : a ≠ 0) (g : Ω) (hg : g ≠ 0) (d : ℕ) (hd : 2 ≤ d)
    [FiniteDimensional (adjoin k (exists_intermediate_field_with_indep_generators a)) Ω]
    (h : ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O (φ ∘ a) = sup_coordinate_valuation O a ^ d * O.valuation g) :
    ∃ (T : DerivationEmbeddingInvariance k) (q : T.ι → Ω) (r : ℕ), T.d = d ∧ 0 < r ∧ adjoin k (exists_intermediate_field_with_indep_generators q) = ⊤ ∧
      (∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) ∧ φ ∘ q = g ^ r • T.cont_diff_at_complex_linear_apply q ∧
      ∀ s : Ω, s ∈ Submodule.span k (Set.range q) ↔
        ∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ sup_coordinate_valuation O a ^ r :=
  frame_valuation_criterion φ a ha g hg d hd h

namespace DerivationEmbeddingInvariance
variable (S : DerivationEmbeddingInvariance k) [Algebra k Ω]
theorem inertia_action_of_finite_order : S.SublatticeShiftAndTailConditions := fun p hp h => absurd (Nat.cast_eq_zero.1 h) hp.ne_zero

theorem conjugate_field_stability {y : S.ι → Ω} (hy : S.GeneralPosition_1 y) (φ : S.exists_bounded_conjugate_fields y →ₐ[k] Ω)
    (hφ : ∀ i, φ ⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = S.cont_diff_at_complex_linear_apply y i) (s : Finset Ω) (hs : ↑s ⊆ (adjoin k (exists_intermediate_field_with_indep_generators y) : Set Ω))
    (hst : ∀ a : S.exists_bounded_conjugate_fields y, (a : Ω) ∈ s → IsAlgebraic (adjoin k (s : Set Ω)) (φ a)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ q ≠ 0 ∧ Q.D ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim y q) ∧ trdeg_of_independent_coordinate_polynomials k (s : Set Ω) + 1 = Q.T.n ∧
      trdeg_of_independent_coordinate_polynomials k (exists_intermediate_field_with_indep_generators q) + 1 = Q.T.n ∧ ∀ a ∈ exists_intermediate_field_with_indep_generators q, IsAlgebraic (adjoin k (s : Set Ω)) a :=
  ValuationExtension_4.conjugate_field_stability S hy φ hφ s hs hst

theorem zero_locus_compatibility [IsAlgClosed Ω] (w : ℕ → S.ι → Ω) (hw : ∀ u, S.power_series_evaluation_condition (w u) ∧ w u ≠ 0 ∧ S.cont_diff_at_complex_linear_apply (w (u + 1)) = w u)
    (h_loc_13536 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → operator_compatibility {u | aeval (w u) P = 0})
    (s : Set ℕ) (hs : ¬ operator_compatibility s) (E : ℕ → IntermediateField k Ω) (m β : ℕ)
    (trace_bound_of_entry_bounds : ∀ u ∈ s, trdeg_of_independent_coordinate_polynomials (E u) (exists_intermediate_field_with_indep_generators (w u)) = m)
    (nonvanishing_on_closed_ball_of_frequently : ∀ u ∈ s, ∀ a ∈ E u ⊔ adjoin k (exists_intermediate_field_with_indep_generators (w u)), IsAlgebraic (E u) a → a ∈ E u)
    (hb : ∀ u ∈ s, ∀ e, Module.rank (E u) (Submodule.span (E u)
      {a | ∃ P : S.R, P.IsHomogeneous e ∧ a = aeval (w u) P}) ≤ ((β * e + m).choose m : ℕ))
    (hle : ∀ b, operator_compatibility {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ operator_compatibility s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (w u) q) ∧ (∀ a ∈ exists_intermediate_field_with_indep_generators q, IsAlgebraic (E u) a) ∧ (S.GeneralPosition_1 (w u) → exists_intermediate_field_with_indep_generators q ⊆ E u) :=
  ValuationExtension_4.zero_locus_compatibility S w hw h_loc_13536 s hs E m β trace_bound_of_entry_bounds nonvanishing_on_closed_ball_of_frequently hb hle
end DerivationEmbeddingInvariance

namespace Quot
variable {S : DerivationEmbeddingInvariance k} (Q : Quot S)
theorem exists_finite_iterate_representatives {x : S.ι → k} (hx : S.point_set_condition x) : ∃ (A : Finset (ℕ × (Q.T.ι → k))) (n₀ : ℕ), (∀ p ∈ A, Q.T.point_set_condition p.2) ∧
    ∀ n ≥ n₀, ∀ q : Q.T.ι → k, q ≠ 0 → Q.D ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (S.cont_diff_at_complex_linear_apply^[n] x) q) →
      ∃ p ∈ A, ∃ (j : ℕ) (c : k), n = p.1 + Q.b * j ∧ q = c • Q.T.cont_diff_at_complex_linear_apply^[j] p.2 :=
  quadratic_scaling_and_torsion_invariance.exists_finite_iterate_representatives Q hx

theorem exists_finite_valuation_test : ∃ C : Set (Ideal S.R), C.Finite ∧ ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : Q.T.ι → Ω)
    (O : ValuationSubring Ω) (D), eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim y q) = Q.D → S.is_metric_interpolant D → D ∉ C → valuation_relation_condition O y D →
    (∃ a ∈ adjoin k (exists_intermediate_field_with_indep_generators q), a ≠ 0 ∧ O.valuation a ≠ 1) →
      valuation_set_relation_1 O (S.exists_bounded_conjugate_fields y) (adjoin k (exists_intermediate_field_with_indep_generators q)) ∧ valuation_set_relation_1 O (adjoin k (exists_intermediate_field_with_indep_generators q)) (S.exists_bounded_conjugate_fields y) :=
  ValuationRestriction_13.exists_finite_exceptional_ideals Q

end Quot

end
end ValuedFieldExtensions_6
