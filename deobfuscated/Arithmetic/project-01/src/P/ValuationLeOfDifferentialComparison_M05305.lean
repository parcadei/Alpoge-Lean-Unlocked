import P.ThetaLevelHypotheses_M72019
import P.PowDvdOfMemSupSpan_M95212
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.K
open MvPolynomial Module
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)
open ValuedFieldExtensions_6.D ValuedFieldExtensions_6.spanning_family_vanishing_criterion Set
open IntermediateField (adjoin subset_adjoin)
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra base_field Ω]
theorem valuation_le_of_differential_comparison (Φ : E291425.DifferentialLieComparison base_field N) (η : Fin N → Ω) (O : ValuationSubring Ω) (hO : Over base_field O) (r : Ω) (B : O.ValueGroup)
    (h : ∀ i, O.valuation (r * Φ.cont_diff_at_complex_linear_apply (rational_matrix_bound_base η) i) ≤ B) (s : Fin N) {j : ℕ} (hj : j ≤ Φ.d) : O.valuation (r * η s ^ j) ≤ B := by
  obtain ⟨m, q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := E291425.exists_homogeneous_power_certificate Φ.F Φ.d Φ.hom Φ.common_zero_eq_zero
  obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (rational_matrix_bound_base η i)
  change sup_coordinate_valuation O (rational_matrix_bound_base η) = _ at e
  have FreeGradedGenerators : 1 ≤ sup_coordinate_valuation O (rational_matrix_bound_base η) := (map_one O.valuation).ge.trans (valuation_le_sup_1 O (rational_matrix_bound_base η) 0)
  have k : O.valuation (r * aeval (rational_matrix_bound_base η) (∑ l, q i l * Φ.F l)) ≤ sup_coordinate_valuation O (rational_matrix_bound_base η) ^ m * B := by
    rw [map_sum, Finset.mul_sum]
    refine O.valuation.map_sum_le fun l _ => ?_
    rw [map_mul (aeval _), mul_left_comm, map_mul]
    exact mul_le_mul' ((finite_place_sum_of_total_degree_le _ (bracket_quadratic_form_le i l).totalDegree_le O hO).trans_eq (by rw [max_eq_right FreeGradedGenerators])) (h l)
  rw [definable_formula_exists_arrays, map_pow, aeval_X, map_mul, map_pow, ← e, pow_add, mul_left_comm] at k
  rw [map_mul, map_pow]
  exact (mul_le_mul' le_rfl ((pow_le_pow_left' (valuation_le_sup_1 O (rational_matrix_bound_base η) s.succ) j).trans (pow_le_pow_right' FreeGradedGenerators hj))).trans
    (le_of_mul_le_mul_left k (pow_pos (zero_lt_one.trans_le FreeGradedGenerators) m))
theorem degree_le_of_valuation_bounds {κ : Type} [Field κ] [Algebra κ Ω] {x y u : Ω} (hx : Transcendental κ x) (hy : y ≠ 0) {d : ℕ}
    (h : ∀ O : ValuationSubring Ω, Over κ O → ∀ j ≤ d, O.valuation (y * x ^ j) ≤ max 1 (O.valuation u)) :
    d ≤ (adjoin κ (range ![u])).relfinrank (adjoin κ (range ![u] ∪ range fun j : Fin (d + 1) => y * x ^ (j : ℕ))) := by
  obtain ⟨c, hc⟩ := exists_rank_bound_of_valuation_le (k := κ) ![u] (fun j : Fin (d + 1) => y * x ^ (j : ℕ)) fun O hO =>
    Finset.sup_le fun j _ => (h O hO j j.is_le).trans (max_le_max le_rfl (valuation_le_sup_1 O ![u] 0))
  generalize (adjoin κ (range ![u])).relfinrank (adjoin κ (range ![u] ∪ range fun j : Fin (d + 1) => y * x ^ (j : ℕ))) = Δ at hc ⊢
  have li : LinearIndependent κ fun n : ℕ => x ^ n := by
    simpa [Function.comp_def] using (Polynomial.basisMonomials κ).linearIndependent.map' (Polynomial.aeval x).toLinearMap
      (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hx))
  have key : ∀ a, (a + 1) * d ≤ Δ * (a + 1 + c + 1) := fun a => by
    have exists_square_decomposition_of_quartic := (li.comp (fun p : Fin (a + 1) × Fin d => (finProdFinEquiv p : ℕ))
      (Fin.val_injective.comp finProdFinEquiv.injective)).map' (LinearMap.mulLeft κ (y ^ (a + 1)))
        (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (pow_ne_zero _ hy)))
    have := (rank_span exists_square_decomposition_of_quartic).ge.trans ((Submodule.rank_mono (Submodule.span_mono (by
      rintro _ ⟨⟨p, j⟩, rfl⟩
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le p.is_le
      refine ⟨X j.castSucc * X (Fin.last d) ^ (p : ℕ) * X 0 ^ e, ((totalDegree_mul _ _).trans (add_le_add
        (totalDegree_mul _ _) le_rfl)).trans (by simp only [totalDegree_X, totalDegree_X_pow]; omega), ?_⟩
      simp only [Function.comp, LinearMap.mulLeft_apply, map_mul, map_pow, aeval_X, finProdFinEquiv_apply_val,
        Fin.val_castSucc, Fin.val_last, Fin.val_zero]
      rw [show y ^ (a + 1) = y ^ (p + e + 1) by rw [← he]]; ring))).trans (hc (a + 1)))
    rw [Cardinal.mk_range_eq _ exists_square_decomposition_of_quartic.injective, Cardinal.mk_fintype, Nat.cast_le, Nat.choose_one_right] at this
    simpa using this
  have := key (Δ * (c + 1))
  by_contra! n
  nlinarith [Nat.mul_le_mul_left (Δ * (c + 1) + 1) n]
theorem height_bound_of_valuation_bound (int : intermediate_field_valuation_bound_6) : height_bound_condition_3 := fun N => by
  classical
  obtain ⟨c, int⟩ := int (Fin N ⊕ Fin N) (Fin N ⊕ Fin N)
  refine ⟨(c + 1) * Fintype.card (Fin N ⊕ Fin N), fun T S Φ Ω _ _ _ ξ η E h d n t m al mul_idempotent_both ⟨l₀, h₀⟩ => ?_⟩
  have fr : ∀ i, Φ.cont_diff_at_complex_linear_apply (rational_matrix_bound_base η) i = rational_matrix_bound_base (arithmeticAction_1 Φ η) i * den Φ η := fun i => by
    cases i using Fin.cases
    exacts [(one_mul _).symm, (div_mul_cancel₀ _ n).symm]
  have prime_ideal_matrix_lift : range (arithmeticAction_1 Φ η) ⊆ is_algebraic_of_mem_adjoin_1 (range η) := range_subset_iff.2 fun l => is_closed_adjoint_algebra
    (arithmetic_action_mem_orbit (a := η) (fun s => subset_adjoin _ _ (mem_range_self s)) (fun _ => Φ) 0 1 l)
  generalize arithmeticAction_1 Φ η = ζ at t mul_idempotent_both h₀ fr prime_ideal_matrix_lift
  obtain ⟨A, -, hA⟩ := (toFinite {A : Set (Fin N) | ¬ range ζ ⊆ is_algebraic_of_mem_adjoin_1 (range ξ ∪ ζ '' A)}).exists_le_maximal (a := ∅)
    fun k => h₀ (mem_closure_iff_is_algebraic.1 (by simpa using k (mem_range_self l₀)))
  obtain ⟨l, hl⟩ := not_forall.1 (mt range_subset_iff.2 hA.1)
  have h1 : range ζ ⊆ is_algebraic_of_mem_adjoin_1 (range ξ ∪ ζ '' insert l A) := by_contra fun k =>
    hl (mem_period_sub_iff _ (.inr ⟨l, hA.2 k (subset_insert _ _) (mem_insert _ _), rfl⟩))
  obtain ⟨s, hs⟩ : ∃ s, η s ∉ is_algebraic_of_mem_adjoin_1 (E ∪ ζ '' A) := not_forall.1 fun k => hl (intertwining_locus_mono (union_subset
    (fun x hx => subspace_divisor_of_le subset_union_left (mem_closure_iff_is_algebraic.2 (al x hx))) (subset_union_right.trans (mem_period_sub_iff _)))
      (intertwining_locus_mono (range_subset_iff.2 k) (prime_ideal_matrix_lift (mem_range_self l))))
  have hx : Transcendental (adjoin base_field (E ∪ ζ '' A)) (η s) := fun k =>
    hs (mem_closure_iff_is_algebraic.2 (IntermediateField.isAlgebraic_adjoin_iff.1 k))
  have analytic_condition_on_extension : E ≤ adjoin base_field (E ∪ ζ '' A) := fun x hx => subset_adjoin _ _ (.inl hx)
  obtain ⟨e, e1, e2⟩ : ∃ e : Fin N ⊕ Fin N → Fin N ⊕ Fin N, range (Sum.elim ξ ζ) ⊆ is_algebraic_of_mem_adjoin_1 (range (Sum.elim ξ ζ ∘ e)) ∧
      ∀ i, Sum.elim ξ ζ (e i) ∈ adjoin base_field (E ∪ ζ '' A) ∨ Sum.elim ξ ζ (e i) = ζ l := by
    refine ⟨Sum.map id fun i => if i ∈ A then i else l, ?_, ?_⟩
    · rw [Sum.elim_comp_map, Sum.elim_range, Sum.elim_range]
      refine union_subset (subset_union_left.trans (mem_period_sub_iff _)) (h1.trans (subspace_divisor_of_le (union_subset_union_right _ ?_)))
      rintro _ ⟨i, rfl | hi, rfl⟩
      · exact ⟨i, by simp⟩
      · exact ⟨i, by simp [hi]⟩
    · rintro (i | i)
      · exact .inl (analytic_condition_on_extension (m i))
      · by_cases k : i ∈ A
        · exact .inl (subset_adjoin _ _ (.inr ⟨i, k, by simp [k]⟩))
        · exact .inr (by simp [k])
  generalize adjoin base_field (E ∪ ζ '' A) = κ at hx analytic_condition_on_extension e2
  obtain ⟨r, -, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := int T S Ω _ e 1 h d t (fun i => mem_closure_iff_is_algebraic.1 (e1 ⟨i, rfl⟩)) (by simp) (by simp)
  have padic_field_derivation : 0 < T ^ (c + 1) := by positivity
  have D1 : T ^ c ≤ T ^ (c + 1) := ackermann_iterate_bound h (by omega)
  have D2 : T ≤ T ^ (c + 1) := Nat.le_self_pow (by omega) T
  rw [pow_mul]
  generalize T ^ (c + 1) = D at padic_field_derivation D1 D2
  haveI : IsScalarTower base_field (adjoin κ (range ![ζ l ^ D])) Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨f1, f2⟩ := parametric_polynomial_of_integral_coordinates padic_field_derivation (fun q a => (d q a).trans D2) (fun i => X (e i) ^ D) (fun i => (totalDegree_X_pow _ _).le) t
    (fun i => mem_closure_iff_is_algebraic.1 (intertwining_locus_mono (range_subset_iff.2 fun a => mem_closure_iff_is_algebraic.2 (IsAlgebraic.of_pow padic_field_derivation (mem_closure_iff_is_algebraic.1
      (mem_period_sub_iff _ (mem_range.2 ⟨a, by simp⟩))))) (e1 ⟨i, rfl⟩))) (adjoin κ (range ![ζ l ^ D])) fun a => by
      rw [map_pow, aeval_X]
      rcases e2 a with k | k
      · exact ⟨⟨_, IntermediateField.algebraMap_mem _ (⟨_, pow_mem k D⟩ : κ)⟩, rfl⟩
      · exact ⟨⟨_, subset_adjoin _ _ (mem_range_self (f := ![ζ l ^ D]) 0)⟩, by rw [k]; rfl⟩
  refine (degree_le_of_valuation_bounds (u := ζ l ^ D) hx (div_ne_zero r2 n) fun O hO j hj => ?_).trans (le_trans ?_ f2)
  · have o : Over base_field O := fun a => hO (algebraMap base_field κ a)
    have v1 : max 1 (sup_coordinate_valuation O (Sum.elim ξ ζ ∘ e)) ^ T ^ c ≤ max 1 (O.valuation (ζ l ^ D)) := by
      refine (pow_le_pow_left' (b := max 1 (O.valuation (ζ l))) (max_le (le_max_left _ _) (Finset.sup_le fun a _ => ?_)) _).trans
        ((pow_le_pow_right' (le_max_left _ _) D1).trans ?_)
      · rcases e2 a with k | k
        · exact le_max_of_le_left ((O.valuation_le_one_iff _).2 (hO ⟨_, k⟩))
        · exact le_max_of_le_right (congrArg O.valuation k).le
      · rcases le_total 1 (O.valuation (ζ l)) with k | k <;> simp [k]
    refine valuation_le_of_differential_comparison Φ η O o _ _ (fun i => le_trans ?_ v1) s hj
    rw [fr, mul_comm (rational_matrix_bound_base ζ i), ← mul_assoc, div_mul_cancel₀ _ n]
    cases i using Fin.cases
    · simpa [rational_matrix_bound_base] using mul_pow_add_sq_le O o
    · exact add_le_mul_add_div (.inr _) O o
  · rw [IntermediateField.relfinrank_eq_finrank_of_le (IntermediateField.adjoin.mono _ _ _ subset_union_left)]
    refine IntermediateField.finrank_le_of_le_right ?_
    have prime_ideal_matrix_lift : ∀ i, Sum.elim ξ ζ i ∈ ((adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ))).restrictScalars
      κ).restrictScalars base_field := fun i => (IntermediateField.mem_restrictScalars base_field).2
        ((IntermediateField.mem_restrictScalars κ).2 (subset_adjoin _ _ (mem_range_self i)))
    generalize adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ)) = G at prime_ideal_matrix_lift
    have h_mem_878 : ∀ i, η i ∈ (G.restrictScalars κ).restrictScalars base_field := fun i => sup_le (fun x hx =>
      (G.restrictScalars κ).algebraMap_mem ⟨x, analytic_condition_on_extension hx⟩) (IntermediateField.adjoin_le_iff.2
        (range_subset_iff.2 fun a => prime_ideal_matrix_lift (.inr a))) (mul_idempotent_both i)
    exact fun x hx => (IntermediateField.adjoin_le_iff (T := G.restrictScalars κ)).2 (union_subset
      (fun y hy => G.algebraMap_mem ⟨y, subset_adjoin _ _ hy⟩) (range_subset_iff.2 fun j => mul_mem (S := IntermediateField base_field Ω)
        (div_mem (aeval_mem_of_rat_mem (fun a => prime_ideal_matrix_lift (e a)) r) (by rw [den, ← eval_scaled_correction]; exact aeval_mem_of_rat_mem h_mem_878 _)) (pow_mem (h_mem_878 s) _))) hx

end AlgebraicCoordinates_1.K
