import P.WittCoordinateLift_M74378
set_option autoImplicit false
noncomputable section
namespace estimate_le_of_index_le.VanishingIdeal
open MvPolynomial Filter DynamicalSetting_1 Ana_100.A
variable {ι : Type} [Fintype ι] {U Z : Set (ι → ℂ)}

def poly_prime_of_valuation_test (Z : Set (ι → ℂ)) : Ideal (PadicComplexValuation ι) := ⨅ x ∈ Z, RingHom.ker (eval x)
omit [Fintype ι] in
theorem mem_vanishing_ideal_iff_eval_eq_zero {A : PadicComplexValuation ι} : A ∈ poly_prime_of_valuation_test Z ↔ ∀ x ∈ Z, eval x A = 0 := by simp only [poly_prime_of_valuation_test, Ideal.mem_iInf, RingHom.mem_ker]

omit [Fintype ι] in
theorem closed_of_bounded_projection {b : ℕ} (h : BoundedProjectionData b U Z) : Closed_1 U Z := by
  obtain ⟨A, -, e⟩ := h
  exact ⟨Set.range A, e.trans (Set.ext fun x => and_congr_right fun _ => (Set.forall_mem_range (p := fun B => eval x B = 0)).symm)⟩

theorem eventually_bounded_projection (h : Closed_1 U Z) : ∀ᶠ b in atTop, BoundedProjectionData b U Z := by
  obtain ⟨T, e⟩ := h
  obtain ⟨S, hS⟩ : (Ideal.span T).FG := IsNoetherian.noetherian _
  filter_upwards [eventually_ge_atTop S.card, eventually_ge_atTop (S.sup totalDegree)] with b h1 h2
  refine ⟨fun i => if h : (i : ℕ) < S.card then (S.equivFin.symm ⟨i, h⟩).1 else 0, fun i => ?_, e.trans (Set.ext fun x => and_congr_right fun _ =>
    ⟨fun h i => ?_, fun h A hA => ?_⟩)⟩
  · dsimp only
    split_ifs with h
    · exact (Finset.le_sup (f := totalDegree) (S.equivFin.symm ⟨i, h⟩).2).trans h2
    · simp
  · dsimp only
    split_ifs with h'
    · exact (Ideal.span_le (I := RingHom.ker (eval x))).2 h (hS.le (Ideal.subset_span (S.equivFin.symm ⟨i, h'⟩).2))
    · exact map_zero _
  · refine (Ideal.span_le (I := RingHom.ker (eval x))).2 (fun B hB => ?_) (hS.ge (Ideal.subset_span hA))
    have := h ⟨S.equivFin ⟨B, hB⟩, (S.equivFin ⟨B, hB⟩).2.trans_le h1⟩
    simpa using this

theorem eventually_bounded_projection_and_compatibility (ideal_prime_condition_of_absolute_value : eventually_root_algebra_compatible) (op : ∀ x ∈ U, ∃ g : PadicComplexValuation ι, eval x g ≠ 0 ∧ ∀ y, eval y g ≠ 0 → y ∈ U) (h : Irred_1 U Z) : ∀ᶠ b in atTop, BoundedProjectionData b U Z ∧ root_algebra_compatibility b Z := by
  refine (eventually_bounded_projection h.1).and ?_
  obtain ⟨⟨T, e⟩, ⟨x, hx⟩, pr⟩ := h
  obtain ⟨g, symmetric_shear_conjugation, hg⟩ := op x (e.le hx).1
  refine ideal_prime_condition_of_absolute_value ι (poly_prime_of_valuation_test Z) Z ⟨fun t => ?_, fun {A B} m => (pr A B (mem_vanishing_ideal_iff_eval_eq_zero.1 m)).imp mem_vanishing_ideal_iff_eval_eq_zero.2 mem_vanishing_ideal_iff_eval_eq_zero.2⟩ (fun y hy A m => mem_vanishing_ideal_iff_eval_eq_zero.1 m y hy)
    (mem_iInf_of_mem g (mem_iInf_of_mem (fun m => symmetric_shear_conjugation (mem_vanishing_ideal_iff_eval_eq_zero.1 m x hx)) fun y hy =>
      e.ge ⟨hg y hy.2, fun A hA => hy.1 (mem_vanishing_ideal_iff_eval_eq_zero.2 fun z hz => (e.le hz).2 A hA)⟩))
  exact symmetric_shear_conjugation (mem_vanishing_ideal_iff_eval_eq_zero.1 (t.ge (Submodule.mem_top (x := g))) x hx)

theorem exists_complex_lattice_realization (finite_condition_of_controlled_fibers : polynomial_substitution_condition_20) (ideal_prime_condition_of_absolute_value : eventually_root_algebra_compatible) : arithmetic_chart_condition := by
  refine fun N M => ⟨fun Y => ⟨fun b h => ⟨⟨closed_of_bounded_projection h.1, finite_condition_of_controlled_fibers _ b Y h.2.1⟩, h.2.2⟩, fun h => (eventually_bounded_projection_and_compatibility ideal_prime_condition_of_absolute_value (fun x hx => ?_) h.1).mono fun b c => ⟨c.1, c.2, h.2⟩⟩,
    fun Γ => ⟨fun b h => ⟨⟨closed_of_bounded_projection h.1, finite_condition_of_controlled_fibers _ b Γ h.2.1⟩, h.2.2⟩, fun h => (eventually_bounded_projection_and_compatibility ideal_prime_condition_of_absolute_value (fun x hx => ?_) h.1).mono fun b c => ⟨c.1, c.2, h.2⟩⟩,
    fun R h => eventually_bounded_projection h⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact ⟨X i, (eval_X i).trans_ne hi, fun y hy => Function.ne_iff.2 ⟨i, (eval_X i).symm.trans_ne hy⟩⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx.2
    refine ⟨X (.inl i) * X (.inr j), ?_, fun y hy => ?_⟩
    · rw [map_mul, eval_X, eval_X]
      exact mul_ne_zero hi hj
    · rw [map_mul, eval_X, eval_X] at hy
      exact ⟨Function.ne_iff.2 ⟨i, left_ne_zero_of_mul hy⟩, Function.ne_iff.2 ⟨j, right_ne_zero_of_mul hy⟩⟩
end estimate_le_of_index_le.VanishingIdeal
