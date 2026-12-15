import P.SpanInsertOnePowMono_M14249

namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V Polynomial WithZero
open scoped Classical LaurentSeries

namespace LaurentPolynomialSupport
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem translation_invariant_forms_map {A : Type} [CommRing A] [Algebra K A] (J : L →ₐ[K] A) {n : ℕ} {u : L} {c : Fin n → K}
    {q : Fin n → Fin n → Fin n → K} {w : Fin n → L} (h : TranslationInvariantForms u c q w) : TranslationInvariantForms (J u) c q fun i => J (w i) :=
  fun i => by simpa only [map_add, map_mul, map_sum, map_smul, AlgHom.commutes] using congrArg J (h i)

theorem sum_mem_pow_bound {u : L} {G : Finset L} (c : L → K[X]) :
    ∑ g ∈ G, aeval u (c g) * g ∈ gen (⊤ : Subring K) ((insert u G : Finset L) : Set L) := by
  refine Subring.sum_mem _ fun g hg => Subring.mul_mem _ ?_ (coordinate_mem_generated_field (by simp [hg]))
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ (algebra_map_mem_gen_1 trivial) (Subring.pow_mem _ (coordinate_mem_generated_field (by simp)) _)

theorem exists_larger_reduced_system [IsAlgClosed K] [Mie_100 K L] {x : PadicComplexValuation K L} {u z : L} (hu : x.valuation_pow_degree_le_of_total_degree_le u = 1) (hz : x.1 z ≤ 1) :
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), z ∈ Set.range w ∧ (∀ i, x.1 (w i) ≤ 1) ∧
      TranslationInvariantForms u (fun i => x.ev (w i)) q w := by
  have u0 : u ≠ 0 := fun e => by simp [e, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at hu
  have unflatten_column : x.1 u = exp (-1) := by rw [x.valuation_eq_exp_neg_valuation_exponent u0, hu]
  have u1 : x.1 u ≤ 1 := ((x.valuation_factor_pos_of_finite u0).1 (by omega)).le
  obtain ⟨G, hG⟩ := exists_polynomial_fraction_unit_denominator (transcendental_of_order_one x hu) (separable_of_uniformizer x hu)
  obtain ⟨g1, g2⟩ := hG x u1
  refine (RelativeLieSpan.presentation_relation (x := x) (R := ⊤) (O := x.1.integer) u0
    (fun y hy => ⟨hy, trivial⟩) (fun y hy => ?_) (insert u G) (gen_mono_of_span_le.2 ⟨fun a _ => valuation_algebra_map_le_one_3 x a, fun y hy => ?_⟩)
    (fun y hy => ?_) {z} (fun y hy => by rw [Finset.mem_singleton.1 hy]; exact hz)).imp
      fun n ⟨w, q, a, b, _, c⟩ => ⟨w, q, a (by simp), b, c⟩
  · have e : x.1 (integral_mul_sum_sub_pow_eq_zero x y) < 1 := x.from_spec_eval_of_is_affine_open hy
    change x.1 (integral_mul_sum_sub_pow_eq_zero x y / u) ≤ 1
    rcases eq_or_ne (integral_mul_sum_sub_pow_eq_zero x y) 0 with e0 | e0
    · simp [e0]
    · have := (x.valuation_factor_pos_of_finite e0).2 e
      rw [map_div₀, unflatten_column, x.valuation_eq_exp_neg_valuation_exponent e0, ← exp_sub, ← exp_zero, exp_le_exp]
      omega
  · rcases Finset.mem_insert.1 hy with rfl | hy
    exacts [u1, g1 y hy]
  · obtain ⟨c, c', a, b⟩ := g2 y hy
    refine ⟨_, sum_mem_pow_bound c', fun e => by simp [e] at a, ?_, ?_⟩
    · change x.1 _ ≤ 1
      rw [map_inv₀, a, inv_one]
    · rw [mul_comm, b]; exact sum_mem_pow_bound c

end LaurentPolynomialSupport

theorem analytic_regularity_of_system (h : SpanSystemHypotheses) : FiniteSpanBounds.analytic_regularity_hypothesis_2 := by
  intro K L _ _ _ _ _ _ x u J blo_104 z
  obtain ⟨e1, e2⟩ := h.finite_span_bound_2 K L x u
  have hu := e1.2 ⟨J, blo_104⟩
  have e := e2 J blo_104
  have hz : x.1 (z * u ^ log (x.1 z)) ≤ exp 0 := ((e _).1 0).2 fun l hl => by
    rw [← sub_add_cancel l (log (x.1 z)), (e z).2.2]
    exact ((e z).1 (log (x.1 z))).1 (le_exp_of_log_le le_rfl) _ (by omega)
  obtain ⟨n, w, q, ⟨i, hi⟩, b, c⟩ := LaurentPolynomialSupport.exists_larger_reduced_system hu hz
  have c' := LaurentPolynomialSupport.translation_invariant_forms_map J c
  rw [blo_104.1] at c'
  obtain ⟨s, s1, s2⟩ : ∃ s : Finset K, (∀ i, x.ev (w i) ∈ s) ∧ ∀ i a a', q i a a' ∈ s :=
    ⟨Finset.univ.image (fun i => x.ev (w i)) ∪ Finset.univ.image fun p : Fin n × Fin n × Fin n => q p.1 p.2.1 p.2.2,
      fun i => Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩),
      fun i a a' => Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, a, a'), Finset.mem_univ _, rfl⟩)⟩
  have m := (h.finite_span_bound_1 K n 1 1 _ q _ one_pos c' fun i l hl => ((e (w i)).1 0).1 (b i) l (by omega)).1
    (Subfield.closure (s : Set K)).toSubring (by simp)
    (fun i => by rw [Nat.cast_one, one_mul]; exact Subfield.subset_closure (s1 i))
    (fun i a a' => by rw [Nat.cast_one, one_mul]; exact Subfield.subset_closure (s2 i a a')) i
  refine ⟨s, fun l => ?_⟩
  rw [← (e z).2.2 (log (x.1 z)), ← hi]
  rcases eq_or_ne (l + log (x.1 z)) 0 with analytic_at_of_local_condition | analytic_at_of_local_condition
  · have := (e (w i)).2.1 0 (b i)
    rw [neg_zero, zpow_zero, mul_one] at this
    rw [analytic_at_of_local_condition, this]
    exact Subfield.subset_closure (s1 i)
  · exact m _ analytic_at_of_local_condition

end w_arith.UniformTestBounds.FiniteSpanBounds
