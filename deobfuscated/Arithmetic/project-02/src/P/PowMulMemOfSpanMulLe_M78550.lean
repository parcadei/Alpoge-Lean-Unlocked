import P.ModelLiftingPrinciples_M55303

namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open CategoryTheory AlgebraicGeometry witt_homogeneous_certificate SchemeFamilyOverRationals IntermediateField

namespace field_relation_of_valuation
variable {E K : Type} [Field E] [Field K] [Algebra E K] {W W' : ValuationSubring K} {s s' : K} {a a' : E}

theorem pow_mul_mem_of_span_mul_le (o : Over E W) (h : W.valuation (s - algebraMap E K a) < 1) : s ∈ W := by
  simpa using add_mem ((W.valuation_le_one_iff _).1 h.le) (o a)

theorem mul (o : Over E W) (h : W.valuation (s - algebraMap E K a) < 1) (h' : W.valuation (s' - algebraMap E K a') < 1) :
    W.valuation (s * s' - algebraMap E K (a * a')) < 1 := by
  rw [show s * s' - algebraMap E K (a * a') = s * (s' - algebraMap E K a') + algebraMap E K a' * (s - algebraMap E K a) by
    rw [map_mul]; ring]
  refine W.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (pow_mul_mem_of_span_mul_le o h))).trans_lt h',
    (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (o _))).trans_lt h]

theorem not_valuation_lt_one_of_inv_mem (n : s ≠ 0) (h : s⁻¹ ∈ W) : ¬ W.valuation s < 1 := fun e => by
  have := (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 h)).trans_lt e
  rw [← map_mul, inv_mul_cancel₀ n, map_one] at this
  exact this.false

theorem weight_lt_of_boundary_bound (o : Over E W) (h : W.valuation (s - algebraMap E K a) < 1) : W.valuation s < 1 ↔ a = 0 := by
  refine ⟨fun e => by_contra fun n => not_valuation_lt_one_of_inv_mem (W := W) (s := algebraMap E K a) (by simpa using n)
    (by simpa using o a⁻¹) ?_, fun e => by simpa [e] using h⟩
  simpa using W.valuation.map_sub_lt e h

theorem eq (o : Over E W) (o' : Over E W') (S : Set K)
    (h : ∀ s ∈ S, ∃ a, W.valuation (s - algebraMap E K a) < 1 ∧ W'.valuation (s - algebraMap E K a) < 1)
    (l : ∀ f ∈ W', ∃ s ∈ Algebra.adjoin E S, s ≠ 0 ∧ s⁻¹ ∈ W' ∧ s * f ∈ Algebra.adjoin E S) : W = W' := by
  have H : ∀ s ∈ Algebra.adjoin E S, ∃ a, W.valuation (s - algebraMap E K a) < 1 ∧
      W'.valuation (s - algebraMap E K a) < 1 := fun s hs => by
    induction hs using Algebra.adjoin_induction with
    | mem s hs => exact h s hs
    | algebraMap a => exact ⟨a, by simp, by simp⟩
    | add s s' _ _ h h' =>
      obtain ⟨a, h1, h2⟩ := h
      obtain ⟨a', shifted_commutator_sandwich_eq_zero, mul_106⟩ := h'
      refine ⟨a + a', ?_⟩
      rw [map_add, add_sub_add_comm]
      exact ⟨W.valuation.map_add_lt h1 shifted_commutator_sandwich_eq_zero, W'.valuation.map_add_lt h2 mul_106⟩
    | mul s s' _ _ h h' =>
      obtain ⟨a, h1, h2⟩ := h
      obtain ⟨a', shifted_commutator_sandwich_eq_zero, mul_106⟩ := h'
      exact ⟨a * a', mul o h1 shifted_commutator_sandwich_eq_zero, mul o' h2 mul_106⟩
  have k : ∀ f ∈ W', f ∈ W ∧ (W'.valuation f < 1 → W.valuation f < 1) := fun f hf => by
    obtain ⟨s, hs, n, u, r⟩ := l f hf
    obtain ⟨a, h1, h2⟩ := H s hs
    obtain ⟨c, shifted_commutator_sandwich_eq_zero, mul_106⟩ := H _ r
    have e : W.valuation (s * f) = W.valuation f := by
      rw [map_mul, le_antisymm ((W.valuation_le_one_iff _).2 (pow_mul_mem_of_span_mul_le o h1))
        (le_of_not_gt fun e => not_valuation_lt_one_of_inv_mem n u ((weight_lt_of_boundary_bound o' h2).2 ((weight_lt_of_boundary_bound o h1).1 e))), one_mul]
    rw [← W.valuation_le_one_iff, ← e, W.valuation_le_one_iff]
    refine ⟨pow_mul_mem_of_span_mul_le o shifted_commutator_sandwich_eq_zero, fun v => (weight_lt_of_boundary_bound o shifted_commutator_sandwich_eq_zero).2 ((weight_lt_of_boundary_bound o' mul_106).1 ?_)⟩
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W'.valuation_le_one_iff _).2 (pow_mul_mem_of_span_mul_le o' h2))).trans_lt v
  refine le_antisymm (fun g hg => by_contra fun n => ?_) fun f hf => (k f hf).1
  have symmetric_shear_conjugation : g ≠ 0 := by rintro rfl; exact n (zero_mem _)
  refine not_valuation_lt_one_of_inv_mem (inv_ne_zero symmetric_shear_conjugation) (by rwa [inv_inv]) ((k _ ((W'.mem_or_inv_mem g).resolve_left n)).2 ?_)
  rw [← W'.valuation_le_one_iff, not_le] at n
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ n

end field_relation_of_valuation

theorem field_relation_of_valuation : global_bound_condition_1 := by
  intro b Φ E _ _ φ
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := b.witt_field_condition E φ.C
  obtain ⟨r1, r2⟩ := b.log_data _ _ φ.i
  obtain ⟨⟨τ, hτ, -⟩, e, he⟩ := b.dedekind_domain_data_1 E φ.C
  have back : ∀ (x : φ.C.FieldValuedPoint) W, W.toSubring = localRing_1 x.exists_balanced_affine_rescaling → Specialises_1 φ.q W (x.1 ≫ φ.i) := fun x W h => by
    refine ⟨fun a => h.ge (p2 a _), fun f a hf => ?_⟩
    obtain ⟨f', h1, -, -, h2⟩ := r2 x.exists_balanced_affine_rescaling f (hf.imp fun _ e => e.1)
    exact ⟨f', h1, ((b.frobenius_lift_approximation E φ.C _ W h).1 _).1 ((projection_eq_of_bracket_eq_zero x f' a).1 ((h2 E x.1 a rfl).1 hf))⟩
  refine ⟨⟨by rw [Category.assoc, φ.isPullback.w, ← Category.assoc, p1], ?_, ⟨⟨τ, hτ⟩⟩, (b.witt_number_field_valuation Φ E φ).2⟩,
    fun x y h => Subtype.ext (φ.isPullback.hom_ext h (by rw [x.2, y.2])), fun p => ⟨fun h =>
      ⟨⟨φ.isPullback.lift p (𝟙 _) (by rw [h, Category.id_comp]), φ.isPullback.lift_snd _ _ _⟩,
        φ.isPullback.lift_fst _ _ _⟩, ?_⟩, fun x W => ⟨fun h => ?_, back x W⟩⟩
  · obtain ⟨χ, hχ⟩ := Φ.exists_siegel_combination_matrix (combine_projector_height_bounds φ.q)
    obtain ⟨t, ρ, h⟩ := (b.algebra_condition_3 Φ E φ χ.toFinitePadicDifferentialData).1 hχ
    rw [eq_top_iff, ← ((b.algebra_condition_3 Φ E φ χ.toFinitePadicDifferentialData).2 t ρ h).1.2]
    exact adjoin.mono _ _ _ (by rintro _ ⟨a, rfl⟩; exact ⟨_, h.2.2 a⟩)
  · rintro ⟨x, rfl⟩
    rw [Category.assoc, φ.isPullback.w, ← Category.assoc, x.2, Category.id_comp]
  obtain ⟨χ, hχ⟩ := Φ.exists_siegel_combination_matrix (φ.i x.exists_balanced_affine_rescaling)
  have g : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ χ.U := (genericPoint_specializes x.exists_balanced_affine_rescaling).mem_open (φ.i ⁻¹ᵁ χ.U).2 hχ
  obtain ⟨t, ρ, k⟩ := (b.algebra_condition_3 Φ E φ χ.toFinitePadicDifferentialData).1 (r1.symm.subst (motive := (· ∈ χ.U)) g)
  obtain ⟨-, shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := (b.algebra_condition_3 Φ E φ χ.toFinitePadicDifferentialData).2 t ρ k
  have h' := back x _ (he x.exists_balanced_affine_rescaling).1
  obtain ⟨ψ, hψ, -⟩ := (b.dedekind_integrality Φ.X _ φ.q).1
  have un : ∀ f z z', has_rational_function_value φ.q f z → has_rational_function_value φ.q f z' → z = z' := fun f z z' h h' =>
    ((hψ _ _).1 h).2.symm.trans ((hψ _ _).1 h').2
  rw [field_relation_of_valuation.eq h.1 h'.1 (Set.range ρ) ?_ fun f hf => ?_, (he _).1]
  · rintro _ ⟨c, rfl⟩
    obtain ⟨d, hd⟩ := ((b.witt_integrality Φ.X).2.2 _ χ.mem c _ hχ).1
    obtain ⟨w, tez_100, twm_100⟩ := h.2 (χ.ι c) _ ⟨d, hd, rfl⟩
    obtain ⟨w', analytic_tensor_entry, invariant_period_coefficient⟩ := h'.2 (χ.ι c) _ ⟨d, hd, rfl⟩
    exact ⟨_, un _ _ _ tez_100 (k.2.2 c) ▸ twm_100, un _ _ _ analytic_tensor_entry (k.2.2 c) ▸ invariant_period_coefficient⟩
  · obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := ((b.sections' E φ.C.X φ.C.hom _ g).2.2 shifted_commutator_sandwich_eq_zero).1 x.exists_balanced_affine_rescaling hχ f ((he _).1.le hf)
    exact ⟨s, mul_106.ge s1, s2, (he _).1.ge mul_vec_eq_zero_of_det_ne_zero, mul_106.ge determinant_product_equations_of_pos⟩

end w_arith.SmoothCurve_1.CyclicInvariantDivisor
