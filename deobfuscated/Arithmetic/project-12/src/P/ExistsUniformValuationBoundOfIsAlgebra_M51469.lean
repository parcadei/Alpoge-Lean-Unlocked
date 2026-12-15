import P.AlgebraicIndependentOfAdjoinEqTop_M93429

noncomputable section
namespace w_arith.BaseValGeom
open w_arith.PolyValuations Classical
namespace prime_valuation_condition_holds_2


theorem valuation_algebra_map_eq_one_of_place_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place_1 K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  refine eq_one_of_both_coordinates_vanish_of_ne_zero ?_ (hu.1 _) (hu.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact hc


theorem generated_function_action {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : FermionicVacuumRelations D z c) {a : PadicAlgCl p} (ha : GeneratedFunctionAlgebra c a) (b : PadicAlgCl p) :
    H.u a (z - algebraMap (PadicAlgCl p) F b) ≠ 0 ∧
      sum_109 (H.u a (z - algebraMap (PadicAlgCl p) F b)) = if b = a then 1 else 0 := by
  obtain ⟨mat_106, h1⟩ := H.place a ha
  have eva_108 : H.u a (z - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
    intro h0
    rw [h0, coordinates_zero.2] at h1
    exact absurd h1 (by norm_num)
  by_cases hb : b = a
  · subst hb
    simp [eva_108, h1]
  · have hlt : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
      refine lt_of_le_of_ne ((le_one_iff_order_nonneg_of_log_zero eva_108 (mat_106.1 _)).2 (by rw [h1]; norm_num)) ?_
      intro h
      rw [h, unit_coordinates_zero.2] at h1
      exact absurd h1 (by norm_num)
    have hc : H.u a (algebraMap (PadicAlgCl p) F (a - b)) = 1 :=
      valuation_algebra_map_eq_one_of_place_1 mat_106 (sub_ne_zero.2 (Ne.symm hb))
    have e : z - algebraMap (PadicAlgCl p) F b =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - b) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact hlt), hc, if_neg hb]
    exact ⟨one_ne_zero, unit_coordinates_zero.2⟩


section rational_scale_bound
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : PolynomialReconstructionConditions l D} {j : A.I}
  {a ρ : PadicAlgCl p} {o : Bool} {w : Valuation F Γ}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem BoundedArithmeticTheta.valuation_bound_of_canonical_data {c σ : K} (h : BoundedArithmeticTheta c a ρ true) (h1 : ‖ρ‖ < ‖σ‖) (h2 : ‖σ‖ < 1) : SmallRangeSequence c a σ := by
  have s0 : 0 < ‖σ‖ := (norm_nonneg _).trans_lt h1
  refine ⟨h.1, norm_pos_iff.1 s0, h2, ?_⟩
  rcases h.1 with hi | rfl
  · exact hi.2.elim (fun e => lt_max_of_lt_right (by simpa [e] using s0)) lt_max_of_lt_left
  · have := h.2.2
    rw [if_pos rfl, norm_zero, max_eq_right (norm_nonneg _)] at this
    exact lt_max_of_lt_right (this.2.trans_lt h1)

theorem RelativeDifferentialPointData.relative_differential_annulus_bound (hw : RelativeDifferentialPointData A j a ρ o w) (h0 : ρ ≠ 0) {g : F} (hg : g ≠ 0) {r x : ℝ} {n : ℤ} (tendsto_inv_pow_at_top_zero : 0 < r)
    (hr : if o then ‖ρ‖ < r else r < ‖ρ‖)
    (wed_100 : ∀ τ : K, min r ‖ρ‖ < ‖τ‖ → ‖τ‖ < max r ‖ρ‖ → SmallRangeSequence (A.c j) a τ ∧ eta_100 ((A.H j).v a τ g) = x + n * Real.log ‖τ‖) :
    eta_100 (w g) = x + n * Real.log ‖ρ‖ ∧ sum_109 (w g) = if o then -n else n := by
  obtain ⟨ε, e, hs⟩ := hw g hg
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h0
  have e1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 e
  cases o
  · have hr : r < ‖ρ‖ := by simpa using hr
    rw [min_eq_left hr.le, max_eq_right hr.le] at wed_100
    have q0 : 0 < ‖ρ‖ / Real.exp ε := by positivity
    have key : ∀ τ : K, max r (‖ρ‖ / Real.exp ε) < ‖τ‖ → ‖τ‖ < ‖ρ‖ →
        x + n * Real.log ‖τ‖ = eta_100 (w g) - sum_109 (w g) * (Real.log ‖ρ‖ - Real.log ‖τ‖) := fun τ t1 t2 => by
      rw [max_lt_iff] at t1
      have l1 := Real.log_lt_log (tendsto_inv_pow_at_top_zero.trans t1.1) t2
      have exists_square_decomposition_of_quartic := Real.log_lt_log q0 t1.2
      rw [Real.log_div p0.ne' (Real.exp_ne_zero _), Real.log_exp] at exists_square_decomposition_of_quartic
      rw [← (wed_100 τ t1.1 t2).2, hs τ (wed_100 τ t1.1 t2).1 (by simpa using t2) (abs_lt.2 ⟨by linarith, by linarith⟩),
        abs_of_neg (by linarith), neg_sub]
    obtain ⟨τ, t1, t2⟩ := exists_padic_norm_between_3 p _ _ (lt_max_of_lt_left tendsto_inv_pow_at_top_zero) (max_lt hr (div_lt_self p0 e1))
    have t0 := (lt_max_of_lt_left tendsto_inv_pow_at_top_zero).trans t1
    obtain ⟨τ', matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := exists_padic_norm_between_3 p _ _ t0 t2
    have shifted_commutator_sandwich_eq_zero := key τ t1 t2
    have mul_106 := key τ' (t1.trans matrix_submodule_bound_combined) integral_base_of_positive_level
    have exi_119 := Real.log_lt_log t0 matrix_submodule_bound_combined
    have : (sum_109 (w g) : ℝ) = n := mul_right_cancel₀ (sub_pos.2 exi_119).ne' (by linarith)
    exact ⟨by rw [this] at shifted_commutator_sandwich_eq_zero; linarith, by simpa using this⟩
  · have hr : ‖ρ‖ < r := by simpa using hr
    rw [min_eq_right hr.le, max_eq_left hr.le] at wed_100
    have key : ∀ τ : K, ‖ρ‖ < ‖τ‖ → ‖τ‖ < min r (‖ρ‖ * Real.exp ε) →
        x + n * Real.log ‖τ‖ = eta_100 (w g) - sum_109 (w g) * (Real.log ‖τ‖ - Real.log ‖ρ‖) := fun τ t1 t2 => by
      rw [lt_min_iff] at t2
      have l1 := Real.log_lt_log p0 t1
      have exists_square_decomposition_of_quartic := Real.log_lt_log (p0.trans t1) t2.2
      rw [Real.log_mul p0.ne' (Real.exp_ne_zero _), Real.log_exp] at exists_square_decomposition_of_quartic
      rw [← (wed_100 τ t1 t2.1).2, hs τ (wed_100 τ t1 t2.1).1 (by simpa using t1) (abs_lt.2 ⟨by linarith, by linarith⟩),
        abs_of_pos (by linarith)]
    obtain ⟨τ, t1, t2⟩ := exists_padic_norm_between_3 p _ _ p0 (lt_min hr (lt_mul_of_one_lt_right p0 e1))
    obtain ⟨τ', matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := exists_padic_norm_between_3 p _ _ p0 t1
    have shifted_commutator_sandwich_eq_zero := key τ t1 t2
    have mul_106 := key τ' matrix_submodule_bound_combined (integral_base_of_positive_level.trans t2)
    have exi_119 := Real.log_lt_log (p0.trans matrix_submodule_bound_combined) integral_base_of_positive_level
    have : (sum_109 (w g) : ℝ) = -n := mul_right_cancel₀ (sub_pos.2 exi_119).ne' (by linarith)
    exact ⟨by rw [this] at shifted_commutator_sandwich_eq_zero; linarith, by rw [if_pos rfl]; exact_mod_cast this⟩
end rational_scale_bound

theorem product_expansion_of_local_factors (n : ℤ) {x s t : ℝ} (hst : s < t) (h : n ≠ 0 → ∃ u, x + n * u = 0 ∧ (u ≤ s ∨ t ≤ u)) :
    (x + n * s < 0 ∨ (x + n * s = 0 ∧ 0 ≤ -n)) ↔ (x + n * t < 0 ∨ (x + n * t = 0 ∧ 0 ≤ n)) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨u, e, hu⟩ := h hn.ne
    have n0 : (n : ℝ) < 0 := by exact_mod_cast hn
    refine ⟨fun h' => Or.inl (by rcases h' with h' | ⟨h', -⟩ <;> nlinarith), fun h' => ?_⟩
    have h1 := h'.resolve_right fun h => absurd h.2 hn.not_ge
    have h2 : u ≤ s := hu.resolve_right fun h => by nlinarith
    exact (show x + n * s ≤ 0 by nlinarith).lt_or_eq.imp id fun e => ⟨e, by omega⟩
  · simp
  · obtain ⟨u, e, hu⟩ := h hn.ne'
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨fun h' => ?_, fun h' => Or.inl (by rcases h' with h' | ⟨h', -⟩ <;> nlinarith)⟩
    have h1 := h'.resolve_right fun h => absurd h.2 (by omega)
    have h2 : t ≤ u := hu.resolve_left fun h => by nlinarith
    exact (show x + n * t ≤ 0 by nlinarith).lt_or_eq.imp id fun e => ⟨e, hn.le⟩

section configuration_finset_condition
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem coordinate_derivative_of_simple_root (q : K × ℤ) : ∃ r : K, q.1 ≠ 0 → q.2 ≠ 0 → r ≠ 0 ∧ Real.log ‖q.1‖ + q.2 * Real.log ‖r‖ = 0 := by
  obtain ⟨k, n⟩ := q
  by_cases h : n = 0
  · exact ⟨0, fun _ h' => absurd h h'⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq k (Int.natAbs_pos.2 h)
  have e : Real.log ‖k‖ = (n.natAbs : ℤ) * Real.log ‖r‖ := by rw [← hr, norm_pow, Real.log_pow]; simp
  have tendsto_inv_pow_at_top_zero : k ≠ 0 → r ≠ 0 := fun hk h0 => hk (by rw [← hr, h0, zero_pow (Int.natAbs_ne_zero.2 h)])
  rcases Int.natAbs_eq n with h' | h'
  · exact ⟨r⁻¹, fun hk _ => ⟨inv_ne_zero (tendsto_inv_pow_at_top_zero hk), by rw [e, ← h', norm_inv, Real.log_inv]; ring⟩⟩
  · refine ⟨r, fun hk _ => ⟨tendsto_inv_pow_at_top_zero hk, ?_⟩⟩
    rw [e, show (n.natAbs : ℤ) = -n by omega]; push_cast; ring

theorem rank_preserving_evaluation_bound {R : Set K} (hR : R.Finite) {frame_residual : ℝ} (h : 0 < frame_residual) : ∃ y > 0, y ≤ frame_residual ∧ ∀ r ∈ R, r ≠ 0 → y ≤ ‖r‖ := by
  induction R, hR using Set.Finite.induction_on with
  | empty => exact ⟨frame_residual, h, le_rfl, by simp⟩
  | @insert r R _ _ ih =>
    obtain ⟨y, h1, h2, h3⟩ := ih
    by_cases tendsto_inv_pow_at_top_zero : r = 0
    · exact ⟨y, h1, h2, fun s hs s0 => h3 s (hs.resolve_left (tendsto_inv_pow_at_top_zero ▸ s0)) s0⟩
    · exact ⟨min y ‖r‖, lt_min h1 (norm_pos_iff.2 tendsto_inv_pow_at_top_zero), (min_le_left _ _).trans h2, fun s hs s0 =>
        hs.elim (fun e => e ▸ min_le_right _ _) fun hs => (min_le_left _ _).trans (h3 s hs s0)⟩

def TupleClosureAxioms {z : F} {c : K} (H : AnalyticLocalSection l D z c) (a : K) (g : F) : Prop := ∃ (R : Set K) (S : Set (K × ℤ)), R.Finite ∧
  S.Finite ∧ ∀ x y : ℝ, (∀ r ∈ R, ¬ (x < ‖r‖ ∧ ‖r‖ < y)) → ∃ q ∈ S, q.1 ≠ 0 ∧
    (x = 0 → GeneratedFunctionAlgebra c a → sum_109 (H.u a g) = q.2) ∧ ∀ τ, SmallRangeSequence c a τ → x < ‖τ‖ → ‖τ‖ < y →
      eta_100 (H.v a τ g) = Real.log ‖q.1‖ + q.2 * Real.log ‖τ‖

theorem exists_uniform_valuation_bound_of_is_algebraic {z : F} {c : K} (H : AnalyticLocalSection l D z c) {a ρ : K} (h : SmallRangeSequence c a ρ) (g : F) (hg : g ≠ 0) : TupleClosureAxioms H a g := by
  have m1 : ∀ t : K, t ≠ 0 → TupleClosureAxioms H a (ι t) := fun t ht => ⟨∅, {(t, 0)}, Set.finite_empty, Set.finite_singleton _,
    fun x y _ => ⟨_, rfl, ht, fun _ hi => (H.place a hi).1.2 t, fun τ _ _ _ => by simp [H.norm]⟩⟩
  have dot_product_singleton_words : ∀ α : K, TupleClosureAxioms H a (z - ι α) := fun α => by
    refine ⟨{α - a}, {(1, 1), (α - a, 0)}, Set.finite_singleton _, Set.toFinite _, fun x y hr => ?_⟩
    by_cases hx : ‖α - a‖ ≤ max x 0
    · refine ⟨(1, 1), Or.inl rfl, one_ne_zero, fun e hi => ?_, fun τ s t _ => ?_⟩
      · obtain rfl : α = a := by simpa [e, sub_eq_zero] using hx
        exact (H.place α hi).2
      · rw [polynomial_residue_estimate H s, if_pos (hx.trans (max_le t.le (norm_nonneg _))), H.norm]; simp
    · rw [not_le, max_lt_iff] at hx
      have h0 := norm_pos_iff.1 hx.2
      refine ⟨(α - a, 0), Or.inr rfl, h0, fun _ hi => ?_, fun τ s _ t => ?_⟩
      · rw [(generated_function_action H.toFermionicVacuumRelations hi α).2, if_neg (sub_ne_zero.1 h0)]
      · rw [polynomial_residue_estimate H s, if_neg fun h' => hr _ rfl ⟨hx.1, h'.trans_lt t⟩, H.norm]; simp
  have number_field_polynomial_data_2 : ∀ x y, x ≠ 0 → y ≠ 0 → TupleClosureAxioms H a x → TupleClosureAxioms H a y → TupleClosureAxioms H a (x * y) := by
    rintro f g pair_eq_code_of_equality symmetric_shear_conjugation ⟨R, S, r1, s1, h1⟩ ⟨R', S', r2, s2, h2⟩
    refine ⟨R ∪ R', Set.image2 (fun q q' => (q.1 * q'.1, q.2 + q'.2)) S S', r1.union r2, s1.image2 _ s2,
      fun x y hr => ?_⟩
    obtain ⟨q, a1, a2, a3, le_one_sub_inv_mul⟩ := h1 x y fun r h => hr r (Or.inl h)
    obtain ⟨q', evr_100, blm_100, def_100, par_102⟩ := h2 x y fun r h => hr r (Or.inr h)
    refine ⟨_, Set.mem_image2_of_mem a1 evr_100, mul_ne_zero a2 blm_100, fun e hi => ?_, fun τ s t t' => ?_⟩
    · rw [map_mul, (value_coordinates_mul_2 (valuation_ne_zero_of_ne_zero _ pair_eq_code_of_equality) (valuation_ne_zero_of_ne_zero _ symmetric_shear_conjugation)).2, a3 e hi, def_100 e hi]
    · rw [map_mul, (value_coordinates_mul_2 (valuation_ne_zero_of_ne_zero _ pair_eq_code_of_equality) (valuation_ne_zero_of_ne_zero _ symmetric_shear_conjugation)).1, le_one_sub_inv_mul τ s t t', par_102 τ s t t', norm_mul,
        Real.log_mul (norm_ne_zero_iff.2 a2) (norm_ne_zero_iff.2 blm_100)]
      push_cast; ring
  have core_condition_22 : ∀ x, x ≠ 0 → TupleClosureAxioms H a x → TupleClosureAxioms H a x⁻¹ := by
    rintro f pair_eq_code_of_equality ⟨R, S, r1, s1, h1⟩
    refine ⟨R, (fun q => (q.1⁻¹, -q.2)) '' S, r1, s1.image _, fun x y hr => ?_⟩
    obtain ⟨q, a1, a2, a3, le_one_sub_inv_mul⟩ := h1 x y hr
    refine ⟨_, Set.mem_image_of_mem _ a1, inv_ne_zero a2, fun e hi => ?_, fun τ s t t' => ?_⟩
    · rw [(order_inv_eq_neg_1 _ pair_eq_code_of_equality).2, a3 e hi]
    · rw [(order_inv_eq_neg_1 _ pair_eq_code_of_equality).1, le_one_sub_inv_mul τ s t t', norm_inv, Real.log_inv]
      push_cast; ring
  have ms : ∀ s : Multiset K, (s.map fun α => z - ι α).prod ≠ 0 ∧ TupleClosureAxioms H a (s.map fun α => z - ι α).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using m1 1 one_ne_zero
    | cons α s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨mul_ne_zero (lattice_combination_ne_zero H h α) ih.1, number_field_polynomial_data_2 _ _ (lattice_combination_ne_zero H h α) ih.1 (dot_product_singleton_words α) ih.2⟩
  have mp : ∀ P : Polynomial K, Polynomial.aeval z P ≠ 0 → TupleClosureAxioms H a (Polynomial.aeval z P) := fun P hP => by
    have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun e => hP (by simp [e])
    rw [aeval_eq_leading_coeff_mul_root_product]
    exact number_field_polynomial_data_2 _ _ (by simpa using hl) (ms _).1 (m1 _ hl) (ms _).2
  obtain ⟨P, Q, h1, h2⟩ := H.split g hg
  have hx : g * Polynomial.aeval z Q / Polynomial.aeval z P ≠ 0 := fun e => by
    have := h1 a ρ h
    simp [e] at this
  have hP : Polynomial.aeval z P ≠ 0 := fun e => hx (by simp [e])
  have hQ : Polynomial.aeval z Q ≠ 0 := fun e => hx (by simp [e])
  have ad_cube_apply_eq_ad_apply : TupleClosureAxioms H a (g * Polynomial.aeval z Q / Polynomial.aeval z P) := by
    refine ⟨∅, {(1, 0)}, Set.finite_empty, Set.finite_singleton _, fun x y _ =>
      ⟨_, rfl, one_ne_zero, fun _ hi => ?_, fun τ s _ _ => by rw [valuation_eq_one_of_sub_lt_one _ (h1 a τ s), unit_coordinates_zero.1]; simp⟩⟩
    obtain ⟨t, ht, hu⟩ := h2 a hi
    have t0 : 1 + t ≠ 0 := fun e => by
      rw [eq_neg_of_add_eq_zero_right e] at ht; simp at ht
    have e1 := valuation_algebra_map_eq_one_of_place_1 (H.place a hi).1 t0
    rw [sub_sub, ← map_one ι, ← map_add, ← e1] at hu
    rw [Valuation.map_eq_of_sub_lt _ hu, e1, unit_coordinates_zero.2]
  have := number_field_polynomial_data_2 _ _ (mul_ne_zero hx hP) (inv_ne_zero hQ) (number_field_polynomial_data_2 _ _ hx hP ad_cube_apply_eq_ad_apply (mp P hP)) (core_condition_22 _ hQ (mp Q hQ))
  rwa [div_mul_cancel₀ _ hP, mul_inv_cancel_right₀ hQ] at this

theorem rho_norm_lt (A : PolynomialReconstructionConditions l D) (j : A.I) (a : K) (T : Set F) (hT : T.Finite) : ∃ R : Set K, R.Finite ∧
    ∀ σ w', BoundedArithmeticTheta (A.c j) a σ false → RelativeDifferentialPointData A j a σ false w' → (∀ ρ w, BoundedArithmeticTheta (A.c j) a ρ true → RelativeDifferentialPointData A j a ρ true w →
      ‖ρ‖ < ‖σ‖ → (∀ r ∈ R, ¬ (‖ρ‖ < ‖r‖ ∧ ‖r‖ < ‖σ‖)) → ScaledFiltrationCompatibility T w w') ∧
    (GeneratedFunctionAlgebra (A.c j) a → (∀ r ∈ R, r ≠ 0 → ‖σ‖ ≤ ‖r‖) → A.directional_valuation_condition_1 T (j, a) w') := by
  by_cases ha : GeneratedFunctionAlgebra (A.c j) a ∨ a = 0
  swap
  · exact ⟨∅, Set.finite_empty, fun σ w' d => absurd d.1 ha⟩
  obtain ⟨family_projection_1, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_padic_norm_between_3 p (max ‖A.c j‖ (1 / 2)) 1 (lt_max_of_lt_right one_half_pos)
    (max_lt (A.H j).thin one_half_lt_one)
  rw [max_lt_iff] at bracket_quadratic_form_le
  choose! R S hR hS hP using exists_uniform_valuation_bound_of_is_algebraic (A.H j) (a := a)
    ⟨ha, norm_pos_iff.1 (one_half_pos.trans bracket_quadratic_form_le.2), definable_formula_exists_arrays, lt_max_of_lt_right bracket_quadratic_form_le.1⟩
  choose definable_coordinate_bounds exists_log_height_bound_of_monic using coordinate_derivative_of_simple_root (p := p)
  refine ⟨⋃ g ∈ T \ {0}, R g ∪ definable_coordinate_bounds '' S g, (hT.diff).biUnion fun g hg => (hR g hg.2).union ((hS g hg.2).image _),
    fun σ w' d s => ?_⟩
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 d.2.1
  have s1 : ‖σ‖ ≤ 1 := by have := d.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
  refine ⟨fun ρ w d' s' hlt hr => ?_, fun hi hr => ⟨hi, fun g hg => ?_⟩⟩
  · have tendsto_inv_pow_at_top_zero : 0 < ‖ρ‖ := norm_pos_iff.2 d'.2.1
    have opposite_eigenvalues_mul_eq_one := Real.log_lt_log tendsto_inv_pow_at_top_zero hlt
    refine ⟨Real.log ‖σ‖ - Real.log ‖ρ‖, sub_pos.2 opposite_eigenvalues_mul_eq_one, fun g hg => ?_⟩
    by_cases symmetric_shear_conjugation : g = 0
    · simp [symmetric_shear_conjugation, coordinates_zero.1, coordinates_zero.2]
    obtain ⟨q, a1, a2, -, le_one_sub_inv_mul⟩ := hP g symmetric_shear_conjugation ‖ρ‖ ‖σ‖ fun r h => hr r (Set.mem_biUnion (x := g) ⟨hg, symmetric_shear_conjugation⟩ (Or.inl h))
    have wed_100 : ∀ τ : K, ‖ρ‖ < ‖τ‖ → ‖τ‖ < ‖σ‖ → SmallRangeSequence (A.c j) a τ ∧ eta_100 ((A.H j).v a τ g) =
        Real.log ‖q.1‖ + q.2 * Real.log ‖τ‖ := fun τ t t' =>
      ⟨d'.valuation_bound_of_canonical_data t (t'.trans_le s1), le_one_sub_inv_mul τ (d'.valuation_bound_of_canonical_data t (t'.trans_le s1)) t t'⟩
    obtain ⟨evr_100, blm_100⟩ := s'.relative_differential_annulus_bound d'.2.1 symmetric_shear_conjugation s0 hlt (by rwa [min_eq_right hlt.le, max_eq_left hlt.le])
    obtain ⟨c1, c2⟩ := s.relative_differential_annulus_bound d.2.1 symmetric_shear_conjugation tendsto_inv_pow_at_top_zero hlt (by rwa [min_eq_left hlt.le, max_eq_right hlt.le])
    rw [if_pos rfl] at blm_100
    rw [if_neg Bool.false_ne_true] at c2
    rw [lexicographic_weight_comparison (valuation_ne_zero_of_ne_zero _ symmetric_shear_conjugation) one_ne_zero, lexicographic_weight_comparison (valuation_ne_zero_of_ne_zero _ symmetric_shear_conjugation) one_ne_zero, evr_100, blm_100, c1, c2, unit_coordinates_zero.1, unit_coordinates_zero.2]
    refine ⟨(neg_neg _).symm, by push_cast; ring, product_expansion_of_local_factors _ opposite_eigenvalues_mul_eq_one fun n0 => ⟨_, (exists_log_height_bound_of_monic q a2 n0).2, ?_⟩⟩
    have := hr _ (Set.mem_biUnion (x := g) ⟨hg, symmetric_shear_conjugation⟩ (Or.inr ⟨q, a1, rfl⟩))
    rw [not_and_or, not_lt, not_lt] at this
    exact this.imp (Real.log_le_log (norm_pos_iff.2 (exists_log_height_bound_of_monic q a2 n0).1)) (Real.log_le_log s0)
  have pl := ((A.H j).place a hi).1
  by_cases symmetric_shear_conjugation : g = 0
  · refine ⟨by simp [symmetric_shear_conjugation], by simp [symmetric_shear_conjugation], fun t t0 h => ?_⟩
    rw [symmetric_shear_conjugation, zero_sub, Valuation.map_neg, valuation_algebra_map_eq_one_of_place_1 pl t0] at h
    exact absurd h (lt_irrefl _)
  have ad : ∀ τ : K, 0 < ‖τ‖ → ‖τ‖ < ‖σ‖ → SmallRangeSequence (A.c j) a τ := fun τ t t' => ⟨ha, norm_pos_iff.1 t, t'.trans_le s1,
    hi.2.elim (fun e => lt_max_of_lt_right (by simpa [e] using t)) lt_max_of_lt_left⟩
  have pow_100 : ∀ (f : F) (x : ℝ) (n : ℤ), f ≠ 0 → (∀ τ, SmallRangeSequence (A.c j) a τ → 0 < ‖τ‖ → ‖τ‖ < ‖σ‖ →
      eta_100 ((A.H j).v a τ f) = x + n * Real.log ‖τ‖) → eta_100 (w' f) = x + n * Real.log ‖σ‖ ∧ sum_109 (w' f) = n :=
    fun f x n pair_eq_code_of_equality hf => s.relative_differential_annulus_bound d.2.1 pair_eq_code_of_equality (half_pos s0) (half_lt_self s0) fun τ t t' => by
      rw [max_eq_right (half_lt_self s0).le] at t'
      have t0 := (lt_min (half_pos s0) s0).trans t
      exact ⟨ad τ t0 t', hf τ (ad τ t0 t') t0 t'⟩
  obtain ⟨q, a1, a2, a3, le_one_sub_inv_mul⟩ := hP g symmetric_shear_conjugation 0 ‖σ‖ fun r h h' => absurd h'.2 (not_lt.2
    (hr r (Set.mem_biUnion (x := g) ⟨hg, symmetric_shear_conjugation⟩ (Or.inl h)) (norm_pos_iff.1 h'.1)))
  obtain ⟨c1, c2⟩ := pow_100 g _ _ symmetric_shear_conjugation le_one_sub_inv_mul
  refine ⟨c2.trans (a3 rfl hi).symm, fun h => ?_, fun t t0 h => ?_⟩
  · rw [le_one_iff_order_nonneg_of_log_zero (valuation_ne_zero_of_ne_zero _ symmetric_shear_conjugation) (pl.1 g), a3 rfl hi]
    rw [lexicographic_weight_comparison (valuation_ne_zero_of_ne_zero _ symmetric_shear_conjugation) one_ne_zero, c1, c2, unit_coordinates_zero.1, unit_coordinates_zero.2] at h
    refine h.elim (fun h => not_lt.1 fun n0 => ?_) (·.2)
    obtain ⟨e0, e⟩ := exists_log_height_bound_of_monic q a2 n0.ne
    have := Real.log_le_log s0 (hr _ (Set.mem_biUnion (x := g) ⟨hg, symmetric_shear_conjugation⟩ (Or.inr ⟨q, a1, rfl⟩)) e0)
    have n1 : (q.2 : ℝ) < 0 := by exact_mod_cast n0
    nlinarith
  by_cases gt : g = ι t
  · rw [gt]
  have t1 : ι t ≠ 0 := (map_ne_zero _).2 t0
  have e1 := valuation_algebra_map_eq_one_of_place_1 pl t0
  have n0 : q.2 = 0 := by
    rw [← a3 rfl hi, Valuation.map_eq_of_sub_lt _ (e1 ▸ h), e1, unit_coordinates_zero.2]
  have pair_eq_code_of_equality : g / ι t - 1 ≠ 0 := sub_ne_zero.2 fun e => gt ((div_eq_one_iff_eq t1).1 e)
  obtain ⟨y, frame_residual, mixed_anticommutator_eq_scaled_delta, y2⟩ := rank_preserving_evaluation_bound ((hR _ pair_eq_code_of_equality).union ((hS _ pair_eq_code_of_equality).image definable_coordinate_bounds)) s0
  obtain ⟨q', evr_100, blm_100, def_100, par_102⟩ := hP _ pair_eq_code_of_equality 0 y fun r h h' => absurd h'.2 (not_lt.2
    (y2 r (Or.inl h) (norm_pos_iff.1 h'.1)))
  have n1 : 0 < q'.2 := by
    have hu : (A.H j).u a (g / ι t - 1) < 1 := by rw [div_sub_one t1, map_div₀, e1, div_one]; exact h
    rw [← def_100 rfl hi]
    exact lt_of_le_of_ne ((le_one_iff_order_nonneg_of_log_zero (valuation_ne_zero_of_ne_zero _ pair_eq_code_of_equality) (pl.1 _)).1 hu.le) fun e =>
      hu.ne (eq_one_of_both_coordinates_vanish_of_ne_zero (valuation_ne_zero_of_ne_zero _ pair_eq_code_of_equality) (pl.1 _) e.symm)
  obtain ⟨τ, t2, matrix_submodule_bound_combined⟩ := exists_padic_norm_between_3 p _ _ (half_pos frame_residual) (half_lt_self frame_residual)
  have integral_base_of_positive_level := (half_pos frame_residual).trans t2
  have valuation_of_lie_reduction_1 := ad τ integral_base_of_positive_level (matrix_submodule_bound_combined.trans_le mixed_anticommutator_eq_scaled_delta)
  obtain ⟨e0, e⟩ := exists_log_height_bound_of_monic q' blm_100 n1.ne'
  have l1 := Real.log_lt_log integral_base_of_positive_level (matrix_submodule_bound_combined.trans_le (y2 _ (Or.inr ⟨q', evr_100, rfl⟩) e0))
  have power_growth_estimate_of_le_pow : (0 : ℝ) < q'.2 := by exact_mod_cast n1
  have v1 : (A.H j).v a τ (g / ι t) = 1 := valuation_eq_one_of_sub_lt_one _ (by
    rw [← map_one ((A.H j).v a τ), valuation_ratio_multiplier_lt _ pair_eq_code_of_equality one_ne_zero, map_one, unit_coordinates_zero.1, par_102 τ valuation_of_lie_reduction_1 integral_base_of_positive_level matrix_submodule_bound_combined]; nlinarith)
  rw [map_div₀, div_eq_one_iff_eq (valuation_ne_zero_of_ne_zero _ t1)] at v1
  have x1 := le_one_sub_inv_mul τ valuation_of_lie_reduction_1 integral_base_of_positive_level (matrix_submodule_bound_combined.trans_le mixed_anticommutator_eq_scaled_delta)
  rw [v1, (A.H j).norm, n0] at x1
  obtain ⟨d1, d2⟩ := pow_100 (ι t) (Real.log ‖t‖) 0 t1 fun τ _ _ _ => by simp [(A.H j).norm]
  rw [lex_value_reconstruction_1 _ (valuation_ne_zero_of_ne_zero w' symmetric_shear_conjugation), lex_value_reconstruction_1 _ (valuation_ne_zero_of_ne_zero w' t1), c1, c2, d1, d2, n0, x1]
  simp
end configuration_finset_condition

end prime_valuation_condition_holds_2

end w_arith.BaseValGeom
