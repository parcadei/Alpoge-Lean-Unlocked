import P.ExistsEquivariantPeriodAction_M47078
import P.AevalEqZeroIffOfPrimeRelation_M22079
import P.TorsionNcardLe_M68068

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K is_dependent_over_set Matrix Filter

variable {g : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : V (Fin g) → ℂ} {a a' l t : auxiliary_index_type (Fin g)} {n : ℕ}

abbrev complex_matrix_space (g : ℕ) : Type := auxiliary_index_type (Fin g) ⧸ NondegenerateAdjointRepresentation (Fin g)

def PrescribedLocalFactors (σ : RingAut ℂ) (u : AddMonoid.End (complex_matrix_space g)) (F F' : V (Fin g) → ℂ) : Prop :=
  ∀ n ≠ 0, ∀ a a', n • a ∈ NondegenerateAdjointRepresentation _ → TranslatedFrame u (2 * n) a a' → σ (F (chain_of_injective_reindexing a)) = F' (chain_of_injective_reindexing a')

def semilinear_endomorphism_condition (σ : RingAut ℂ) (u : AddMonoid.End (complex_matrix_space g)) : Prop :=
  ∀ n ≠ 0, ∀ a a' b b', n • a ∈ NondegenerateAdjointRepresentation _ → n • b ∈ NondegenerateAdjointRepresentation _ → TranslatedFrame u (2 * n) a a' → TranslatedFrame u (2 * n) b b' →
    σ (ex (auxiliary_polynomial_substitution_1 a b : ℚ)) = ex (auxiliary_polynomial_substitution_1 a' b' : ℚ)

theorem TranslatedFrame.target_nonneg_and_le {u : AddMonoid.End (complex_matrix_space g)} {m : ℕ} (h : TranslatedFrame u m a a') (m₀ : m ≠ 0)
    (ha : n • a ∈ NondegenerateAdjointRepresentation _) : n • a' ∈ NondegenerateAdjointRepresentation _ := by
  have k : ∀ x : auxiliary_index_type (Fin g), (n * m) • (((m : ℚ)⁻¹ • x : auxiliary_index_type (Fin g)) : complex_matrix_space g) = (n • x : auxiliary_index_type (Fin g)) := fun x => by
    rw [← QuotientAddGroup.mk_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ m, smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
  rw [← QuotientAddGroup.eq_zero_iff, ← k, ← show _ = _ from h, ← map_nsmul, k,
    (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero]

theorem exists_translated_frame (u : AddMonoid.End (complex_matrix_space g)) (n₀ : n ≠ 0) (a : auxiliary_index_type (Fin g)) : ∃ a', TranslatedFrame u n a a' := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (u ((n : ℚ)⁻¹ • a : auxiliary_index_type (Fin g)))
  exact ⟨(n : ℚ) • x, by rw [TranslatedFrame, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), hx]⟩

private theorem pairing_cast_eq_substitution (a b : auxiliary_index_type (Fin g)) : ((sym (chain_of_injective_reindexing a) (chain_of_injective_reindexing b) : ℝ) : ℂ) = (auxiliary_polynomial_substitution_1 a b : ℚ) := by
  simp [sym, auxiliary_polynomial_substitution_1, chain_of_injective_reindexing, dotProduct]

private theorem two_smul_chain_reindex (a : auxiliary_index_type (Fin g)) : ((2 : ℕ) : ℝ) • chain_of_injective_reindexing a = chain_of_injective_reindexing (2 • a) := by
  ext <;> simp [chain_of_injective_reindexing]

private theorem auxiliary_substitution_smul_smul (c d : ℕ) (a b : auxiliary_index_type (Fin g)) : auxiliary_polynomial_substitution_1 (c • a) (d • b) = c * d * auxiliary_polynomial_substitution_1 a b := by
  simp only [auxiliary_polynomial_substitution_1, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  ring

private theorem pairing_skew_2 (a b : auxiliary_index_type (Fin g)) : auxiliary_polynomial_substitution_1 a b = -auxiliary_polynomial_substitution_1 b a := by
  simp [auxiliary_polynomial_substitution_1, dotProduct_comm]

private theorem exponential_period_even {x y : ℚ} (z : ℤ) (h : x = y + 2 * z) : ex x = ex y := by
  rw [h, Rat.cast_add, ex_add, show ((2 * z : ℚ) : ℂ) = 2 * z by push_cast; rfl, ex_even_int, mul_one]

private theorem translation_comp_eq_phase_mul (a b : auxiliary_index_type (Fin g)) (F : V (Fin g) → ℂ) :
    trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing a) (trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing b) F) = ex (auxiliary_polynomial_substitution_1 b a : ℚ) • trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing (a + b)) F := by
  rw [period_uniformization_comp, PlaneCurveParametrizationData.reindex_add_1, pairing_cast_eq_substitution, Complex.ofReal_one, one_mul]

private theorem period_uniformization_double (h : PlaneCurveParametrizationData.FilteredRationalSection Ω (NondegenerateAdjointRepresentation _) F) (hl : l ∈ NondegenerateAdjointRepresentation _) : trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing (2 • l)) F = F := by
  obtain ⟨ε, e, k⟩ := h.2 l hl
  have : trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing l) (ε • F) = ε • trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing l) F := funext fun _ => mul_left_comm _ _ _
  have z : auxiliary_polynomial_substitution_1 l l = 0 := by linarith [pairing_skew_2 l l]
  rw [two_nsmul, ← one_smul ℂ (trdeg_of_independent_coordinate_polynomials _ _ _), ← ex_zero_3, ← Rat.cast_zero, ← z, ← translation_comp_eq_phase_mul, k, this, k, smul_smul, ← sq,
    e, one_smul]

private theorem scaled_section_bound (h_mem_2487 : Adj_101 Ω) (h : PlaneCurveParametrizationData.FilteredRationalSection Ω (NondegenerateAdjointRepresentation _) F) (ht : 2 • t ∈ NondegenerateAdjointRepresentation _) :
    period_function_condition_1 Ω (NondegenerateAdjointRepresentation _) (2 ^ 2) fun x => trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing t) F (((2 : ℕ) : ℝ) • x) := by
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · obtain ⟨f, d, hf⟩ := h.1.trdeg_of_independent_coordinate_polynomials h_mem_2487 (chain_of_injective_reindexing t)
    refine ⟨fun z => f ((2 : ℂ) • z), by fun_prop, fun x => ?_⟩
    have c : ∀ y : Fin g → ℝ, complex_of_rooted_direction_system (((2 : ℕ) : ℝ) • y) = (2 : ℂ) • complex_of_rooted_direction_system y := fun y => funext fun i => by simp [complex_of_rooted_direction_system]
    have p : eve_101 Ω (((2 : ℕ) : ℝ) • x) = (2 : ℂ) • eve_101 Ω x := by
      rw [eve_101, eve_101, Prod.smul_fst, Prod.smul_snd, c, c, mulVec_smul, smul_add]
    beta_reduce
    rw [hf, p, Prod.smul_fst, c, smul_dotProduct, dotProduct_smul]
    congr 2
    simp only [smul_eq_mul]
    push_cast
    ring
  · obtain ⟨s, -, hs, -⟩ := IntegralPolynomials_4.adjoint_pairings_integral ht hl
    have : trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing (2 • l)) (trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing t) F) = trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing t) F := by
      conv_rhs => rw [← period_uniformization_double h hl]
      rw [translation_comp_eq_phase_mul, translation_comp_eq_phase_mul, add_comm, exponential_period_even s]
      have a := auxiliary_substitution_smul_smul 2 1 t l
      have b := auxiliary_substitution_smul_smul 1 2 t l
      rw [one_smul] at a b
      rw [pairing_skew_2 (2 • l), ← hs, a, b]
      push_cast
      ring
    conv_rhs => rw [← this]
    rw [trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, smul_add, two_smul_chain_reindex]
    congr 2
    rw [← two_smul_chain_reindex]
    simp only [sym, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    ring

private theorem exists_endomorphism_eventually_congruent (U : ℕ → auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g)) (hU : ∀ N, ∀ l ∈ NondegenerateAdjointRepresentation _, U N l ∈ NondegenerateAdjointRepresentation _) :
    ∃ u : AddMonoid.End (complex_matrix_space g), ∀ n ≠ 0, ∀ a a', TranslatedFrame u n a a' →
      ∀ᶠ N in hyperfilter ℕ, ∃ l ∈ NondegenerateAdjointRepresentation _, a' = U N a + n • l := by
  let W (N) : complex_matrix_space g →+ complex_matrix_space g := QuotientAddGroup.map _ _ (U N).toAddMonoidHom (hU N)
  choose u hu using fun y : complex_matrix_space g => show ∃ z, ∀ᶠ N in hyperfilter ℕ, W N y = z by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨m, m₀, hm⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    obtain ⟨z, -, hz⟩ := ((hyperfilter ℕ).eventually_exists_mem_iff (P := fun z N => W N a = z)
      (finite_place_sum.ControlledFiberMap.torsion_ncard_le (g := g) m₀).1).1 (.of_forall fun N => ⟨_, show m • W N a = 0 by
        rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hm, map_zero], rfl⟩)
    exact ⟨z, hz⟩
  refine ⟨AddMonoidHom.mk' u fun x y => ?_, fun n n₀ a a' h => (hu ((n : ℚ)⁻¹ • a : auxiliary_index_type (Fin g))).mono fun N k => ?_⟩
  · obtain ⟨N, p, q, r⟩ := ((hu x).and ((hu y).and (hu (x + y)))).exists
    rw [← p, ← q, ← r, map_add]
  · refine ⟨_, QuotientAddGroup.eq_iff_sub_mem.1 (k.trans h).symm, ?_⟩
    change _ = _ + n • (_ - U N _)
    rw [map_smul, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), add_sub_cancel]

theorem field_point_growth_bound_1 (h_mem_2487 : Adj_101 Ω) (σ : RingAut ℂ) : ∃ Ω' u, Adj_101 Ω' ∧ semilinear_endomorphism_condition σ u ∧ ∀ t, 2 • t ∈ NondegenerateAdjointRepresentation _ →
    ∃ F', period_function_condition_1 Ω' (NondegenerateAdjointRepresentation _) (2 ^ 2) F' ∧ PrescribedLocalFactors σ u (exists_torsion_scalar_translate Ω 2 t) F' := by
  obtain ⟨Ω', F, s, sec, k⟩ := finite_place_sum.exists_conjugate_adjoint_approximation h_mem_2487 σ
  choose U keep hU using fun N : ℕ => k N.factorial N.factorial_ne_zero
  obtain ⟨u, hu⟩ := exists_endomorphism_eventually_congruent U keep
  have deep : ∀ a : auxiliary_index_type (Fin g), ∀ᶠ N : ℕ in hyperfilter ℕ, N.factorial • a ∈ NondegenerateAdjointRepresentation _ := fun a => by
    obtain ⟨m, m₀, hm⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    refine Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun N h => ?_)
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero m₀) h
    rw [hc, mul_nsmul]
    exact nsmul_mem hm c
  have int : ∀ N {n : ℕ} {a l}, n • a ∈ NondegenerateAdjointRepresentation _ → l ∈ NondegenerateAdjointRepresentation _ → ∃ z : ℤ, auxiliary_polynomial_substitution_1 ((2 * n) • l) (U N a) = 2 * z := by
    intro N n a l ha hl
    obtain ⟨z, -, hz, -⟩ := IntegralPolynomials_4.adjoint_pairings_integral hl (keep N _ ha)
    refine ⟨z, ?_⟩
    rw [← hz, map_nsmul, ← one_smul ℕ (U N a), auxiliary_substitution_smul_smul, one_smul, ← one_smul ℕ l, auxiliary_substitution_smul_smul, one_smul]
    push_cast
    ring
  refine ⟨Ω', u, s, fun n n₀ a a' b b' ha hb p q => ?_, fun t ht => ?_⟩
  · obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d'⟩ := (((hu _ (by positivity) _ _ p).and
      (hu _ (by positivity) _ _ q)).and ((deep a).and (deep b))).exists
    obtain ⟨x, hx⟩ := int N hb hl
    obtain ⟨y, hy⟩ := int N ha hm
    obtain ⟨z, -, hz, -⟩ := IntegralPolynomials_4.adjoint_pairings_integral hl hm
    have w := auxiliary_substitution_smul_smul (2 * n) (2 * n) l m
    rw [(hU N a d).2 b d', eq_comm]
    refine exponential_period_even (x - y + 2 * n * n * z) ?_
    rw [pairing_skew_2] at hy
    simp only [MonomialExpansion.auxiliary_substitution_eq_2, map_add, LinearMap.add_apply] at hx hy hz w ⊢
    push_cast at w ⊢
    rw [w, hx, hz]
    linear_combination -hy
  obtain ⟨t', p⟩ := exists_translated_frame u (n := 2 * 2) (by decide) t
  have form := scaled_section_bound s sec (p.target_nonneg_and_le (by decide) ht)
  refine ⟨_, form, fun n n₀ a a' ha q => ?_⟩
  obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d', d''⟩ := (((hu _ (by decide) _ _ p).and
    (hu _ (by positivity) _ _ q)).and ((deep t).and ((deep (2 • a)).and (deep (2 • a + t))))).exists
  obtain ⟨x, hx⟩ := int N ht hl
  obtain ⟨y, hy⟩ := int N ha hm
  have shift := congrFun (form.2 _ (nsmul_mem hm (2 * n))) (chain_of_injective_reindexing (U N a))
  rw [trdeg_of_independent_coordinate_polynomials, pairing_cast_eq_substitution, hy, show ex (((2 ^ 2 : ℕ) : ℝ) * ((2 * y : ℚ) : ℂ)) = 1 from
    (congrArg ex (by push_cast; ring)).trans (ex_even_int (4 * y)), one_mul, ← PlaneCurveParametrizationData.reindex_add_1] at shift
  have move := translation_comp_eq_phase_mul (U N t) ((2 * 2) • l) F
  rw [exponential_period_even (y := 0) x (by rw [hx, zero_add]), Rat.cast_zero, ex_zero_3, one_smul, mul_smul,
    period_uniformization_double sec (nsmul_mem hl 2), ← mul_smul] at move
  rw [shift, ← move, exists_torsion_scalar_translate, two_smul_chain_reindex, two_smul_chain_reindex, trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, pairing_cast_eq_substitution, pairing_cast_eq_substitution, Complex.ofReal_one, one_mul, one_mul,
    ← PlaneCurveParametrizationData.reindex_add_1, ← PlaneCurveParametrizationData.reindex_add_1, map_mul, (hU N t d).2 _ d', (hU N _ d'').1, map_add, map_nsmul]

end NumberFieldEmbeddings_1
