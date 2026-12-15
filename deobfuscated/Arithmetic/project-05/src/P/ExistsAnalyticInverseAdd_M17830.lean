import P.MatrixParameterMemLattice_M46261
import P.IntegralExtensionMap_M04867
import P.EvalWeightedHomogeneousScale_M55301
import P.TenVariableDegreeInduction_M07836

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Filter

variable {g : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : period_coordinate_space (Fin g) →
    ℂ} {a a' l t : matrix_parameter_space (Fin g)} {n : ℕ}

abbrev complex_matrix_space (g : ℕ) : Type := matrix_parameter_space (Fin g) ⧸ prime_matrix_lattice (Fin g)

def PrescribedLocalFactors (σ : RingAut ℂ) (u : AddMonoid.End (complex_matrix_space g)) (F F' : period_coordinate_space (Fin g) → ℂ) :
    Prop :=
  ∀ n ≠ 0, ∀ a a', n • a ∈ prime_matrix_lattice _ → TranslatedFrame u (2 * n) a a' →
    σ (F (geometric_differential a)) = F' (geometric_differential a')

def semilinear_endomorphism_condition (σ : RingAut ℂ) (u : AddMonoid.End (complex_matrix_space g)) : Prop :=
  ∀ n ≠ 0, ∀ a a' b b', n • a ∈ prime_matrix_lattice _ → n • b ∈ prime_matrix_lattice _ →
    TranslatedFrame u (2 * n) a a' → TranslatedFrame u (2 * n) b b' →
    σ (complex_phase (matrix_parameter_pairing a b : ℚ)) = complex_phase (matrix_parameter_pairing a' b' : ℚ)

theorem TranslatedFrame.target_nonneg_and_le {u : AddMonoid.End (complex_matrix_space g)} {m : ℕ} (h : TranslatedFrame u m a a')
    (m₀ : m ≠ 0)
    (ha : n • a ∈ prime_matrix_lattice _) : n • a' ∈ prime_matrix_lattice _ := by
  have k : ∀ x : matrix_parameter_space (Fin g),
    (n * m) • (((m : ℚ)⁻¹ • x : matrix_parameter_space (Fin g)) : complex_matrix_space g) =
    (n • x : matrix_parameter_space (Fin g)) := fun x => by
    rw [← QuotientAddGroup.mk_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ m,
      smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
  rw [← QuotientAddGroup.eq_zero_iff, ← k, ← show _ = _ from h, ← map_nsmul, k,
    (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero]

theorem exists_translated_frame (u : AddMonoid.End (complex_matrix_space g)) (n₀ : n ≠ 0) (a : matrix_parameter_space (Fin g)) :
    ∃ a', TranslatedFrame u n a a' := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (u ((n : ℚ)⁻¹ • a : matrix_parameter_space (Fin g)))
  exact ⟨(n : ℚ) • x, by rw [TranslatedFrame, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), hx]⟩

private theorem geometric_pairing_eq_matrix_pairing (a b : matrix_parameter_space (Fin g)) :
    ((real_pairing (geometric_differential a) (geometric_differential b) : ℝ) : ℂ) = (matrix_parameter_pairing a b : ℚ) := by
  simp [real_pairing, matrix_parameter_pairing, geometric_differential, dotProduct]

private theorem two_smul_chain_reindex (a : matrix_parameter_space (Fin g)) :
    ((2 : ℕ) : ℝ) • geometric_differential a = geometric_differential (2 • a) := by
  ext <;> simp [geometric_differential]

private theorem auxiliary_substitution_smul_smul (c d : ℕ) (a b : matrix_parameter_space (Fin g)) :
    matrix_parameter_pairing (c • a) (d • b) = c * d * matrix_parameter_pairing a b := by
  simp only [matrix_parameter_pairing, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  ring

private theorem complex_phase_eq_of_even_shift {x y : ℚ} (z : ℤ) (h : x = y + 2 * z) : complex_phase x = complex_phase y := by
  rw [h, Rat.cast_add, complex_phase_add, show ((2 * z : ℚ) : ℂ) = 2 * z by
    push_cast; rfl, complex_phase_even, mul_one]

private theorem translation_composition_formula (a b : matrix_parameter_space (Fin g)) (F : period_coordinate_space (Fin g) → ℂ) :
    stable_of_integral_pairing 1 (geometric_differential a) (stable_of_integral_pairing 1 (geometric_differential b) F) = complex_phase
      (matrix_parameter_pairing b a : ℚ) • stable_of_integral_pairing 1 (geometric_differential (a + b)) F := by
  rw [phase_translate_comp, geometric_differential_add, geometric_pairing_eq_matrix_pairing,
    Complex.ofReal_one, one_mul]

private theorem stable_of_double_lattice_vector (h : period_function_condition_3 Ω (prime_matrix_lattice _) F)
    (hl : l ∈ prime_matrix_lattice _) : stable_of_integral_pairing 1 (geometric_differential (2 • l)) F = F := by
  obtain ⟨ε, e, k⟩ := h.2 l hl
  have : stable_of_integral_pairing 1 (geometric_differential l) (ε • F) = ε • stable_of_integral_pairing 1 (geometric_differential l) F :=
    funext fun _ => mul_left_comm _ _ _
  have z : matrix_parameter_pairing l l = 0 := by linarith [auxiliary_substitution_skew_1 l l]
  rw [two_nsmul, ← one_smul ℂ (stable_of_integral_pairing _ _ _), ← complex_phase_zero, ← Rat.cast_zero, ← z,
    ← translation_composition_formula, k, this, k, smul_smul, ← sq,
    e, one_smul]

private theorem scaled_section_bound (h_mem_2487 : is_period_matrix Ω) (h : period_function_condition_3 Ω
    (prime_matrix_lattice _) F) (ht : 2 • t ∈ prime_matrix_lattice _) :
    period_function_condition_1 Ω (prime_matrix_lattice _) (2 ^ 2) fun x =>
      stable_of_integral_pairing 1 (geometric_differential t) F (((2 : ℕ) : ℝ) • x) := by
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · obtain ⟨f, d, hf⟩ := h.1.stable_of_integral_pairing h_mem_2487 (geometric_differential t)
    refine ⟨fun z => f ((2 : ℂ) • z), by fun_prop, fun x => ?_⟩
    have c : ∀ y : Fin g → ℝ, complexify_vector_1 (((2 : ℕ) : ℝ) • y) = (2 : ℂ) • complexify_vector_1 y :=
      fun y => funext fun i => by simp [complexify_vector_1]
    have p : period_vector Ω (((2 : ℕ) : ℝ) • x) = (2 : ℂ) • period_vector Ω x := by
      rw [period_vector, period_vector, Prod.smul_fst, Prod.smul_snd, c, c, mulVec_smul, smul_add]
    beta_reduce
    rw [hf, p, Prod.smul_fst, c, smul_dotProduct, dotProduct_smul]
    congr 2
    simp only [smul_eq_mul]
    push_cast
    ring
  · obtain ⟨s, -, hs, -⟩ := lattice_pairings_integral ht hl
    have : stable_of_integral_pairing 1 (geometric_differential (2 • l)) (stable_of_integral_pairing 1 (geometric_differential t) F) =
      stable_of_integral_pairing 1 (geometric_differential t) F := by
      conv_rhs => rw [← stable_of_double_lattice_vector h hl]
      rw [translation_composition_formula, translation_composition_formula, add_comm, complex_phase_eq_of_even_shift s]
      have a := auxiliary_substitution_smul_smul 2 1 t l
      have b := auxiliary_substitution_smul_smul 1 2 t l
      rw [one_smul] at a b
      rw [auxiliary_substitution_skew_1 (2 • l), ← hs, a, b]
      push_cast
      ring
    conv_rhs => rw [← this]
    rw [stable_of_integral_pairing, stable_of_integral_pairing, stable_of_integral_pairing, stable_of_integral_pairing, smul_add, two_smul_chain_reindex]
    congr 2
    rw [← two_smul_chain_reindex]
    simp only [real_pairing, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    push_cast
    ring

private theorem exists_endomorphism_eventually_congruent (U : ℕ → matrix_parameter_space (Fin g) →ₗ[ℚ] matrix_parameter_space (Fin g)) (hU : ∀ N,
    ∀ l ∈ prime_matrix_lattice _, U N l ∈ prime_matrix_lattice _) :
    ∃ u : AddMonoid.End (complex_matrix_space g), ∀ n ≠ 0, ∀ a a', TranslatedFrame u n a a' →
      ∀ᶠ N in hyperfilter ℕ, ∃ l ∈ prime_matrix_lattice _, a' = U N a + n • l := by
  let W (N) : complex_matrix_space g →+ complex_matrix_space g :=
    QuotientAddGroup.map _ _ (U N).toAddMonoidHom (hU N)
  choose u hu using fun y : complex_matrix_space g => show ∃ z, ∀ᶠ N in hyperfilter ℕ, W N y = z by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨m, m₀, hm⟩ := exists_nonzero_smul_mem_matrix_set a
    obtain ⟨z, -, hz⟩ := ((hyperfilter ℕ).eventually_exists_mem_iff (P := fun z N => W N a = z)
      (lattice_torsion_card_le (g := g) m₀).1).1 (.of_forall fun N =>
        ⟨_, show m • W N a = 0 by
        rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hm,
          map_zero], rfl⟩)
    exact ⟨z, hz⟩
  refine ⟨AddMonoidHom.mk' u fun x y => ?_, fun n n₀ a a' h =>
    (hu ((n : ℚ)⁻¹ • a : matrix_parameter_space (Fin g))).mono fun N k => ?_⟩
  · obtain ⟨N, p, q, r⟩ := ((hu x).and ((hu y).and (hu (x + y)))).exists
    rw [← p, ← q, ← r, map_add]
  · refine ⟨_, QuotientAddGroup.eq_iff_sub_mem.1 (k.trans h).symm, ?_⟩
    change _ = _ + n • (_ - U N _)
    rw [map_smul, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀),
      add_sub_cancel]

theorem field_point_growth_bound_1 (h_mem_2487 : is_period_matrix Ω) (σ : RingAut ℂ) :
    ∃ Ω' u, is_period_matrix Ω' ∧ semilinear_endomorphism_condition σ u ∧ ∀ t, 2 • t ∈ prime_matrix_lattice _ →
    ∃ F', period_function_condition_1 Ω' (prime_matrix_lattice _) (2 ^ 2) F' ∧ PrescribedLocalFactors σ u (exists_torsion_scalar_translate Ω 2 t) F' := by
  obtain ⟨Ω', F, s, sec, k⟩ := exists_theta_value_galois_action h_mem_2487 σ
  choose U keep hU using fun N : ℕ => k N.factorial N.factorial_ne_zero
  obtain ⟨u, hu⟩ := exists_endomorphism_eventually_congruent U keep
  have deep : ∀ a : matrix_parameter_space (Fin g), ∀ᶠ N :
    ℕ in hyperfilter ℕ, N.factorial • a ∈ prime_matrix_lattice _ := fun a => by
    obtain ⟨m, m₀, hm⟩ := exists_nonzero_smul_mem_matrix_set a
    refine Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun N h => ?_)
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero m₀) h
    rw [hc, mul_nsmul]
    exact nsmul_mem hm c
  have int : ∀ N {n : ℕ} {a l}, n • a ∈ prime_matrix_lattice _ → l ∈ prime_matrix_lattice _ → ∃ z : ℤ,
    matrix_parameter_pairing ((2 * n) • l) (U N a) = 2 * z := by
    intro N n a l ha hl
    obtain ⟨z, -, hz, -⟩ := lattice_pairings_integral hl (keep N _ ha)
    refine ⟨z, ?_⟩
    rw [← hz, map_nsmul, ← one_smul ℕ (U N a), auxiliary_substitution_smul_smul, one_smul, ← one_smul ℕ l, auxiliary_substitution_smul_smul,
      one_smul]
    push_cast
    ring
  refine ⟨Ω', u, s, fun n n₀ a a' b b' ha hb p q => ?_, fun t ht => ?_⟩
  · obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d'⟩ := (((hu _ (by positivity) _ _ p).and
      (hu _ (by positivity) _ _ q)).and ((deep a).and (deep b))).exists
    obtain ⟨x, hx⟩ := int N hb hl
    obtain ⟨y, hy⟩ := int N ha hm
    obtain ⟨z, -, hz, -⟩ := lattice_pairings_integral hl hm
    have w := auxiliary_substitution_smul_smul (2 * n) (2 * n) l m
    rw [(hU N a d).2 b d', eq_comm]
    refine complex_phase_eq_of_even_shift (x - y + 2 * n * n * z) ?_
    rw [auxiliary_substitution_skew_1] at hy
    simp only [matrix_pairing_eq_sum, map_add, LinearMap.add_apply] at hx hy hz w ⊢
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
  have shift := congrFun (form.2 _ (nsmul_mem hm (2 * n))) (geometric_differential (U N a))
  rw [stable_of_integral_pairing, geometric_pairing_eq_matrix_pairing, hy,
    show complex_phase (((2 ^ 2 : ℕ) : ℝ) * ((2 * y : ℚ) : ℂ)) = 1 from
    (congrArg complex_phase (by push_cast; ring)).trans (complex_phase_even (4 * y)), one_mul,
      ← geometric_differential_add] at shift
  have move := translation_composition_formula (U N t) ((2 * 2) • l) F
  rw [complex_phase_eq_of_even_shift (y := 0) x (by rw [hx, zero_add]), Rat.cast_zero, complex_phase_zero, one_smul,
    mul_smul,
    stable_of_double_lattice_vector sec (nsmul_mem hl 2), ← mul_smul] at move
  rw [shift, ← move, exists_torsion_scalar_translate, two_smul_chain_reindex, two_smul_chain_reindex, stable_of_integral_pairing, stable_of_integral_pairing,
    geometric_pairing_eq_matrix_pairing, geometric_pairing_eq_matrix_pairing, Complex.ofReal_one, one_mul,
    one_mul,
    ← geometric_differential_add, ← geometric_differential_add, map_mul, (hU N t d).2 _ d', (hU N _ d'').1,
      map_add, map_nsmul]

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g n : ℕ} {σ τ : RingAut ℂ} {u v : AddMonoid.End (complex_matrix_space g)}
    {F G H : period_coordinate_space (Fin g) → ℂ}
  {a a' a'' : matrix_parameter_space (Fin g)}

private theorem TranslatedFrame.right (h : TranslatedFrame (v * u) n a a'') (k : TranslatedFrame u n a a') : TranslatedFrame v n a' a'' :=
  (congrArg v k).symm.trans h

private theorem TranslatedFrame.polarization_comparison (h : TranslatedFrame v n a a') (one : u * v = 1) : TranslatedFrame u n a' a :=
  TranslatedFrame.right (one ▸ rfl) h

private theorem PrescribedLocalFactors.mul (h : PrescribedLocalFactors τ v G H) (k : PrescribedLocalFactors σ u F G) :
    PrescribedLocalFactors (τ * σ) (v * u) F H := by
  intro n n₀ a a'' ha p
  obtain ⟨a', q⟩ := exists_translated_frame u (mul_ne_zero two_ne_zero n₀) a
  rw [RingAut.mul_apply, k n n₀ a a' ha q, h n n₀ a' a'' (q.target_nonneg_and_le (by
    positivity) ha) (p.right q)]

private theorem PrescribedLocalFactors.exi_104 (h : PrescribedLocalFactors σ u F G) (one : u * v = 1) : PrescribedLocalFactors σ⁻¹ v G F :=
    fun n n₀ a a' ha p => by
  rw [← h n n₀ a' a (p.target_nonneg_and_le (by positivity) ha) (p.polarization_comparison one)]
  exact σ.symm_apply_apply _

private theorem semilinear_endomorphism_condition.mul (h : semilinear_endomorphism_condition τ v) (k : semilinear_endomorphism_condition σ u) :
    semilinear_endomorphism_condition (τ * σ) (v * u) := by
  intro n n₀ a a'' b b'' ha hb p p'
  obtain ⟨a', q⟩ := exists_translated_frame u (mul_ne_zero two_ne_zero n₀) a
  obtain ⟨b', q'⟩ := exists_translated_frame u (mul_ne_zero two_ne_zero n₀) b
  rw [RingAut.mul_apply, k n n₀ a a' b b' ha hb q q', h n n₀ a' a'' b' b'' (q.target_nonneg_and_le (by
    positivity) ha)
    (q'.target_nonneg_and_le (by positivity) hb) (p.right q) (p'.right q')]

private theorem semilinear_endomorphism_condition.exi_104 (h : semilinear_endomorphism_condition σ u) (one : u * v = 1) : semilinear_endomorphism_condition σ⁻¹ v := by
  intro n n₀ a a' b b' ha hb p p'
  rw [← h n n₀ a' a b' b (p.target_nonneg_and_le (by positivity) ha) (p'.target_nonneg_and_le (by
    positivity) hb) (p.polarization_comparison one) (p'.polarization_comparison one)]
  exact σ.symm_apply_apply _

theorem semilinear_endomorphism_condition.taylor_substitution_of_scaled_coordinates (h : semilinear_endomorphism_condition σ u) : ∃ v, u * v = 1 ∧ v * u = 1 := by
  have inj : Function.Injective u := (injective_iff_map_eq_zero u).2 fun y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := exists_nonzero_smul_mem_matrix_set a
    have m₀ := mul_ne_zero two_ne_zero n₀
    obtain ⟨a', p⟩ := exists_translated_frame u m₀ a
    have k : ∀ x : matrix_parameter_space (Fin g), (2 * n) • (((2 * n : ℕ) : ℚ)⁻¹ • x : matrix_parameter_space (Fin g)) = x :=
      fun x => by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
    have mem : a' ∈ prime_matrix_lattice _ := by
      rw [← QuotientAddGroup.eq_zero_iff, ← k a', QuotientAddGroup.mk_nsmul, ← show _ = _ from p,
        ← map_nsmul,
        ← QuotientAddGroup.mk_nsmul, k, hy]
    have int : ∀ b ∈ prime_matrix_lattice _, matrix_parameter_pairing a b ∈ AddSubgroup.zmultiples 1 :=
      fun b hb => by
      obtain ⟨b', q⟩ := exists_translated_frame u m₀ b
      obtain ⟨s, -, hs, -⟩ :=
        lattice_pairings_integral mem (one_smul ℕ b' ▸ q.target_nonneg_and_le m₀
        (nsmul_mem hb 1))
      have e := h n n₀ a a' b b' hn (nsmul_mem hb n) p q
      obtain ⟨z, hz⟩ :=
        Complex.exp_eq_one_iff.1 (show complex_phase ((matrix_parameter_pairing a b : ℚ) + (matrix_parameter_pairing a b : ℚ)) =
        1 from σ.injective (by
        rw [complex_phase_add, map_mul, e, hs, ← complex_phase_add, ← two_mul, Rat.cast_intCast,
          complex_phase_even, map_one]))
      refine ⟨z, (zsmul_one z).trans (Rat.cast_injective (α := ℂ)
        (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_))⟩
      rw [Rat.cast_intCast]
      linear_combination -hz
    have unit : ∀ i, (Pi.single i 1 : Fin g → ℚ) ∈ AddSubgroup.pi Set.univ fun _ =>
      AddSubgroup.zmultiples 1 :=
      fun i => AddSubgroup.single_mem_pi i _ |>.2 fun _ => AddSubgroup.mem_zmultiples 1
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨fun i _ => ?_, fun i _ => ?_⟩
    · simpa [matrix_parameter_pairing] using int (0, Pi.single i 1) ⟨zero_mem _, unit i⟩
    · simpa [matrix_parameter_pairing] using int (Pi.single i 1, 0) ⟨unit i, zero_mem _⟩
  have exists_theta_mem_mul_with_smul_identity : Function.Surjective u := fun y => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := exists_nonzero_smul_mem_matrix_set a
    exact (((lattice_torsion_card_le (g := g) n₀).1.injOn_iff_bijOn_of_mapsTo (f := u) fun y
      (hy : n • y = 0) =>
      show n • u y = 0 by rw [← map_nsmul, hy, map_zero]).1 inj.injOn).surjOn
        ((QuotientAddGroup.eq_zero_iff _).2 hn : n • (a : complex_matrix_space g) = 0) |>.imp fun _ =>
          And.right
  let e := AddEquiv.ofBijective u ⟨inj, exists_theta_mem_mul_with_smul_identity⟩
  exact ⟨e.symm.toAddMonoidHom, AddMonoidHom.ext e.apply_symm_apply,
    AddMonoidHom.ext e.symm_apply_apply⟩

private theorem complex_phase_sum {I : Type} (s : Finset I) (x : I → ℚ) :
    complex_phase (∑ i ∈ s, x i : ℚ) = ∏ i ∈ s, complex_phase (x i) := by
  simp only [complex_phase, Rat.cast_sum, Finset.mul_sum, Complex.exp_sum]

private theorem orbit_action_compatibility {h : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    [MulAction (RingAut ℂ) I]
    (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ} (h_mem_2487 : ∀ i, is_period_matrix (Ω i))
    (m : RingAut ℂ → I → AddMonoid.End (complex_matrix_space g)) (one : ∀ i, m 1 i = 1)
    (mul : ∀ σ τ i, m (σ * τ) i = m σ i * m τ (σ⁻¹ • i)) (pair : ∀ σ i, semilinear_endomorphism_condition σ (m σ i))
    {F : I → period_coordinate_space (Fin g) → ℂ} (F₀ : ∀ i, F i ≠ 0) (form : ∀ i,
      period_function_condition_1 (Ω i) (prime_matrix_lattice _) (2 ^ 2) (F i))
    (conj : ∀ σ i, ∃ G, period_function_condition_1 (Ω i) (prime_matrix_lattice _) (2 ^ 2) G ∧
      PrescribedLocalFactors σ (m σ i) (F (σ⁻¹ • i)) G) :
    ∃ Y : ComplexTorusAction h 1 ⊤,
      {y : I → complex_matrix_space g | ∀ σ i, m σ i (y (σ⁻¹ • i)) = y i}.encard ≤ Y.nor_100.encard := by
  obtain ⟨Q, hQ⟩ := exists_coordinate_projection ε
  obtain ⟨A, hA⟩ : ∃ A : RingAut ℂ → AddMonoid.End (complex_matrix_space h), ∀ σ y i,
    Q (A σ y) i = m σ i (Q y (σ⁻¹ • i)) :=
    ⟨fun σ => Q.symm.toAddMonoidHom.comp ((AddMonoidHom.pi fun i => (m σ i).comp
      (Pi.evalAddMonoidHom (fun _ => complex_matrix_space g) (σ⁻¹ • i))).comp Q.toAddMonoidHom),
      fun σ y i => congrFun (Q.apply_symm_apply _) i⟩
  have mat_109 : ∀ {σ n a a'}, TranslatedFrame (A σ) n a a' → ∀ i,
      TranslatedFrame (m σ i) n (translated_frame_estimate_of_separation ε (σ⁻¹ • i) a) (translated_frame_estimate_of_separation ε i a') := fun {σ n a a'} p i => by
    have := hA σ ((n : ℚ)⁻¹ • a : matrix_parameter_space (Fin h)) i
    rw [show _ = _ from p, hQ, hQ] at this
    exact this.symm
  have mem : ∀ {n : ℕ} {a}, n • a ∈ prime_matrix_lattice (Fin h) → ∀ i,
    n • translated_frame_estimate_of_separation ε i a ∈ prime_matrix_lattice (Fin g) := fun k i =>
    ⟨fun _ _ => k.1 _ trivial, fun _ _ => k.2 _ trivial⟩
  choose G hG carry using conj
  refine ⟨⟨assembled_period_matrix ε Ω, prime_matrix_lattice _, ⟨⟨fun σ => A σ, AddMonoidHom.ext fun y =>
    Q.injective (funext fun i => ?_)⟩,
    fun σ τ => AddMonoidHom.ext fun y => Q.injective (funext fun i => ?_)⟩,
      adjoint_orbit_approximation_reindex ε h_mem_2487, one_ne_zero,
    le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_, fun σ =>
      ⟨2, two_ne_zero, _, product_translated_frames_ne_zero ε F₀, _,
      period_function_prod_1 ε form, period_function_prod_1 ε (hG σ), fun a => ?_⟩⟩,
    Set.encard_le_encard_of_injOn (f := Q.symm) (fun y hy σ => Q.injective (funext fun i =>
      ?_)) Q.symm.injective.injOn⟩
  · exact (hA 1 y i).trans (by rw [one, inv_one, one_smul]; rfl)
  · refine (hA (σ * τ) y i).trans (Eq.trans ?_ (hA σ (A τ y) i).symm)
    rw [hA, mul, _root_.mul_inv_rev, mul_smul]
    rfl
  · obtain ⟨n, n₀, ha⟩ := exists_nonzero_smul_mem_matrix_set a
    obtain ⟨k, k₀, hb⟩ := exists_nonzero_smul_mem_matrix_set b
    refine ⟨2 * (n * k), by positivity, fun a' b' p q => ?_⟩
    rw [translated_frame_separation_estimate ε, translated_frame_separation_estimate ε, complex_phase_sum, complex_phase_sum, map_prod,
      ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => pair σ i _ (by positivity) _ _ _ _
      (mem (mul_nsmul a n k ▸ nsmul_mem ha k) _) (mem (mul_smul n k b ▸ nsmul_mem hb n) _)
        (mat_109 p i) (mat_109 q i)
  · obtain ⟨n, n₀, ha⟩ := exists_nonzero_smul_mem_matrix_set a
    refine ⟨2 * n, by positivity, fun a' p => ?_⟩
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => carry σ i n n₀ _ _ (mem ha _) (mat_109 p i)
  · exact (hA σ _ i).trans (by rw [Q.apply_symm_apply, hy])

theorem number_field_matrix_condition_holds_3 : torus_action_transfer_to_top := by
  classical
  rintro g Γ ⟨Ω₀, L, α, s₀, k₀, le, ge, pairing, conjugate⟩ index
  obtain rfl : L = prime_matrix_lattice _ := le.antisymm fun l hl => one_smul ℕ l ▸ ge l hl
  set X : ComplexTorusAction g 1 Γ := ⟨Ω₀, _, α, s₀, k₀, le, ge, pairing, conjugate⟩
  have := Subgroup.fintypeOfIndexNeZero index
  choose Ω u h_mem_2487 pair coord using fun i : RingAut ℂ ⧸ Γ => field_point_growth_bound_1 s₀ i.out
  choose v right left using fun i => (pair i).taylor_substitution_of_scaled_coordinates
  have transport : ∀ i F, period_function_condition_1 Ω₀ (prime_matrix_lattice _) (2 ^ 2) F →
      ∃ G, period_function_condition_1 (Ω i) (prime_matrix_lattice _) (2 ^ 2) G ∧ PrescribedLocalFactors i.out (u i) F G :=
        fun i F hF => by
    obtain ⟨c, -, rfl, -⟩ := X.exists_even_period_witnesses two_ne_zero even_two hF
    choose G hG carry using fun b : paired_residue_indices (Fin g) (2 * 1) =>
      coord i (matrix_parameter_of_residues b) (nsmul_residue_mem_lattice two_ne_zero b)
    refine ⟨∑ b, i.out (c b) • G b, (theta_function_space _ _ _).sum_mem fun b _ =>
      (theta_function_space _ _ _).smul_mem _ (hG b),
      fun n n₀ a a' ha p => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (carry b n n₀ a a' ha p)
  let γ (σ : RingAut ℂ) (i : RingAut ℂ ⧸ Γ) : Γ :=
    ⟨i.out⁻¹ * (σ * (σ⁻¹ • i).out), QuotientGroup.eq.1 (by
    rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_inv_smul, QuotientGroup.out_eq'])⟩
  have split : ∀ σ i, i.out * ((γ σ i).1 * (σ⁻¹ • i).out⁻¹) = σ := fun σ i => by simp [γ, mul_assoc]
  obtain ⟨ρ, hρ, -⟩ := X.exists_equivariant_period_action two_ne_zero even_two
  have base : period_function_condition_1 Ω₀ (prime_matrix_lattice _) (2 ^ 2) (exists_torsion_scalar_translate Ω₀ 2 0) :=
    X.period_condition_torsion_translate even_two fun l _ => ⟨0, by simp [matrix_parameter_pairing]⟩
  choose F form carry using fun i => transport i _ base
  obtain ⟨Y, hY⟩ := orbit_action_compatibility (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    (Finite.equivFinOfCardEq Γ.index_eq_card.symm).symm)) h_mem_2487 (fun σ i =>
      u i * (α (γ σ i) * v (σ⁻¹ • i)))
    (fun i => by rw [show γ 1 i = 1 from Subtype.ext (by simp [γ]), map_one, one_mul, inv_one,
      one_smul, right])
    (fun σ τ i => by
      rw [show γ (σ * τ) i = γ σ i * γ τ (σ⁻¹ • i) from Subtype.ext (by
        simp [γ, mul_assoc, mul_smul]), map_mul,
        mul_assoc (u i), mul_assoc (α _) (v _), ← mul_assoc (v _), left, one_mul,
          _root_.mul_inv_rev, mul_smul,
        mul_assoc])
    (fun σ i => (congrArg (semilinear_endomorphism_condition · _) (split σ i)).mp ((pair i).mul (semilinear_endomorphism_condition.mul
      (fun _ n₀ _ _ _ _ => X.ex_auxiliary_substitution_congr n₀) ((pair _).exi_104 (right _)))))
    (fun i z => torsion_translate_ne_zero s₀ two_ne_zero 0 (eq_zero_of_vanishes_on_chain s₀ base.1 fun a => by
      obtain ⟨n, n₀, ha⟩ := exists_nonzero_smul_mem_matrix_set a
      obtain ⟨a', p⟩ := exists_translated_frame (u i) (mul_ne_zero two_ne_zero n₀) a
      exact (map_eq_zero i.out).1 ((carry i n n₀ a a' ha p).trans (congrFun z _)))) form fun σ i =>
    (transport i _ (ρ (γ σ i) ⟨_, base⟩).2).imp fun G k =>
      ⟨k.1, (congrArg (PrescribedLocalFactors · _ _ _) (split σ i)).mp
      (k.2.mul (PrescribedLocalFactors.mul (fun _ n₀ _ _ => X.action_apply_reindexed (ρ (γ σ i) ⟨_, base⟩).2 (hρ _ _) n₀)
        ((carry _).exi_104 (right _))))⟩
  refine ⟨Y, le_trans ?_ hY⟩
  refine Set.encard_le_encard_of_injOn (f := fun y i => u i y) (fun y hy σ i => congrArg (u i)
    ((congrArg (α _) (DFunLike.congr_fun (left _) y)).trans (hy _))) fun x _ y _ e => ?_
  exact (DFunLike.congr_fun (left default) x).symm.trans
    ((congrArg (v default) (congrFun e default)).trans
    (DFunLike.congr_fun (left default) y))

end NumberFieldEmbeddings_1

end
