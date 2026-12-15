import P.MemLatticeIffExistsEmbedding_M39338
import P.PadicComplexRealization_M04784
import P.NsmulInvSmul_M37019

namespace PlaneCurveParametrizationData.J

open Matrix int_106 DualLieFrames DualLieFrames.T is_dependent_over_set ComplexArithmetic.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : Equ_100}
  {e : Alg_100 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}
variable {Ω' : Matrix (Fin g) (Fin g) ℂ} {F : V (Fin g) → ℂ}

theorem exists_multiple_mem_branched_fiber {a : V (Fin g)} (h : IsRat a) : ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ BranchedFiberData g :=
  let ⟨m, l, a, b⟩ := h
  ⟨m, a, GeometricMatrix.exists_lattice_repr_of_mem.2 ⟨l, by rw [← b, Nat.cast_smul_eq_nsmul]⟩⟩

theorem exists_rational_nonzero_and_matrix (s : Adj_101 Ω) (σ : RingAut ℂ) : ∃ (Ω' : _) (F : V (Fin g) → ℂ), Adj_101 Ω' ∧
    DifferentiablePointGerm Ω' 1 F ∧ (∀ l ∈ BranchedFiberData g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x) ∧
    (∃ x, IsRat x ∧ F x ≠ 0) ∧ ∀ n, n ≠ 0 → ∃ U, semilinear_period_condition Ω σ F n U := by
  obtain ⟨Ω', F, Γ, s', h, p, z, k⟩ := theta_quasiperiodicity_and_graph s σ
  obtain ⟨a, a1, a2⟩ := dense_rat.exists_mem_open (isOpen_ne_fun s.integral_of_derivation_valuation_bounds.continuous_of_power_perturbation_bound
    (continuous_const (y := 0))) (Function.ne_iff.1 s.automorphic_norm_ne_zero)
  obtain ⟨m, m0, hm⟩ := exists_multiple_mem_branched_fiber a1
  have local_congruence_of_intertwining : ∀ {n : ℕ} (k : ℕ) {a}, n • a ∈ BranchedFiberData g → (k * n) • a ∈ BranchedFiberData g := fun k a e => by
    rw [mul_smul]
    exact nsmul_mem e k
  obtain ⟨U₀, d₀, ⟨u1, -, mem_subfield_of_algebraic_sequence⟩, triple_sub_one_mul_eq_zero⟩ := k (m * (4 * m)) (by positivity)
  have e0 := (mem_subfield_of_algebraic_sequence a (by rw [mul_comm]; exact local_congruence_of_intertwining _ hm)).1
  have ne : (d₀ • F) (U₀ a) ≠ 0 := e0 ▸ (map_ne_zero σ).2 a2
  refine ⟨Ω', d₀ • F, s', h.smul _, fun l hl x => by simp only [Pi.smul_apply, p l hl, smul_eq_mul]; ring,
    ⟨_, (GeometricMatrix.exists_lattice_repr_of_mem.1 (u1 _ hm)).elim fun l e => ⟨m, l, m0, by
      rw [e, map_nsmul, Nat.cast_smul_eq_nsmul]⟩, ne⟩, fun n n0 => ?_⟩
  obtain ⟨U, d, ⟨v1, v2, v3⟩, le_mul_pow_succ_of_div_le⟩ := k (n * (m * (4 * m))) (by positivity)
  obtain ⟨c, rfl⟩ : ∃ c, a = (4 * m) • c := ⟨_, (nsmul_inv_smul_1 (by omega) a).symm⟩
  rw [← mul_smul] at hm
  have l1 := z (U c - U₀ c) (by simpa using sub_mem (le_mul_pow_succ_of_div_le c (local_congruence_of_intertwining n hm)) (triple_sub_one_mul_eq_zero c hm))
  have e1 := (v3 ((4 * m) • c) (local_congruence_of_intertwining n (by
    rw [smul_comm]; exact nsmul_mem hm _))).1
  obtain ⟨i, hi⟩ := symplectic_pairing_integral (u1 _ hm) l1
  rw [show U ((4 * m) • c) = U₀ ((4 * m) • c) + 4 • m • (U c - U₀ c) by
    rw [map_nsmul, map_nsmul, ← mul_smul, smul_sub, add_sub_cancel], e0, Pi.smul_apply,
    Pi.smul_apply, p _ (nsmul_mem l1 m), AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) (2 * i) (by
      rw [mul_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, AdjointGeneratingTriple.sym_smul_left] at hi
      rw [← Nat.cast_smul_eq_nsmul ℝ m, AdjointGeneratingTriple.sym_smul_right_2, hi]
      push_cast
      ring), AdjointGeneratingTriple.ex_zero_2, one_mul] at e1
  obtain rfl : d₀ = d := mul_right_cancel₀ (right_ne_zero_of_mul ne) e1
  have exists_projective_image_data : ∀ {a}, n • a ∈ BranchedFiberData g → (n * (m * (4 * m))) • a ∈ BranchedFiberData g := fun e => by
    rw [mul_comm]
    exact local_congruence_of_intertwining _ e
  refine ⟨U, v1, fun x hx => ?_, fun a ha => ⟨(v3 a (exists_projective_image_data ha)).1, fun b hb =>
    (v3 a (exists_projective_image_data ha)).2 b (exists_projective_image_data hb)⟩⟩
  obtain ⟨l, evr_100, y, blm_100, e⟩ := v2 x hx
  exact ⟨l, evr_100, _, nsmul_mem blm_100 (m * (4 * m)), by rw [e, smul_smul, mul_assoc 4 n]⟩

theorem exists_uniform_sign_on_fiber (s : Adj_101 Ω) (p : ∀ l ∈ BranchedFiberData g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x)
    {n : ℕ} (hn : n ≠ 0) {U} (h : semilinear_period_condition Ω σ F n U) {b} (hb : b ∈ BranchedFiberData g) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ x, n • x ∈ BranchedFiberData g → trdeg_of_independent_coordinate_polynomials 1 b F x = ε * F x := by
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := h
  obtain ⟨l, a1, l₂, a2, rfl⟩ := mem_subfield_of_algebraic_sequence b hb
  obtain ⟨k, rfl⟩ := GeometricMatrix.exists_lattice_repr_of_mem.1 a1
  refine ⟨(-1) ^ (k.1 ⬝ᵥ k.2), by rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp,
    fun x hx => ?_⟩
  obtain ⟨a, a3, l₁, le_one_sub_inv_mul, e⟩ := mem_subfield_of_algebraic_sequence _ hx
  obtain ⟨a, rfl⟩ : ∃ c, a = n • c := ⟨_, (nsmul_inv_smul_1 hn a).symm⟩
  obtain rfl : x = U a + 4 • l₁ := nsmul_right_injective hn (by
    simp only [e, smul_add, map_nsmul, smul_smul, mul_comm])
  have c1 := congrArg σ (congrFun (s.lattice_action_eq_sign_smul k) a)
  rw [trdeg_of_independent_coordinate_polynomials, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, Complex.ofReal_one, one_mul, (triple_sub_one_mul_eq_zero a a3).1,
    (triple_sub_one_mul_eq_zero _ (nsmul_mem a1 n)).2 a a3, (triple_sub_one_mul_eq_zero _ (by
      rw [smul_add]; exact add_mem a3 (nsmul_mem a1 n))).1, map_add, map_zpow₀, map_neg,
    map_one] at c1
  have m := u1 _ a1
  have dot_product_singleton_words := nsmul_mem a2 n
  rw [mul_smul]
  generalize U (exists_kernel_vector_or_bounded_multiplier k) = β, U a = y, n • l₂ = l₃ at c1 m dot_product_singleton_words ⊢
  obtain ⟨i, hi⟩ := symplectic_pairing_integral m le_one_sub_inv_mul
  obtain ⟨j, hj⟩ := symplectic_pairing_integral m dot_product_singleton_words
  obtain ⟨o, ho⟩ := symplectic_pairing_integral dot_product_singleton_words le_one_sub_inv_mul
  rw [trdeg_of_independent_coordinate_polynomials, add_add_add_comm, ← smul_add, p _ (add_mem le_one_sub_inv_mul dot_product_singleton_words), p _ le_one_sub_inv_mul, mul_left_comm ((-1) ^ _), ← c1,
    ← mul_assoc, ← mul_assoc, ← AdjointGeneratingTriple.determinant_product_equations_add, ← AdjointGeneratingTriple.determinant_product_equations_add]
  congr 1
  refine AdjointGeneratingTriple.ex_eq_of_sub_even (4 * i + 2 * j + 8 * o) ?_
  simp only [← Nat.cast_smul_eq_nsmul ℝ, AdjointGeneratingTriple.sym_add_left_2, AdjointGeneratingTriple.sym_add_right_1, AdjointGeneratingTriple.sym_smul_left,
    AdjointGeneratingTriple.sym_smul_right_2, hi, hj, ho, AdjointGeneratingTriple.sym_skew (a := l₃) (b := y)]
  push_cast
  ring

theorem automorphism_preserves_scaled_representation (h : Adj_101 Ω) (σ : RingAut ℂ) : ∃ Ω' F, Adj_101 Ω' ∧ FilteredRationalSection Ω' (NondegenerateAdjointRepresentation _) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g), (∀ l ∈ NondegenerateAdjointRepresentation _, U l ∈ NondegenerateAdjointRepresentation _) ∧ ∀ a, N • a ∈ NondegenerateAdjointRepresentation _ →
      σ (EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a)) = F (chain_of_injective_reindexing (U a)) ∧
        ∀ b, N • b ∈ NondegenerateAdjointRepresentation _ → σ (ex (auxiliary_polynomial_substitution_1 a b : ℚ)) = ex (auxiliary_polynomial_substitution_1 (U a) (U b) : ℚ) := by
  obtain ⟨Ω', F, s, h1, p, ⟨x, x1, deformed_anticommutator⟩, k⟩ := exists_rational_nonzero_and_matrix h σ
  refine ⟨Ω', F, s, ⟨h1, fun b hb => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨m, m0, hm⟩ := exists_multiple_mem_branched_fiber x1
    refine ⟨trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing b) F x / F x, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := k m m0
      obtain ⟨ε, e1, e2⟩ := exists_uniform_sign_on_fiber h p m0 hU (mem_branched_fiber_iff_1.2 hb)
      rwa [e2 x hm, mul_div_cancel_right₀ _ deformed_anticommutator]
    · refine Continuous.ext_on dense_rat (h1.trdeg_of_independent_coordinate_polynomials s _).continuous_of_power_perturbation_bound (h1.smul _).continuous_of_power_perturbation_bound
        fun y hy => ?_
      obtain ⟨n, n0, hn⟩ := exists_multiple_mem_branched_fiber hy
      obtain ⟨U, hU⟩ := k (m * n) (by positivity)
      obtain ⟨ε, -, e2⟩ := exists_uniform_sign_on_fiber h p (by positivity) hU (mem_branched_fiber_iff_1.2 hb)
      rw [e2 x (by rw [mul_comm, mul_smul]; exact nsmul_mem hm _), mul_div_cancel_right₀ _ deformed_anticommutator]
      exact e2 y (by rw [mul_smul]; exact nsmul_mem hn _)
  · obtain ⟨U, u1, -, mem_subfield_of_algebraic_sequence⟩ := k N hN
    obtain ⟨U', v1, v2⟩ := exists_compatible_representation_maps u1
    have e : ∀ a b : auxiliary_index_type (Fin g), ((auxiliary_polynomial_substitution_1 a b : ℚ) : ℂ) = (sym (chain_of_injective_reindexing a) (chain_of_injective_reindexing b) : ℝ) := fun a b => by
      simp [sym, auxiliary_polynomial_substitution_1, chain_of_injective_reindexing, dotProduct]
    exact ⟨U', v2, fun a ha => ⟨v1 a ▸ (mem_subfield_of_algebraic_sequence _ (mem_branched_fiber_iff.2 ha)).1, fun b hb => by
      rw [e, e, v1, v1, (mem_subfield_of_algebraic_sequence _ (mem_branched_fiber_iff.2 ha)).2 _ (mem_branched_fiber_iff.2 hb)]⟩⟩

theorem action_trivial_of_fixes_torsion {c E θ} {Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type (Fin g) ⧸ NondegenerateAdjointRepresentation (Fin g))} (h : PadicComplexRealization e Ω c E θ)
    (hc : c ≠ 0) (k : CompatibleTorsionAction E θ Φ)
    (u : ∃ m, ∀ g : compatible_group_actions M, automorphism_level_condition m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    TorsionActionCompatibility E θ Φ := by
  refine ⟨fun r hr => EvenThetaCharacter.matrix_bound_of_split_map e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.exists_rational_intertwiner_of_weight_vanishing] using automorphic_norm_of_orbit_approximation h.sg (r := r) (by omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable Alg_100 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ Alg_100).trans (by simp))
  obtain ⟨σ, hσ⟩ := exists_action_comp_embedding e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, map_ring_bifiltration_exp_mul_exp⟩ := automorphism_preserves_scaled_representation h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q => ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [trdeg_of_independent_coordinate_polynomials, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (map_ring_bifiltration_exp_mul_exp N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.exists_rational_intertwiner_of_weight_vanishing, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end PlaneCurveParametrizationData.J
