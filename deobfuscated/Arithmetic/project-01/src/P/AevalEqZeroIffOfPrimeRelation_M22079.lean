import P.PairedFrameBoundOfDet_M92506
import P.ActionTrivialOfFixesTorsion_M27904
import P.AlgebraicNumbers_M47248

open Module Matrix ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData
open int_106 hiding Alg_100
open NumberFieldTower_1 (Alg_100)
open scoped InnerProductSpace
noncomputable section
namespace finite_place_sum

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : Equ_100} [NumberField M] {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100}
section
variable (q : n ≃ n')

def is_analytic_over_of_involution_preserving (a : V n') : V n := (a.1 ∘ q, a.2 ∘ q)

def aeval_eq_zero_iff_of_prime_relation : auxiliary_index_type n' →ₗ[ℚ] auxiliary_index_type n where
  toFun a := (a.1 ∘ q, a.2 ∘ q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem linear_forms_involutive (a : V n) : is_analytic_over_of_involution_preserving q (is_analytic_over_of_involution_preserving q.symm a) = a := by ext <;> simp [is_analytic_over_of_involution_preserving]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem index_equiv_apply_symm (a : auxiliary_index_type n) : aeval_eq_zero_iff_of_prime_relation q (aeval_eq_zero_iff_of_prime_relation q.symm a) = a := by ext <;> simp [aeval_eq_zero_iff_of_prime_relation]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem map_mem_integral_lattice {a : auxiliary_index_type n'} (h : a ∈ NondegenerateAdjointRepresentation n') : aeval_eq_zero_iff_of_prime_relation q a ∈ NondegenerateAdjointRepresentation n :=
  ⟨fun i _ => h.1 (q i) trivial, fun i _ => h.2 (q i) trivial⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem sym_reindex_1 (a b : V n') : sym (is_analytic_over_of_involution_preserving q a) (is_analytic_over_of_involution_preserving q b) = sym a b := by
  simp only [sym, is_analytic_over_of_involution_preserving, comp_equiv_dotProduct_comp_equiv]

omit [DecidableEq n] [DecidableEq n'] in
theorem auxiliary_substitution_eq (a b : auxiliary_index_type n') : auxiliary_polynomial_substitution_1 (aeval_eq_zero_iff_of_prime_relation q a) (aeval_eq_zero_iff_of_prime_relation q b) = auxiliary_polynomial_substitution_1 a b :=
  congrArg₂ (· - ·) (comp_equiv_dotProduct_comp_equiv _ _ q) (comp_equiv_dotProduct_comp_equiv _ _ q)

omit [DecidableEq n] [DecidableEq n'] in
theorem degree_mul_of_ne_zero (Ω : Matrix n' n' ℂ) (x : n' → ℂ) : Ω.submatrix q q *ᵥ (x ∘ q) = (Ω *ᵥ x) ∘ q := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

omit [DecidableEq n] [DecidableEq n'] in
theorem scale_estimate_comp (Ω : Matrix n' n' ℂ) (a : V n') : eve_101 (Ω.submatrix q q) (is_analytic_over_of_involution_preserving q a) = eve_101 Ω a ∘ q :=
  congrArg (· + complex_of_rooted_direction_system a.2 ∘ q) (degree_mul_of_ne_zero q Ω (complex_of_rooted_direction_system a.1))

omit [DecidableEq n] [DecidableEq n'] in
theorem valuation_pairing_eq_dot_product (Ω : Matrix n' n' ℂ) (a : V n') :
    complex_of_rooted_direction_system (is_analytic_over_of_involution_preserving q a).1 ⬝ᵥ eve_101 (Ω.submatrix q q) (is_analytic_over_of_involution_preserving q a) = complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a := by
  rw [scale_estimate_comp]
  exact comp_equiv_dotProduct_comp_equiv (complex_of_rooted_direction_system a.1) (eve_101 Ω a) q

omit [DecidableEq n] [DecidableEq n'] in
theorem automorphic_norm_reindex (Ω : Matrix n' n' ℂ) (a : V n') : EvenAutomorphicFunctionConditions (Ω.submatrix q q) (is_analytic_over_of_involution_preserving q a) = EvenAutomorphicFunctionConditions Ω a := by
  rw [EvenAutomorphicFunctionConditions, EvenAutomorphicFunctionConditions, valuation_pairing_eq_dot_product, scale_estimate_comp]
  congr 1
  unfold ComplexArithmetic.K.exists_aeval_compatible_specialization
  rw [← (Equiv.arrowCongr q.symm (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun l => congrArg ex ?_
  rw [← comp_equiv_dotProduct_comp_equiv (fun i => (l i : ℂ)) _ q]
  congr 1
  exact congrArg (· + 2 • (eve_101 Ω a ∘ q)) (degree_mul_of_ne_zero q Ω fun i => (l i : ℂ))

theorem orbit_approximation_submatrix (h : Adj_101 Ω') : Adj_101 (Ω'.submatrix q q) :=
  ⟨h.1.submatrix q, h.2.submatrix q.injective⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem adjoint_representation_reindex {F : V n' → ℂ} (h : FilteredRationalSection Ω' (NondegenerateAdjointRepresentation n') F) :
    FilteredRationalSection (Ω'.submatrix q q) (NondegenerateAdjointRepresentation n) fun a => F (is_analytic_over_of_involution_preserving q.symm a) := by
  obtain ⟨⟨f, f1, f2⟩, s⟩ := h
  refine ⟨⟨fun z => f (z ∘ q.symm), f1.comp (differentiable_pi.2 fun i => by fun_prop),
    fun a => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ x, a = is_analytic_over_of_involution_preserving q x := ⟨_, (linear_forms_involutive q a).symm⟩
    have := linear_forms_involutive q.symm a
    rw [Equiv.symm_symm] at this
    simp only [this, valuation_pairing_eq_dot_product, f2]
    rw [scale_estimate_comp]
    congr 2
    funext i
    simp
  · refine (s _ (map_mem_integral_lattice q.symm hb)).imp fun ε k => ⟨k.1, funext fun a => ?_⟩
    have := congrFun k.2 (is_analytic_over_of_involution_preserving q.symm a)
    simp only [trdeg_of_independent_coordinate_polynomials, Pi.smul_apply] at this ⊢
    rw [← this, ← sym_reindex_1 q.symm]
    rfl

end

theorem exists_conjugate_adjoint_approximation (h : Adj_101 Ω) (σ : RingAut ℂ) : ∃ Ω' F, Adj_101 Ω' ∧ FilteredRationalSection Ω' (NondegenerateAdjointRepresentation n) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n, (∀ l ∈ NondegenerateAdjointRepresentation n, U l ∈ NondegenerateAdjointRepresentation n) ∧ ∀ a, N • a ∈ NondegenerateAdjointRepresentation n →
      σ (EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a)) = F (chain_of_injective_reindexing (U a)) ∧
        ∀ b, N • b ∈ NondegenerateAdjointRepresentation n → σ (ex (auxiliary_polynomial_substitution_1 a b : ℚ)) = ex (auxiliary_polynomial_substitution_1 (U a) (U b) : ℚ) := by
  let q := Fintype.equivFin n
  obtain ⟨Ω', F, s, f, k⟩ := PlaneCurveParametrizationData.J.automorphism_preserves_scaled_representation (orbit_approximation_submatrix q.symm h) σ
  refine ⟨_, _, orbit_approximation_submatrix q s, adjoint_representation_reindex q f, fun N hN => ?_⟩
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence⟩ := k N hN
  have m : ∀ a, N • a ∈ NondegenerateAdjointRepresentation n → N • aeval_eq_zero_iff_of_prime_relation q.symm a ∈ NondegenerateAdjointRepresentation _ := fun a ha => by
    rw [← map_nsmul]
    exact map_mem_integral_lattice _ ha
  refine ⟨aeval_eq_zero_iff_of_prime_relation q ∘ₗ U ∘ₗ aeval_eq_zero_iff_of_prime_relation q.symm, fun l hl => map_mem_integral_lattice _ (u1 _ (map_mem_integral_lattice _ hl)), fun a ha =>
    ⟨?_, fun b hb => ?_⟩⟩
  · rw [← automorphic_norm_reindex q.symm]
    refine (mem_subfield_of_algebraic_sequence _ (m a ha)).1.trans (congrArg F ?_)
    exact (linear_forms_involutive q.symm _).symm
  · rw [← auxiliary_substitution_eq q.symm, (mem_subfield_of_algebraic_sequence _ (m a ha)).2 _ (m b hb)]
    simp only [LinearMap.comp_apply, auxiliary_substitution_eq]

theorem action_trivial_on_two_power_torsion {c : ℂ} {θ : auxiliary_index_type n → Alg_100} {Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n ⧸ NondegenerateAdjointRepresentation n)}
    (h : PadicComplexRealization e Ω c ε θ) (k : PlaneCurveParametrizationData.Lw ε θ Φ)
    (u : ∃ m, ∀ g : compatible_group_actions M, automorphism_level_condition m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    TorsionActionCompatibility ε θ Φ := by
  have hc : c ≠ 0 := left_ne_zero_of_mul (exists_nonzero_quadratic_slice h 0).choose_spec
  refine ⟨fun r hr => EvenThetaCharacter.matrix_bound_of_split_map e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.exists_rational_intertwiner_of_weight_vanishing] using automorphic_norm_of_orbit_approximation h.sg (r := r) (by omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable Alg_100 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ Alg_100).trans (by simp))
  obtain ⟨σ, hσ⟩ := exists_action_comp_embedding e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, map_ring_bifiltration_exp_mul_exp⟩ := exists_conjugate_adjoint_approximation h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q => ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [trdeg_of_independent_coordinate_polynomials, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (map_ring_bifiltration_exp_mul_exp N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.exists_rational_intertwiner_of_weight_vanishing, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end finite_place_sum

end
