import P.ChainOfInjectiveReindexing_M50399
import P.AnalyticActionHypotheses_M12672
import P.DualPairingDimensionBound_M18147
import P.ReductionNeZeroOfEven_M89814

namespace is_dependent_over_set

open Matrix MvPolynomial ComplexArithmetic.K
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

def wit_100 {k : Type} [NormedField k] (r : ℕ) (θ : auxiliary_index_type n → k) : Prop :=
  ∃ (j : ℕ) (C : ℝ), ∀ a b, r ^ (j + 1) • b ∈ NondegenerateAdjointRepresentation n →
    ∃ b', r ^ j • b' ∈ NondegenerateAdjointRepresentation n ∧ θ (a + b') ≠ 0 ∧ ‖θ (a + b)‖ ≤ C * ‖θ (a + b')‖

theorem exists_norm_aeval_le {σ F k : Type} [Field F] [NormedField k] (e : F →+* k) (Q : MvPolynomial σ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → F, (∀ i, ‖e (x i)‖ ≤ 1) → ‖e (aeval x Q)‖ ≤ C := by
  refine ⟨∑ d ∈ Q.support, ‖e (Q.coeff d)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun x hx => ?_⟩
  rw [aeval_def, eval₂_eq, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [map_mul, norm_mul, map_prod, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => ?_)
  rw [map_pow, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx i)

theorem homogeneous_vanishing_criterion_1 {σ A F k : Type} [Fintype σ] [CommRing A] [Field F] [IsAlgClosed F]
    [NormedField k] (e : F →+* k) (e₀ : A →+* F) (S : Finset (MvPolynomial σ A)) (J : σ → Prop)
    (h : ∀ x : σ → F, (∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0) →
      (∀ j, J j → x j = 0) → x = 0) :
    ∃ C : ℝ, ∀ x : σ → F, (∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0) → x ≠ 0 →
      ∀ i, ∃ j, J j ∧ x j ≠ 0 ∧ ‖e (x i)‖ ≤ C * ‖e (x j)‖ := by
  classical
  let Z : Set (σ → F) := {x | ∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0}
  let g : σ → MvPolynomial σ F := fun j => if J j then X j else 0
  have key : ∀ i, ∃ (E : ℕ) (Q : σ → MvPolynomial σ F), ∀ x ∈ Z,
      x i ^ E = ∑ j, aeval x (Q j) * if J j then x j else 0 := fun i => by
    have : (X i : MvPolynomial σ F) ∈ (vanishingIdeal F Z ⊔ Ideal.span (Set.range g)).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := F)]
      intro x hx
      rw [h x (fun c m hm => ?_) fun j hj => ?_]
      · simp
      · have e1 : ∀ (m : MvPolynomial σ A) (y : σ → F), aeval y (eval₂ (C.comp e₀) (fun i => C c * X i) m :
            MvPolynomial σ F) = eval₂ e₀ (fun i => c * y i) m := fun m y => by
          induction m using MvPolynomial.induction_on with
          | C a => simp
          | add p q a b => simp only [eval₂_add, map_add, a, b]
          | mul_X p i a => simp only [eval₂_mul, eval₂_X, map_mul, a, aeval_C, aeval_X,
              Algebra.algebraMap_self, RingHom.id_apply]
        rw [← e1]
        exact hx _ (Ideal.mem_sup_left fun y hy => (e1 m y).trans (hy c m hm))
      · simpa [g, hj] using hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
    obtain ⟨E, hE⟩ := this
    obtain ⟨β, hβ, y, hy, e1⟩ := Submodule.mem_sup.1 hE
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hy
    refine ⟨E, Q, fun x hx => ?_⟩
    have := congrArg (aeval x) e1
    rw [map_add, hβ x hx, zero_add, map_sum, map_pow, aeval_X] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, g]
    split_ifs <;> simp
  choose E Q hQ using key
  choose c c0 hc using fun i j => exists_norm_aeval_le e (Q i j)
  refine ⟨∑ i, ∑ j, c i j, fun x hx x0 i => ?_⟩
  have : Nonempty σ := ⟨i⟩
  obtain ⟨i₀, hi⟩ := Finite.exists_max fun i => ‖e (x i)‖
  obtain ⟨j₀, hj⟩ := Finite.exists_max fun j => ‖e (if J j then x j else 0)‖
  have n0 : 0 < ‖e (x i₀)‖ := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 x0
    exact (norm_pos_iff.2 ((map_ne_zero e).2 ha)).trans_le (hi a)
  have x1 : x i₀ ≠ 0 := (map_ne_zero e).1 (norm_pos_iff.1 n0)
  have h1 := hQ i₀ (fun a => (x i₀)⁻¹ * x a) fun c m hm => by
    simpa only [mul_assoc] using hx (c * (x i₀)⁻¹) m hm
  simp only [inv_mul_cancel₀ x1, one_pow] at h1
  have h2 : ‖e (x i₀)‖ ≤ (∑ j, c i₀ j) * ‖e (if J j₀ then x j₀ else 0)‖ := by
    have := congrArg (fun z => ‖e (x i₀ * z)‖) h1
    simp only [mul_one, Finset.mul_sum, map_sum] at this
    rw [this, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_left_comm, map_mul, norm_mul]
    refine mul_le_mul (hc _ _ _ fun a => ?_) (le_trans (le_of_eq ?_) (hj j)) (norm_nonneg _) (c0 _ _)
    · rw [map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ n0, mul_one]
      exact hi a
    · split_ifs
      · rw [mul_inv_cancel_left₀ x1]
      · rw [mul_zero]
  by_cases blo_104 : J j₀
  · rw [if_pos blo_104] at h2
    refine ⟨j₀, blo_104, fun k => ?_, (hi i).trans (h2.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i => ∑ j, c i j)
        (fun a _ => Finset.sum_nonneg fun b _ => c0 a b) (Finset.mem_univ i₀)) (norm_nonneg _)))⟩
    rw [k, map_zero, norm_zero, mul_zero] at h2
    exact h2.not_gt n0
  · rw [if_neg blo_104, map_zero, norm_zero, mul_zero] at h2
    exact absurd n0 h2.not_gt

def lattice_pair_index (l : (n → ℤ) × (n → ℤ)) : auxiliary_index_type n := (fun i => l.1 i, fun i => l.2 i)

omit [Fintype n] [DecidableEq n] in
theorem mem_adjoint_iff_lattice_pair {a : auxiliary_index_type n} : a ∈ NondegenerateAdjointRepresentation n ↔ ∃ l, a = lattice_pair_index l := by
  constructor
  · rintro ⟨h1, h2⟩
    choose u hu using fun i => AddSubgroup.mem_zmultiples_iff.1 (h1 i trivial)
    choose v wed_100 using fun i => AddSubgroup.mem_zmultiples_iff.1 (h2 i trivial)
    exact ⟨(u, v), Prod.ext (funext fun i => by simp [lattice_pair_index, ← hu])
      (funext fun i => by simp [lattice_pair_index, ← wed_100])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [lattice_pair_index]⟩, fun i _ => ⟨l.2 i, by simp [lattice_pair_index]⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem chain_reindex_add (a b : auxiliary_index_type n) : chain_of_injective_reindexing (a + b) = chain_of_injective_reindexing a + chain_of_injective_reindexing b := by
  ext i <;> simp [chain_of_injective_reindexing]

omit [Fintype n] [DecidableEq n] in
theorem reindexing_nsmul (m : ℕ) (a : auxiliary_index_type n) : chain_of_injective_reindexing (m • a) = (m : ℝ) • chain_of_injective_reindexing a := by
  ext i <;> simp [chain_of_injective_reindexing]

omit [Fintype n] [DecidableEq n] in
theorem lattice_pair_chain_eq_embedding (l : (n → ℤ) × (n → ℤ)) : chain_of_injective_reindexing (lattice_pair_index l) = exists_kernel_vector_or_bounded_multiplier l := by
  ext i <;> simp [chain_of_injective_reindexing, lattice_pair_index, exists_kernel_vector_or_bounded_multiplier]

omit [Fintype n] [DecidableEq n] in
theorem reindex_quadratic_slice {m : ℕ} (b : FiniteRelationWitnesses n m) : chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b) = field_range_le_of_ratios_generate b := by
  ext i <;> simp [chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three, field_range_le_of_ratios_generate]

omit [DecidableEq n] in
theorem sym_chain_eq_substitution (a b : auxiliary_index_type n) : sym (chain_of_injective_reindexing a) (chain_of_injective_reindexing b) = auxiliary_polynomial_substitution_1 a b := by
  simp [sym, auxiliary_polynomial_substitution_1, chain_of_injective_reindexing, dotProduct]

omit [Fintype n] [DecidableEq n] in
theorem exists_lattice_decomposition {m : ℕ} (hm : m ≠ 0) {b : auxiliary_index_type n} (h : m • b ∈ NondegenerateAdjointRepresentation n) :
    ∃ (i : FiniteRelationWitnesses n m) (l : (n → ℤ) × (n → ℤ)), b = exists_coordinate_slice_degree_lt_three i + lattice_pair_index l := by
  obtain ⟨l, hl⟩ := mem_adjoint_iff_lattice_pair.1 h
  have m0 : (0 : ℤ) < m := by omega
  have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have key : ∀ (q : ℚ) (z : ℤ), m * q = z → ∃ (i : Fin m) (w : ℤ), q = (i : ℚ) / m + w := by
    intro q z e
    have h1 := Int.emod_nonneg z m0.ne'
    have h2 := Int.emod_lt_of_pos z m0
    refine ⟨⟨(z % m).toNat, by omega⟩, z / m, ?_⟩
    have h3 : (((z % m).toNat : ℕ) : ℚ) = (z % m : ℤ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((z % m : ℤ) : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast Int.emod_add_mul_ediv z m
    simp only [h3]
    field_simp
    linear_combination e - h4
  choose u u' hu using fun i => key (b.1 i) (l.1 i) (by
    simpa [lattice_pair_index] using congrFun (congrArg Prod.fst hl) i)
  choose v v' wed_100 using fun i => key (b.2 i) (l.2 i) (by
    simpa [lattice_pair_index] using congrFun (congrArg Prod.snd hl) i)
  exact ⟨(u, v), (u', v'), Prod.ext (funext hu) (funext wed_100)⟩

theorem automorphic_translation (h : Adj_101 Ω) (x : V n) (l : (n → ℤ) × (n → ℤ)) :
    EvenAutomorphicFunctionConditions Ω (x + exists_kernel_vector_or_bounded_multiplier l) = ex ((l.1 ⬝ᵥ l.2 : ℤ) - sym (exists_kernel_vector_or_bounded_multiplier l) x) * EvenAutomorphicFunctionConditions Ω x := by
  have := congrFun (h.lattice_action_eq_sign_smul l) x
  simp only [trdeg_of_independent_coordinate_polynomials, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul] at this
  refine mul_left_cancel₀ (ex_ne_zero_2 (sym (exists_kernel_vector_or_bounded_multiplier l) x)) ?_
  rw [this, ← mul_assoc, ← ex_add, add_sub_cancel, ex_int_eq_neg_one_zpow]

theorem exists_unit_norm_exp_lift (ι : int_106.Alg_100 →+* ℂ) {k : Type} [NormedField k] (e : int_106.Alg_100 →+* k) (q : ℚ) :
    ∃ w, ι w = ex q ∧ ‖e w‖ = 1 := by
  have n0 : 2 * q.den ≠ 0 := mul_ne_zero two_ne_zero q.den_nz
  have h1 : ex q ^ (2 * q.den) = 1 := by
    rw [← ex_even_int q.num, ex, ex, ← Complex.exp_nat_mul]
    congr 1
    have : (q.num : ℂ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
    rw [this]; push_cast; ring
  obtain ⟨w, hw⟩ := phase_coefficient_condition.dual_pairing_dimension_bound ι (IsAlgebraic.of_pow (Nat.pos_of_ne_zero n0)
    (h1 ▸ isAlgebraic_one) : IsAlgebraic ℚ (ex q))
  refine ⟨w, hw, (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 ?_⟩
  rw [← norm_pow, ← map_pow, show w ^ (2 * q.den) = 1 from ι.injective (by rw [map_pow, hw, h1, map_one]), map_one,
    norm_one]

omit [DecidableEq n] in
theorem exists_compact_lattice_cover : ∃ K : Set (V n), IsCompact K ∧ ∀ a, ∃ x ∈ K, ∃ l, a = x + exists_kernel_vector_or_bounded_multiplier l := by
  refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, fun a =>
    ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_,
      (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), by ext i <;> simp [exists_kernel_vector_or_bounded_multiplier]⟩⟩
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩

omit [DecidableEq n] in
theorem image_of_saturated_indices {r : ℕ} (hr : 2 ≤ r) : Dense (chain_of_injective_reindexing '' {b : auxiliary_index_type n | ∃ j, r ^ j • b ∈ NondegenerateAdjointRepresentation n}) := by
  rw [Metric.dense_iff]
  intro a ε ε0
  have r1 : (1 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ε⁻¹ r1
  have m0 : (0 : ℝ) < (r : ℝ) ^ j := by positivity
  have tendsto_inv_pow_at_top_zero : (r : ℚ) ≠ 0 := by positivity
  have key : ∀ x : ℝ, dist ((((⌊(r : ℝ) ^ j * x⌋ : ℚ) / r ^ j : ℚ) : ℝ)) x < ε := by
    intro x
    have h1 := Int.floor_le ((r : ℝ) ^ j * x)
    have h2 := Int.lt_floor_add_one ((r : ℝ) ^ j * x)
    push_cast
    rw [Real.dist_eq, show (⌊(r : ℝ) ^ j * x⌋ : ℝ) / r ^ j - x =
      (⌊(r : ℝ) ^ j * x⌋ - r ^ j * x) / r ^ j by field_simp, abs_div, abs_of_pos m0, div_lt_iff₀ m0]
    have := (inv_lt_iff_one_lt_mul₀' ε0).1 hj
    refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) this <;> linarith
  refine ⟨_, ?_, (fun i => (⌊(r : ℝ) ^ j * a.1 i⌋ : ℚ) / r ^ j,
    fun i => (⌊(r : ℝ) ^ j * a.2 i⌋ : ℚ) / r ^ j), ⟨j, mem_adjoint_iff_lattice_pair.2
      ⟨(fun i => ⌊(r : ℝ) ^ j * a.1 i⌋, fun i => ⌊(r : ℝ) ^ j * a.2 i⌋), ?_⟩⟩, rfl⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [lattice_pair_index] <;> field_simp

theorem exists_nonzero_norm_translate (h : Adj_101 Ω) {r : ℕ} (hr : 2 ≤ r) :
    ∃ j, ∀ a : V n, ∃ b : auxiliary_index_type n, r ^ j • b ∈ NondegenerateAdjointRepresentation n ∧ EvenAutomorphicFunctionConditions Ω (a + chain_of_injective_reindexing b) ≠ 0 := by
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_compact_lattice_cover (n := n)
  have matrix_reduction_of_auxiliary_bounds := h.integral_of_derivation_valuation_bounds.continuous_of_power_perturbation_bound
  have up : ∀ {i j : ℕ} {b : auxiliary_index_type n}, i ≤ j → r ^ i • b ∈ NondegenerateAdjointRepresentation n → r ^ j • b ∈ NondegenerateAdjointRepresentation n := by
    intro i j b e hb
    rw [← Nat.sub_add_cancel e, pow_add, mul_smul]
    exact nsmul_mem hb _
  obtain ⟨j, hj⟩ := shifted_commutator_sandwich_eq_zero.elim_directed_family_closed
    (fun j : ℕ => {a | ∀ b : auxiliary_index_type n, r ^ j • b ∈ NondegenerateAdjointRepresentation n → EvenAutomorphicFunctionConditions Ω (a + chain_of_injective_reindexing b) = 0})
    (fun j => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_eq (matrix_reduction_of_auxiliary_bounds.comp (continuous_id.add continuous_const)) continuous_const)
    (Set.disjoint_left.2 fun a _ ha => h.automorphic_norm_ne_zero (by
      have := Continuous.ext_on (image_of_saturated_indices (n := n) hr) (matrix_reduction_of_auxiliary_bounds.comp (continuous_const_add a))
        (continuous_const (y := 0)) (by
          rintro _ ⟨b, ⟨j, hb⟩, rfl⟩
          exact Set.mem_iInter.1 ha j b hb)
      funext x
      simpa using congrFun this (x - a)))
    (directed_of_isDirected_le fun i j e a ha b hb => ha b (up e hb))
  refine ⟨j, fun a => ?_⟩
  obtain ⟨x, hx, l, rfl⟩ := mul_106 a
  by_contra! H
  refine Set.disjoint_left.1 hj hx fun b hb => ?_
  have := H b hb
  rw [add_right_comm, automorphic_translation h] at this
  exact (mul_eq_zero.1 this).resolve_left (ex_ne_zero_2 _)

theorem normalized_complex_reduction_formula (h : Adj_101 Ω) (m : ℕ) (a : V n) :
    weierstrass_root_parameters m Ω (eve_101 Ω a) = (ex (m ^ 2 * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)))⁻¹ • ComplexArithmetic.K.exi_110 m Ω a := by
  rw [h.four_tuple_congr, smul_smul, inv_mul_cancel₀ (ex_ne_zero_2 _), one_smul]

theorem exists_finite_projective_constraints (h : Adj_101 Ω) {m : ℕ} (hm : Even m) (m0 : m ≠ 0) (ι : int_106.Alg_100 →+* ℂ)
    (ha : ∀ a : auxiliary_index_type n, ∃ (c : ℂ) (w : FiniteRelationWitnesses n m → int_106.Alg_100),
      weierstrass_root_parameters m Ω (eve_101 Ω (chain_of_injective_reindexing a)) = c • fun i => ι (w i)) :
    ∃ S : Finset (MvPolynomial (Σ _ : Unit, FiniteRelationWitnesses n m) AnalyticActionHypotheses), ∀ P : Unit → FiniteRelationWitnesses n m → ℂ, (∀ j, P j ≠ 0) →
      (satisfies_polynomial_system (ι.comp (algebraMap AnalyticActionHypotheses int_106.Alg_100)) S P ↔
        ∃ u ∈ Set.univ, ∀ j, ∃ c : ℂ, P j = c • weierstrass_root_parameters m Ω u) := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_compact_lattice_cover (n := n)
  have ana_103 : ∀ m, AnalyticOnNhd ℂ (weierstrass_root_parameters m Ω) Set.univ := fun m =>
    differentiable_period_family (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m
  have ne : ∀ m, Even m → m ≠ 0 → ∀ u, weierstrass_root_parameters m Ω u ≠ 0 := fun m e e0 u => by
    obtain ⟨a, rfl⟩ := P.surjective u
    rw [hP, normalized_complex_reduction_formula h]
    exact smul_ne_zero (inv_ne_zero (ex_ne_zero_2 _)) (h.reduction_ne_zero_of_even e e0 a)
  have valuation_bound_polynomial_eval : ∀ m, Even m → ∀ x l, ∃ c : ℂ, weierstrass_root_parameters m Ω (P (x + exists_kernel_vector_or_bounded_multiplier l)) = c • weierstrass_root_parameters m Ω (P x) :=
    fun m e x l => ⟨_, by rw [hP, normalized_complex_reduction_formula h, h.even_theta_lattice_translate e, h.four_tuple_congr, smul_smul, smul_smul]⟩
  have cp : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ u ∈ Set.univ, ∃ x ∈ C,
      (∀ _ : Unit, ∃ c : ℂ, weierstrass_root_parameters m Ω u = c • weierstrass_root_parameters m Ω x) ∧
        ∀ _ : Unit, ∃ c : ℂ, weierstrass_root_parameters 2 Ω u = c • weierstrass_root_parameters 2 Ω x :=
    ⟨P '' K, shifted_commutator_sandwich_eq_zero.image P.continuous, Set.subset_univ _, fun u _ => by
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨x, hx, l, rfl⟩ := mul_106 a
      exact ⟨_, ⟨x, hx, rfl⟩, fun _ => valuation_bound_polynomial_eval m hm x l, fun _ => valuation_bound_polynomial_eval 2 even_two x l⟩⟩
  obtain ⟨S, hS⟩ := AnalyticFamilyOnDomain.uniform_bound_of_compact_cover (K := Unit) (J := Unit) (g := fun _ => weierstrass_root_parameters 2 Ω)
    (f := fun _ => weierstrass_root_parameters m Ω) ⟨isOpen_univ, isPreconnected_univ, fun _ => ana_103 2,
      fun u _ _ => ne 2 even_two two_ne_zero u,
      cp.imp fun C k => ⟨k.1, k.2.1, fun u hu => (k.2.2 u hu).imp fun x hx => ⟨hx.1, hx.2.2⟩⟩,
      fun u _ t k => (k ()).elim fun c hc => h.translation_eq_zero_of_root_scaling hc⟩ (fun _ => ana_103 m)
    (fun u _ _ => ne m hm m0 u) cp
  exact satisfies_polynomial_system.hypersurface_bound_of_jacobian (fun _ => ana_103 m) (fun u _ _ => ne m hm m0 u) hS ι
    (T := P '' (chain_of_injective_reindexing '' {b : auxiliary_index_type n | ∃ j, 2 ^ j • b ∈ NondegenerateAdjointRepresentation n})) (Set.subset_univ _)
    (fun g hg z y _ => congrFun (Continuous.ext_on
      (P.surjective.denseRange.dense_image P.continuous (image_of_saturated_indices le_rfl))
      (continuousOn_univ.1 hg.continuousOn) continuous_const z) y) (by
      rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩ _
      rw [hP]
      exact ha a)

theorem algebraic_coordinate_scaling {I : Type} (ι : int_106.Alg_100 →+* ℂ) (S : Finset (MvPolynomial (Σ _ : Unit, I) AnalyticActionHypotheses))
    (x : (Σ _ : Unit, I) → int_106.Alg_100) : (∀ c : int_106.Alg_100, ∀ p ∈ S,
      eval₂ (algebraMap AnalyticActionHypotheses int_106.Alg_100) (fun i => c * x i) p = 0) ↔
      satisfies_polynomial_system (ι.comp (algebraMap AnalyticActionHypotheses int_106.Alg_100)) S fun u i => ι (x ⟨u, i⟩) := by
  rw [satisfies_polynomial_system.map ι (P := fun u i => x ⟨u, i⟩)]
  exact ⟨fun k c => k (c ()), fun k c => k fun _ => c⟩

theorem polynomial_subspace_of_embedding (h : Adj_101 Ω) {r : ℕ} (hr : 2 ≤ r) (ι : int_106.Alg_100 →+* ℂ) {θ : auxiliary_index_type n → int_106.Alg_100} {c : ℂ}
    (hθ : ∀ a, EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a) = c * ι (θ a)) {k : Type} [NormedField k] (e : int_106.Alg_100 →+* k) :
    wit_100 r fun a => e (θ a) := by
  obtain ⟨j, hj⟩ := exists_nonzero_norm_translate h hr
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * r ^ (j + 1) := ⟨_, rfl⟩
  have m0 : m ≠ 0 := hm ▸ mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega))
  have mul_idempotent_both : Even m := hm ▸ even_two_mul _
  have c0 : c ≠ 0 := by
    obtain ⟨b, -, hb⟩ := hj 0
    rw [zero_add, hθ] at hb
    exact left_ne_zero_of_mul hb
  have up : ∀ b : auxiliary_index_type n, r ^ (j + 1) • b ∈ NondegenerateAdjointRepresentation n → m • b ∈ NondegenerateAdjointRepresentation n := fun b hb => by
    rw [hm, mul_smul]; exact nsmul_mem hb _
  have homogeneous_system_of_integral_extension : ∀ a : auxiliary_index_type n, ∃ (d : ℂ) (w : FiniteRelationWitnesses n m → int_106.Alg_100), d ≠ 0 ∧ (∀ i, ‖e (w i)‖ = 1) ∧
      weierstrass_root_parameters m Ω (eve_101 Ω (chain_of_injective_reindexing a)) = d • fun i => ι (w i * θ (m • a + exists_coordinate_slice_degree_lt_three i)) := fun a => by
    choose w tez_100 twm_100 using fun i : FiniteRelationWitnesses n m => exists_unit_norm_exp_lift ι e (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three i) (m • a))
    refine ⟨_, w, mul_ne_zero (inv_ne_zero (ex_ne_zero_2
      (m ^ 2 * (complex_of_rooted_direction_system (chain_of_injective_reindexing a).1 ⬝ᵥ eve_101 Ω (chain_of_injective_reindexing a))))) c0, twm_100, ?_⟩
    rw [normalized_complex_reduction_formula h, mul_smul]
    congr 1
    funext i
    simp only [ComplexArithmetic.K.exi_110, trdeg_of_independent_coordinate_polynomials, Pi.smul_apply, smul_eq_mul]
    rw [← reindexing_nsmul, ← reindex_quadratic_slice, ← chain_reindex_add, hθ, sym_chain_eq_substitution, map_mul, tez_100]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ratCast]
    ring
  obtain ⟨S, hS⟩ := exists_finite_projective_constraints h mul_idempotent_both m0 ι fun a => by
    obtain ⟨d, w, -, -, k⟩ := homogeneous_system_of_integral_extension a
    exact ⟨d, _, k⟩
  have prime_ideal_matrix_lift : ∀ x : (Σ _ : Unit, FiniteRelationWitnesses n m) → int_106.Alg_100, (∀ c : int_106.Alg_100, ∀ p ∈ S,
      eval₂ (algebraMap AnalyticActionHypotheses int_106.Alg_100) (fun i => c * x i) p = 0) ↔
      satisfies_polynomial_system (ι.comp (algebraMap AnalyticActionHypotheses int_106.Alg_100)) S fun u i => ι (x ⟨u, i⟩) := algebraic_coordinate_scaling ι S
  have nz : ∀ x : (Σ _ : Unit, FiniteRelationWitnesses n m) → int_106.Alg_100, x ≠ 0 →
      ∀ u : Unit, (fun i => ι (x ⟨u, i⟩)) ≠ 0 := fun x x0 u k =>
    x0 (funext fun i => (map_eq_zero ι).1 (congrFun k i.2))
  obtain ⟨C, hC⟩ := homogeneous_vanishing_criterion_1 e (algebraMap AnalyticActionHypotheses int_106.Alg_100) S (fun i => r ^ j • exists_coordinate_slice_degree_lt_three i.2 ∈ NondegenerateAdjointRepresentation n)
    fun x hx blo_104 => by_contra fun x0 => by
      obtain ⟨u, -, k⟩ := (hS _ (nz x x0)).1 ((prime_ideal_matrix_lift x).1 hx)
      obtain ⟨d, hd⟩ := k ()
      obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨b, evr_100, blm_100⟩ := hj ((m : ℝ) • a)
      obtain ⟨i, l, rfl⟩ := exists_lattice_decomposition m0 (up b (by rw [pow_succ', mul_smul]; exact nsmul_mem evr_100 _))
      rw [chain_reindex_add, lattice_pair_chain_eq_embedding, reindex_quadratic_slice, ← add_assoc, automorphic_translation h] at blm_100
      rw [smul_add] at evr_100
      have shifted_commutator_sandwich_eq_zero := congrFun hd i
      rw [blo_104 ⟨(), i⟩ ((add_mem_cancel_right (nsmul_mem (mem_adjoint_iff_lattice_pair.2 ⟨l, rfl⟩) _)).1 evr_100), map_zero, hP,
        normalized_complex_reduction_formula h] at shifted_commutator_sandwich_eq_zero
      simp only [Pi.smul_apply, smul_eq_mul, ComplexArithmetic.K.exi_110, trdeg_of_independent_coordinate_polynomials, zero_eq_mul, mul_eq_zero, inv_eq_zero,
        ex_ne_zero_2, right_ne_zero_of_mul blm_100, or_false] at shifted_commutator_sandwich_eq_zero
      exact nz x x0 () (by rw [hd, shifted_commutator_sandwich_eq_zero, zero_smul])
  refine ⟨j, C, fun a b hb => ?_⟩
  obtain ⟨i, l, rfl⟩ := exists_lattice_decomposition m0 (up b hb)
  obtain ⟨d, w, d0, tez_100, k⟩ := homogeneous_system_of_integral_extension ((m : ℚ)⁻¹ • a)
  rw [← Nat.cast_smul_eq_nsmul ℚ m, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)] at k
  have x0 : (fun i : Σ _ : Unit, FiniteRelationWitnesses n m => w i.2 * θ (a + exists_coordinate_slice_degree_lt_three i.2)) ≠ 0 := fun z => by
    have shifted_commutator_sandwich_eq_zero := h.reduction_ne_zero_of_even mul_idempotent_both m0 (chain_of_injective_reindexing ((m : ℚ)⁻¹ • a))
    rw [h.four_tuple_congr, k] at shifted_commutator_sandwich_eq_zero
    refine shifted_commutator_sandwich_eq_zero (funext fun i => ?_)
    have : w i * θ (a + exists_coordinate_slice_degree_lt_three i) = 0 := congrFun z ⟨(), i⟩
    simp only [Pi.smul_apply, this, map_zero, smul_zero, Pi.zero_apply]
  have x1 := (hS _ (nz _ x0)).2 ⟨eve_101 Ω (chain_of_injective_reindexing ((m : ℚ)⁻¹ • a)), trivial, fun _ =>
    ⟨d⁻¹, by rw [k, inv_smul_smul₀ d0]⟩⟩
  obtain ⟨i', h1, h2, h3⟩ := hC (fun i : Σ _ : Unit, FiniteRelationWitnesses n m => w i.2 * θ (a + exists_coordinate_slice_degree_lt_three i.2))
    ((prime_ideal_matrix_lift _).2 x1) x0 ⟨(), i⟩
  refine ⟨exists_coordinate_slice_degree_lt_three i'.2, h1, (map_ne_zero e).2 (right_ne_zero_of_mul h2), ?_⟩
  simp only [map_mul, norm_mul, tez_100, one_mul] at h3
  obtain ⟨v, v1, v2⟩ := exists_unit_norm_exp_lift ι e ((l.1 ⬝ᵥ l.2 : ℤ) - auxiliary_polynomial_substitution_1 (lattice_pair_index l) (a + exists_coordinate_slice_degree_lt_three i))
  have : θ (a + (exists_coordinate_slice_degree_lt_three i + lattice_pair_index l)) = v * θ (a + exists_coordinate_slice_degree_lt_three i) := ι.injective (mul_left_cancel₀ c0 (by
    rw [← hθ, ← add_assoc, chain_reindex_add, lattice_pair_chain_eq_embedding, automorphic_translation h, hθ, map_mul, v1, ← lattice_pair_chain_eq_embedding, sym_chain_eq_substitution]
    push_cast
    ring))
  simpa only [this, map_mul, norm_mul, v2, one_mul] using h3

end is_dependent_over_set
