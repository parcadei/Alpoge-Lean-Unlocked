import P.AnalyticOnNhdApply_M47448
import P.ExistsPreimageOfAlgebraic_M84228
import P.ThetaPeriodValueNeZero_M94179
import P.GeometricDifferentialAdd_M41187

open ExplicitBounds_1.sequence_relation_property ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

def theta_parameter_condition {k : Type} [NormedField k] (r : ℕ) (θ : matrix_parameter_space n → k) : Prop :=
  ∃ (j : ℕ) (C : ℝ), ∀ a b, r ^ (j + 1) • b ∈ prime_matrix_lattice n →
    ∃ b', r ^ j • b' ∈ prime_matrix_lattice n ∧ θ (a + b') ≠ 0 ∧ ‖θ (a + b)‖ ≤ C * ‖θ (a + b')‖

theorem exists_norm_aeval_bound {σ F k : Type} [Field F] [NormedField k] (e : F →+* k)
    (Q : MvPolynomial σ F) :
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

theorem scaled_polynomial_system_bound {σ A F k : Type} [Fintype σ] [CommRing A]
    [Field F] [IsAlgClosed F]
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
      · have e1 : ∀ (m : MvPolynomial σ A) (y : σ → F),
          aeval y (eval₂ (C.comp e₀) (fun i => C c * X i) m :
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
  choose c c0 hc using fun i j => exists_norm_aeval_bound e (Q i j)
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
    refine mul_le_mul (hc _ _ _ fun a => ?_) (le_trans (le_of_eq ?_) (hj j)) (norm_nonneg _)
      (c0 _ _)
    · rw [map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ n0, mul_one]
      exact hi a
    · split_ifs
      · rw [mul_inv_cancel_left₀ x1]
      · rw [mul_zero]
  by_cases blo_104 : J j₀
  · rw [ite_eq_left blo_104] at h2
    refine ⟨j₀, blo_104, fun k => ?_, (hi i).trans (h2.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i => ∑ j, c i j)
        (fun a _ => Finset.sum_nonneg fun b _ => c0 a b) (Finset.mem_univ i₀)) (norm_nonneg _)))⟩
    rw [k, map_zero, norm_zero, mul_zero] at h2
    exact h2.not_gt n0
  · rw [ite_eq_right blo_104, map_zero, norm_zero, mul_zero] at h2
    exact absurd n0 h2.not_gt

def integer_pair_parameter (l : (n → ℤ) × (n → ℤ)) : matrix_parameter_space n := (fun i => l.1 i, fun i => l.2 i)

omit [Fintype n] [DecidableEq n] in
theorem mem_prime_matrix_lattice_iff {a : matrix_parameter_space n} :
    a ∈ prime_matrix_lattice n ↔ ∃ l, a = integer_pair_parameter l := by
  constructor
  · rintro ⟨h1, h2⟩
    choose u hu using fun i => AddSubgroup.mem_zmultiples_iff.1 (h1 i trivial)
    choose v wed_100 using fun i => AddSubgroup.mem_zmultiples_iff.1 (h2 i trivial)
    exact ⟨(u, v), Prod.ext (funext fun i => by simp [integer_pair_parameter, ← hu])
      (funext fun i => by simp [integer_pair_parameter, ← wed_100])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [integer_pair_parameter]⟩, fun i _ => ⟨l.2 i, by simp [integer_pair_parameter]⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem geometric_differential_nsmul (m : ℕ) (a : matrix_parameter_space n) :
    geometric_differential (m • a) = (m : ℝ) • geometric_differential a := by
  ext i <;> simp [geometric_differential]

omit [Fintype n] [DecidableEq n] in
theorem geometric_differential_eq_period (l : (n → ℤ) × (n → ℤ)) :
    geometric_differential (integer_pair_parameter l) = period_lattice_vector l := by
  ext i <;> simp [geometric_differential, integer_pair_parameter, period_lattice_vector]

omit [Fintype n] [DecidableEq n] in
theorem geometric_differential_of_residues {m : ℕ} (b : paired_residue_indices n m) :
    geometric_differential (matrix_parameter_of_residues b) = residue_period_coordinates b := by
  ext i <;> simp [geometric_differential, matrix_parameter_of_residues, residue_period_coordinates]

omit [DecidableEq n] in
theorem geometric_differential_pairing (a b : matrix_parameter_space n) :
    real_pairing (geometric_differential a) (geometric_differential b) = matrix_parameter_pairing a b := by
  simp [real_pairing, matrix_parameter_pairing, geometric_differential, dotProduct]

omit [Fintype n] [DecidableEq n] in
theorem exists_residue_add_lattice {m : ℕ} (hm : m ≠ 0) {b : matrix_parameter_space n}
    (h : m • b ∈ prime_matrix_lattice n) :
    ∃ (i : paired_residue_indices n m) (l : (n → ℤ) × (n → ℤ)), b = matrix_parameter_of_residues i + integer_pair_parameter l := by
  obtain ⟨l, hl⟩ := mem_prime_matrix_lattice_iff.1 h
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
    simpa [integer_pair_parameter] using congrFun (congrArg Prod.fst hl) i)
  choose v v' wed_100 using fun i => key (b.2 i) (l.2 i) (by
    simpa [integer_pair_parameter] using congrFun (congrArg Prod.snd hl) i)
  exact ⟨(u, v), (u', v'), Prod.ext (funext hu) (funext wed_100)⟩

theorem theta_lattice_translate (h : is_period_matrix Ω) (x : period_coordinate_space n) (l : (n → ℤ) × (n → ℤ)) :
    theta_value_1 Ω (x + period_lattice_vector l) = complex_phase ((l.1 ⬝ᵥ l.2 : ℤ) - real_pairing
      (period_lattice_vector l) x) * theta_value_1 Ω x := by
  have := congrFun (h.theta_parity_transformation l) x
  simp only [stable_of_integral_pairing, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul] at this
  refine mul_left_cancel₀ (complex_phase_ne_zero (real_pairing (period_lattice_vector l) x)) ?_
  rw [this, ← mul_assoc, ← complex_phase_add, add_sub_cancel, complex_phase_int]

theorem exists_unit_norm_phase_lift (ι : rational_alg_closure →+* ℂ) {k : Type} [NormedField k]
    (e : rational_alg_closure →+* k) (q : ℚ) :
    ∃ w, ι w = complex_phase q ∧ ‖e w‖ = 1 := by
  have n0 : 2 * q.den ≠ 0 := mul_ne_zero two_ne_zero q.den_nz
  have h1 : complex_phase q ^ (2 * q.den) = 1 := by
    rw [← complex_phase_even q.num, complex_phase, complex_phase, ← Complex.exp_nat_mul]
    congr 1
    have : (q.num : ℂ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
    rw [this]; push_cast; ring
  obtain ⟨w, hw⟩ := exists_preimage_of_is_algebraic_1 ι (IsAlgebraic.of_pow (Nat.pos_of_ne_zero n0)
    (h1 ▸ isAlgebraic_one) : IsAlgebraic ℚ (complex_phase q))
  refine ⟨w, hw, (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 ?_⟩
  rw [← norm_pow, ← map_pow, show w ^ (2 * q.den) = 1 from ι.injective (by
    rw [map_pow, hw, h1, map_one]), map_one,
    norm_one]

omit [DecidableEq n] in
theorem exists_compact_period_representatives_1 : ∃ K : Set (period_coordinate_space n), IsCompact K ∧ ∀ a, ∃ x ∈ K,
    ∃ l, a = x + period_lattice_vector l := by
  refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, fun a =>
    ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_,
      (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), by ext i <;> simp [period_lattice_vector]⟩⟩
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩

omit [DecidableEq n] in
theorem dense_scaled_lattice_image {r : ℕ} (hr : 2 ≤ r) :
    Dense (geometric_differential '' {b : matrix_parameter_space n | ∃ j, r ^ j • b ∈ prime_matrix_lattice n}) := by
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
    fun i => (⌊(r : ℝ) ^ j * a.2 i⌋ : ℚ) / r ^ j), ⟨j, mem_prime_matrix_lattice_iff.2
      ⟨(fun i => ⌊(r : ℝ) ^ j * a.1 i⌋, fun i => ⌊(r : ℝ) ^ j * a.2 i⌋), ?_⟩⟩, rfl⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [integer_pair_parameter] <;> field_simp

theorem exists_lattice_shift_theta_ne_zero (h : is_period_matrix Ω) {r : ℕ} (hr : 2 ≤ r) :
    ∃ j, ∀ a : period_coordinate_space n, ∃ b : matrix_parameter_space n, r ^ j • b ∈ prime_matrix_lattice n ∧
      theta_value_1 Ω (a + geometric_differential b) ≠ 0 := by
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_compact_period_representatives_1 (n := n)
  have matrix_reduction_of_auxiliary_bounds := h.period_matrix_level_one.continuous_of_power_perturbation_bound
  have up : ∀ {i j : ℕ} {b : matrix_parameter_space n}, i ≤ j → r ^ i • b ∈ prime_matrix_lattice n →
    r ^ j • b ∈ prime_matrix_lattice n := by
    intro i j b e hb
    rw [← Nat.sub_add_cancel e, pow_add, mul_smul]
    exact nsmul_mem hb _
  obtain ⟨j, hj⟩ := shifted_commutator_sandwich_eq_zero.elim_directed_family_closed
    (fun j : ℕ => {a | ∀ b : matrix_parameter_space n, r ^ j • b ∈ prime_matrix_lattice n →
      theta_value_1 Ω (a + geometric_differential b) = 0})
    (fun j => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_eq (matrix_reduction_of_auxiliary_bounds.comp (continuous_id.add continuous_const)) continuous_const)
    (Set.disjoint_left.2 fun a _ ha => h.theta_value_ne_zero (by
      have := Continuous.ext_on (dense_scaled_lattice_image (n := n) hr) (matrix_reduction_of_auxiliary_bounds.comp (continuous_const_add a))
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
  rw [add_right_comm, theta_lattice_translate h] at this
  exact (mul_eq_zero.1 this).resolve_left (complex_phase_ne_zero _)

theorem theta_period_transformation (h : is_period_matrix Ω) (m : ℕ) (a : period_coordinate_space n) :
    theta_term m Ω (period_vector Ω a) =
      (complex_phase (m ^ 2 * (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a)))⁻¹ • theta_period_value m Ω a := by
  rw [h.theta_eq_phase_smul, smul_smul,
    inv_mul_cancel₀ (complex_phase_ne_zero _), one_smul]

theorem exists_period_polynomial_system (h : is_period_matrix Ω) {m : ℕ} (hm : Even m)
    (m0 : m ≠ 0) (ι : rational_alg_closure →+* ℂ)
    (ha : ∀ a : matrix_parameter_space n, ∃ (c : ℂ) (w : paired_residue_indices n m → rational_alg_closure),
      theta_term m Ω (period_vector Ω (geometric_differential a)) = c • fun i => ι (w i)) :
    ∃ S : Finset (MvPolynomial (Σ _ : Unit, paired_residue_indices n m) analytic_parameter_space_2), ∀ P : Unit →
      paired_residue_indices n m → ℂ, (∀ j, P j ≠ 0) →
      (vanishes_under_block_scaling (ι.comp (algebraMap analytic_parameter_space_2 rational_alg_closure)) S P ↔
        ∃ u ∈ Set.univ, ∀ j, ∃ c : ℂ, P j = c • theta_term m Ω u) := by
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_compact_period_representatives_1 (n := n)
  have ana_103 : ∀ m, AnalyticOnNhd ℂ (theta_term m Ω) Set.univ := fun m =>
    differentiable_on_theta_family (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ =>
      differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m
  have ne : ∀ m, Even m → m ≠ 0 → ∀ u, theta_term m Ω u ≠ 0 := fun m e e0 u => by
    obtain ⟨a, rfl⟩ := P.surjective u
    rw [hP, theta_period_transformation h]
    exact smul_ne_zero (inv_ne_zero (complex_phase_ne_zero _)) (h.theta_period_value_ne_zero e e0 a)
  have valuation_bound_polynomial_eval : ∀ m, Even m → ∀ x l, ∃ c : ℂ,
    theta_term m Ω (P (x + period_lattice_vector l)) = c • theta_term m Ω (P x) :=
    fun m e x l => ⟨_, by
      rw [hP, theta_period_transformation h, h.theta_period_value_translate e,
        h.theta_eq_phase_smul, smul_smul, smul_smul]⟩
  have cp : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ u ∈ Set.univ, ∃ x ∈ C,
      (∀ _ : Unit, ∃ c : ℂ, theta_term m Ω u = c • theta_term m Ω x) ∧
        ∀ _ : Unit, ∃ c : ℂ, theta_term 2 Ω u = c • theta_term 2 Ω x :=
    ⟨P '' K, shifted_commutator_sandwich_eq_zero.image P.continuous, Set.subset_univ _, fun u _ => by
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨x, hx, l, rfl⟩ := mul_106 a
      exact ⟨_, ⟨x, hx, rfl⟩, fun _ => valuation_bound_polynomial_eval m hm x l, fun _ => valuation_bound_polynomial_eval 2 even_two x l⟩⟩
  obtain ⟨S, hS⟩ :=
    AnalyticFamilyDomain.uniform_nonvanishing_of_compact_cover (K := Unit) (J := Unit) (g := fun _ =>
    theta_term 2 Ω)
    (f := fun _ => theta_term m Ω) ⟨isOpen_univ, isPreconnected_univ, fun _ => ana_103 2,
      fun u _ _ => ne 2 even_two two_ne_zero u,
      cp.imp fun C k => ⟨k.1, k.2.1, fun u hu => (k.2.2 u hu).imp fun x hx => ⟨hx.1, hx.2.2⟩⟩,
      fun u _ t k => (k ()).elim fun c hc => h.eq_zero_of_theta_derivative_proportional hc⟩ (fun _ => ana_103 m)
    (fun u _ _ => ne m hm m0 u) cp
  exact vanishes_under_block_scaling.polynomial_system_iff_projective_image (fun _ => ana_103 m) (fun u _ _ => ne m hm m0 u) hS ι
    (T := P '' (geometric_differential '' {b : matrix_parameter_space n | ∃ j, 2 ^ j • b ∈ prime_matrix_lattice n}))
      (Set.subset_univ _)
    (fun g hg z y _ => congrFun (Continuous.ext_on
      (P.surjective.denseRange.dense_image P.continuous (dense_scaled_lattice_image le_rfl))
      (continuousOn_univ.1 hg.continuousOn) continuous_const z) y) (by
      rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩ _
      rw [hP]
      exact ha a)

theorem scaled_eval_iff_polynomial_system {I : Type} (ι : rational_alg_closure →+* ℂ)
    (S : Finset (MvPolynomial (Σ _ : Unit, I) analytic_parameter_space_2))
    (x : (Σ _ : Unit, I) → rational_alg_closure) : (∀ c : rational_alg_closure, ∀ p ∈ S,
      eval₂ (algebraMap analytic_parameter_space_2 rational_alg_closure) (fun i => c * x i) p = 0) ↔
      vanishes_under_block_scaling (ι.comp (algebraMap analytic_parameter_space_2 rational_alg_closure)) S fun u i => ι (x ⟨u, i⟩) := by
  rw [vanishes_under_block_scaling.map ι (P := fun u i => x ⟨u, i⟩)]
  exact ⟨fun k c => k (c ()), fun k c => k fun _ => c⟩

theorem norm_condition_of_embedding (h : is_period_matrix Ω) {r : ℕ} (hr : 2 ≤ r)
    (ι : rational_alg_closure →+* ℂ) {θ : matrix_parameter_space n → rational_alg_closure} {c : ℂ}
    (hθ : ∀ a, theta_value_1 Ω (geometric_differential a) = c * ι (θ a)) {k : Type} [NormedField k]
      (e : rational_alg_closure →+* k) :
    theta_parameter_condition r fun a => e (θ a) := by
  obtain ⟨j, hj⟩ := exists_lattice_shift_theta_ne_zero h hr
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * r ^ (j + 1) := ⟨_, rfl⟩
  have m0 : m ≠ 0 := hm ▸ mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega))
  have mul_idempotent_both : Even m := hm ▸ even_two_mul _
  have c0 : c ≠ 0 := by
    obtain ⟨b, -, hb⟩ := hj 0
    rw [zero_add, hθ] at hb
    exact left_ne_zero_of_mul hb
  have up : ∀ b : matrix_parameter_space n, r ^ (j + 1) • b ∈ prime_matrix_lattice n → m • b ∈ prime_matrix_lattice n :=
    fun b hb => by
    rw [hm, mul_smul]; exact nsmul_mem hb _
  have homogeneous_system_of_integral_extension : ∀ a : matrix_parameter_space n, ∃ (d : ℂ) (w : paired_residue_indices n m → rational_alg_closure), d ≠ 0 ∧
    (∀ i, ‖e (w i)‖ = 1) ∧
      theta_term m Ω (period_vector Ω (geometric_differential a)) = d • fun i =>
        ι (w i * θ (m • a + matrix_parameter_of_residues i)) := fun a => by
    choose w tez_100 twm_100 using fun i : paired_residue_indices n m =>
      exists_unit_norm_phase_lift ι e (matrix_parameter_pairing (matrix_parameter_of_residues i) (m • a))
    refine ⟨_, w, mul_ne_zero (inv_ne_zero (complex_phase_ne_zero
      (m ^ 2 * (complexify_vector_1 (geometric_differential a).1 ⬝ᵥ period_vector Ω (geometric_differential a))))) c0, twm_100, ?_⟩
    rw [theta_period_transformation h, mul_smul]
    congr 1
    funext i
    simp only [theta_period_value, stable_of_integral_pairing, Pi.smul_apply, smul_eq_mul]
    rw [← geometric_differential_nsmul, ← geometric_differential_of_residues, ← geometric_differential_add, hθ,
      geometric_differential_pairing, map_mul, tez_100]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ratCast]
    ring
  obtain ⟨S, hS⟩ := exists_period_polynomial_system h mul_idempotent_both m0 ι fun a => by
    obtain ⟨d, w, -, -, k⟩ := homogeneous_system_of_integral_extension a
    exact ⟨d, _, k⟩
  have prime_ideal_matrix_lift : ∀ x : (Σ _ : Unit, paired_residue_indices n m) → rational_alg_closure, (∀ c : rational_alg_closure, ∀ p ∈ S,
      eval₂ (algebraMap analytic_parameter_space_2 rational_alg_closure) (fun i => c * x i) p = 0) ↔
      vanishes_under_block_scaling (ι.comp (algebraMap analytic_parameter_space_2 rational_alg_closure)) S fun u i => ι (x ⟨u, i⟩) :=
        scaled_eval_iff_polynomial_system ι S
  have nz : ∀ x : (Σ _ : Unit, paired_residue_indices n m) → rational_alg_closure, x ≠ 0 →
      ∀ u : Unit, (fun i => ι (x ⟨u, i⟩)) ≠ 0 := fun x x0 u k =>
    x0 (funext fun i => (map_eq_zero ι).1 (congrFun k i.2))
  obtain ⟨C, hC⟩ :=
    scaled_polynomial_system_bound e (algebraMap analytic_parameter_space_2 rational_alg_closure) S (fun i =>
    r ^ j • matrix_parameter_of_residues i.2 ∈ prime_matrix_lattice n)
    fun x hx blo_104 => by_contra fun x0 => by
      obtain ⟨u, -, k⟩ := (hS _ (nz x x0)).1 ((prime_ideal_matrix_lift x).1 hx)
      obtain ⟨d, hd⟩ := k ()
      obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨b, evr_100, blm_100⟩ := hj ((m : ℝ) • a)
      obtain ⟨i, l, rfl⟩ :=
        exists_residue_add_lattice m0 (up b (by
          rw [pow_succ', mul_smul]; exact nsmul_mem evr_100 _))
      rw [geometric_differential_add, geometric_differential_eq_period, geometric_differential_of_residues, ← add_assoc,
        theta_lattice_translate h] at blm_100
      rw [smul_add] at evr_100
      have shifted_commutator_sandwich_eq_zero := congrFun hd i
      rw [blo_104 ⟨(), i⟩ ((add_mem_cancel_right (nsmul_mem (mem_prime_matrix_lattice_iff.2 ⟨l,
        rfl⟩) _)).1 evr_100), map_zero, hP,
        theta_period_transformation h] at shifted_commutator_sandwich_eq_zero
      simp only [Pi.smul_apply, smul_eq_mul, theta_period_value, stable_of_integral_pairing, zero_eq_mul,
        mul_eq_zero, inv_eq_zero,
        complex_phase_ne_zero, right_ne_zero_of_mul blm_100, or_false] at shifted_commutator_sandwich_eq_zero
      exact nz x x0 () (by rw [hd, shifted_commutator_sandwich_eq_zero, zero_smul])
  refine ⟨j, C, fun a b hb => ?_⟩
  obtain ⟨i, l, rfl⟩ := exists_residue_add_lattice m0 (up b hb)
  obtain ⟨d, w, d0, tez_100, k⟩ := homogeneous_system_of_integral_extension ((m : ℚ)⁻¹ • a)
  rw [← Nat.cast_smul_eq_nsmul ℚ m, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)] at k
  have x0 : (fun i : Σ _ : Unit, paired_residue_indices n m => w i.2 * θ (a + matrix_parameter_of_residues i.2)) ≠ 0 :=
    fun z => by
    have shifted_commutator_sandwich_eq_zero := h.theta_period_value_ne_zero mul_idempotent_both m0 (geometric_differential ((m : ℚ)⁻¹ • a))
    rw [h.theta_eq_phase_smul, k] at shifted_commutator_sandwich_eq_zero
    refine shifted_commutator_sandwich_eq_zero (funext fun i => ?_)
    have : w i * θ (a + matrix_parameter_of_residues i) = 0 := congrFun z ⟨(), i⟩
    simp only [Pi.smul_apply, this, map_zero, smul_zero, Pi.zero_apply]
  have x1 := (hS _ (nz _ x0)).2 ⟨period_vector Ω (geometric_differential ((m : ℚ)⁻¹ • a)), trivial, fun _ =>
    ⟨d⁻¹, by rw [k, inv_smul_smul₀ d0]⟩⟩
  obtain ⟨i', h1, h2, h3⟩ :=
    hC (fun i : Σ _ : Unit, paired_residue_indices n m => w i.2 * θ (a + matrix_parameter_of_residues i.2))
    ((prime_ideal_matrix_lift _).2 x1) x0 ⟨(), i⟩
  refine ⟨matrix_parameter_of_residues i'.2, h1, (map_ne_zero e).2 (right_ne_zero_of_mul h2), ?_⟩
  simp only [map_mul, norm_mul, tez_100, one_mul] at h3
  obtain ⟨v, v1, v2⟩ :=
    exists_unit_norm_phase_lift ι e ((l.1 ⬝ᵥ l.2 : ℤ) - matrix_parameter_pairing (integer_pair_parameter l)
    (a + matrix_parameter_of_residues i))
  have : θ (a + (matrix_parameter_of_residues i + integer_pair_parameter l)) = v * θ (a + matrix_parameter_of_residues i) :=
    ι.injective (mul_left_cancel₀ c0 (by
    rw [← hθ, ← add_assoc, geometric_differential_add, geometric_differential_eq_period, theta_lattice_translate h, hθ,
      map_mul, v1, ← geometric_differential_eq_period, geometric_differential_pairing]
    push_cast
    ring))
  simpa only [this, map_mul, norm_mul, v2, one_mul] using h3

end ExplicitBounds_1.ArithmeticLinearAlgebra
