import Mathlib.Algebra.Order.Archimedean.Real.Hom
import P.NonarchimedeanNormAddLe_M73002
import P.AnalyticOnNhdOfDifferentiableOn_M09129
import P.ComplexPhaseAdd_M71555

namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r m : ℕ} {e : ℚ →
    k} {θ : matrix_parameter_space n → k}
  {a b c l : matrix_parameter_space n}

omit [Fintype n] [DecidableEq n] in
theorem mem_prime_matrix_lattice_iff_1 : a ∈ prime_matrix_lattice n ↔ (∀ i, ∃ z : ℤ, a.1 i = z) ∧
    ∀ i, ∃ z : ℤ, a.2 i = z := by
  simp [prime_matrix_lattice, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff,
    eq_comm]

omit [DecidableEq n] in
theorem dot_product_integral_of_integral {u v : n → ℚ} (hu : ∀ i, ∃ z : ℤ, u i = z) (wed_100 : ∀ i, ∃ z : ℤ,
    v i = z) :
    ∃ z : ℤ, u ⬝ᵥ v = z := by
  choose s hs using hu
  choose t ht using wed_100
  exact ⟨∑ i, s i * t i, by simp [dotProduct, hs, ht]⟩

omit [DecidableEq n] in
theorem lattice_pairing_integral_1 (ha : a ∈ prime_matrix_lattice n) (hb : b ∈ prime_matrix_lattice n) :
    ∃ z : ℤ, matrix_parameter_pairing a b = z := by
  obtain ⟨s, hs⟩ :=
    dot_product_integral_of_integral (mem_prime_matrix_lattice_iff_1.1 ha).1
    (mem_prime_matrix_lattice_iff_1.1 hb).2
  obtain ⟨t, ht⟩ :=
    dot_product_integral_of_integral (mem_prime_matrix_lattice_iff_1.1 ha).2
    (mem_prime_matrix_lattice_iff_1.1 hb).1
  exact ⟨s - t, by rw [matrix_parameter_pairing, hs, ht, Int.cast_sub]⟩

omit [Fintype n] [DecidableEq n] in
theorem smul_mem_prime_lattice_of_dvd {M N : ℕ} (h : M ∣ N) (ha : M • a ∈ prime_matrix_lattice n) :
    N • a ∈ prime_matrix_lattice n := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem exists_residue_pair_mod_lattice (hm : m ≠ 0) (h : m • c ∈ prime_matrix_lattice n) :
    ∃ b : paired_residue_indices n m, c - matrix_parameter_of_residues b ∈ prime_matrix_lattice n := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have : ∀ x : ℚ, (∃ z : ℤ, m • x = z) → ∃ y : Fin m, ∃ z : ℤ, x - y / m = z := by
    rintro x ⟨z, hz⟩
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z (Int.natCast_ne_zero.2 hm))
    have := Int.emod_lt_of_pos z (Int.natCast_pos.2 (Nat.pos_of_ne_zero hm))
    refine ⟨⟨y, by omega⟩, z / m, ?_⟩
    have e := Int.emod_add_mul_ediv z m
    rw [hy] at e
    have e' : (y : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast e
    rw [nsmul_eq_mul] at hz
    field_simp
    linear_combination hz - e'
  choose s hs using fun i => this _ ((mem_prime_matrix_lattice_iff_1.1 h).1 i)
  choose t ht using fun i => this _ ((mem_prime_matrix_lattice_iff_1.1 h).2 i)
  exact ⟨(s, t), mem_prime_matrix_lattice_iff_1.2 ⟨hs, ht⟩⟩

theorem theta_character_zsmul (h : EvenMatrixThetaRelations r e θ) (z : ℤ) (s : ℚ) :
    e (z * s) = e s ^ z ∧ e s ≠ 0 := by
  have e0 : e 0 = 1 := by
    have := h.add 1 0
    rw [add_zero, h.one] at this
    linear_combination this
  let ε : Multiplicative ℚ →* k := ⟨⟨fun x => e x.toAdd, e0⟩, fun x y => h.add _ _⟩
  exact ⟨by simpa [ε] using map_zpow ε (.ofAdd s) z,
    left_ne_zero_of_mul_eq_one ((h.add s (-s)).symm.trans (by rw [add_neg_cancel, e0]))⟩

end ExplicitBounds_1.ArithmeticLinearAlgebra

section

open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Complex Polynomial Matrix

theorem exists_generator_of_padic_norms {q : ℕ} [Fact q.Prime] (ε : rational_alg_closure →+* PadicAlgCl q)
    (K : padic_galois_group) [NumberField K] :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ w : K, w ≠ 0 → ∃ z : ℤ, ‖ε w‖ = ρ ^ z := by
  let j : K →+* PadicAlgCl q := ε.comp (algebraMap K rational_alg_closure)
  obtain ⟨π, hπ⟩ := (Place_1.height_one_prime j).valuation_exists_uniformizer K
  refine ⟨‖j π⁻¹‖, not_le.1 fun k => ?_, fun w hw =>
    ⟨WithZero.log ((Place_1.height_one_prime j).valuation K w), ?_⟩⟩
  · rw [← Place_1.prime_valuation_le_one_iff_norm_le_one, map_inv₀, hπ, ← WithZero.exp_neg,
      ← WithZero.exp_zero,
      WithZero.exp_le_exp] at k
    omega
  · rw [map_inv₀, norm_inv, _root_.inv_zpow']
    exact Place_1.norm_eq_uniformizer_pow j hπ hw

section
variable {n : Type}

theorem mem_matrix_lattice_iff_1 {a : matrix_parameter_space n} :
    a ∈ prime_matrix_lattice n ↔ ∃ l : (n → ℤ) × (n → ℤ),
    a = (fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), Prod.ext (funext fun i => by simp [← hx]) (funext fun i => by simp [← hy])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp⟩, fun i _ => ⟨l.2 i, by simp⟩⟩

theorem geometric_differential_injective : Function.Injective (geometric_differential : matrix_parameter_space n → period_coordinate_space n) :=
  fun _a _b h =>
  Prod.ext (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i))
    (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i))

theorem mem_period_kernel_iff {a : matrix_parameter_space n} :
    a ∈ prime_matrix_lattice n ↔ ∃ l, geometric_differential a = period_lattice_vector l :=
  mem_matrix_lattice_iff_1.trans (exists_congr fun l => by
    rw [← geometric_differential_injective.eq_iff]
    exact Eq.congr_right (by ext <;> simp [geometric_differential, period_lattice_vector]))

theorem exists_differential_of_admissible_periods {x : period_coordinate_space n} (h : admissible_period_coordinates x) :
    ∃ a, geometric_differential a = x := by
  obtain ⟨m, l, m0, h⟩ := h
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m0
  refine ⟨(fun i => l.1 i / m, fun i => l.2 i / m), Prod.ext (funext fun i => ?_)
    (funext fun i => ?_)⟩
  · have : (m : ℝ) * x.1 i = l.1 i := congrFun (congrArg Prod.fst h) i
    simp [geometric_differential, ← this, m0]
  · have : (m : ℝ) * x.2 i = l.2 i := congrFun (congrArg Prod.snd h) i
    simp [geometric_differential, ← this, m0]

variable [Fintype n]

theorem exists_nonzero_smul_mem_matrix_set (a : matrix_parameter_space n) :
    ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ prime_matrix_lattice n := by
  classical
  have key : ∀ (x : ℚ) (m : ℕ), x.den ∣ m → m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x _ ⟨c, rfl⟩
    refine ⟨c * x.num, ?_⟩
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_,
    fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem lattice_pairings_integral {a b : matrix_parameter_space n} (ha : a ∈ prime_matrix_lattice n)
    (hb : b ∈ prime_matrix_lattice n) :
    ∃ s t : ℤ, matrix_parameter_pairing a b = s ∧ b.1 ⬝ᵥ b.2 = t := by
  obtain ⟨x, rfl⟩ := mem_matrix_lattice_iff_1.1 ha
  obtain ⟨y, rfl⟩ := mem_matrix_lattice_iff_1.1 hb
  exact ⟨x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1, y.1 ⬝ᵥ y.2, by
    simp [matrix_parameter_pairing, dotProduct], by simp [dotProduct]⟩

end

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

section

section

open ExplicitBounds_1.AnalyticDifferentials_1
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {k : ℝ} {F : period_coordinate_space n → ℂ}

theorem differentiable_theta_summand {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (h_mem_2487 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, is_period_matrix (Ω u)) :
      AnalyticOnNhd ℂ (fun u => riemann_theta (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  unfold riemann_theta
  refine analytic_on_tsum_locally_dominated hU (fun l => ?_) fun u hu => ?_
  · refine differentiable_complex_phase.comp_differentiableOn ?_
    simp only [dotProduct, mulVec, Pi.add_apply, two_smul]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.add ?_ ((hz' i).add (hz' i))
    exact DifferentiableOn.fun_sum fun j _ => (h_mem_2487 i j).mul_const _
  · obtain ⟨c, c0, hc⟩ := pos_def_lower_bound (h u hu).2
    have hn := hU.mem_nhds hu
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |(Ω x i j).im - ((Ω u).map im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((continuous_im.continuousAt).comp ((h_mem_2487 i j).continuousOn.continuousAt hn)).tendsto
        (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    have h2 : ∀ᶠ x in nhds u, ∀ i, |(z x i).im| ≤ ‖z u‖ + 1 := by
      have := Metric.tendsto_nhds.1 (hz.continuousOn.continuousAt hn).tendsto 1 one_pos
      filter_upwards [this] with x hx i
      rw [dist_eq_norm] at hx
      have h3 := norm_le_norm_add_norm_sub' (z x) (z u)
      have h4 := norm_le_pi_norm (z x) i
      have h5 := abs_im_le_norm (z x i)
      linarith
    refine ⟨fun l => Real.exp (Real.pi * ((2 * (‖z u‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) *
      Real.exp (-∑ i, |(l i : ℝ)|), summable_exp_neg_sum_abs_1.mul_left _, ?_⟩
    filter_upwards [h1, h2] with x hx1 hx2 l
    exact norm_theta_term_le_prod (by positivity) (fun y => by
      have := hc y
      rwa [show 2 * (c / 2) = c by ring]) hx1 hx2 l

theorem differentiable_on_theta_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (h_mem_2487 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, is_period_matrix (Ω u)) (m : ℕ) :
      AnalyticOnNhd ℂ (fun u => theta_term m (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, DifferentiableOn ℂ (fun u => period_vector (Ω u) (residue_period_coordinates b) i) U := by
    intro i
    simp only [period_vector, dotProduct, mulVec, Pi.add_apply]
    exact (DifferentiableOn.fun_sum fun j _ => (h_mem_2487 i j).mul_const _).add_const _
  unfold theta_term
  refine AnalyticOnNhd.mul (analytic_on_nhd_of_differentiable_on hU ?_)
    (differentiable_theta_summand hU h_mem_2487 ?_ h)
  · refine differentiable_complex_phase.comp_differentiableOn ?_
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableOn.fun_sum fun i _ =>
      ((hp i).add ((hz' i).const_mul _)).const_mul _
  · rw [differentiableOn_pi]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hz' i).const_mul _).add (hp i)

theorem is_period_matrix.exists_period_linear_equiv (h : is_period_matrix Ω) :
    ∃ P : period_coordinate_space n ≃L[ℝ] (n → ℂ), ⇑P = period_vector Ω := by
  let L : period_coordinate_space n →ₗ[ℝ] (n → ℂ) :=
    { toFun := period_vector Ω
      map_add' := period_vector_add
      map_smul' := fun c a => by
        rw [period_map_real_smul]; funext i; simp }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : period_vector Ω a = 0 := ha
    have h1 : Ω.map im *ᵥ a.1 = 0 := by
      rw [← im_mul_vec_complexify]
      funext i
      have := congrArg (fun v => (v i).im) ha'
      simpa [period_vector, complexify_vector_1] using this
    have h2 : a.1 = 0 := by
      by_contra h0
      have := h.2.dotProduct_mulVec_pos h0
      rw [h1] at this; simp at this
    have h3 : a.2 = 0 := by
      funext i
      have := congrFun ha' i
      simpa [period_vector, h2, complexify_vector_1, mulVec, dotProduct] using this
    exact Prod.ext h2 h3
  have hd : Module.finrank ℝ (period_coordinate_space n) = Module.finrank ℝ (n → ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp; ring
  exact ⟨(L.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

theorem phase_translate_comp (k : ℝ) (a b : period_coordinate_space n) (F : period_coordinate_space n → ℂ) :
    stable_of_integral_pairing k a (stable_of_integral_pairing k b F) = complex_phase (k * real_pairing b a) • stable_of_integral_pairing k
      (a + b) F := by
  funext x
  simp only [stable_of_integral_pairing, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← complex_phase_add, ← complex_phase_add, real_pairing_add_left_2,
    real_pairing_add_right_2, add_assoc x]
  congr 2
  push_cast; ring

theorem period_transformation_law.stable_of_integral_pairing (h : is_period_matrix Ω) (hF : period_transformation_law Ω k F)
    (b : period_coordinate_space n) : period_transformation_law Ω k (ArithmeticLinearAlgebra.stable_of_integral_pairing k b F) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z =>
    complex_phase (k * (2 * (complexify_vector_1 b.1 ⬝ᵥ z) + complexify_vector_1 b.1 ⬝ᵥ period_vector Ω b)) * f
      (z + period_vector Ω b), ?_,
    fun a => ?_⟩
  · refine Differentiable.mul (differentiable_complex_phase.comp ?_) (hf.comp (by fun_prop))
    simp only [dotProduct]; fun_prop
  · simp only [ArithmeticLinearAlgebra.stable_of_integral_pairing]
    rw [e, period_vector_add, ← mul_assoc, ← mul_assoc, ← complex_phase_add, ← complex_phase_add]
    congr 2
    rw [Prod.fst_add, complexify_add_1, add_dotProduct, dotProduct_add, dotProduct_add,
      period_vector_pairing_identity h.1 a b, real_pairing_skew a b]
    push_cast; ring

theorem period_transformation_law.continuous_of_power_perturbation_bound (hF : period_transformation_law Ω k F) : Continuous F := by
  obtain ⟨f, hf, e⟩ := hF
  have hp : Continuous (period_vector Ω) := by
    refine continuous_pi fun i => ?_
    simp only [period_vector, complexify_vector_1, mulVec, dotProduct, Pi.add_apply]; fun_prop
  rw [show F = _ from funext e]
  refine Continuous.mul (differentiable_complex_phase.continuous.comp ?_) (hf.continuous.comp hp)
  simp only [dotProduct, complexify_vector_1]; fun_prop

theorem period_transformation_law.add {G : period_coordinate_space n → ℂ} (hF : period_transformation_law Ω k F)
    (hG : period_transformation_law Ω k G) : period_transformation_law Ω k (F + G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  exact ⟨f + g, hf.add hg, fun a => by simp only [Pi.add_apply, e, e', mul_add]⟩

theorem period_transformation_law.smul (hF : period_transformation_law Ω k F) (c : ℂ) :
    period_transformation_law Ω k (c • F) := by
  obtain ⟨f, hf, e⟩ := hF
  exact ⟨c • f, hf.const_smul c, fun a => by
    simp only [Pi.smul_apply, e, smul_eq_mul]; ring⟩

theorem period_transformation_law.mul_ne_zero_of_regular (h : is_period_matrix Ω) {k' : ℝ} {G : period_coordinate_space n →
    ℂ} (hF : period_transformation_law Ω k F) (hG : period_transformation_law Ω k' G)
    (h₁ : F ≠ 0) (h₂ : G ≠ 0) : F * G ≠ 0 := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  intro h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h₁
  have period_pairing_add_left_1 : f (period_vector Ω a) ≠ 0 := fun h => ha (by rw [e, h]; simp)
  have hfg : ∀ z, f z ≠ 0 → g z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := P.surjective z
    have := congrFun h0 x
    rw [Pi.mul_apply, e, e', ← hP] at this
    simpa [complex_phase_ne_zero, hz] using this
  have hga : AnalyticOnNhd ℂ g Set.univ :=
    analytic_on_nhd_of_differentiable_on isOpen_univ hg.differentiableOn
  have exi_115 : g =ᶠ[nhds (period_vector Ω a)] 0 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne period_pairing_add_left_1] with z hz using hfg z hz
  have hg0 := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) exi_115
  apply h₂
  funext x
  rw [e', hg0 (Set.mem_univ _)]; simp

theorem period_transformation_law.witt_filtration_finset_prod (h : is_period_matrix Ω) {α n' : Type} [Fintype α] [Fintype n']
    [DecidableEq n']
    {W : α → Matrix n' n' ℂ} (hW : ∀ i, is_period_matrix (W i)) {l : α → ℝ} {G : α → period_coordinate_space n' →
      ℂ}
    (hG : ∀ i, period_transformation_law (W i) (l i) (G i)) (T : α → period_coordinate_space n →ₗ[ℝ] period_coordinate_space n')
      (M : α → Matrix n' n ℂ)
    (hM : ∀ i a, period_vector (W i) (T i a) = M i *ᵥ period_vector Ω a)
    (hs : ∀ a b, ∑ i, l i * real_pairing (T i a) (T i b) = k * real_pairing a b) :
    period_transformation_law Ω k fun a => ∏ i, G i (T i a) := by
  classical
  choose g hg e using hG
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  let v : period_coordinate_space n → n → ℂ :=
    fun a => ∑ i, (l i : ℂ) • (complexify_vector_1 (T i a).1 ᵥ* M i) - (k : ℂ) • complexify_vector_1 a.1
  have wed_100 : ∀ a b, v a ⬝ᵥ period_vector Ω b =
      ∑ i, (l i : ℂ) * (complexify_vector_1 (T i a).1 ⬝ᵥ period_vector (W i) (T i b)) - k *
        (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω b) := by
    intro a b
    simp only [v, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hM,
      dotProduct_mulVec]
  have hsym : ∀ a b, v a ⬝ᵥ period_vector Ω b = v b ⬝ᵥ period_vector Ω a := by
    intro a b
    have h1 : ∑ i, (l i : ℂ) * (real_pairing (T i a) (T i b) : ℝ) = k *
      (real_pairing a b : ℝ) := by
      exact_mod_cast hs a b
    rw [wed_100, wed_100, period_vector_pairing_identity h.1 a b]
    simp only [fun i => period_vector_pairing_identity (hW i).1 (T i a) (T i b), mul_add,
      Finset.sum_add_distrib, h1]
    ring
  let q : (n → ℂ) → ℂ := fun z => ∑ j, (v (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hq : ∀ a, q (period_vector Ω a) = v a ⬝ᵥ period_vector Ω a := by
    intro a
    change _ = ∑ j, v a j * period_vector Ω a j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsym, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => complex_phase (q z) * ∏ i, g i (M i *ᵥ z), ?_, fun a => ?_⟩
  · refine Differentiable.mul (differentiable_complex_phase.comp ?_) ?_
    · simp only [q, dotProduct]; fun_prop
    · have hd : ∀ i, Differentiable ℂ fun z => g i (M i *ᵥ z) := by
        intro i
        refine (hg i).comp ?_
        rw [differentiable_pi]
        intro j
        simp only [mulVec, dotProduct]; fun_prop
      intro z
      exact (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e]
    rw [Finset.prod_mul_distrib, ← complex_phase_sum_2, ← mul_assoc, ← complex_phase_add, hq, wed_100]
    simp only [hM]
    congr 2
    ring

theorem is_period_matrix.period_matrix_level_one (h : is_period_matrix Ω) :
    period_transformation_law Ω 1 (theta_value_1 Ω) := by
  refine ⟨riemann_theta Ω, ?_, fun a => by simp [theta_value_1]⟩
  have := differentiable_theta_summand (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h
  exact differentiableOn_univ.1 this.differentiableOn

theorem is_period_matrix.theta_parity_transformation (h : is_period_matrix Ω) (l : (n →
    ℤ) × (n → ℤ)) :
    stable_of_integral_pairing 1 (period_lattice_vector l) (theta_value_1 Ω) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • theta_value_1 Ω := by
  funext a
  simp only [stable_of_integral_pairing, theta_value_1, Pi.smul_apply, smul_eq_mul]
  rw [period_vector_add, riemann_theta_period_shift h.1, ← complex_phase_int, ← mul_assoc, ← mul_assoc,
    ← mul_assoc,
    ← complex_phase_add, ← complex_phase_add, ← complex_phase_add]
  congr 2
  have e : complexify_vector_1 (period_lattice_vector l).1 ⬝ᵥ period_vector Ω (period_lattice_vector l) =
      complexify_vector_1 (period_lattice_vector l).1 ⬝ᵥ Ω *ᵥ complexify_vector_1 (period_lattice_vector l).1 +
        ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [period_vector, dotProduct_add]; simp [complexify_vector_1, period_lattice_vector, dotProduct]
  rw [Prod.fst_add, complexify_add_1, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_add,
    period_vector_pairing_identity h.1 a (period_lattice_vector l), real_pairing_skew a (period_lattice_vector l), e,
      two_smul, dotProduct_add]
  push_cast; ring

theorem theta_value_neg (a : period_coordinate_space n) : theta_value_1 Ω (-a) = theta_value_1 Ω a := by
  simp only [theta_value_1, period_vector_neg, riemann_theta_neg, Prod.fst_neg, complexify_neg,
    neg_dotProduct,
    dotProduct_neg, neg_neg]

theorem is_period_matrix.theta_eq_phase_smul (h : is_period_matrix Ω) (m : ℕ)
    (a : period_coordinate_space n) :
    theta_period_value m Ω a = complex_phase
      (m ^ 2 * (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a)) • theta_term m Ω
      (period_vector Ω a) := by
  funext b
  simp only [theta_period_value, theta_term, stable_of_integral_pairing, theta_value_1, Pi.smul_apply,
    smul_eq_mul]
  have e := period_vector_pairing_identity h.1 ((m : ℝ) • a) (residue_period_coordinates b)
  rw [period_vector_add, ← mul_assoc, ← mul_assoc, ← complex_phase_add, ← complex_phase_add, Prod.fst_add,
    complexify_add_1, add_dotProduct, dotProduct_add, dotProduct_add, e,
    real_pairing_skew ((m : ℝ) • a) (residue_period_coordinates b), period_map_real_smul, Prod.smul_fst,
      complexify_smul]
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, ofReal_natCast]
  congr 2
  push_cast; ring

theorem is_period_matrix.theta_period_value_translate (h : is_period_matrix Ω) {m : ℕ}
    (hm : Even m) (a : period_coordinate_space n) (l : (n → ℤ) × (n → ℤ)) :
    theta_period_value m Ω (a + period_lattice_vector l) = complex_phase (m ^ 2 * real_pairing a
      (period_lattice_vector l)) • theta_period_value m Ω a := by
  funext b
  have e1 : (m : ℝ) • period_lattice_vector l = period_lattice_vector ((m : ℤ) • l) := by
    ext i <;> simp [period_lattice_vector]
  have e2 : (-1 : ℂ) ^ (((m : ℤ) • l).1 ⬝ᵥ ((m : ℤ) • l).2) = 1 := by
    apply Even.neg_one_zpow
    rw [Prod.smul_fst, smul_dotProduct, smul_eq_mul]
    exact (Even.natCast hm).mul_right _
  have spe_100 := congrFun (h.theta_parity_transformation ((m : ℤ) • l))
    ((m : ℝ) • a + residue_period_coordinates b)
  rw [e2, one_smul, ← e1] at spe_100
  obtain ⟨N, hN⟩ :
    ∃ N : ℤ, (m : ℝ) * real_pairing (residue_period_coordinates b) (period_lattice_vector l) = N := by
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · exact ⟨0, by simp⟩
    · have : (m : ℝ) • residue_period_coordinates b = period_lattice_vector (fun i => (b.1 i : ℤ), fun i =>
        (b.2 i : ℤ)) := by
        have : (m : ℝ) ≠ 0 := by positivity
        ext i <;> simp [period_lattice_vector, residue_period_coordinates] <;> field_simp
      exact ⟨_, by rw [← real_pairing_smul_left_2, this, real_pairing_period_eq_dot_sub_dot]⟩
  simp only [theta_period_value, stable_of_integral_pairing, Pi.smul_apply, smul_eq_mul] at spe_100 ⊢
  rw [← spe_100, smul_add, add_right_comm ((m : ℝ) • a), ← mul_assoc, ← mul_assoc, ← complex_phase_add,
    ← complex_phase_add]
  congr 1
  rw [← mul_one (complex_phase (_ + _ + _)), ← complex_phase_even N, ← complex_phase_add]
  congr 1
  simp only [real_pairing_add_right_2, real_pairing_smul_left_2, real_pairing_smul_right,
    real_pairing_skew a (period_lattice_vector l),
      real_pairing_skew (residue_period_coordinates b) (period_lattice_vector l)]
  have : (N : ℂ) = (m : ℂ) * (real_pairing (residue_period_coordinates b) (period_lattice_vector l) : ℝ) := by
    exact_mod_cast hN.symm
  rw [this]
  push_cast; ring

theorem dense_admissible_period_coordinates : Dense {a : period_coordinate_space n | admissible_period_coordinates a} := by
  rw [Metric.dense_iff]
  intro a ε ε0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ε0
  have m0 : (0 : ℝ) < m + 1 := by positivity
  have key : ∀ x : ℝ, dist ((⌊(m + 1) * x⌋ : ℝ) / (m + 1)) x < ε := by
    intro x
    refine lt_of_le_of_lt ?_ hm
    have h1 := Int.floor_le ((m + 1) * x)
    have h2 := Int.lt_floor_add_one ((m + 1) * x)
    rw [Real.dist_eq, show (⌊(m + 1) * x⌋ : ℝ) / (m + 1) - x =
      (⌊(m + 1) * x⌋ - (m + 1) * x) / (m + 1) by field_simp, abs_div, abs_of_pos m0]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) m0.le <;> linarith
  refine ⟨(fun i => (⌊(m + 1) * a.1 i⌋ : ℝ) / (m + 1), fun i => (⌊(m + 1) * a.2 i⌋ : ℝ) / (m + 1)),
    ?_, m + 1, (fun i => ⌊(m + 1) * a.1 i⌋, fun i => ⌊(m + 1) * a.2 i⌋), m.succ_ne_zero, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [period_lattice_vector] <;> field_simp

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Complex ComplexConjugate
open MvPolynomial
variable {κ N : ℕ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem complex_phase_nat_mul_1 (t : ℂ) (n : ℕ) : complex_phase (n * t) = complex_phase t ^ n := by
  rw [complex_phase, complex_phase, ← exp_nat_mul, mul_left_comm]

end ExplicitBounds_1.ArithmeticLinearAlgebra

end
