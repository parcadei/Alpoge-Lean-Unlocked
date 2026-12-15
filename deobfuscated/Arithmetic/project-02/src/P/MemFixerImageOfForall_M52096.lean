import P.ExistsThetaWithPeriods_M17047

open ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.TorsionPhasePermutation

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : padic_galois_group}
  {e : rational_alg_closure →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (period_coordinate_space (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × period_coordinate_space (Fin g))}
section
variable {j : period_coordinate_space (Fin g) →+ A} {φ : fixing_subgroup_1 (e '' M) →* Module.End ℤ A}
    {τ : RingAut ℂ}
  {a a' a'' b b' : period_coordinate_space (Fin g)} {n : ℕ}

variable (j φ) in
def period_conjugacy (σ : RingAut ℂ) (a a' : period_coordinate_space (Fin g)) : Prop :=
  ∃ h : σ ∈ fixing_subgroup_1 (e '' M), φ ⟨σ, h⟩ (j a) = j a'

theorem mem_fixer_image_of_forall (hσ : ∀ z ∈ M, σ (e z) = e z) :
    σ ∈ fixing_subgroup_1 (e '' M) := by
  rintro _ ⟨z, hz, rfl⟩
  exact hσ z hz

theorem action_inv_cancel_2 (s : fixing_subgroup_1 (e '' M)) (y : A) :
    φ s (φ s⁻¹ y) = y := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem specialization_injective (s : fixing_subgroup_1 (e '' M)) : Function.Injective (φ s) :=
  Function.LeftInverse.injective (g := φ s⁻¹) fun y => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem exists_period_relation_both_sides (h : PeriodActionCompatibility Ω j φ) (hσ : ∀ z ∈ M,
    σ (e z) = e z) (a : period_coordinate_space (Fin g)) :
    (∃ a', period_conjugacy j φ σ a a') ∧ ∃ a', period_conjugacy j φ σ a' a :=
  ⟨(h.mem ⟨σ, mem_fixer_image_of_forall hσ⟩ a).imp fun _ k => ⟨_, k.symm⟩,
    (h.mem (⟨σ, mem_fixer_image_of_forall hσ⟩ : fixing_subgroup_1 _)⁻¹ a).imp fun _ k =>
      ⟨mem_fixer_image_of_forall hσ, (congrArg _ k).trans (action_inv_cancel_2 _ _)⟩⟩

theorem nsmul_kernel_iff (_ : ∀ z ∈ M, σ (e z) = e z) (k : period_conjugacy j φ σ a a')
    (n : ℕ) :
    j (n • a) = 0 ↔ j (n • a') = 0 := by
  rw [map_nsmul, map_nsmul, ← k.2, ← map_nsmul (φ _), map_eq_zero_iff _ (specialization_injective _)]

theorem matrix_relation_comp (h : period_conjugacy j φ σ a a') (k : period_conjugacy j φ τ a' a'') :
    period_conjugacy j φ (τ * σ) a a'' :=
  ⟨mul_mem k.1 h.1, by
    rw [← k.2, ← h.2, ← Module.End.mul_apply, ← map_mul]
    rfl⟩

theorem period_relation_refl (a : period_coordinate_space (Fin g)) : period_conjugacy j φ 1 a a :=
  ⟨one_mem _, LinearMap.congr_fun φ.map_one _⟩

theorem lift_sub_lift_mem_ker (h : period_conjugacy j φ σ a a') (k : period_conjugacy j φ σ a a'') :
    a' - a'' ∈ j.ker := by
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  exact h.2.symm.trans k.2

theorem lift_compatible_with_embedding (h : PeriodActionCompatibility Ω j φ) (hn : n ≠ 0) (ha : j (n • a) = 0) :
    ∃ S : Finset rational_alg_closure,
    ∀ σ τ : RingAut ℂ, (∀ z ∈ M, σ (e z) = e z) → (∀ z ∈ M, τ (e z) = e z) →
      (∀ z ∈ S, σ (e z) = τ (e z)) → ∀ a', period_conjugacy j φ σ a a' → period_conjugacy j φ τ a a' := by
  obtain ⟨S, hS⟩ := h.tor n (j a) hn (map_nsmul j n a ▸ ha)
  refine ⟨S, fun σ τ hσ hτ q a' m => ⟨mem_fixer_image_of_forall hτ, ?_⟩⟩
  have := hS ((⟨σ, mem_fixer_image_of_forall hσ⟩ : fixing_subgroup_1 _)⁻¹ * ⟨τ,
    mem_fixer_image_of_forall hτ⟩) fun z hz => σ.symm_apply_eq.2 (q z hz).symm
  rw [← m.2, ← action_inv_cancel_2 ⟨σ, mem_fixer_image_of_forall hσ⟩ (φ _ (j a)),
    ← Module.End.mul_apply (φ _⁻¹), ← map_mul, this]

theorem exists_integral_period_pairing (h : PeriodActionCompatibility Ω j φ) (hσ : ∀ z ∈ M, σ (e z) = e z) :
    ∃ (A : LinearMap.BilinForm ℝ (period_coordinate_space (Fin g))) (F : period_coordinate_space (Fin g) → ℂ),
      (∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, A a b = n) ∧
      ((∀ a b, A a b = 16 * real_pairing a b) → period_transformation_law Ω 1 F ∧ ∀ l ∈ j.ker,
        stable_of_integral_pairing 1 (16 • l) F = F) ∧
      ∀ n : ℕ, n ≠ 0 → ∃ (U : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)) (d : ℂ), ∀ a,
        j (n • a) = 0 →
        period_conjugacy j φ σ a (U a) ∧ σ (theta_value_1 Ω (4 • a)) = d * F (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ (complex_phase (16 * real_pairing a b)) = complex_phase (A (U a) (U b)) := by
  classical
  obtain ⟨P, hP⟩ := h.sg.exists_period_linear_equiv
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : is_full_lattice Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := exists_period_lattice_vector (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (period_lattice_vector l) = 0 ↔ ‖P.symm (P (period_lattice_vector l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i =>
        k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (genus_differential_data g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (genus_differential_data g i), map_smul,
        map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (genus_differential_mem_period_lattice i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × period_coordinate_space (Fin g)) :=
    ((φ ⟨σ, mem_fixer_image_of_forall hσ⟩).toAddMonoidHom.comp
      (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have exi_136 {z a} : (z, a) ∈ G ↔ φ ⟨σ, mem_fixer_image_of_forall hσ⟩ (j a) = j (P.symm z) :=
    Iff.rfl
  have cg : ConjugatePeriodLattices Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (exists_period_relation_both_sides h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (exists_period_relation_both_sides h hσ a).1.elim fun a' k => ⟨P a', exi_136.2 (by
      rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [exi_136, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [exi_136, map_zero, map_zero, map_eq_zero_iff _ (specialization_injective _)]; rfl,
    fun x => (h.integral_of_derivation_valuation_bounds ⟨σ, mem_fixer_image_of_forall hσ⟩ x).imp fun q k => k.mono fun z k =>
      ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, aeval_mem_span_of_quotient_span, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := cg.exists_theta_with_periods
  let η : period_coordinate_space (Fin g) → ℂ :=
    fun a => Complex.exp (-(Real.pi / 2) * period_pairing_1 H (P a) (P a))
  have total_degree_aeval_le_sq := differentiable_pi.1 aeval_mem_span_of_quotient_span.diff
  let A : LinearMap.BilinForm ℝ (period_coordinate_space (Fin g)) :=
    LinearMap.mk₂ ℝ (fun a b => (period_pairing_1 H (P a) (P b)).im)
    (fun _ _ _ => by simp [period_pairing_1, mulVec_add]) (fun _ _ _ => by
      simp [period_pairing_1, mulVec_smul])
    (fun _ _ _ => by simp [period_pairing_1]) fun _ _ _ => by simp [period_pairing_1]
  have pe' : ∀ l, j l = 0 → ∀ a, η (a + l) • ϑ (P (a + l)) = complex_phase (A a l) • η a • ϑ (P a) :=
    fun l hl a => by
      simp only [η, map_add, bracket_quadratic_form_le (P l) ⟨l, hl, rfl⟩, smul_smul, complex_phase]
      congr 1
      rw [← Complex.exp_add, ← Complex.exp_add, period_pairing_add_add,
        period_pairing_conj_symm aeval_mem_span_of_quotient_span.norm_pairing_le_of_orthogonal (P a) (P l)]
      congr 1
      have := Complex.sub_conj (period_pairing_1 H (P a) (P l))
      push_cast at this
      change _ = _ * ((period_pairing_1 H (P a) (P l)).im : ℂ) + _
      linear_combination (Real.pi / 2 : ℂ) * this
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := definable_formula_exists_arrays 0 0 G.zero_mem
    exact (theta_projective_addition_law h.sg).ne 0 (funext fun b => by
      simpa [z] using congrFun hc b)
  refine ⟨A, fun a => η ((4⁻¹ : ℝ) • a) * ϑ (P ((4⁻¹ : ℝ) • a)) 0, fun a ha b hb =>
    (HermitianThetaLaw.theta_period_form_properties aeval_mem_span_of_quotient_span lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩,
    fun k => ⟨?_, fun l hl => funext fun a => ?_⟩, fun n n0 => ?_⟩
  · obtain ⟨f, f1, f2⟩ :=
      exists_differentiable_period_interpolant h.sg aeval_mem_span_of_quotient_span.norm_pairing_le_of_orthogonal fun a b => hP ▸ k a b
    refine ⟨fun z => Complex.exp (-(Real.pi / 32) * f z) * ϑ ((4⁻¹ : ℂ) • z) 0,
      ((f1.const_mul _).cexp).mul ((total_degree_aeval_le_sq 0).comp (by fun_prop)), fun a => ?_⟩
    have e : P ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℂ) • period_vector Ω a := by
      rw [map_smul, hP, ← Complex.coe_smul]
      norm_num
    simp only [η, e, f2, complex_phase, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [period_pairing_1, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    simp
    ring
  · have e := congrFun (pe' (4 • l) (by rw [map_nsmul, show j l = 0 from hl, smul_zero])
      ((4⁻¹ : ℝ) • a)) 0
    rw [stable_of_integral_pairing, show (4⁻¹ : ℝ) • (a + 16 • l) = (4⁻¹ : ℝ) • a + 4 • l by module]
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [e, ← mul_assoc, ← complex_phase_add, k, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
      real_pairing_smul_left_1, real_pairing_smul_left_1, real_pairing_smul_right_2,
        real_pairing_skew_2 l]
    push_cast
    rw [show _ + _ = (0 : ℂ) by ring, complex_phase_zero, one_mul]
  · obtain ⟨U, d, hU⟩ := eva_104 n n0
    refine ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, d, fun a ha => ?_⟩
    obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := hU a ha
    have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
    refine ⟨⟨mem_fixer_image_of_forall hσ, u1⟩, ?_, fun b hb => (triple_sub_one_mul_eq_zero b hb).trans (by
      rw [← p a, ← p b]; rfl)⟩
    beta_reduce
    rw [show ∀ x : period_coordinate_space (Fin g), (4⁻¹ : ℝ) • 4 • x = x from fun x => by module]
    simp only [η, p]
    refine Eq.trans (congrArg σ ?_) ((congrFun mem_subfield_of_algebraic_sequence 0).trans (mul_assoc _ _ _))
    have : residue_period_coordinates (0 : paired_residue_indices (Fin g) 4) = 0 := by ext <;> simp [residue_period_coordinates]
    rw [theta_period_value, this, pairing_action_one_zero, Nat.cast_smul_eq_nsmul]

variable (j) in
def series_approximation_condition (B : LinearMap.BilinForm ℝ (period_coordinate_space (Fin g))) : Prop :=
  ∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, B a b = n

variable (j φ) in
def period_form_galois_condition (B : LinearMap.BilinForm ℝ (period_coordinate_space (Fin g))) (σ : RingAut ℂ) : Prop :=
  ∀ (n : ℕ) a b a' b', n ≠ 0 → j (n • a) = 0 → j (n • b) = 0 → period_conjugacy j φ σ a a' →
    period_conjugacy j φ σ b b' →
    σ (complex_phase (16 * real_pairing a b) ^ (2 * n)) = complex_phase (B a' b') ^ (2 * n)

variable {B B' : LinearMap.BilinForm ℝ (period_coordinate_space (Fin g))}

theorem torsion_phase_compatibility (hσ : ∀ z ∈ M, σ (e z) = e z) (hB : series_approximation_condition j B)
    (h : ∀ n : ℕ, n ≠ 0 →
    ∃ U : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g), ∀ a, j (n • a) = 0 →
      period_conjugacy j φ σ a (U a) ∧
      ∀ b, j (n • b) = 0 → σ (complex_phase (16 * real_pairing a b)) = complex_phase (B (U a) (U b))) :
        period_form_galois_condition j φ B σ := by
  intro n a b a' b' n0 ha hb m m'
  obtain ⟨U, hU⟩ := h n n0
  obtain ⟨x, hx⟩ :=
    hB _ (lift_sub_lift_mem_ker m (hU a ha).1) _
    ((nsmul_kernel_iff hσ m' n).1 hb)
  obtain ⟨y, hy⟩ :=
    hB _ ((nsmul_kernel_iff hσ (hU a ha).1 n).1 ha) _ (lift_sub_lift_mem_ker m'
    (hU b hb).1)
  rw [map_pow, (hU a ha).2 b hb, ← complex_phase_nat_mul_1, ← complex_phase_nat_mul_1]
  simp only [map_nsmul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub] at hx hy
  simp only [nsmul_eq_mul] at hx hy
  refine (complex_phase_eq_of_even_shift_1 (x + y) ?_).symm
  have : ((n * (B a' b' - B (U a) (U b)) : ℝ) : ℂ) = (x + y : ℝ) := by
    rw [← hx, ← hy]
    congr 1
    ring
  push_cast at this ⊢
  linear_combination 2 * this

theorem matrix_unique (h : PeriodActionCompatibility Ω j φ) (hσ : ∀ z ∈ M,
    σ (e z) = e z) (k : period_form_galois_condition j φ B σ)
    (k' : period_form_galois_condition j φ B' σ) : B = B' := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  refine genus_matrix_unique m0 fun i i' => ?_
  have h1 := hm _ (genus_differential_mem_period_lattice i)
  have h2 := hm _ (genus_differential_mem_period_lattice i')
  generalize m • genus_differential_data g i = x at h1
  generalize m • genus_differential_data g i' = y at h2
  obtain ⟨n, hn⟩ := exists_nat_gt |B x y - B' x y|
  have n1 : (0 : ℝ) < n := (abs_nonneg _).trans_lt hn
  have n0 : n ≠ 0 := by exact_mod_cast n1.ne'
  have c : ∀ x : period_coordinate_space (Fin g), n • (n : ℝ)⁻¹ • x = x := fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ n1.ne']
  obtain ⟨a, ha⟩ := (exists_period_relation_both_sides h hσ ((n : ℝ)⁻¹ • x)).2
  obtain ⟨b, hb⟩ := (exists_period_relation_both_sides h hσ ((n : ℝ)⁻¹ • y)).2
  have a1 := (nsmul_kernel_iff hσ ha n).2 (by rwa [c])
  have evr_100 := (nsmul_kernel_iff hσ hb n).2 (by rwa [c])
  have q := (k n a b _ _ n0 a1 evr_100 ha hb).symm.trans (k' n a b _ _ n0 a1 evr_100 ha hb)
  rw [← complex_phase_nat_mul_1, ← complex_phase_nat_mul_1] at q
  obtain ⟨z, hz⟩ :=
    integer_of_phase_two_mul_eq_one (r := (B x y - B' x y) / n) (mul_right_cancel₀
    (complex_phase_ne_zero ((2 * n : ℕ) * (B' ((n : ℝ)⁻¹ • x) ((n : ℝ)⁻¹ • y) : ℝ))) (by
      have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n0
      rw [← complex_phase_add, one_mul, ← q]
      congr 1
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring))
  have : |(z : ℝ)| < 1 := by rwa [← hz, abs_div, abs_of_pos n1, div_lt_one n1]
  rw [Int.abs_lt_one_iff.1 (show |z| < 1 by exact_mod_cast this), Int.cast_zero,
    div_eq_zero_iff] at hz
  exact sub_eq_zero.1 (hz.resolve_right n1.ne')

theorem exists_phase_power_preimage (h : PeriodActionCompatibility Ω j φ) (n0 : n ≠ 0) (ha : j (n • a) = 0)
    (hb : j (n • b) = 0) :
    ∃ z, e z = complex_phase (16 * real_pairing a b) ^ (2 * n) := by
  obtain ⟨l, hl⟩ := mem_period_lattice_iff_exists_vector_1.1 (h.ker.1 ha)
  obtain ⟨l', hl'⟩ := mem_period_lattice_iff_exists_vector_1.1 (h.ker.1 hb)
  have := real_pairing_period_vectors l l'
  rw [hl, hl', ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, real_pairing_smul_left_1,
    real_pairing_smul_right_2] at this
  refine mem_range_of_is_algebraic e (@IsAlgebraic.of_pow _ _ _ _ e.toAlgebra _ n
    (Nat.pos_of_ne_zero n0) ?_)
  rw [← pow_mul, ← complex_phase_nat_mul_1, complex_phase_eq_of_even_shift_1 (t := 0) (16 * (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1)) (by
    have := congrArg ((↑) : ℝ → ℂ) this
    push_cast at this ⊢
    linear_combination 32 * this), complex_phase_zero]
  exact @isAlgebraic_one _ _ _ _ e.toAlgebra _

theorem countable_compatible_period_forms (h : PeriodActionCompatibility Ω j φ) :
    {B | series_approximation_condition j B}.Countable := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  refine Set.Countable.mono (fun B k => ?_) (Set.Countable.preimage
    (f := fun (B : LinearMap.BilinForm ℝ (period_coordinate_space (Fin g))) (i : (Fin g ⊕ Fin g) ×
      (Fin g ⊕ Fin g)) =>
      B (m • genus_differential_data g i.1) (m • genus_differential_data g i.2)) (Set.countable_univ_pi fun _ =>
      Set.countable_range ((↑) : ℤ → ℝ)) fun B B' k => genus_matrix_unique m0 fun i i' =>
        congrFun k (i, i'))
  intro i _
  obtain ⟨z, hz⟩ :=
    k _ (hm _ (genus_differential_mem_period_lattice i.1)) _
    (hm _ (genus_differential_mem_period_lattice i.2))
  exact ⟨z, hz.symm⟩

theorem period_action_of_fixing_finite_set (h : PeriodActionCompatibility Ω j φ) :
    ∃ S : Finset rational_alg_closure, ∀ γ : number_field_extension_data_1 M, (∀ z ∈ S, γ.1 z = z) →
    ∀ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) → period_form_galois_condition j φ (period_pairing_2 g) σ := by
  have exists_valuation_comparison_family : ∀ {γ : number_field_extension_data_1 M} {σ : RingAut ℂ}, (∀ z, σ (e z) = e (γ.1 z)) → ∀ z ∈ M,
    σ (e z) = e z :=
    fun {γ σ} h z hz => by rw [h, γ.2 z hz]
  have := (countable_compatible_period_forms h).to_subtype
  have fin : ∀ (n : ℕ) a b, n ≠ 0 → j (n • a) = 0 → j (n • b) = 0 → ∃ S : Finset rational_alg_closure,
      ∀ (γ γ' : number_field_extension_data_1 M) (σ σ' : RingAut ℂ), (∀ z, σ (e z) = e (γ.1 z)) →
      (∀ z, σ' (e z) = e (γ'.1 z)) → (∀ z ∈ S, γ'.1 z = γ.1 z) →
      (∀ a', period_conjugacy j φ σ a a' → period_conjugacy j φ σ' a a') ∧ (∀ b', period_conjugacy j φ σ b b' →
        period_conjugacy j φ σ' b b') ∧
        σ (complex_phase (16 * real_pairing a b) ^ (2 * n)) = σ'
          (complex_phase (16 * real_pairing a b) ^ (2 * n)) := fun n a b n0 ha hb => by
    classical
    obtain ⟨S, hS⟩ := lift_compatible_with_embedding h n0 ha
    obtain ⟨S', hS'⟩ := lift_compatible_with_embedding h n0 hb
    obtain ⟨z, hz⟩ := exists_phase_power_preimage h n0 ha hb
    exact ⟨insert z (S ∪ S'), fun γ γ' σ σ' h₃ h₄ h₅ => ⟨hS σ σ' (exists_valuation_comparison_family h₃) (exists_valuation_comparison_family h₄) fun z hz => by
      rw [h₃, h₄, h₅ z (by simp [hz])], hS' σ σ' (exists_valuation_comparison_family h₃) (exists_valuation_comparison_family h₄) fun z hz => by
      rw [h₃, h₄, h₅ z (by simp [hz])], by rw [← hz, h₃, h₄, h₅ z (by simp)]⟩⟩
  obtain ⟨B, γ₀, S, -, k⟩ :=
    exists_finite_fixing_set_3 (M := M) (ι := {B | series_approximation_condition j B}) ∅
    (fun B => {γ | ∀ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) → period_form_galois_condition j φ B.1 σ})
    (fun γ _ => by
      obtain ⟨σ₀, h₀⟩ := exists_complex_automorphism_extending_2 e γ.1
      obtain ⟨B, F, a1, -, a2⟩ := exists_integral_period_pairing h (exists_valuation_comparison_family h₀)
      refine ⟨⟨B, a1⟩, fun σ hσ n a b a' b' n0 ha hb m m' => ?_⟩
      obtain ⟨S, hS⟩ := fin n a b n0 ha hb
      obtain ⟨u₁, finite_index_system_data, u₃⟩ := hS γ γ σ σ₀ hσ h₀ fun _ _ => rfl
      exact u₃.trans (torsion_phase_compatibility (exists_valuation_comparison_family h₀) a1 (fun n n0 => let ⟨U, _, k⟩ := a2 n n0
        ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) n a b a' b' n0 ha hb (u₁ _ m) (finite_index_system_data _ m')))
    fun B γ _ q => by
      simp only [Set.mem_ofPred_eq, period_form_galois_condition, not_forall] at q
      obtain ⟨σ, hσ, n, a, b, a', b', n0, ha, hb, m, m', q⟩ := q
      obtain ⟨S, hS⟩ := fin n a b n0 ha hb
      refine ⟨S, fun γ' _ h₂ h₃ => ?_⟩
      obtain ⟨σ', h'⟩ := exists_complex_automorphism_extending_2 e γ'.1
      obtain ⟨u₁, finite_index_system_data, u₃⟩ := hS γ γ' σ σ' hσ h' h₂
      exact q (u₃.trans (h₃ σ' h' n a b a' b' n0 ha hb (u₁ _ m) (finite_index_system_data _ m')))
  refine ⟨S, fun γ hγ σ hσ n a b a' b' n0 ha hb m m' => ?_⟩
  obtain ⟨σ₀, h₀⟩ := exists_complex_automorphism_extending_2 e γ₀.1
  obtain ⟨a'', q⟩ := (exists_period_relation_both_sides h (exists_valuation_comparison_family h₀) a').1
  obtain ⟨b'', q'⟩ := (exists_period_relation_both_sides h (exists_valuation_comparison_family h₀) b').1
  have e1 := k γ₀ (by
    simp) (fun _ _ => rfl) σ₀ h₀ n a' b' a'' b'' n0
      ((nsmul_kernel_iff (exists_valuation_comparison_family hσ) m n).1 ha)
    ((nsmul_kernel_iff (exists_valuation_comparison_family hσ) m' n).1 hb) q q'
  have e2 := k (γ₀ * γ) (by simp) (fun z hz => congrArg γ₀.1 (hγ z hz)) (σ₀ * σ)
    (fun z => (congrArg σ₀ (hσ z)).trans (h₀ _)) n a b a'' b'' n0 ha hb
      (matrix_relation_comp m q) (matrix_relation_comp m' q')
  refine (σ₀.injective (e2.trans e1.symm)).trans ?_
  simp [period_pairing_2]

end

theorem PeriodActionCompatibility.exists_finite_set_controlling_powers [NumberField M] {j : period_coordinate_space (Fin g) →+ A}
    {φ : fixing_subgroup_1 (e '' M) →* Module.End ℤ A}
    (h : PeriodActionCompatibility Ω j φ) :
    ∃ S : Finset rational_alg_closure, ∀ σ : fixing_subgroup_1 (e '' M), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ n : ℕ,
      n ≠ 0 →
      ∃ (U : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)) (d : ℂ), (∀ l ∈ period_lattice_1 g,
        U l ∈ period_lattice_1 g) ∧ ∀ a, n • a ∈ period_lattice_1 g →
        φ σ (j a) = j (U a) ∧ σ.1 (theta_value_1 Ω a) = d * theta_value_1 Ω (U a) ∧
          ∀ b, n • b ∈ period_lattice_1 g →
            σ.1 (complex_phase (real_pairing a b)) = complex_phase (real_pairing (U a) (U b)) := by
  classical
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨S₀, h₀⟩ := period_action_of_fixing_finite_set h
  obtain ⟨c, hc⟩ : ∃ c, c = 16 * m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by omega
  have c1 : ((2 * c : ℕ) : ℝ) ≠ 0 := by positivity
  have inv : ∀ {k : ℕ} (x : period_coordinate_space (Fin g)), (k : ℝ) ≠ 0 → k • (k : ℝ)⁻¹ • x = x :=
    fun x hk => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hk]
  choose S hS using fun i => lift_compatible_with_embedding h (n := m * (2 * c))
    (a := ((2 * c : ℕ) : ℝ)⁻¹ • genus_differential_data g i) (by positivity) (by
      rw [mul_smul, inv _ c1]
      exact hm _ (genus_differential_mem_period_lattice i))
  refine ⟨S₀ ∪ Finset.univ.biUnion S, fun ⟨σ, h₁⟩ h₂ n n0 => ?_⟩
  obtain ⟨γ, hσ⟩ := exists_induced_field_map e (K := M) fun z hz => h₁ _ ⟨z, hz, rfl⟩
  have hγ (z) (hz : z ∈ S₀ ∪ Finset.univ.biUnion S) : γ.1 z = z :=
    e.injective ((hσ z).symm.trans (h₂ z hz))
  have exists_valuation_comparison_family : ∀ z ∈ M, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  obtain ⟨B, F, a1, a2, a3⟩ := exists_integral_period_pairing h exists_valuation_comparison_family
  obtain rfl :=
    matrix_unique h exists_valuation_comparison_family (torsion_phase_compatibility exists_valuation_comparison_family a1 fun n n0 =>
    let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩)
    (h₀ γ (fun z hz => hγ z (Finset.mem_union_left _ hz)) σ hσ)
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  obtain ⟨U, d, hU⟩ := a3 (m * (n * (2 * c)) * 4) (by positivity)
  let Λ : AddSubgroup (period_coordinate_space (Fin g)) :=
    (period_lattice_1 g).comap (nsmulAddMonoidHom (n * (2 * c)))
  have four : ∀ x : period_coordinate_space (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by
    simpa only [Nat.cast_ofNat] using inv (k := 4) x (by norm_num)
  have l1 : ∀ a ∈ Λ, j ((m * (n * (2 * c)) * 4) • (4 : ℝ)⁻¹ • a) = 0 := fun a ha => by
    rw [mul_smul, four, mul_smul]
    exact hm _ ha
  have exists_square_decomposition_of_quartic : ∀ a ∈ Λ, period_conjugacy j φ σ a (U a) := fun a ha => (hU a (by
    rw [mul_smul, smul_comm, map_nsmul, mul_smul, hm ((n * (2 * c)) • a) ha, smul_zero])).1
  have exi_119 : ∀ {k : ℕ} a, k ∣ n * (2 * c) → k • a ∈ period_lattice_1 g → a ∈ Λ := fun a ⟨r, hr⟩ ha => by
    change (n * (2 * c)) • a ∈ period_lattice_1 g
    rw [hr, mul_comm, mul_smul]
    exact nsmul_mem ha r
  have u0 : ∀ i, ((2 * c : ℕ) : ℝ)⁻¹ • (U (genus_differential_data g i) - genus_differential_data g i) ∈ period_lattice_1 g :=
    fun i => by
    have := h.ker.1 (lift_sub_lift_mem_ker
      (exists_square_decomposition_of_quartic _ (exi_119 _ (dvd_mul_left _ _) ((inv _ c1).symm ▸ genus_differential_mem_period_lattice i)))
      (hS i 1 σ (fun _ _ => rfl) exists_valuation_comparison_family (fun z hz => ((hσ z).trans (congrArg e (hγ z
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩))))).symm) _
        (period_relation_refl _)))
    rwa [map_smul, ← smul_sub] at this
  have u1 : ∀ l, ∃ l',
    U (period_lattice_vector l) = period_lattice_vector l + ((2 * c : ℕ) : ℝ) • period_lattice_vector l' := fun l => by
    obtain ⟨l', e⟩ :=
      mem_period_lattice_iff_exists_vector_1.1 (period_lattice_le_of_generators (G := (period_lattice_1 g).comap
      (((2 * c : ℕ) : ℝ)⁻¹ • (U - LinearMap.id)).toAddMonoidHom) u0 (mem_period_lattice_iff_exists_vector_1.2 ⟨l,
        rfl⟩))
    exact ⟨l', by
      rw [e]
      exact eq_add_of_sub_eq' (smul_inv_smul₀ c1 _).symm⟩
  have analytic_tensor_entry : ∀ a ∈ Λ, ∀ b ∈ Λ,
    σ (complex_phase (real_pairing a b)) = complex_phase (real_pairing (U a) (U b)) := fun a ha b hb => by
    have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [period_pairing_2, LinearMap.mk₂_apply] at this
    simp only [map_smul, real_pairing_smul_left_1, real_pairing_smul_right_2] at this
    convert this using 3 <;> push_cast <;> ring
  have : NeZero c := ⟨c0⟩
  obtain ⟨d', hd⟩ :=
    even_period_transformation_comparison (σ := σ) (m := c) h.sg h.sg (hc ▸ ⟨8 * m, by
      ring⟩) h.sg.period_matrix_level_one f1
    h.sg.theta_value_ne_zero (fun l => by
      rw [← Int.cast_natCast, ← period_lattice_vector_zsmul, h.sg.theta_parity_transformation,
        Even.neg_one_zpow ⟨8 * m * c * (l.1 ⬝ᵥ l.2), by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul, hc]
        push_cast
        ring⟩, one_smul])
    (fun l => by
      rw [Nat.cast_smul_eq_nsmul, hc, mul_smul]
      exact f2 _ (hm _ (mem_period_lattice_iff_exists_vector_1.2 ⟨l, rfl⟩))) U Λ (c := d)
    (fun l => (u1 l).elim fun l' e => ⟨(c : ℤ) • l', by
      rw [e, period_lattice_vector_add, period_lattice_vector_zsmul, period_lattice_vector_zsmul, smul_smul]
      push_cast
      rfl⟩)
    (fun l l' e => (u1 l).elim fun l'' e' => ⟨l' + (-2 : ℤ) • l'', by
      rw [period_lattice_vector_add, period_lattice_vector_zsmul, smul_add, ← e, e']
      push_cast
      module⟩)
    (fun a ha => by
      have := (hU _ (l1 a ha)).2.1
      rwa [← map_nsmul, four] at this) analytic_tensor_entry
    (fun l => exi_119 _ (one_dvd _) (by simpa using mem_period_lattice_iff_exists_vector_1.2 ⟨l, rfl⟩))
    fun b => exi_119 (k := c) _ ⟨n * 2, by ring⟩ ((smul_residue_coordinates_mem_lattice b).elim fun l e =>
      mem_period_lattice_iff_exists_vector_1.2 ⟨l, by rw [← e, Nat.cast_smul_eq_nsmul]⟩)
  have exists_affine_fourth_power_repr : ∀ a, n • a ∈ period_lattice_1 g → a ∈ Λ := fun a => exi_119 a (dvd_mul_right _ _)
  refine ⟨U, d', fun l hl => ?_, fun a ha => ⟨(exists_square_decomposition_of_quartic a (exists_affine_fourth_power_repr a ha)).2, hd a (exists_affine_fourth_power_repr a ha),
    fun b hb => analytic_tensor_entry a (exists_affine_fourth_power_repr a ha) b (exists_affine_fourth_power_repr b hb)⟩⟩
  obtain ⟨l, rfl⟩ := mem_period_lattice_iff_exists_vector_1.1 hl
  obtain ⟨l', e⟩ := u1 l
  rw [e, Nat.cast_smul_eq_nsmul]
  exact add_mem hl (nsmul_mem (mem_period_lattice_iff_exists_vector_1.2 ⟨l', rfl⟩) _)

end ExplicitBounds_1.ArithmeticLinearAlgebra.TorsionPhasePermutation
