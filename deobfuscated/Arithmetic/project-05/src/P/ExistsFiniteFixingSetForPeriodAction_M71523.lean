import P.MemFixerImageOfForall_M52096
import P.MemConeOfClosureNonvanishing_M40291

section

open ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.TorsionPhasePermutation

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : padic_galois_group}
  {e : rational_alg_closure →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (period_coordinate_space (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × period_coordinate_space (Fin g))}

theorem exists_finite_fixing_set_for_period_action {j : period_coordinate_space (Fin g) →+ A}
    {φ : fixing_subgroup_1 (e '' M) →* Module.End ℤ A} (h : PeriodActionCompatibility Ω j φ)
    {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset rational_alg_closure, ∀ σ : fixing_subgroup_1 (e '' M),
      (∀ z ∈ S, σ.1 (e z) = e z) →
      ∀ a : matrix_parameter_space (Fin g), n • a ∈ prime_matrix_lattice _ →
        φ σ (j (geometric_differential a)) = j (geometric_differential a) := by
  classical
  obtain ⟨-, m, m0, k₂⟩ := h.ker
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  let f : ((Fin g → ℤ) × (Fin g → ℤ)) →+ A :=
    AddMonoidHom.mk' (fun l => j ((n : ℝ)⁻¹ • period_lattice_vector l))
    fun a b => by
      rw [← map_add, ← smul_add]
      congr 2
      ext <;> simp [period_lattice_vector]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  choose S hS using fun l => h.tor (m * n) (f l) (mul_ne_zero m0 hn) (by
    change (m * n) • j _ = 0
    rw [← map_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ n0]
    exact k₂ _ (mem_period_lattice_iff_exists_vector.2 ⟨l, rfl⟩))
  refine ⟨s.biUnion S, fun σ hσ a ha => ?_⟩
  obtain ⟨l, hl⟩ := mem_period_lattice_iff_exists_vector.1 (smul_differential_mem_lattice_iff.2 ha)
  have e₁ : (φ σ).comp f.toIntLinearMap = f.toIntLinearMap := LinearMap.ext_on hs fun x hx =>
    hS x σ fun z hz => hσ z (Finset.mem_biUnion.2 ⟨x, hx, hz⟩)
  have e₂ : f l = j (geometric_differential a) := by
    change j _ = _
    rw [← hl, ← Nat.cast_smul_eq_nsmul ℝ n, inv_smul_smul₀ n0]
  rw [← e₂]
  exact LinearMap.congr_fun e₁ l

theorem PeriodActionCompatibility.exists_galois_action_on_quotient [NumberField M] {j : period_coordinate_space (Fin g) →+ A}
    {φ : fixing_subgroup_1 (e '' M) →* Module.End ℤ A}
    (h : PeriodActionCompatibility Ω j φ) : ∃ (c : ℂ) (E θ : _) (M' : padic_galois_group) (_ : NumberField M')
      (Φ : number_field_extension_data_1 M' →* AddMonoid.End (matrix_parameter_space (Fin g) ⧸ prime_matrix_lattice (Fin g))), M ≤ M' ∧
        c ≠ 0 ∧ ComplexThetaRealization e Ω c E θ ∧
      MatrixQuotientAction E θ Φ ∧ ∀ (γ : number_field_extension_data_1 M') (σ : fixing_subgroup_1 (e '' M)),
        (∀ z, σ.1 (e z) = e (γ.1 z)) →
        ∀ a a' : matrix_parameter_space (Fin g), φ σ (j (geometric_differential a)) = j (geometric_differential a') →
          Φ γ a = a' := by
  classical
  have : Algebra.IsAlgebraic ℚ rational_alg_closure := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨S₀, law⟩ := h.exists_finite_set_controlling_powers
  have k₁ := h.ker.1
  let π : matrix_parameter_space (Fin g) →+ A := j.comp (period_coordinate_hom g)
  have hπ : ∀ a, π a = j (geometric_differential a) := fun _ => rfl
  have h_loc_2054 : ∀ a b : matrix_parameter_space (Fin g), (real_pairing (geometric_differential a) (geometric_differential b) : ℂ) =
    (matrix_parameter_pairing a b : ℚ) := fun a b => by
    simp [real_pairing, matrix_parameter_pairing, geometric_differential, dotProduct]
  have key : ∀ σ : fixing_subgroup_1 (e '' M), (∀ z ∈ S₀, σ.1 (e z) = e z) →
      ∀ K n : ℕ, K ≠ 0 → n ≠ 0 → (∀ b, (2 * K ^ 2) • b ∈ prime_matrix_lattice _ → φ σ (π b) = π b) →
      ∃ (U : matrix_parameter_space (Fin g) →ₗ[ℚ] matrix_parameter_space (Fin g)) (d : ℂ), (∀ l ∈ prime_matrix_lattice _,
        U l ∈ prime_matrix_lattice _) ∧
        (∀ a, K • a ∈ prime_matrix_lattice _ → σ.1 (theta_value_1 Ω (geometric_differential a)) = d * theta_value_1 Ω
          (geometric_differential a)) ∧ ∀ a, n • a ∈ prime_matrix_lattice _ →
          φ σ (π a) = π (U a) ∧ σ.1 (theta_value_1 Ω (geometric_differential a)) = d * theta_value_1 Ω
            (geometric_differential (U a)) ∧
            ∀ b, n • b ∈ prime_matrix_lattice _ →
              σ.1 (complex_phase (matrix_parameter_pairing a b)) = complex_phase (matrix_parameter_pairing (U a) (U b)) :=
              fun σ h₁ K n K0 n0 h₃ => by
    obtain ⟨U, d, u₁, finite_index_system_data⟩ := law σ h₁ (n * (2 * K ^ 2)) (by positivity)
    obtain ⟨U', v₁, v₂⟩ := exists_lattice_preserving_map u₁
    have u₃ : ∀ a, (n * (2 * K ^ 2)) • a ∈ prime_matrix_lattice _ → φ σ (π a) = π (U' a) :=
      fun a ha => by
      rw [hπ, hπ, v₁, (finite_index_system_data _ (smul_differential_mem_lattice_iff.2 ha)).1]
    have up : ∀ {c : ℕ} {a : matrix_parameter_space (Fin g)}, c ∣ n * (2 * K ^ 2) → c • a ∈ prime_matrix_lattice _ →
        (n * (2 * K ^ 2)) • a ∈ prime_matrix_lattice _ := fun ⟨x, hx⟩ ha => by
      rw [hx, mul_comm, mul_smul]
      exact nsmul_mem ha _
    refine ⟨U', d, v₂, fun a ha => ?_, fun a ha => ⟨u₃ a (up (dvd_mul_right _ _) ha),
      v₁ a ▸ (finite_index_system_data _ (smul_differential_mem_lattice_iff.2 (up (dvd_mul_right _ _) ha))).2.1, fun b hb => ?_⟩⟩
    · rw [(finite_index_system_data _ (smul_differential_mem_lattice_iff.2 (up ⟨n * 2 * K, by ring⟩ ha))).2.1, ← v₁,
        theta_value_of_lattice_multiple h.sg K0 (fun b hb => ?_) ha]
      refine differential_mem_period_lattice_iff.1 (k₁ (AddMonoidHom.mem_ker.2 ?_))
      rw [← hπ, map_sub, ← u₃ b (up (dvd_mul_left _ _) hb), h₃ b hb, sub_self]
    · rw [← h_loc_2054, ← h_loc_2054, v₁, v₁]
      exact (finite_index_system_data _ (smul_differential_mem_lattice_iff.2 (up (dvd_mul_right _ _) ha))).2.2 _
        (smul_differential_mem_lattice_iff.2 (up (dvd_mul_right _ _) hb))
  have triv : ∀ σ : fixing_subgroup_1 (e '' M), (∀ z, σ.1 (e z) = e z) → ∀ a, φ σ (π a) = π a :=
    fun σ hσ a => by
      obtain ⟨n, n0, hn⟩ := exists_nonzero_smul_mem_matrix_set a
      obtain ⟨S, hS⟩ := exists_finite_fixing_set_for_period_action h n0
      exact hS σ (fun z _ => hσ z) a hn
  obtain ⟨x₀, x1, deformed_anticommutator⟩ :=
    dense_admissible_period_coordinates.exists_mem_open
    (isOpen_ne_fun h.sg.period_matrix_level_one.continuous_of_power_perturbation_bound
    continuous_const) (Function.ne_iff.1 h.sg.theta_value_ne_zero)
  obtain ⟨a₀, rfl⟩ := exists_differential_of_admissible_periods x1
  replace deformed_anticommutator : theta_value_1 Ω (geometric_differential a₀) ≠ 0 := deformed_anticommutator
  obtain ⟨n₀, n0, hn⟩ := exists_nonzero_smul_mem_matrix_set a₀
  choose θ hθ using fun a : matrix_parameter_space (Fin g) =>
    mem_range_of_fixed_aut e (x := theta_value_1 Ω (geometric_differential a) / theta_value_1 Ω
      (geometric_differential a₀)) fun σ hσ => by
    obtain ⟨k, com_109, hk⟩ := exists_nonzero_smul_mem_matrix_set a
    let σ' : fixing_subgroup_1 (e '' M) := ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ z⟩
    obtain ⟨U, d, -, u, -⟩ := key σ' (fun z _ => hσ z) (k * n₀) 1 (mul_ne_zero com_109 n0) one_ne_zero
      fun b _ => triv σ' hσ b
    have shifted_commutator_sandwich_eq_zero : σ _ = _ := u a (by rw [mul_comm, mul_smul]; exact nsmul_mem hk _)
    have mul_106 : σ _ = _ := u a₀ (by rw [mul_smul]; exact nsmul_mem hn _)
    have d0 : d ≠ 0 := fun c => (map_ne_zero σ).2 deformed_anticommutator (by rw [mul_106, c, zero_mul])
    rw [map_div₀, shifted_commutator_sandwich_eq_zero, mul_106, mul_div_mul_left _ _ d0]
  choose E hE using fun t : ℚ => mem_range_of_is_algebraic e (x := complex_phase t)
    (let _ := e.toAlgebra; (complex_phase_is_algebraic t).tower_top rational_alg_closure)
  obtain ⟨S, hS⟩ := exists_finite_fixing_set_for_period_action h (n := 2 * n₀ ^ 2) (by positivity)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ
    ((S₀ ∪ S : Finset rational_alg_closure) : Set rational_alg_closure)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨M', _, le, hM⟩ : ∃ (M' : padic_galois_group) (_ : NumberField M'), M ≤ M' ∧ ∀ z ∈ S₀ ∪ S,
    z ∈ M' :=
    ⟨M ⊔ IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset rational_alg_closure) : Set rational_alg_closure), ⟨⟩,
      le_sup_left, fun z hz =>
      (le_sup_right : _ ≤ M ⊔ _) (IntermediateField.subset_adjoin _ _ hz)⟩
  choose s hs using fun γ : number_field_extension_data_1 M' => show ∃ σ : fixing_subgroup_1 (e '' M), ∀ z,
    σ.1 (e z) = e (γ.1 z) by
    obtain ⟨σ, hσ⟩ := exists_complex_automorphism_extending_1 e γ.1
    exact ⟨⟨σ, by rintro _ ⟨z, hz, rfl⟩; rw [hσ, γ.2 z (le hz)]⟩, hσ⟩
  have ind : ∀ (σ σ' : fixing_subgroup_1 (e '' M)), (∀ z, σ.1 (e z) = σ'.1 (e z)) →
      ∀ a, φ σ (π a) = φ σ' (π a) := fun σ σ' q a => by
    have := triv (σ'⁻¹ * σ) (fun z => by
      change σ'.1.symm (σ.1 (e z)) = _
      rw [q, RingEquiv.symm_apply_apply]) a
    conv_rhs => rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have lw : ∀ (γ : number_field_extension_data_1 M') (N : ℕ), N ≠ 0 → ∃ U, period_operator_condition E θ γ.1 N U ∧
      ∀ a : matrix_parameter_space (Fin g), N • a ∈ prime_matrix_lattice _ → φ (s γ) (π a) = π (U a) :=
        fun γ N is_compatible_lie_extension => by
    obtain ⟨U, d, u₁, finite_index_system_data, u₃⟩ := key (s γ)
      (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_left _ hz))]) n₀ N n0 is_compatible_lie_extension
      fun b hb => hS _ (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_right _ hz))]) b hb
    have d0 : d ≠ 0 := fun c => (map_ne_zero (s γ).1).2 deformed_anticommutator (by rw [finite_index_system_data a₀ hn, c, zero_mul])
    refine ⟨U, ⟨u₁, fun a ha => ⟨e.injective ?_, fun b hb => e.injective ?_⟩⟩,
      fun a ha => (u₃ a ha).1⟩
    · rw [← hs, hθ, hθ, map_div₀, (u₃ a ha).2.1, finite_index_system_data a₀ hn, mul_div_mul_left _ _ d0]
    · rw [← hs, hE, hE]
      exact (u₃ a ha).2.2 b hb
  have ex' : ∀ (γ : number_field_extension_data_1 M') a, ∃ a', φ (s γ) (π a) = π a' ∧ (a ∈ prime_matrix_lattice _ →
    a' ∈ prime_matrix_lattice _) := fun γ a => by
    obtain ⟨N, is_compatible_lie_extension, hN⟩ := exists_nonzero_smul_mem_matrix_set a
    obtain ⟨U, u1, mem_subfield_of_algebraic_sequence⟩ := lw γ N is_compatible_lie_extension
    exact ⟨U a, mem_subfield_of_algebraic_sequence a hN, u1.1 a⟩
  let α : number_field_extension_data_1 M' → π.range →+ π.range := fun γ =>
    ((φ (s γ)).toAddMonoidHom.comp π.range.subtype).codRestrict _ (by
      rintro ⟨_, a, rfl⟩
      obtain ⟨a', q, -⟩ := ex' γ a
      exact ⟨a', q.symm⟩)
  obtain ⟨Φ, hΦ⟩ := finite_action_lift (L := prime_matrix_lattice (Fin g)) π.rangeRestrict
    (fun a ha => differential_mem_period_lattice_iff.1 (k₁ (congrArg Subtype.val ha :))) α
    (by
      rintro ⟨_, a, rfl⟩
      exact Subtype.ext (triv _ (hs 1) a))
    (by
      rintro γ γ' ⟨_, a, rfl⟩
      refine Subtype.ext ((ind _ (s γ * s γ') (fun z => ?_) a).trans (by rw [map_mul]; rfl))
      change _ = (s γ).1 ((s γ').1 _)
      rw [hs, hs, hs]
      rfl)
    fun γ a => (ex' γ a).imp fun a' q => ⟨Subtype.ext q.1, q.2⟩
  replace hΦ : ∀ γ (a a' : matrix_parameter_space (Fin g)), φ (s γ) (π a) = π a' → Φ γ a = a' :=
    fun γ a a' q => hΦ γ a a' (Subtype.ext q)
  refine ⟨_, E, θ, M', inferInstance, Φ, le, deformed_anticommutator, ⟨h.sg, hE, fun a => by
    rw [hθ, mul_div_cancel₀ _ deformed_anticommutator]⟩, ⟨fun γ N is_compatible_lie_extension => (lw γ N is_compatible_lie_extension).imp fun U u =>
      ⟨u.1, fun a ha => hΦ γ a _ (u.2 a ha)⟩, fun N is_compatible_lie_extension => ?_⟩, fun γ σ q a a' c =>
      hΦ γ a a' ((ind _ σ (fun z => by rw [hs, q]) a).trans c)⟩
  obtain ⟨Z, int_109⟩ := exists_finite_fixing_set_for_period_action h is_compatible_lie_extension
  refine ⟨Z, fun γ q y hy => ?_⟩
  induction y using QuotientAddGroup.induction_on with | H a => ?_
  exact hΦ γ a a (int_109 _ (fun z hz => by rw [hs, q z hz]) a
    ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy))

end ExplicitBounds_1.ArithmeticLinearAlgebra.TorsionPhasePermutation

end

section

section
open ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.sequence_relation_property
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem height_condition_map_embedding {k : Type} [Field k] (e : k →+* ℂ) {ζ : k} {D : ℕ}
    {y : paired_residue_indices (Fin g) r → k} (h : paired_residue_relation ζ D ⊤ y) :
    paired_residue_relation (e ζ) D ⊤ fun b => e (y b) := by
  intro l hl x hx
  let _ := e.toAlgebra
  let B := Basis.ofVectorSpace k ℂ
  have R : ∀ (m : Fin l → paired_residue_indices (Fin g) r) M,
    root_of_unity_matrix_sum m (e ζ) M = e (root_of_unity_matrix_sum m ζ M) := fun m M => by
    simp only [root_of_unity_matrix_sum, map_sum, map_zpow₀]
  have L : ∀ (a : (Fin l → paired_residue_indices (Fin g) r) → k) i,
      B.repr (∑ m, x m * e (a m)) i = ∑ m, B.repr (x m) i * a m := fun a i => by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm, show e (a m) * x m = a m • x m from (Algebra.smul_def _ _).symm, map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  simp only [← map_prod]
  refine B.repr.injective (Finsupp.ext fun i => ?_)
  rw [L, map_zero]
  refine h l hl _ fun M k => ?_
  have := hx M k
  simp only [R] at this
  rw [← L, this, map_zero, Finsupp.zero_apply]

open MvPolynomial in
theorem eval_zero_of_residue_vanishing (z : r ≠ 0) {D : ℕ} {y : paired_residue_indices (Fin g) r →
    ℂ} (h : paired_residue_relation (complex_phase (1 / r ^ 2)) D ⊤ y)
    {Q : MvPolynomial (paired_residue_indices (Fin g) r) ℂ} (d : Q.totalDegree ≤ D) (q : ∀ v ∈ residue_function_set g r,
      eval v Q = 0) :
    eval y Q = 0 := by
  rw [← sum_homogeneousComponent Q, map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  obtain ⟨x, hx⟩ :=
    (homogeneous_eval_iff_sum_products id (fun v => eval v (homogeneousComponent l Q)) l).1
    ⟨_, homogeneousComponent_isHomogeneous l Q, fun _ => rfl⟩
  refine (hx y).trans (h l ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans d) x fun M _ =>
    (finite_phase_sum_zero_iff z x).1 (fun Ω s =>
      (hx (period_residue_value r Ω)).symm.trans (homogeneous_component_vanishes_on_line (fun c =>
        ?_) l)) M)
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (f := fun c : ℂ =>
    eval (c • period_residue_value r Ω) Q)
    (g := fun _ => 0) ((continuous_eval Q).comp (by fun_prop)) continuous_const fun c k => ?_) c
  exact q _ ⟨Ω, c, s, k, rfl⟩

open MvPolynomial in
theorem linear_image_residue_vanishing (d : 8 ∣ r) (z : r ≠ 0) {D : ℕ} (D₁ : 1 ≤ D)
    (rel : ∀ L : Fin (finrank ℂ (has_bounded_algebraic_relation g) + 1) → paired_residue_indices (Fin g) r → ℂ,
      ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.totalDegree ≤ D ∧ ∀ v ∈ residue_function_set g r,
        eval (fun j => L j ⬝ᵥ v) Q = 0) {y : paired_residue_indices (Fin g) r → ℂ}
    (p : paired_residue_criterion (y · ≠ 0)) (h : paired_residue_relation (complex_phase (1 / r ^ 2)) D ⊤ y) :
      y ∈ residue_function_set g r := by
  obtain ⟨o, c, u₀, s₀⟩ := period_matrix_locus_nonempty (g := g)
  have im := fun u (s : u ∈ {u : has_bounded_algebraic_relation g | is_period_matrix (complex_parameter_matrix_1 u)}) =>
    injective_fderiv_frame_coordinates ((by norm_num : 4 ∣ 8).trans d) z s
  have mem : ∀ u ∈ {u : has_bounded_algebraic_relation g | is_period_matrix (complex_parameter_matrix_1 u)},
    frame_rank_coordinates r u ∈ residue_function_set g r := fun u s => period_locus_eq_residue_set ▸ ⟨u, s, rfl⟩
  obtain ⟨I, differential_lie_comparison_reindex, hI⟩ :=
    exists_prime_vanishing_ideal o c ⟨u₀, s₀⟩ (period_matrix_locus_property (r := r))
  obtain ⟨w, hw⟩ :=
    exists_independent_coordinates_of_immersion (period_matrix_locus_property u₀ s₀) (im u₀ s₀)
  have a := prime_ideal_relation_bound differential_lie_comparison_reindex D₁ (X ∘ w) (fun Q q =>
    hw Q (Filter.mem_of_superset (o.mem_nhds s₀) fun u s =>
    (hI _).1 (by rwa [rename_eq_aeval]) u s)) (fun L => by
      obtain ⟨Q, q₀, q₁, q⟩ := rel L
      refine ⟨Q, q₀, q₁, (hI _).2 fun u s => ?_⟩
      rw [eval_aeval_eq_eval_eval]
      simpa [dotProduct] using q _ (mem u s)) (x := y) fun Q q k =>
        eval_zero_of_residue_vanishing z h k (by
        rw [← period_locus_eq_residue_set]
        rintro _ ⟨u, s, rfl⟩
        exact (hI _).1 q u s)
  choose b b₁ b₂ using period_residue_nonvanishing_criterion ((by norm_num : 2 ∣ 8).trans d) z s₀
  refine mem_cone_of_closure_nonvanishing d z ?_ p
  rw [← period_locus_eq_residue_set]
  refine analytic_image_dimension_bound o c period_matrix_locus_property im (fun t => ?_) (x := ∏ i,
    X (b i)) ⟨u₀, s₀, ?_⟩ (fun v k e => ?_)
    fun P k => a P ((hI P).2 k)
  · obtain ⟨Q, q₀, -, q⟩ := rel fun j => Pi.single (t j) 1
    refine ⟨Q, q₀, fun u s => ?_⟩
    rw [eval_rename]
    simpa [Function.comp_def] using q _ (mem u s)
  · simpa [Finset.prod_eq_zero_iff, frame_rank_coordinates] using b₂
  · rw [period_locus_eq_residue_set] at k ⊢
    refine mem_cone_of_closure_nonvanishing d z k fun i => ⟨b i, b₁ i, ?_⟩
    revert i
    simpa [Finset.prod_eq_zero_iff] using e

theorem theta_value_ne_zero_1 {g r : ℕ} (d : 8 ∣ r) (z : r ≠ 0)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (s : is_period_matrix Ω) :
    paired_residue_criterion fun b : paired_residue_indices (Fin g) r =>
      theta_value_1 Ω (geometric_differential (matrix_parameter_of_residues b)) ≠ 0 :=
        period_residue_nonvanishing_criterion ((by norm_num : 2 ∣ 8).trans d) z s

theorem matrix_condition_of_height_bound :
    ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = complex_phase (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : paired_residue_indices (Fin g) r → k,
      paired_residue_criterion (y · ≠ 0) →
      paired_residue_relation ζ (D (g + r)) ⊤ y → paired_residue_condition e y := by
  obtain ⟨A, isa_101, hA⟩ := exists_computable_independence_bound
  obtain ⟨B, coordinate_transform, hB⟩ := derivation_scalar_integrality.exists_computable_majorant_1 isa_101
  have q := derivation_scalar_integrality.computable_identity.mul derivation_scalar_integrality.computable_identity
  refine ⟨_, ((q.add (derivation_scalar_integrality.computable_const_nat_1 2)).mul
    (((coordinate_transform.computable_bound_imp_growth.mul (q.add (derivation_scalar_integrality.computable_const_nat_1 3))).pow
    (q.add (derivation_scalar_integrality.computable_const_nat_1 1))).add
    (derivation_scalar_integrality.computable_const_nat_1 1))).1, fun g r k _ e ζ h_loc_2791 d z y p h => ?_⟩
  obtain ⟨Ω, c, s, c₀, t⟩ :=
    linear_image_residue_vanishing d z (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (fun L => by
    obtain ⟨Q, q₀, q₁, q⟩ :=
      polynomial_dependence_of_rank_bound (fun u : residue_function_set g r => u.1) (hA g r ((by
        norm_num : 2 ∣ 8).trans d) z) L
    refine ⟨Q, q₀, q₁.trans ?_, fun v k => q ⟨v, k⟩⟩
    have : finrank ℂ (has_bounded_algebraic_relation g) ≤ (g + r) * (g + r) + 1 := by
      have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
      simp only [finrank_prod, finrank_self, finrank_pi, Fintype.card_prod,
        Fintype.card_fin] at this ⊢
      nlinarith
    have b := hB _ _ (le_refl (g + r))
    refine Nat.mul_le_mul (by omega) (Nat.succ_le_succ ((Nat.pow_le_pow_left (Nat.le_succ_of_le
      (Nat.mul_le_mul b (by omega))) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) this))))
    (fun b => (p b).imp fun b' k => ⟨k.1, (map_ne_zero e).2 k.2⟩) (h_loc_2791 ▸ height_condition_map_embedding e h)
  refine ⟨c⁻¹, Ω, inv_ne_zero c₀, s, fun b => ?_⟩
  rw [congrFun t b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c₀, period_residue_value]

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility.Cone

end

end

section
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

variable {k k' : Type} [Field k] [Field k'] {g r D : ℕ} {N : ℕ∞} {ζ : k}
section

theorem linear_relations_base_change_iff {κ I : Type} [Fintype κ] (φ : k →+* k') (P : I → Prop) (R : κ → I →
    k) (w : κ → k') :
    (∀ x : κ → k', (∀ i, P i → ∑ m, x m * φ (R m i) = 0) → ∑ m, x m * w m = 0) ↔
      ∀ x : κ → k, (∀ i, P i → ∑ m, x m * R m i = 0) → ∑ m, φ (x m) * w m = 0 := by
  classical
  refine ⟨fun h x a => h _ fun i p => ?_, fun h x a => ?_⟩
  · simpa only [map_sum, map_mul, map_zero] using congrArg φ (a i p)
  let _ := φ.toAlgebra
  let b := Basis.ofVectorSpace k k'
  let s := Finset.univ.biUnion fun m => (b.repr (x m)).support
  have e (m) : x m = ∑ j ∈ s, φ (b.repr (x m) j) * b j := by
    conv_lhs => rw [← b.linearCombination_repr (x m), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (s := s)
        (Finset.subset_biUnion_of_mem (fun m => (b.repr (x m)).support) (Finset.mem_univ m))
        (fun i a => a • b i)
        (fun _ _ => zero_smul _ _)]
    rfl
  have z (j) : ∑ m, φ (b.repr (x m) j) * w m = 0 := h _ fun i p => by
    have := congrArg (fun u => b.repr u j) (a i p)
    simp only [map_sum, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero,
      Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm (x m), show φ (R m i) * x m = R m i • x m from rfl, map_smul, Finsupp.smul_apply,
      smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl fun m _ => by rw [e m, Finset.sum_mul], Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← mul_zero (b j), ← z j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

end

theorem matrix_condition_of_support :
    ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = complex_phase (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : paired_residue_indices (Fin g) r → k,
      paired_residue_criterion (y · ≠ 0) →
      paired_residue_relation ζ (D (g + r)) ⊤ y → paired_residue_condition e y :=
        Cone.matrix_condition_of_height_bound

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

end

end

end
