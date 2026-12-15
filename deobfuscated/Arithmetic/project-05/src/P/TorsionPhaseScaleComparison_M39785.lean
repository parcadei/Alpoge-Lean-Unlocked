import Mathlib.Data.Matrix.ColumnRowPartitioned
import P.EventuallyAndOfFieldExtensions_M24645
import P.PrimeConditionIffDvd_M51165
import P.TorsionPhaseOfFixedEmbedding_M08743
import P.ExistsSurjectiveChartIsomorphism_M20545
import P.ExistsFiniteFixingSetForPeriodAction_M71523

section

section
open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.SchemeModel
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {e : rational_alg_closure →+* ℂ}
  {ι : Type} [Fintype ι] {Λ : AddSubgroup E} {f : E → ι → ℂ} {K : padic_galois_group}

theorem exists_conjugate_torsion_coordinates (h : NonvanishingHolomorphicLift e Λ f) {g : RingAut rational_alg_closure}
    {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g x))
    (h₁ : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ w, conjugate_coordinate_condition f σ z w)
    (h₂ : ∀ w w' (n : ℕ), n ≠ 0 → n • w ∈ Λ → n • w' ∈ Λ →
      ∃ z z', conjugate_coordinate_condition f σ z w ∧ conjugate_coordinate_condition f σ z' w' ∧
        conjugate_coordinate_condition f σ (z + z') (w + w')) :
    ∃ φ : E ⧸ Λ →+ E ⧸ Λ, quotient_equivariance f σ φ := by
  have ex : ∀ z, ∃ w, conjugate_coordinate_condition f σ z w :=
    fun z => h.exists_lift_of_homogeneous_vanishing (fun n =>
    projective_scalar_ne_zero_2 h (σ := σ) (z := z) (c := 0)
    (y := 0) (n.trans (zero_smul _ _).symm) rfl) fun p d hp k => by
      have exists_alg_equiv_of_fixed_values : ∀ y : ι → ℂ, eval₂ e (fun s => σ (y s)) p =
          σ (eval₂ (e.comp g.symm.toRingHom) y p) := fun y => by
        refine Eq.trans ?_ (eval₂_comp_left σ.toRingHom _ y p).symm
        congr 1
        exact RingHom.ext fun x => ((hσ _).trans (congrArg e (g.apply_symm_apply x))).symm
      have := Continuous.ext_on h.dense_rational_lattice_span (continuous_eval_of_continuous_coordinates
        (e.comp g.symm.toRingHom) (g := f)
        (fun s => (continuous_apply s).comp h.diff.continuous) p) (continuous_const (y := 0)) (by
          rintro z ⟨n, n0, hn⟩
          obtain ⟨w, c, hc⟩ := h₁ z n n0 hn
          refine σ.injective ?_
          rw [← exists_alg_equiv_of_fixed_values, hc, eval2_smul_of_is_homogeneous_2 e hp, k, mul_zero, map_zero])
      rw [exists_alg_equiv_of_fixed_values, congrFun this z, map_zero]
  have two : ∀ {z w : Fin 2 → E}, conjugate_coordinate_condition f σ (z 0) (w 0) →
    conjugate_coordinate_condition f σ (z 1) (w 1) →
      conjugate_coordinate_condition (fun (z : Fin 2 → E) (x : Fin 2 → ι) => ∏ j, f (z j) (x j)) σ z w := by
    rintro z w ⟨c, a⟩ ⟨c', b⟩
    refine ⟨c * c', funext fun x => ?_⟩
    simp only [Fin.prod_univ_two, map_mul, congrFun a, congrFun b, Pi.smul_apply, smul_eq_mul]
    ring
  refine exists_add_hom_quotient h ex (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, wed_100⟩ := ex (z + z')
  let T : (Fin 2 → E) →L[ℂ] Fin 2 → E := .pi ![.proj 0 + .proj 1, .proj 1]
  have k := conjugate_coordinates_transform (h.pow 2) (T := T) (fun z m => Fin.forall_fin_two.2
    ⟨fun _ => Λ.add_mem (m 0 trivial) (m 1 trivial), fun _ => m 1 trivial⟩) hσ (fun w n n0 m => by
      obtain ⟨z, z', a, b, c⟩ := h₂ (w 0) (w 1) n n0 (m 0 trivial) (m 1 trivial)
      exact ⟨![z, z'], two a b, two c b⟩) (two (z := ![z, z']) (w := ![w, w']) a b)
  exact (conjugate_coordinate_iff_sub_mem_lattice_1 h wed_100).2
    ((conjugate_coordinate_iff_sub_mem_lattice_1 (h.pow 2) (two (z := T ![z, z']) (w := ![v, w']) wed_100 b)).1 k 0
      trivial)

theorem holomorphic_lift_lattice_action (h : NonvanishingHolomorphicLift e Λ f) {Q : Type} [AddCommGroup Q]
    {L : AddSubgroup Q} (r : Q →+ E)
    (ker : ∀ a, r a ∈ Λ ↔ a ∈ L) (exists_theta_mem_mul_with_smul_identity : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, r a = z)
    (den : ∀ a, ∃ n : ℕ, n ≠ 0 ∧ n • a ∈ L) (Φ : number_field_extension_data_1 K →* AddMonoid.End (Q ⧸ L))
    (co : ∀ (g : number_field_extension_data_1 K) (σ : RingAut ℂ), (∀ x, σ (e x) = e (g.1 x)) → ∀ a a' : Q, Φ g a = a' →
      conjugate_coordinate_condition f σ (r a) (r a')) :
    ∃ (A : ProperIntegralVariety K) (c u : _) (π : Q ⧸ L →+ weierstrass_representation_space A), SurjectiveVarietyParametrization e A c Λ f u ∧
      (∀ a : Q, variety_base_change.map_abelian_variety_points A e rfl (π a) = u (r a)) ∧ Function.Injective π ∧
      (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧ ∀ g y, π (Φ g y) = g • π y := by
  obtain ⟨A, c, u, k⟩ := h.exists_surjective_chart_isomorphism K fun σ s => by
    obtain ⟨g₀, h₀⟩ := exists_automorphism_between_embeddings e (σ.toRingHom.comp e)
    obtain ⟨g, hg⟩ : ∃ g : number_field_extension_data_1 K, ∀ x, σ (e x) = e (g.1 x) :=
      ⟨⟨g₀, fun x hx => e.injective ((h₀ x).trans (s x hx))⟩, fun x => (h₀ x).symm⟩
    refine exists_conjugate_torsion_coordinates h hg (fun z n n0 m => ?_) fun w w' n n0 m m' => ?_
    · obtain ⟨a, rfl⟩ := exists_theta_mem_mul_with_smul_identity z n n0 m
      obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
      exact ⟨_, co g σ hg a a' q.symm⟩
    · have : ∀ a' : Q, ∃ a : Q, Φ g a = a' := fun a' => by
        obtain ⟨a, q⟩ := QuotientAddGroup.mk_surjective (Φ g⁻¹ a')
        refine ⟨a, ?_⟩
        rw [q]
        change (Φ g * Φ g⁻¹) _ = _
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      obtain ⟨a', rfl⟩ := exists_theta_mem_mul_with_smul_identity w n n0 m
      obtain ⟨b', rfl⟩ := exists_theta_mem_mul_with_smul_identity w' n n0 m'
      obtain ⟨a, p⟩ := this a'
      obtain ⟨b, q⟩ := this b'
      refine ⟨_, _, co g σ hg a a' p, co g σ hg b b' q, ?_⟩
      rw [← map_add, ← map_add]
      exact co g σ hg _ _ ((map_add (Φ g) _ _).trans (congrArg₂ (· + ·) p q))
  have u0 : ∀ a, u (r a) = 0 ↔ a ∈ L := fun a => by rw [← ker, ← k.ker, AddMonoidHom.mem_ker]
  choose j hj using fun a : Q => (k.projective_point_algebraic_iff (r a)).2 (by
    obtain ⟨n, n0, m⟩ := den a
    exact h.alg _ n n0 (map_nsmul r n a ▸ (ker _).2 m))
  let j' : Q →+ weierstrass_representation_space A := .mk' j fun a b => base_change_points_apply A e (by
    beta_reduce
    rw [map_add, hj, hj, hj, map_add, map_add])
  have eventually_eq_of_equal_invariants : ∀ a, j' a = 0 ↔ a ∈ L := fun a => by
    rw [← u0, ← hj, ← (base_change_points_apply A e).eq_iff, map_zero]
    rfl
  refine ⟨A, c, u, QuotientAddGroup.lift L j' fun a m => (eventually_eq_of_equal_invariants a).2 m, k, hj,
    (injective_iff_map_eq_zero _).2 fun y q => ?_, fun P t => ?_, fun g y =>
      base_change_points_apply A e ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact (QuotientAddGroup.eq_zero_iff a).2 ((eventually_eq_of_equal_invariants a).1 q)
  · obtain ⟨n, n0, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 t
    obtain ⟨z, q⟩ := k.surj (variety_base_change.map_abelian_variety_points A e rfl P)
    obtain ⟨a, rfl⟩ := exists_theta_mem_mul_with_smul_identity z n n0.ne' (by
      rw [← k.ker, AddMonoidHom.mem_ker, map_nsmul, q, ← map_nsmul, hn, map_zero])
    exact ⟨a, base_change_points_apply A e ((hj a).trans q)⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
    obtain ⟨σ, s⟩ := exists_aut_extending_conjugation e g.1
    rw [← q]
    exact (hj a').trans ((k.galois_point_eq_iff s (hj a) _).2 (co g σ s a a' q.symm)).symm

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

section
open ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.SchemeModel ExplicitBounds_1.ArithmeticLinearAlgebra
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

open Matrix
variable {g : ℕ} {e : rational_alg_closure →+* ℂ} {ε : ℚ → rational_alg_closure} {L : padic_galois_group}
    {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : matrix_parameter_space (Fin g) → rational_alg_closure} {Φ : operator_compatibility.galois_matrix_parameter_space L (Fin g)}

noncomputable def period_subgroup (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  (AddMonoidHom.mk' (fun l => period_vector Ω (period_lattice_vector l)) fun l l' => by
    rw [period_lattice_vector_add, period_vector_add]).range

theorem theta_period_eq_scaled_residue (h : ComplexThetaRealization e Ω c ε θ) (a : matrix_parameter_space (Fin g))
    (b : paired_residue_indices (Fin g) 4) :
    theta_period_value 4 Ω (geometric_differential a) b = c * e (residue_matrix_weight 4 ε θ a b) := by
  rw [← theta_period_geometric_differential, residue_matrix_weight, residue_matrix_weight, map_mul, h.ex, h.exists_rational_intertwiner_of_weight_vanishing, mul_left_comm]

theorem theta_term_eq_smul_residue_vector (h : ComplexThetaRealization e Ω c ε θ)
    (a : matrix_parameter_space (Fin g)) : ∃ t : ℂ, t ≠ 0 ∧
    theta_term 4 Ω (period_vector Ω (geometric_differential a)) = t • fun b =>
      e (residue_matrix_weight 4 ε θ a b) := by
  have k := h.sg.theta_eq_phase_smul 4 (geometric_differential a)
  refine ⟨_, mul_ne_zero (inv_ne_zero (complex_phase_ne_zero _)) fun z : c = 0 =>
    h.sg.theta_period_value_ne_zero (m := 4) (by decide)
    four_ne_zero (geometric_differential a) (funext fun b => by
      rw [theta_period_eq_scaled_residue h, z, zero_mul, Pi.zero_apply]),
    ((eq_inv_smul_iff₀ (complex_phase_ne_zero _)).2 k.symm).trans (Eq.trans (congrArg _ ?_)
      (mul_smul _ _ _).symm)⟩
  exact funext (theta_period_eq_scaled_residue h a)

theorem exists_period_vector_of_torsion (h : is_period_matrix Ω) (z : Fin g →
    ℂ) (n : ℕ) (n0 : n ≠ 0) (m : n • z ∈ period_subgroup Ω) :
    ∃ a, period_vector Ω (geometric_differential a) = z := by
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨l, hl⟩ := m
  obtain ⟨a, rfl⟩ := exists_differential_of_admissible_periods (x := a) ⟨n, l, n0, P.injective (by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← hl, hP]
    rfl)⟩
  exact ⟨a, by rw [hP]⟩

theorem nonvanishing_lift_of_theta_realization (h : ComplexThetaRealization e Ω c ε θ) :
    NonvanishingHolomorphicLift e (period_subgroup Ω) (theta_term 4 Ω) := by
  obtain ⟨P, hP⟩ := h.sg.exists_period_linear_equiv
  obtain ⟨Λ, m, k⟩ := exists_theta_projective_lattice_embedding h.sg
  obtain rfl : Λ = period_subgroup Ω := AddSubgroup.ext fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, m]
    constructor
    · intro t
      rw [← hP]
      refine (AddSubgroup.closure_le ((period_subgroup Ω).comap (P : period_coordinate_space (Fin g) →+ _))).2 ?_ t
      rintro _ ⟨l, rfl⟩
      exact ⟨l, (congrFun hP _).symm⟩
    · rintro ⟨l, t⟩
      exact AddSubgroup.subset_closure ⟨l, P.injective (hP ▸ t)⟩
  refine ⟨k.diff, k.ne, k.inj, k.scalar_eq_zero_of_tangent_relation, k.exists_finite_valuation_cover_2, fun z n n0 m => ?_⟩
  obtain ⟨a, rfl⟩ := exists_period_vector_of_torsion h.sg z n n0 m
  obtain ⟨t, -, ht⟩ := theta_term_eq_smul_residue_vector h a
  exact ⟨t, _, ht⟩

theorem exists_theta_parametrization (h : ComplexThetaRealization e Ω c ε θ)
    (co : operator_compatibility.theta_galois_compatibility ε θ Φ) :
    ∃ (A : ProperIntegralVariety L) (d u : _) (π : matrix_parameter_space (Fin g) ⧸ prime_matrix_lattice
      (Fin g) →+ weierstrass_representation_space A),
      SurjectiveVarietyParametrization e A d (period_subgroup Ω) (theta_term 4 Ω) u ∧
        (∀ a : matrix_parameter_space (Fin g),
        variety_base_change.map_abelian_variety_points A e rfl (π a) = u (period_vector Ω (geometric_differential a))) ∧
      Function.Injective π ∧ (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧
      ∀ τ y, π (Φ τ y) = τ • π y := by
  obtain ⟨P, hP⟩ := h.sg.exists_period_linear_equiv
  refine holomorphic_lift_lattice_action (nonvanishing_lift_of_theta_realization h) (.mk' (fun a =>
    period_vector Ω (geometric_differential a)) fun a b => by
    rw [← period_vector_add]
    refine congrArg (period_vector Ω) ?_
    ext <;> simp [geometric_differential]) (fun a =>
      ?_) (exists_period_vector_of_torsion h.sg) exists_nonzero_smul_mem_matrix_set Φ fun τ σ s
        a a' q => ?_
  · refine (exists_congr fun l => ?_).trans mem_period_kernel_iff.symm
    change period_vector Ω _ = period_vector Ω _ ↔ _
    rw [← hP, P.injective.eq_iff, eq_comm]
  · obtain ⟨x, -, hx⟩ := co τ a a' q
    obtain ⟨t, -, ht⟩ := theta_term_eq_smul_residue_vector h a
    obtain ⟨t', t0, ht'⟩ := theta_term_eq_smul_residue_vector h a'
    refine ⟨σ t * e x / t', funext fun b => ?_⟩
    change σ (theta_term 4 Ω (period_vector Ω (geometric_differential a)) b) = _ *
      theta_term 4 Ω (period_vector Ω (geometric_differential a')) b
    simp only [ht, ht', Pi.smul_apply, smul_eq_mul, map_mul, s, congrFun hx b]
    field_simp

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

section

section
open ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Module
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K M L : padic_galois_group} [NumberField K] [NumberField M] [NumberField L] {A : ProperIntegralVariety K}
    {e : rational_alg_closure →+* ℂ}
  {ε : ℚ → rational_alg_closure} {g l : ℕ} {X : AlgebraicThetaData M e ε (Fin g)}
    {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space (Fin g)}

open CategoryTheory AlgebraicGeometry in
theorem exists_algebraic_theta_uniformization {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : period_coordinate_space (Fin g) →+ complex_realization_1 A e} (t : VarietyPeriodMap A Ω j)
    (hε : ∀ t, e (ε t) = complex_phase t) :
      ∃ (M : padic_galois_group) (_ : NumberField M) (X : AlgebraicThetaData M e ε (Fin g)) (π : _),
      TorsionUniformization A X π ∧ X.Ω = Ω ∧ ∀ a,
        variety_base_change.map_abelian_variety_points A e rfl (π a) = j (geometric_differential a) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := variety_base_change.map_abelian_variety_points A (i := algebraMap K rational_alg_closure) e rfl
  have inj : Function.Injective io := map_abelian_variety_points_injective A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : complex_realization_1 A e} (q : n • y = 0) : ∃ P, io P = y :=
    exists_point_base_change_preimage
      (field_property_of_nsmul_surjective arithmetic_geometry_principle_1) rfl z q
  have tor : ∀ {n} {a : matrix_parameter_space (Fin g)}, n • a ∈ prime_matrix_lattice _ →
    (m * n) • j (geometric_differential a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (smul_differential_mem_lattice_iff.2 ha)
  choose π₀ hπ using fun a : matrix_parameter_space (Fin g) => show ∃ y, io y = j (period_coordinate_hom g a) by
    obtain ⟨n, n0, hn⟩ := exists_nonzero_smul_mem_matrix_set a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A :=
    AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (geometric_differential a) := hπ
  have fx (σ : fixing_subgroup_1 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : fixing_subgroup_1 (e '' K) →* Module.End ℤ (complex_realization_1 A e) :=
    { toFun σ := (complex_realization_endomorphism A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => variety_base_change.ext (by
        change spec_map_2 (RingHom.id ℂ) ≫ P.point_morphism = _
        simp [spec_map_2])
      map_mul' σ τ := LinearMap.ext fun P => variety_base_change.ext (by
        change spec_map_2 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.point_morphism =
          spec_map_2 (σ.1 : ℂ →+* ℂ) ≫ spec_map_2 (τ.1 : ℂ →+* ℂ) ≫ P.point_morphism
        simp [spec_map_2]) }
  have admissible_polynomial_family_estimate (σ : fixing_subgroup_1 (e '' K)) (ν : number_field_extension_data_1 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := variety_base_change.ext (by
    change spec_map_2 (σ.1 : ℂ →+* ℂ) ≫ spec_map_2 e ≫ _ =
      spec_map_2 e ≫ spec_map_2 (ν.1 : rational_alg_closure →+* rational_alg_closure) ≫ _
    rw [← Category.assoc, ← Category.assoc, spec_map_comp_1, spec_map_comp_1]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, dyadic_quadratic_valuation_bound, lc, hΦ⟩ :=
    TorsionPhasePermutation.PeriodActionCompatibility.exists_galois_action_on_quotient (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := exists_finite_point_stabilizer_support P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_induced_field_map e (fx σ)
      rw [admissible_polynomial_family_estimate σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.torsion_phase_of_fixed_embedding (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((dyadic_quadratic_valuation_bound.ex r).trans (hε r).symm)
  have exists_independent_descent (γ : number_field_extension_data_1 M) (σ : number_field_extension_data_1 K) (q : σ.1 = γ.1) (a a' : matrix_parameter_space (Fin g))
    (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := exists_complex_automorphism_extending_1 e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, admissible_polynomial_family_estimate _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := Affine.arithmetic_variety_condition_holds K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, TorsionPhasePermutation.action_trivial_on_two_primary_torsion dyadic_quadratic_valuation_bound c0 lc
    ⟨max m' (max m 2), ?_⟩, dyadic_quadratic_valuation_bound⟩, π, ⟨le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, exists_independent_descent, j, t, hπ⟩, rfl, hπ⟩
  · rintro γ ⟨l, _, ι, l1, exists_square_decomposition_of_quartic⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine exists_independent_descent γ (exists_algebraically_closed_lift le γ) rfl a a (variety_base_change.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ exists_square_decomposition_of_quartic (π a).point_morphism_1 ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg variety_base_change.point_morphism_1 (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact differential_mem_period_lattice_iff.1
      (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, is_compatible_lie_extension, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.surjective (io y)
    obtain ⟨a, rfl⟩ := exists_preimage_of_multiple_mem_lattice is_compatible_lie_extension.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

theorem period_vector_eq_matrix_mul (Ω : Matrix (Fin g) (Fin g) ℂ) (a : Fin g ⊕ Fin g → ℤ) :
    period_vector Ω (period_lattice_vector (a ∘ Sum.inl, a ∘ Sum.inr)) = fromCols Ω 1 *ᵥ fun j =>
      (a j : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, period_vector]
  congr 2 <;> exact funext fun i => Complex.ofReal_intCast _

theorem abelian_exponential_periods {σ : K →+* ℂ} {U} {t : Fin g →
    _} {u : _ →+ variety_base_change A σ} {Ω N : Matrix (Fin g) (Fin g) ℂ}
    {m : ℕ} (d : variety_complexity A = g) (x : AbelianExponentialMap (U := U) t u) (s : is_period_matrix Ω)
      (is_compatible_lie_extension : N.det ≠ 0) (m0 : m ≠ 0)
    (k : ∀ z, u (N *ᵥ z) = 0 → ∃ a : _ ⊕ Fin g → ℤ, z = fromCols Ω 1 *ᵥ fun j => (a j : ℂ))
    (k' : ∀ a : _ ⊕ Fin g → ℤ, m • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (a j : ℂ)) = 0) :
    ∃ (e ε : _) (M : padic_galois_group) (_ : NumberField M) (X : AlgebraicThetaData M e ε (Fin g)) (π : _),
      TorsionUniformization A X π ∧ X.Ω = Ω ∧
      e.comp (algebraMap K rational_alg_closure) = σ ∧ ∀ a ∈ prime_matrix_lattice _, π (m • a) = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e : rational_alg_closure →+* ℂ, e.comp (algebraMap K rational_alg_closure) = σ := by
    have : Algebra.IsAlgebraic ℚ rational_alg_closure := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K rational_alg_closure := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let _ := σ.toAlgebra
    exact ⟨(IsAlgClosed.lift : rational_alg_closure →ₐ[K] ℂ).toRingHom,
      RingHom.ext (IsAlgClosed.lift : rational_alg_closure →ₐ[K] ℂ).commutes⟩
  choose ε hε using fun t : ℚ => mem_range_of_is_algebraic e (x := complex_phase t)
    (let _ := e.toAlgebra; (complex_phase_is_algebraic t).tower_top rational_alg_closure)
  obtain ⟨P, hP⟩ := s.exists_period_linear_equiv
  let j : period_coordinate_space (Fin g) →+ complex_realization_1 A e :=
    (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj : ∀ a, j a = u (N *ᵥ period_vector Ω a) := fun a => by rw [← hP]; rfl
  have k₂ : ∀ l ∈ period_lattice_1 g, j (m • l) = 0 := fun l hl => by
    obtain ⟨a, rfl⟩ := mem_period_lattice_iff_exists_vector.1 hl
    rw [map_nsmul, hj, ← k' (Sum.elim a.1 a.2), ← period_vector_eq_matrix_mul]
    rfl
  obtain ⟨M, i, X, π, b, c, h⟩ := exists_algebraic_theta_uniformization (j := j) ⟨d, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := k _ ((hj a).symm.trans z)
    rw [← period_vector_eq_matrix_mul, ← hP] at q
    exact P.injective q ▸ AddSubgroup.subset_closure ⟨_, rfl⟩, m, m0, k₂⟩, U, t, u, N, x, is_compatible_lie_extension, hj⟩ hε
  refine ⟨e, ε, M, i, X, π, b, c, rfl, fun a z => map_abelian_variety_points_injective A e rfl ?_⟩
  rw [map_zero, map_nsmul, map_nsmul, h, ← map_nsmul, k₂ _ (differential_mem_period_lattice_iff.2 z)]

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

section
open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Module
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K M : padic_galois_group} {A B C : ProperIntegralVariety K} {e : rational_alg_closure →+* ℂ} {ε : ℚ →
    rational_alg_closure} {g : ℕ} {X : AlgebraicThetaData M e ε (Fin g)}
  {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A}

theorem exists_level_fixing_finset [NumberField K] (Y : Finset rational_alg_closure) :
    ∃ m, ∀ g : number_field_extension_data_1 K, galois_level_condition m g.1 → ∀ z ∈ Y, g.1 z = z := by
  have f := finite_exceptional_stabilizers (N := (fixing_subgroup_1 (Y : Set rational_alg_closure)).comap
    (number_field_extension_data_1 K).subtype) ⟨Y, fun _ a => a⟩
  let E₀ := fun w : Place_1 K => (nonempty_padic_closure_embedding w).some
  refine ⟨f.toFinset.sup fun w => (E₀ w).p, fun g ⟨p, hp, e, lt, i⟩ => by_contra fun c => ?_⟩
  let E : PadicClosureEmbedding (Place_1.height_one_prime (e.comp (algebraMap K rational_alg_closure))) :=
    ⟨p, e, fun _ => Iff.rfl⟩
  have a := Finset.le_sup (f := fun w => (E₀ w).p) (f.mem_toFinset.2 ⟨g, ⟨E, i⟩, c⟩)
  have b := ((E₀ _).prime_condition_iff_dvd _).1 ((E.prime_condition_iff_dvd p).2 dvd_rfl)
  rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq (E₀ _).prime.out hp.out] at b
  exact (b ▸ a).not_gt lt

theorem TorsionUniformization.torsion_phase_scale_comparison (h : TorsionUniformization A X π) (σ : number_field_extension_data_1 K) (a) :
    ∃ a', σ • π a = π a' := by
  obtain ⟨n, n0, k⟩ := torsion_uniformization_is_torsion h a
  obtain ⟨a', e⟩ := h.exists_theta_mem_mul_with_smul_identity (σ • π a) (isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨n, Nat.pos_of_ne_zero n0, by rw [← smul_comm, k, smul_zero]⟩)
  exact ⟨a', e.symm⟩

theorem TorsionUniformization.exists_preimage_two_power_torsion (h : TorsionUniformization A X π) {j : ℕ}
    {P : weierstrass_representation_space A} (p : 2 ^ j • P = 0) : ∃ a, π a = P :=
  h.exists_theta_mem_mul_with_smul_identity P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, p⟩)

theorem TorsionUniformization.exists_level_fixing_two_primary_torsion [NumberField K] [NumberField M]
    (h : TorsionUniformization A X π) : ∃ m, ∀ σ : number_field_extension_data_1 K, galois_level_condition m σ.1 →
    ∀ (j : ℕ) (P : weierstrass_representation_space A), 2 ^ j • P = 0 → σ • P = P := by
  obtain ⟨S, hS⟩ := exists_finset_stabilizer_le M
  obtain ⟨m₁, h₁⟩ := exists_level_fixing_finset (K := K) S
  obtain ⟨m₂, h₂⟩ := X.measure_estimate_of_continuous_graph.derivation_of_leibniz_1
  obtain ⟨n, n0, hn⟩ := h.ker.2
  obtain ⟨k, c, hc, d⟩ := exists_coprime_mul_pow_divisible (r := 2) n n0
  refine ⟨max m₁ m₂, fun σ i j P p => ?_⟩
  obtain ⟨a, rfl⟩ := h.exists_preimage_two_power_torsion p
  let D : weierstrass_representation_space A →+ weierstrass_representation_space A := DistribSMul.toAddMonoidHom _ σ - AddMonoidHom.id _
  have hD : ∀ P, D P = σ • P - P := fun _ => rfl
  rw [← sub_eq_zero, ← hD]
  refine map_two_power_torsion_eq_zero π D hc d (exists_smul_eq_1 (by
    positivity)) (fun j a p => ?_) j a p
  obtain ⟨a', e⟩ := h.torsion_phase_scale_comparison σ a
  obtain ⟨γ, hγ⟩ : ∃ γ : number_field_extension_data_1 M, σ.1 = γ.1 :=
    ⟨⟨σ.1, hS _ (h₁ σ (torsion_conjecture.prime_ring_property_of_le i (le_max_left ..)))⟩, rfl⟩
  have u := h.exists_independent_descent γ σ hγ a a' e
  rw [h₂ γ (hγ ▸ torsion_conjecture.prime_ring_property_of_le i (le_max_right ..)) j _ (by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact h.ker.1 ((map_nsmul π _ _).trans p))] at u
  rw [hD, e, ← map_sub, ← map_nsmul]
  exact hn _ (QuotientAddGroup.eq_iff_sub_mem.1 u.symm)

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

section
open ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K F M M' : padic_galois_group} {A : ProperIntegralVariety K} {B : ProperIntegralVariety F} {e : rational_alg_closure →+* ℂ} {ε : ℚ →
    rational_alg_closure} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : period_coordinate_space (Fin g) →+ complex_realization_1 A e}
  {j' : period_coordinate_space (Fin g') →+ complex_realization_1 B e} {X : AlgebraicThetaData M e ε (Fin g)}
    {Y : AlgebraicThetaData M' e ε (Fin g')}
  {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A} {π' : matrix_parameter_space (Fin g') →+ weierstrass_representation_space B}

theorem exists_torsion_uniformization [NumberField K] (A : ProperIntegralVariety K) (hε : ∀ t,
    e (ε t) = complex_phase t) (h : variety_complexity A = g) :
    ∃ (M : padic_galois_group) (_ : NumberField M) (X : AlgebraicThetaData M e ε (Fin g)) (π : _),
      TorsionUniformization A X π := by
  obtain ⟨Ω, j, t⟩ := exists_variety_period_map A e h
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := variety_base_change.map_abelian_variety_points A (i := algebraMap K rational_alg_closure) e rfl
  have inj : Function.Injective io := map_abelian_variety_points_injective A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : complex_realization_1 A e} (q : n • y = 0) : ∃ P, io P = y :=
    exists_point_base_change_preimage
      (field_property_of_nsmul_surjective arithmetic_geometry_principle_1) rfl z q
  have tor : ∀ {n} {a : matrix_parameter_space (Fin g)}, n • a ∈ prime_matrix_lattice _ →
    (m * n) • j (geometric_differential a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (smul_differential_mem_lattice_iff.2 ha)
  choose π₀ hπ using fun a : matrix_parameter_space (Fin g) => show ∃ y, io y = j (period_coordinate_hom g a) by
    obtain ⟨n, n0, hn⟩ := exists_nonzero_smul_mem_matrix_set a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A :=
    AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (geometric_differential a) := hπ
  have fx (σ : fixing_subgroup_1 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : fixing_subgroup_1 (e '' K) →* Module.End ℤ (complex_realization_1 A e) :=
    { toFun σ := (complex_realization_endomorphism A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => variety_base_change.ext (by
        change spec_map_2 (RingHom.id ℂ) ≫ P.point_morphism = _
        simp [spec_map_2])
      map_mul' σ τ := LinearMap.ext fun P => variety_base_change.ext (by
        change spec_map_2 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.point_morphism =
          spec_map_2 (σ.1 : ℂ →+* ℂ) ≫ spec_map_2 (τ.1 : ℂ →+* ℂ) ≫ P.point_morphism
        simp [spec_map_2]) }
  have admissible_polynomial_family_estimate (σ : fixing_subgroup_1 (e '' K)) (ν : number_field_extension_data_1 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := variety_base_change.ext (by
    change spec_map_2 (σ.1 : ℂ →+* ℂ) ≫ spec_map_2 e ≫ _ =
      spec_map_2 e ≫ spec_map_2 (ν.1 : rational_alg_closure →+* rational_alg_closure) ≫ _
    rw [← Category.assoc, ← Category.assoc, spec_map_comp_1, spec_map_comp_1]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, dyadic_quadratic_valuation_bound, lc, hΦ⟩ :=
    TorsionPhasePermutation.PeriodActionCompatibility.exists_galois_action_on_quotient (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := exists_finite_point_stabilizer_support P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_induced_field_map e (fx σ)
      rw [admissible_polynomial_family_estimate σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.torsion_phase_of_fixed_embedding (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((dyadic_quadratic_valuation_bound.ex r).trans (hε r).symm)
  have exists_independent_descent (γ : number_field_extension_data_1 M) (σ : number_field_extension_data_1 K) (q : σ.1 = γ.1) (a a' : matrix_parameter_space (Fin g))
    (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := exists_complex_automorphism_extending_1 e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, admissible_polynomial_family_estimate _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := Affine.arithmetic_variety_condition_holds K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, TorsionPhasePermutation.action_trivial_on_two_primary_torsion dyadic_quadratic_valuation_bound c0 lc
    ⟨max m' (max m 2), ?_⟩, dyadic_quadratic_valuation_bound⟩, π, le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, exists_independent_descent, j, t, hπ⟩
  · rintro γ ⟨l, _, ι, l1, exists_square_decomposition_of_quartic⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine exists_independent_descent γ (exists_algebraically_closed_lift le γ) rfl a a (variety_base_change.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ exists_square_decomposition_of_quartic (π a).point_morphism_1 ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg variety_base_change.point_morphism_1 (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact differential_mem_period_lattice_iff.1
      (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, is_compatible_lie_extension, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.surjective (io y)
    obtain ⟨a, rfl⟩ := exists_preimage_of_multiple_mem_lattice is_compatible_lie_extension.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

end
