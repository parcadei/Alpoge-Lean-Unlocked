import P.EvalWeightedHomogeneousScale_M55301
import P.ExistsAuxiliaryOfOrbitApproximation_M19408
import P.IntegralThetaFamily_M57593
import P.IntegralPeriodPairing_M14781

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1.SeparatingFormFamily

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : SeparatingFormFamily g k C Γ)

private theorem odd_power_product_relation {F : period_coordinate_space (Fin g) → ℂ} (h : X.LatticeThetaFunction F) :
    period_function_condition_1 X.Ω (X.map.comp (period_coordinate_hom g)).ker (16 ^ 2) fun a => F (16 • a) := by
  obtain ⟨⟨f, hf, e⟩, eve_101⟩ := h
  refine ⟨⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · simp only [e, ← Nat.cast_smul_eq_nsmul ℝ, Prod.smul_fst, complexify_smul, period_map_real_smul,
      smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [← congrFun (eve_101 _ hl) (16 • a), stable_of_integral_pairing, stable_of_integral_pairing, smul_add,
    real_pairing_nsmul_left, real_pairing_nsmul_right]
  congr 2
  push_cast
  rw [← mul_assoc, ← mul_assoc]
  norm_num
  rfl

structure RelativeSlopeMeasure (Y : ComplexTorusAction g k Γ) : Prop where
  period : Y.Ω = X.Ω
  mem_iff : ∀ a, a ∈ Y.lattice ↔ X.map (geometric_differential a) = 0
  action_eq_iff_map_action_eq : ∀ σ (a a' : matrix_parameter_space (Fin g)), Y.action σ a = a' ↔
    X.action σ (X.map (geometric_differential a)) = X.map (geometric_differential a')

theorem exists_preimage_of_nsmul_kernel {n : ℕ} (n₀ : n ≠ 0) {x} (h : X.map (n • x) = 0) : ∃ a, geometric_differential a = x :=
  exists_preimage_of_multiple_mem_lattice n₀ (mem_period_lattice_iff_exists_vector.2 (X.integral _ h))

theorem exists_relative_slope_measure : ∃ Y, X.RelativeSlopeMeasure Y := by
  let π := X.map.comp (period_coordinate_hom g)
  have up (l) (hl : l ∈ prime_matrix_lattice (Fin g)) : π (k • l) = 0 := by
    obtain ⟨m, hm⟩ := mem_period_kernel_iff.1 hl
    rw [map_nsmul, ← X.exponent m, map_nsmul, ← hm]
    rfl
  have order (a b) :
    ∃ n : ℕ, n ≠ 0 ∧ X.map (n • geometric_differential a) = 0 ∧ X.map (n • geometric_differential b) = 0 := by
    obtain ⟨m, m₀, hm⟩ := exists_nonzero_smul_mem_matrix_set a
    obtain ⟨n, n₀, hn⟩ := exists_nonzero_smul_mem_matrix_set b
    have e {c} {m : ℕ} (h : m • c ∈ prime_matrix_lattice (Fin g)) :
      X.map ((k * m) • geometric_differential c) = 0 := by
      rw [← up _ h, ← mul_smul, map_nsmul, map_nsmul]
      rfl
    exact ⟨k * m * n, by simp [X.ne_zero, m₀, n₀], map_nsmul_zero_of_dvd (e hm) (dvd_mul_right _ _),
      map_nsmul_zero_of_dvd (e hn) ⟨m, by ring⟩⟩
  have rat {n : ℕ} (n₀ : n ≠ 0) {y} (h : n • y = 0) : ∃ a, y = π a := by
    obtain ⟨x, rfl⟩ := X.surjective y
    obtain ⟨a, rfl⟩ := X.exists_preimage_of_nsmul_kernel n₀ ((map_nsmul _ _ _).trans h)
    exact ⟨a, rfl⟩
  have image (σ a) : ∃ a', X.action σ (π a) = π a' := (order a a).elim fun n h =>
    rat h.1 (by rw [← map_nsmul, ← map_zero (X.action σ), ← h.2.1, map_nsmul X.map]; rfl)
  obtain ⟨Φ, hΦ⟩ :=
    dedekind_domain_field_condition_2.exists_equivariant_lattice_map_1 ((Module.toAddMonoidEnd _ C).toMonoidHom.comp X.action)
    (fun _ : Unit => π) π.ker
    (fun a h => h ()) (fun σ a => (image σ a).imp fun _ h _ => h)
    fun σ a h => ⟨0, zero_mem _, fun _ => by rw [show π a = 0 from h, map_zero, map_zero]⟩
  have action (σ) (a a' : matrix_parameter_space (Fin g)) : Φ σ a = a' ↔ X.action σ (π a) = π a' := by
    refine ⟨fun h => ?_, fun h => hΦ σ _ _ fun _ => h⟩
    obtain ⟨b, hb⟩ := image σ a
    have := QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ _ _ fun _ => hb).symm.trans h)
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at this
    exact hb.trans this
  have mat_109 {σ n a a'} (h : TranslatedFrame (Φ σ) n a a') :
      X.action σ (X.map ((n : ℝ)⁻¹ • geometric_differential a)) = X.map ((n : ℝ)⁻¹ • geometric_differential a') := by
    simpa [π, period_coordinate_hom, reindex_smul_1] using (action _ _ _).1 h
  refine ⟨⟨X.Ω, π.ker, Φ, X.exi_130, X.ne_zero, fun a h =>
    mem_period_kernel_iff.2 (X.integral _ h), up, fun σ a b => ?_,
    fun σ => ?_⟩, rfl, fun _ => Iff.rfl, action⟩
  · obtain ⟨N, N₀, ha, hb⟩ := order a b
    have n₀ : 8 * N ≠ 0 := by omega
    refine ⟨8 * N, n₀, fun a' b' h h' => ?_⟩
    obtain ⟨F, -, -, law⟩ := X.conjugate σ
    obtain ⟨U, d, hU⟩ := law (N * (8 * N)) (by positivity)
    replace h := mat_109 h
    replace h' := mat_109 h'
    rw [← nsmul_inv_cast_smul n₀ (geometric_differential a), ← mul_smul] at ha
    rw [← nsmul_inv_cast_smul n₀ (geometric_differential b), ← mul_smul] at hb
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← geometric_pairing_eq,
      ← geometric_pairing_eq, ← nsmul_inv_cast_smul n₀ (geometric_differential a),
      ← nsmul_inv_cast_smul n₀ (geometric_differential b), ← nsmul_inv_cast_smul n₀ (geometric_differential a'),
        ← nsmul_inv_cast_smul n₀ (geometric_differential b')]
    generalize (_ : ℝ) • geometric_differential a = x, (_ : ℝ) • geometric_differential b = y,
      (_ : ℝ) • geometric_differential a' = x', (_ : ℝ) • geometric_differential b' = y' at ha hb h h'
    have mul {z} (hz : X.map ((N * (8 * N)) • z) = 0) :
      X.map ((N * (8 * N)) • (2 * N) • z) = 0 := by
      rw [smul_comm, map_nsmul, hz, smul_zero]
    have e := (hU _ (mul ha)).2.2 _ (mul hb)
    obtain ⟨u, hu⟩ := SeparatingFormFamily.real_pairing_integral_of_mem_ker (show X.map (U x - x') = 0 by
      rw [map_sub, ← (hU x ha).1, h, sub_self])
      ((action_preserves_torsion_iff (hU y hb).1 _).2 hb)
    obtain ⟨v, wed_100⟩ := SeparatingFormFamily.real_pairing_integral_of_mem_ker ((action_preserves_torsion_iff h _).2 ha)
      (show X.map (U y - y') = 0 by rw [map_sub, ← (hU y hb).1, h', sub_self])
    rw [map_nsmul, map_nsmul, ← add_sub_cancel x' (U x), smul_add, real_pairing_add_left] at e
    nth_rewrite 1 [← add_sub_cancel y' (U y)] at e
    simp only [smul_add, real_pairing_add_right_1, real_pairing_nsmul_left,
      real_pairing_nsmul_right] at e hu wed_100 ⊢
    refine ((congrArg (fun t => σ.1 (complex_phase t)) (by
      push_cast; ring)).trans e).trans (complex_phase_eq_of_even_shift_1 (4 * (u + v)) ?_)
    rw [Int.cast_mul, Int.cast_add, ← Complex.ofReal_intCast u, ← Complex.ofReal_intCast v, ← hu,
      ← wed_100]
    push_cast
    ring
  · have : NeZero (16 * k) := ⟨mul_ne_zero (by norm_num) X.ne_zero⟩
    obtain ⟨F, hF, c⟩ := X.matrix_pair_compatibility_of_transform σ 0
    refine ⟨16, by
      norm_num, _, fun z => ?_, _, X.odd_power_product_relation (base_estimate_is_theta_function 0), X.odd_power_product_relation hF, fun a =>
        ?_⟩
    · obtain ⟨b, hb⟩ :=
        Function.ne_iff.1 (X.exi_130.theta_period_value_ne_zero (m := 2) (by decide) (by decide) 0)
      have e : residue_period_coordinates (0 : paired_residue_indices (Fin g) (16 * k)) = 0 := by
        ext <;> simp [residue_period_coordinates]
      have := congrFun z (((16 : ℕ) : ℝ)⁻¹ • residue_period_coordinates b)
      rw [nsmul_inv_cast_smul (by norm_num), base_estimate_of_norm_transform, e, ite_eq_left (show derivation_coordinate_condition _ _ from fun l _ =>
        ⟨0, by
        simp [real_pairing]⟩),
        pairing_action_one_zero] at this
      exact hb (by simp [theta_period_value, stable_of_integral_pairing, this])
    obtain ⟨N, N₀, ha, -⟩ := order a a
    refine ⟨N, N₀, fun a' h => ?_⟩
    simpa only [mul_smul, nsmul_inv_cast_smul N₀] using c N _ _ N₀ (by
      rwa [sq, mul_smul, nsmul_inv_cast_smul N₀]) (mat_109 h)

noncomputable def eval_weighted_homogeneous_scale {t : ℕ} (t₀ : t ≠ 0) : SeparatingFormFamily g (t * k) C Γ where
  Ω := X.Ω
  map := X.map.comp (DistribSMul.toAddMonoidHom _ (t : ℝ)⁻¹)
  action := X.action
  exi_130 := X.exi_130
  ne_zero := mul_ne_zero t₀ X.ne_zero
  surjective := X.surjective.comp fun a => ⟨t • a, (smul_comm _ _ _).trans (nsmul_inv_cast_smul t₀ a)⟩
  integral a h :=
    X.integral a (by
      rw [← nsmul_inv_cast_smul t₀ a, map_nsmul]; exact (congrArg _ h).trans (smul_zero _))
  exponent l := (congrArg X.map (by
    rw [mul_smul]
    exact (smul_comm _ _ _).trans (nsmul_inv_cast_smul t₀ _))).trans (X.exponent l)
  conjugate σ := by
    have up {a} (h : X.map ((t : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
      rw [← nsmul_inv_cast_smul t₀ a, map_nsmul, h, smul_zero]
    obtain ⟨F, h₁, h₂, h₃⟩ := X.conjugate σ
    exact ⟨F, h₁, fun l h => h₂ l (up h), fun n n₀ => (h₃ n n₀).imp fun U =>
      Exists.imp fun d h a ha =>
      ⟨(h _ ((congrArg _ (smul_comm _ _ _)).trans ha)).1.trans (congrArg _ (map_smul U _ a)),
        (h a (up ha)).2.1,
        fun b hb => (h a (up ha)).2.2 b (up hb)⟩⟩

variable {X} {Y : ComplexTorusAction g k Γ} {t : ℕ} (t₀ : t ≠ 0) (h : X.RelativeSlopeMeasure Y)
include h

theorem RelativeSlopeMeasure.lattice_theta_function_scale_iff {F : period_coordinate_space (Fin g) → ℂ} :
    period_function_condition_1 Y.Ω Y.lattice ((16 * t) ^ 2)
    (fun a => F (((16 * t : ℕ) : ℝ) • a)) ↔ (X.eval_weighted_homogeneous_scale t₀).LatticeThetaFunction F := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  have key (l a) : stable_of_integral_pairing ((16 * t) ^ 2 : ℕ) l (fun a => F (((16 * t : ℕ) : ℝ) • a)) a =
      stable_of_integral_pairing 1 (16 • t • l) F (((16 * t : ℕ) : ℝ) • a) := by
    rw [stable_of_integral_pairing, stable_of_integral_pairing, smul_add, ← mul_smul, ← Nat.cast_smul_eq_nsmul ℝ,
      real_pairing_smul_left_1, real_pairing_smul_right_2]
    congr 2
    push_cast
    ring
  rw [period_function_condition_1, h.period]
  refine and_congr ⟨fun k => ?_, fun k => by simpa using differentiable_germ_smul (Ω := X.Ω) k ((16 * t : ℕ) : ℝ)⟩
    ⟨fun k l hl => funext fun a => ?_, fun k l hl => funext fun a => (key _ _).trans (congrFun (k _
      ((congrArg X.map ((smul_comm _ _ _).trans (nsmul_inv_cast_smul t₀ _))).trans ((h.mem_iff l).1 hl)))
        _)⟩
  · have := differentiable_germ_smul k ((16 * t : ℕ) : ℝ)⁻¹
    rwa [Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ s₀, one_pow, funext fun a =>
      congrArg F (smul_inv_smul₀ s₀ a)] at this
  obtain ⟨b, hb⟩ := X.exists_preimage_of_nsmul_kernel one_ne_zero ((congrArg _ (one_smul _ _)).trans hl)
  replace hb : geometric_differential b = (t : ℝ)⁻¹ • l := hb
  rw [← smul_inv_smul₀ s₀ a, ← nsmul_inv_cast_smul t₀ l, ← hb, ← key, k b ((h.mem_iff b).2 (hb ▸ hl))]

theorem RelativeSlopeMeasure.invariant_spanning_family_criterion {ι : Type} {ψ : ι → period_coordinate_space (Fin g) → ℂ}
    (form : ∀ i, period_function_condition_1 Y.Ω Y.lattice ((16 * t) ^ 2) (ψ i))
    (integral_solution_of_inverse_matrices : ∀ F, period_function_condition_1 Y.Ω Y.lattice ((16 * t) ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ))
    (fixed : ∀ σ i, galois_period_compatibility σ.1 (Y.action σ) (ψ i) (ψ i)) :
    (X.eval_weighted_homogeneous_scale t₀).TranslationInvariantForms fun i a => ψ i (((16 * t : ℕ) : ℝ)⁻¹ • a) := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨fun i => (h.lattice_theta_function_scale_iff t₀).1 (by simpa only [inv_smul_smul₀ s₀] using form i),
    fun σ i n a a' n₀ ha e => ?_, fun b => ?_⟩
  · have ha' := (action_preserves_torsion_iff e _).2 ha
    obtain ⟨x, hx⟩ := X.exists_preimage_of_nsmul_kernel (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha)
    obtain ⟨x', hx'⟩ := X.exists_preimage_of_nsmul_kernel (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha')
    have value {a : period_coordinate_space (Fin g)} {x} (hx : geometric_differential x = (t : ℝ)⁻¹ • a) :
        ((16 * t : ℕ) : ℝ)⁻¹ • (16 * n) • a = geometric_differential (n • x) := by
      rw [reindex_nsmul_1, hx, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
    have mem : n • n • x ∈ Y.lattice := by
      rw [h.mem_iff, ← mul_smul, ← sq, reindex_nsmul_1, hx, Nat.cast_smul_eq_nsmul, smul_comm]
      exact ha
    have move : TranslatedFrame (Y.action σ) n (n • x) (n • x') := by
      rw [TranslatedFrame, smul_comm, smul_comm _ n, nsmul_inv_smul n₀, nsmul_inv_smul n₀, h.action_eq_iff_map_action_eq, hx,
        hx']
      exact e
    obtain ⟨y, hy⟩ := Y.exists_finite_congruence_representatives_1 σ (mul_ne_zero two_ne_zero n₀) (n • x)
    obtain ⟨l, hl, rfl⟩ := move.difference_mem_of_theta_approx (hy.mono (by omega) (dvd_mul_left n 2)) n₀
    obtain ⟨z, hz⟩ := Y.exists_integer_substitution hl (move.nsmul_mem_of_mem_kernel n₀ mem)
    beta_reduce
    rw [value hx, value hx', ComplexTorusAction.action_apply_reindexed (form i) (fixed σ i) n₀ mem hy,
      ← congrFun ((form i).2 _ (nsmul_mem hl n)) (geometric_differential (n • x')), stable_of_integral_pairing, reindex_add,
        pairing_geometric_differential, auxiliary_substitution_nsmul_left, ← substitution_smul_right, hz,
      complex_phase_eq_of_even_shift_1 (t := 0) (128 * t ^ 2 * z) (by push_cast; ring), complex_phase_zero, one_mul]
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun a => ((16 * t : ℕ) : ℝ)⁻¹ • a)
    (integral_solution_of_inverse_matrices _ ((h.lattice_theta_function_scale_iff t₀).2 (base_estimate_is_theta_function b)))
  rw [Submodule.map_span, ← Set.range_comp] at this
  exact (funext fun a => congrArg _ (smul_inv_smul₀ s₀ a) : _ = (X.eval_weighted_homogeneous_scale t₀).base_estimate_of_norm_transform b) ▸ this

end NumberFieldEmbeddings_1.SeparatingFormFamily

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open CategoryTheory AlgebraicGeometry Matrix

variable {K : faltings_data} [NumberField K] {A : AbelianVariety_2 K} {e : base_field →+* ℂ} {g k : ℕ}
    {ι : Type} {F : Com_100 A e g}
  {X : SeparatingFormFamily g k (integral_realization_type A (e.comp (algebraMap K base_field))) (fixing_subgroup (e '' K))}

theorem Com_100.Isc_100.torsion_action_fixed (cover : F.Isc_100 X) {σ : fixing_subgroup (e '' K)}
    {s : faltings_field_data K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : faltings_model_data A, n • P = 0 →
      s • P = P) {y}
    (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨P, rfl⟩ : ∃ P, integral_realization_type.map_abelian_variety_points A e rfl P = y :=
    exists_point_base_change_preimage (A := dedekind_domain_field_condition_2.proper_model A)
      (field_property_of_nsmul_surjective arithmetic_geometry_principle_1) rfl n₀ hy
  refine integral_realization_type.ext ?_
  conv_rhs => rw [← h P (map_abelian_variety_points_injective (dedekind_domain_field_condition_2.proper_model A) e rfl
    ((map_nsmul (integral_realization_type.map_abelian_variety_points A e rfl) n P).trans
      (hy.trans (map_zero (integral_realization_type.map_abelian_variety_points A e rfl)).symm)))]
  rw [cover.2]
  change spec_map (σ.1 : ℂ →+* ℂ) ≫ spec_map e ≫ P.point_morphism = spec_map e ≫ spec_map
    (s.1 : base_field →+* base_field) ≫ P.point_morphism
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (spec_map · ≫ P.point_morphism) (RingHom.ext hs)

theorem Com_100.Isc_100.exists_surjective_chart_isomorphism [Fintype ι] (cover : F.Isc_100 X) {ψ : ι →
    period_coordinate_space (Fin g) → ℂ}
    (s : X.TranslationInvariantForms ψ) :
      ∃ (B : AbelianVariety_2 K) (c : AffineRatioCover B.X ι) (u : period_coordinate_space (Fin g) →+ integral_realization_type B
      (e.comp (algebraMap K base_field))),
      Isomorphic_1 A B ∧ Function.Surjective u ∧ ∀ a,
        c.represents_in_ratio_cover (u a).point_morphism (ψ · (16 • a)) := by
  obtain ⟨f, Λ, h⟩ := s.exists_integral_projective_family
  have is_algebraic_of_is_integral_adjoin (i) (n : ℕ) (x) (n₀ : n ≠ 0) (hx : X.map (n • x) = 0) : IsAlgebraic ℚ (ψ i x) := by
    obtain ⟨m, y, hy⟩ :=
      exists_frobenius_pow_mem_of_fixed 1 e.fieldRange (x := ψ i x) fun σ hσ => ((s.form_transform_self
      ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ _ ⟨z, rfl⟩⟩ i).map_eq_of_torsion n₀ (fun y =>
        cover.torsion_action_fixed (s := 1)
        (fun z => hσ _ ⟨z, rfl⟩) (by positivity) fun P _ => one_smul _ P) hx).symm
    rw [one_pow, pow_one] at hy
    exact hy ▸ ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).algHom e.toRatAlgHom
  have tor := h.tor (e := e) is_algebraic_of_is_integral_adjoin
  obtain ⟨B, c, u, hu⟩ := tor.exists_surjective_chart_isomorphism K fun σ hσ =>
    h.exists_galois_intertwiner s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : faltings_bound ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.variety_complexity_eq_finrank tor).trans (by simp)
  obtain ⟨F'⟩ := ((residue_matrix_bound_1 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.exists_linear_equiv_of_abelian_exp tor (w := F'.exp) ⟨F'.exp_parameter_spec.1, F'.exp_parameter_spec.2, F'.exp_parameter_spec.3, F'.exp_parameter_spec.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.exi_130.exists_period_linear_equiv
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u
    (period_vector X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.vanishing_of_homogeneous_saturation, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    u.comp P.toLinearEquiv.toAddMonoidHom,
      number_field_matrix_spec.uniformization_kernel_comparison F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_)
      fun γ Q Q' z w fin hQ hQ' hw => ?_, hu.surj.comp P.surjective, fun a => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := exists_complex_automorphism_extending_2 e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.galois_point_eq_iff (g := γ) hσ (hQ'.trans ha') _).2 (h.equivariant_period_action s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (integral_realization_type.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change spec_map (σ : ℂ →+* ℂ) ≫ spec_map e ≫ Q.point_morphism = spec_map e ≫ spec_map
      (γ.1 : base_field →+* base_field) ≫ Q.point_morphism
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (spec_map · ≫ Q.point_morphism) (RingHom.ext hσ)
  obtain ⟨d, d₀, hd⟩ := h.value a
  rw [← hP, ← inv_smul_eq_iff₀ d₀] at hd
  exact (hu.co (P a)).represents_iff_exists_unit_smul.2 ⟨Units.mk0 _ (inv_ne_zero d₀), hd.symm⟩

theorem number_field_prime_property_1 : arithmetic_geometry_condition_8 := fun K _ A e => by
  obtain ⟨F, k, X, cover⟩ := chart_pullback_compatible A e
  obtain ⟨Y, law⟩ := X.exists_relative_slope_measure
  have fix {σ : fixing_subgroup (e '' K)} {s : faltings_field_data K} (hs : ∀ z,
    σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0)
      (h : ∀ P : faltings_model_data A, n • P = 0 → s • P = P) (y) (hy : n • y = 0) :
        Y.action σ y = y := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (law.action_eq_iff_map_action_eq σ a a).2 (cover.torsion_action_fixed hs n₀ h ?_)
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← reindex_nsmul_1, ← law.mem_iff]
    exact (QuotientAddGroup.eq_zero_iff _).1 hy
  refine ⟨k, Y, fun n n₀ =>
    (exists_finite_fixing_set (finite_nsmul_kernel arithmetic_geometry_principle_1
      (dedekind_domain_field_condition_2.proper_model A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E r hr ne good σ s hs frob j => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := exists_induced_field_map e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact fix (s := s) hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · let γ : faltings_field_data K :=
      ⟨s, fun z hz => e.injective ((hs z).symm.trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
    exact fix (s := γ) hs (pow_ne_zero j hr.ne_zero) fun P => good γ ⟨E, frob⟩ _ P fun d => ne
      ((Nat.prime_dvd_prime_iff_eq E.prime.out hr).1 (E.prime.out.dvd_of_dvd_pow
        (Int.natCast_dvd_natCast.1
        ((PadicClosureEmbedding.prime_condition_iff_dvd ⟨E.p, E.e, E.above⟩ _).1 d)))).symm
  rintro _ m ψ s₀ ⟨t, rfl⟩ form integral_solution_of_inverse_matrices fixed
  have t₀ := right_ne_zero_of_mul s₀
  have t₁ : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 t₀
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨B, c, u, iso, exists_theta_mem_mul_with_smul_identity, co⟩ :=
    Com_100.Isc_100.exists_surjective_chart_isomorphism (F := F) (X := X.eval_weighted_homogeneous_scale t₀)
    ⟨⟨(t : ℂ)⁻¹ • N, by simp [N₀, t₀], fun a => (hN ((t : ℝ)⁻¹ • a)).trans (by
      rw [period_map_real_smul, mulVec_smul, smul_mulVec, Complex.ofReal_inv, Complex.ofReal_natCast]
      rfl)⟩, act⟩ (law.invariant_spanning_family_criterion t₀ form integral_solution_of_inverse_matrices fixed)
  refine ⟨B, c, u.comp (nsmulAddMonoidHom t), iso, exists_theta_mem_mul_with_smul_identity.comp fun a => ⟨_, nsmul_inv_cast_smul t₀ a⟩,
    fun a => ?_⟩
  change c.represents_in_ratio_cover (u (t • a)).point_morphism _
  simpa only [← mul_smul 16 t, smul_comm _ (16 * t), nsmul_inv_cast_smul s₀] using co (t • a)

end NumberFieldEmbeddings_1

end
