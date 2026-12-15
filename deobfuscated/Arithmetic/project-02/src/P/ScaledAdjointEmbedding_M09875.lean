import P.ExistsDerivationTestFamily_M33389
import P.PeriodMatrixMulVecInt_M16882

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

section
open Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : padic_galois_group} {e : rational_alg_closure →+* ℂ}
    {C : Type} [AddCommGroup C]
  {j : period_coordinate_space (Fin g) →+ C} {σ : RingAut ℂ} {φ : fixing_subgroup_1 (e '' K) →* Module.End ℤ C}

private theorem exists_weighted_bilinear_representation (h : TorsionPhasePermutation.PeriodActionCompatibility Ω j φ) (hσ : ∀ z ∈ K,
    σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (period_coordinate_space (Fin g)))
      (u : period_coordinate_space (Fin g) → paired_residue_indices (Fin g) 4 → ℂ),
      H.IsHermitian ∧ (∀ a b, B a b = (period_pairing_1 H (period_vector Ω a) (period_vector Ω b)).im) ∧
        Continuous u ∧
      (∀ l, j l = 0 → ∀ a, u (a + l) =
        Complex.exp (Real.pi * (period_pairing_1 H (period_vector Ω a) (period_vector Ω l) + period_pairing_1
          H (period_vector Ω l) (period_vector Ω l) / 2)) • u a) ∧
      (∀ a a', φ ⟨σ, TorsionPhasePermutation.mem_fixer_image_of_forall hσ⟩ (j a) = j a' → ∃ c : ℂ,
        (fun b => σ (theta_period_value 4 Ω a b)) = c • u a') ∧ TorsionPhasePermutation.period_form_galois_condition j φ B σ := by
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
    ((φ ⟨σ, TorsionPhasePermutation.mem_fixer_image_of_forall hσ⟩).toAddMonoidHom.comp
      (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have exi_136 {z a} :
    (z, a) ∈ G ↔ φ ⟨σ, TorsionPhasePermutation.mem_fixer_image_of_forall hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : TorsionPhasePermutation.ConjugatePeriodLattices Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (TorsionPhasePermutation.exists_period_relation_both_sides h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (TorsionPhasePermutation.exists_period_relation_both_sides h hσ a).1.elim fun a' k => ⟨P a', exi_136.2 (by
      rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [exi_136, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [exi_136, map_zero, map_zero,
      map_eq_zero_iff _ (TorsionPhasePermutation.specialization_injective _)]; rfl,
    fun x => (h.integral_of_derivation_valuation_bounds ⟨σ, TorsionPhasePermutation.mem_fixer_image_of_forall hσ⟩ x).imp fun q k =>
      k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, aeval_mem_span_of_quotient_span, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := cg.exists_theta_with_periods
  let A : LinearMap.BilinForm ℝ (period_coordinate_space (Fin g)) :=
    LinearMap.mk₂ ℝ (fun a b => (period_pairing_1 H (P a) (P b)).im)
    (fun _ _ _ => by simp [period_pairing_1, mulVec_add]) (fun _ _ _ => by
      simp [period_pairing_1, mulVec_smul])
    (fun _ _ _ => by simp [period_pairing_1]) fun _ _ _ => by simp [period_pairing_1]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := definable_formula_exists_arrays 0 0 G.zero_mem
    exact (theta_projective_addition_law h.sg).ne 0 (funext fun b => by
      simpa [z] using congrFun hc b)
  have int : TorsionPhasePermutation.series_approximation_condition j A :=
    fun a ha b hb => (HermitianThetaLaw.theta_period_form_properties aeval_mem_span_of_quotient_span lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, ϑ ∘ P, aeval_mem_span_of_quotient_span.norm_pairing_le_of_orthogonal, fun a b => hP ▸ rfl, aeval_mem_span_of_quotient_span.diff.continuous.comp P.continuous,
    fun l hl a => (congrArg ϑ (map_add P a l)).trans (hP ▸ bracket_quadratic_form_le (P l) ⟨l, hl, rfl⟩ (P a)),
    fun a a' k => definable_formula_exists_arrays _ a (exi_136.2 (by rw [P.symm_apply_apply, k])),
      TorsionPhasePermutation.torsion_phase_compatibility hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := eva_104 n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha =>
    ⟨⟨TorsionPhasePermutation.mem_fixer_image_of_forall hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

private theorem period_map_galois_compatibility (h : TorsionPhasePermutation.PeriodActionCompatibility Ω j φ) (hσ : ∀ z ∈ K,
    σ (e z) = e z) {w : period_coordinate_space (Fin g) → paired_residue_indices (Fin g) 4 → ℂ}
    (hw : Continuous w) (period : ∀ l, j l = 0 → ∀ a,
      w (a + 4 • l) = complex_phase (16 * real_pairing a (4 • l)) • w a)
    (k : ∀ a a', φ ⟨σ, TorsionPhasePermutation.mem_fixer_image_of_forall hσ⟩ (j a) = j a' → ∃ c : ℂ,
      (fun b => σ (theta_period_value 4 Ω (4 • a) b)) = c • w (4 • a')) :
    TorsionPhasePermutation.period_form_galois_condition j φ (period_pairing_2 g) σ := by
  obtain ⟨H, B, u, norm_pairing_le_of_orthogonal, hB, hu, q₁, q₂, pair⟩ := exists_weighted_bilinear_representation h hσ
  obtain ⟨P, hP⟩ := h.sg.exists_period_linear_equiv
  obtain ⟨m, m₀, hm⟩ := h.ker.2
  have factor (a') : w a' ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ u a' = c • w a' := by
    obtain ⟨a', rfl⟩ : ∃ x, 4 • x = a' := ⟨_, nsmul_inv_cast_smul four_ne_zero a'⟩
    obtain ⟨a, _, ha⟩ := (TorsionPhasePermutation.exists_period_relation_both_sides h hσ a').2
    obtain ⟨c, hc⟩ := k a a' ha
    obtain ⟨d, hd⟩ := q₂ (4 • a) (4 • a') (by rw [map_nsmul, map_nsmul, map_nsmul, ha])
    generalize 4 • a = a at hc hd
    have ne : (fun b => σ (theta_period_value 4 Ω a b)) ≠ 0 := fun z =>
      h.sg.theta_period_value_ne_zero (by decide) four_ne_zero a (funext fun b => by
        simpa using congrFun z b)
    have d₀ := left_ne_zero_of_smul (hd ▸ ne)
    exact ⟨right_ne_zero_of_smul (hc ▸ ne), d⁻¹ * c,
      mul_ne_zero (inv_ne_zero d₀) (left_ne_zero_of_smul (hc ▸ ne)),
      by rw [mul_smul, ← hc, hd, inv_smul_smul₀ d₀]⟩
  choose ne c c₀ hc using factor
  let β (l a : period_coordinate_space (Fin g)) : ℂ :=
    Real.pi * (period_pairing_1 H (period_vector Ω a) (period_vector Ω l) + period_pairing_1 H
    (period_vector Ω l) (period_vector Ω l) / 2) -
    Real.pi * Complex.I * (16 * real_pairing a l)
  have hβ (l) : Continuous (β l) := by
    simp only [β, real_pairing, period_pairing_1, ← hP]
    fun_prop
  have mult {l} (hl : j l = 0) (a) : c (a + 4 • l) = Complex.exp (β (4 • l) a) * c a := by
    have e := hc (a + 4 • l)
    rw [q₁ _ (by rw [map_nsmul, hl, smul_zero]), period l hl, hc, smul_smul, smul_smul] at e
    rw [Complex.exp_sub, div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact (smul_left_injective ℂ (ne _) e).symm
  refine genus_matrix_unique (A := B) (A' :=
    period_pairing_2 g) (mul_ne_zero four_ne_zero m₀) (fun i i' => ?_) ▸ pair
  have key := exponential_translation_compatibility (continuous_scalar_of_smul_eq hu hw ne hc) c₀ (hβ _) (hβ _)
    (mult (hm _ (genus_differential_mem_period_lattice i')))
    (mult (hm _ (genus_differential_mem_period_lattice i)))
  rw [mul_smul, mul_smul, hB]
  generalize 4 • m • genus_differential_data g i = x at key
  generalize 4 • m • genus_differential_data g i' = y at key
  have zero (a : period_coordinate_space (Fin g)) :
    real_pairing 0 a = 0 ∧ period_pairing_1 H (period_vector Ω 0) (period_vector Ω a) = 0 :=
    ⟨by simp [real_pairing], by simp [← hP, period_pairing_1]⟩
  simp only [β, zero, real_pairing_skew_2 (a := y) (b := x),
    period_pairing_conj_symm norm_pairing_le_of_orthogonal (period_vector Ω x) (period_vector Ω y)] at key
  replace key := congrArg Complex.im key
  refine mul_left_cancel₀ Real.pi_ne_zero ?_
  change _ = Real.pi * (16 * real_pairing x y)
  simp at key
  linarith

end

open Matrix

variable {K : faltings_data} [NumberField K] {A B : AbelianVariety_2 K} {e : base_field →+* ℂ}
    {g q k m m' : ℕ} {F : Com_100 A e g}
  {F' : Com_100 B e g} {Y : EquivariantAnalyticCover g q m (integral_realization_type A (e.comp (algebraMap K base_field)))
    (fixing_subgroup (e '' K))}
  {Y' : EquivariantAnalyticCover g q m' (integral_realization_type B (e.comp (algebraMap K base_field))) (fixing_subgroup (e '' K))}

theorem Com_100.TranslationInvariantForms.integral_matrix_pair_of_group_action (h : F.TranslationInvariantForms Y) {N T E χ}
    (map : ∀ a, Y.cover.map a = F.exp (N *ᵥ period_vector Y.cover.Ω a))
      (form : F.IsForm_1 Y.cover.Ω N T E) (hχ : equivariant_character_condition χ)
    (s : faltings_field_data K) : integral_matrix_pair_condition (F.law s) (χ s) E E := by
  obtain ⟨⟨N', hN', map'⟩, mor⟩ := h
  have t : dedekind_domain_field_condition_2.VarietyPeriodMap (dedekind_domain_field_condition_2.proper_model A) Y.cover.Ω Y.cover.map :=
    ⟨F.dim_eq, Y.cover.exi_130,
    ⟨fun a z => mem_period_lattice_iff_exists_vector.2 (Y.cover.integral a z), q, Y.cover.ne_zero, fun l hl =>
      (mem_period_lattice_iff_exists_vector.1 hl).elim fun l' k => k ▸ Y.cover.exponent l'⟩, _, F.parameter,
        F.exp, N',
    ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩, hN', map'⟩
  obtain ⟨φ, ga, h_arg_9296, key⟩ := exists_equivariant_period_action t
  obtain ⟨σ, hσ⟩ := exists_complex_automorphism_extending_1 e s.1
  have fix : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, s.2 z hz]
  choose L hL using fun b : paired_residue_indices (Fin g) 4 =>
    Y.invariant_spanning_family_criterion.theta_coefficient_translation (t := residue_period_coordinates b) fun y hy => by
    obtain ⟨l, rfl⟩ := Y.cover.integral y hy
    rw [residue_vector_eq_inv_smul_period, smul_smul, real_pairing_smul_left_1,
      real_pairing_period_vectors]
    generalize (integer_series_to_laurent b).1 ⬝ᵥ l.2 - (integer_series_to_laurent b).2 ⬝ᵥ l.1 = n
    exact ⟨4 * n, by push_cast; ring⟩
  have pair := period_map_galois_compatibility ga fix (w := fun a b => ∑ i, σ (L b i) * Y.ψ i (4 • a))
    (continuous_pi fun b => continuous_finsetSum _ fun i _ => continuous_const.mul
      ((Y.invariant_spanning_family_criterion.isTheta i).1.continuous_of_power_perturbation_bound.comp (continuous_nsmul 4)))
    (fun l hl a => funext fun b => by
      rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← congrFun ((Y.invariant_spanning_family_criterion.isTheta i).2 l hl) (4 • a), stable_of_integral_pairing,
        ← mul_assoc (complex_phase _), ← complex_phase_add,
        smul_add, smul_smul, real_pairing_nsmul_left, real_pairing_nsmul_right,
          real_pairing_nsmul_right, real_pairing_skew_2 (a := l),
        complex_phase_eq_of_even_shift_1 (t := 0) 0 (by push_cast; ring), complex_phase_zero, one_mul]
      rfl)
    fun a a' ha => by
      obtain ⟨c, hc⟩ :=
        Y.conjugate ⟨σ, TorsionPhasePermutation.mem_fixer_image_of_forall fix⟩ a a'
        (.trans (integral_realization_type.ext ((mor _ _).trans (h_arg_9296 _ _).symm)) ha)
      refine ⟨c, funext fun b => ?_⟩
      rw [theta_period_value, hL, Nat.cast_smul_eq_nsmul, smul_smul, smul_smul, dotProduct, map_sum,
        Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, mul_left_comm]
        exact congrArg _ (hc i)
  refine integral_matrix_pair_of_congruence fun n => (period_pairing_compatibility (T := T.toLinearMap) hχ hσ
    (fun x => (map _).trans (congrArg F.exp (form.linear x))) form.form (fun x y => ?_)
    (key σ ⟨s.1, s.2⟩ _ hσ pair) n).imp fun _ h => h.2
  rw [show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from ext fun a b =>
    Int.cast_mul 16 (E a b), smul_mulVec,
    dotProduct_smul, ← form.form]
  rfl

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix MvPolynomial EquivariantAnalyticCover

variable {K : faltings_data} {e : base_field →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C]
    [AddCommGroup C']
  {Y : EquivariantAnalyticCover g q m C (fixing_subgroup (e '' K))} {Y' : EquivariantAnalyticCover g q m' C'
    (fixing_subgroup (e '' K))} {c : The_100 g k m}
  {c' : The_100 g k m'}

theorem The_100.DoublingStablePairs.symm {S} (h : c.DoublingStablePairs c' K q d S) :
    c'.DoublingStablePairs c K q d (Prod.swap ⁻¹' S) := by
  obtain ⟨⟨p, hp, z₁, z₂⟩, double, der_100, forward, backward⟩ := h
  refine ⟨⟨p.swap, hp, z₂, z₁⟩, fun p hp => ?_, fun s p hp => ?_, backward, forward⟩
  · obtain ⟨p', hp', u, v⟩ := double _ hp
    exact ⟨p'.swap, hp', v, u⟩
  · obtain ⟨p', hp', u, v⟩ := der_100 s _ hp
    exact ⟨p'.swap, hp', v, u⟩

private theorem scaled_adjoint_embedding (l : coordinate_index_type_1 g k) :
    period_coordinate_vector_1 l = ((16 * extension_degree_bound g k : ℕ) : ℝ)⁻¹ • period_lattice_vector (integer_series_to_laurent l) := by
  rw [period_coordinate_vector_1, torsion_card_le_degree_pow, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem period_vector_zero_of_up_zero {l : coordinate_index_type_1 g k} (h : integer_series_to_laurent l = 0) :
    period_coordinate_vector_1 l = 0 := by
  rw [scaled_adjoint_embedding, h, period_lattice_vector_zero, smul_zero]

private theorem cover_period_vector_double (k₀ : k ≠ 0) (hq : q ∣ k) {l l' : coordinate_index_type_1 g k}
    (h : ∃ t, integer_series_to_laurent l' = 2 • (integer_series_to_laurent l + (8 * k * extension_degree_bound g k) • t)) :
    Y.cover.map (period_coordinate_vector_1 l') = 2 • Y.cover.map (period_coordinate_vector_1 l) := by
  obtain ⟨t, h⟩ := h
  rw [scaled_lattice_embedding_bound k₀ hq (x := 2 • integer_series_to_laurent l) (t := t) (by
    rw [h, smul_add, smul_smul]; congr 2; ring), ← map_nsmul,
    scaled_adjoint_embedding, smul_comm 2, show period_lattice_vector (2 • integer_series_to_laurent l) = 2 • period_lattice_vector
      (integer_series_to_laurent l) from map_nsmul (period_lattice_hom g) 2 _]

private theorem action_cover_period_vector (t : Y.theta_table_compatible e c) {σ : fixing_subgroup (e '' K)}
    {s : RingAut base_field}
    (hs : ∀ x, σ.1 (e x) = e (s x)) {l l' : coordinate_index_type_1 g k} (h : c.PrescribedLocalFactors s l l') :
    Y.action σ (Y.cover.map (period_coordinate_vector_1 l)) = Y.cover.map (period_coordinate_vector_1 l') :=
  exists_scalar_galois_coordinates.2 ((proportional_iff_cross_mul (derivation_test_ne_zero _)).2 fun i j => by
    simp only [t.exists_derivation_test_family, hs, ← map_mul, h i j])

private theorem dense_of_divisible_period_points {R : ℕ} (k₀ : k ≠ 0) (dvd : q * q * R.factorial ∣ k) {S : Set C}
    (h : ∀ l : coordinate_index_type_1 g k, (∃ t, integer_series_to_laurent l = q • t) → Y.cover.map (period_coordinate_vector_1 l) ∈ S) :
      Y.IsDense R S := by
  intro r hr Q hQ zero a
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  have M₀ : extension_degree_bound g k ≠ 0 := by
    unfold extension_degree_bound polynomial_level_bound
    positivity
  have := NeZero.mk (mul_ne_zero (mul_ne_zero (by decide : 16 ≠ 0) k₀) M₀)
  obtain ⟨u, hu⟩ := dvd
  have hM : extension_degree_bound g k = q * (16 * q * R.factorial * (u * polynomial_level_bound g (16 * k))) := by
    rw [extension_degree_bound]
    nth_rw 1 [hu]
    ring
  suffices (fun x => eval (Y.ψ · x) Q) = 0 from congrFun this (16 • a)
  by_contra F₀
  obtain ⟨l, hl⟩ := (Wei_100.eval (w := 1) (x := fun x i => Y.ψ i x)
    (fun i => (Y.invariant_spanning_family_criterion.isTheta i).weighted_frame_of_homogeneous_eval) hQ).exists_nonzero_torsion_evaluation Y.cover.exi_130
      (Even.mul_right (by decide) q)
    (right_ne_zero_of_mul (hM ▸ M₀)) (dvd_mul_right _ _) hr F₀
  obtain ⟨b, hb⟩ := exists_laurent_congruence (m := 16 * k * extension_degree_bound g k) (q • l)
  obtain ⟨l', hl'⟩ := hb 0
  have hb : integer_series_to_laurent b = q • l + (16 * k * extension_degree_bound g k) • (-l') := by
    rw [zero_add b, show integer_series_to_laurent (0 : coordinate_index_type_1 g k) = 0 by
      ext <;> simp [integer_series_to_laurent], zero_add, natCast_zsmul] at hl'
    rw [hl', smul_neg, add_neg_cancel_right]
  have := zero _ (scaled_lattice_embedding_bound (Y := Y) k₀ hq hb ▸ h b (hq.elim fun v wed_100 =>
    ⟨l + (16 * v * extension_degree_bound g k) • (-l'), by
    rw [hb, smul_add, smul_smul]
    nth_rw 1 [wed_100]
    congr 2
    ring⟩))
  refine hl (Eq.trans ?_ this)
  have q₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Y.cover.ne_zero
  congr 2
  funext i
  rw [exists_derivation_test_family, show period_lattice_vector (q • l) = q • period_lattice_vector l from map_nsmul (period_lattice_hom g) q l,
    ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, torsion_card_le_degree_pow, hM]
  congr 2
  push_cast
  field_simp

theorem The_100.DoublingStablePairs.cover_map_prod {S} (h : c.DoublingStablePairs c' K q d S) (v : c.theta_value_entry_nonvanishing K n)
    (dvd : q * q * (number_field_degree_bound_2 g q d).factorial ∣ k) (t : Y.theta_table_compatible e c) (t' : Y'.theta_table_compatible e c') :
    Y.AnalyticSolutionChart Y' d ((fun p => (Y.cover.map (period_coordinate_vector_1 p.1),
      Y'.cover.map (period_coordinate_vector_1 p.2))) '' S) := by
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  obtain ⟨⟨o, ho, z₁, z₂⟩, double, der_100, ⟨eq_zero_of_grid_vanishing, G, ⟨i₀, G₀⟩, hG⟩, -⟩ := h
  refine ⟨⟨o, ho, by simp [period_vector_zero_of_up_zero, z₁, z₂]⟩, ?_, fun σ => ?_,
    dense_of_divisible_period_points v.ne_zero dvd fun l hl => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', u, w⟩ := double p hp
    exact ⟨p', hp', Prod.ext (cover_period_vector_double v.ne_zero hq u)
      (cover_period_vector_double v.ne_zero hq w)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs⟩ := exists_induced_field_map e (K := K) (σ := σ.1) fun x hx => σ.2 _ ⟨x, hx, rfl⟩
    obtain ⟨p', hp', u, w⟩ := der_100 ⟨s.1, s.2⟩ p hp
    exact ⟨p', hp', Prod.ext (action_cover_period_vector t hs u).symm (action_cover_period_vector t' hs w).symm⟩
  · obtain ⟨l', hl'⟩ := eq_zero_of_grid_vanishing l hl
    exact ⟨_, ⟨_, hl', rfl⟩, rfl⟩
  choose Q hQ value using fun i => exists_homogeneous_polynomial_sum fun μ => e (G i μ)
  have table (l i) :
    eval (Y.exists_derivation_test_family (period_coordinate_vector_1 l)) (Q i) = e (∑ μ, G i μ * ∏ t, c.value (μ t) l) := by
    simp only [value, t.exists_derivation_test_family, map_sum, map_mul, map_prod]
  refine ⟨Q, hQ, ⟨i₀, ?_⟩, ?_⟩
  · rw [← period_vector_zero_of_up_zero z₁, table]
    simpa only [(v.zero _ z₁).1, map_ne_zero] using G₀
  rintro a a' ⟨p, hp, q⟩
  obtain ⟨κ, hκ⟩ := cover_eq_iff_proportional.1 (Prod.ext_iff.1 q).1.symm
  obtain ⟨κ', hκ'⟩ := cover_eq_iff_proportional.1 (Prod.ext_iff.1 q).2
  obtain ⟨u, hu⟩ := (proportional_iff_cross_mul (x := fun i => eval (Y.exists_derivation_test_family (period_coordinate_vector_1 p.1)) (Q i))
    (Y'.derivation_test_ne_zero (period_coordinate_vector_1 p.2))).2 fun i j => by
      simp only [table, t'.exists_derivation_test_family, ← map_mul, hG p hp i j]
  refine ⟨κ ^ d * (u * κ'), fun i => ?_⟩
  rw [show Y.exists_derivation_test_family a = _ from _root_.funext hκ, eval_binary_form_smul (hQ i), hu, hκ']
  ring

end NumberFieldEmbeddings_1

end
