import P.ProductGeodesicApply_M48451
import P.NormalizedCoeffAutomorphism_M27027

namespace NumberFieldEmbeddings_1

open IdealMatrices int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module finite_place_sum finite_place_sum.ControlledFiberMap NumberField Height

variable {g k M : ℕ}

section
variable {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : SeparatingFormFamily g k C Γ)

theorem SeparatingFormFamily.normalized_coordinates_mem {n : ℕ} (n₀ : n ≠ 0) : ∃ Y : SeparatingFormFamily g (k * n) C Γ, Y.Ω = X.Ω ∧ Y.action = X.action ∧
    ∀ a, Y.map a = X.map ((n : ℝ)⁻¹ • a) := by
  have r₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  have back (a : V (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ r₀]
  have down (a : V (Fin g)) (h : X.map ((n : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
    rw [← back a, map_nsmul, h, smul_zero]
  refine ⟨⟨X.Ω, X.map.comp (LinearMap.lsmul ℝ _ (n : ℝ)⁻¹).toAddMonoidHom, X.action, X.exi_130,
    mul_ne_zero X.ne_zero n₀, fun y => ?_, fun a h => ?_, fun l => ?_, fun σ => ?_⟩, rfl, rfl, fun _ => rfl⟩
  · obtain ⟨a, rfl⟩ := X.surjective y
    exact ⟨(n : ℝ) • a, congrArg X.map (inv_smul_smul₀ r₀ a)⟩
  · obtain ⟨l, hl⟩ := X.integral _ h
    exact ⟨(n : ℤ) • l, by rw [AdjointGeneratingTriple.period_pair_smul_1, ← hl, Int.cast_natCast]; exact (smul_inv_smul₀ r₀ a).symm⟩
  · refine (congrArg X.map ?_).trans (X.exponent l)
    change (n : ℝ)⁻¹ • (k * n) • exists_kernel_vector_or_bounded_multiplier l = _
    rw [mul_smul, smul_comm, smul_comm _ n, back]
  · obtain ⟨F, integral_of_derivation_valuation_bounds, period, law⟩ := X.conjugate σ
    refine ⟨F, integral_of_derivation_valuation_bounds, fun l h => period l (down l h), fun m m₀ => ?_⟩
    obtain ⟨U, d, h⟩ := law m m₀
    refine ⟨U, d, fun a o => ⟨?_, (h a (down _ o)).2.1, fun b q => (h a (down _ o)).2.2 b (down _ q)⟩⟩
    exact (h ((n : ℝ)⁻¹ • a) ((congrArg X.map (smul_comm _ _ _)).trans o)).1.trans (congrArg X.map (U.map_smul _ _))

theorem SeparatingFormFamily.period_subgroup_kernel_bounds {u : (Fin g → ℂ) → C} (map : ∀ a, X.map a = u (eve_101 X.Ω a)) :
    (∀ z, u z = 0 → z ∈ period_subgroup_locus X.Ω) ∧ ∀ z ∈ period_subgroup_locus X.Ω, k • u z = 0 := by
  have exists_pow_fix_of_is_algebraic (m : polynomial_map_family_condition g → ℤ) :
      eve_101 X.Ω (exists_kernel_vector_or_bounded_multiplier (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, ComplexArithmetic.K.eve_101]
    rfl
  refine ⟨fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (exists_pow_fix_of_is_algebraic (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (congrArg (fun v => k • u v) (exists_pow_fix_of_is_algebraic m)).symm.trans ?_
    rw [← map, ← map_nsmul, X.exponent]

private theorem SeparatingFormFamily.finite_scaled_torsion_values (M₀ : M ≠ 0) (d : 16 * k ∣ M) (κ : ℂ) :
    {z | ∃ b x, X.map (M • x) = 0 ∧ z = κ * X.base_estimate_of_norm_transform b x}.Finite := by
  have pos : 0 < 2 * M ^ 2 := by positivity
  have one : ex (1 / M ^ 2) ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [← zpow_natCast, ← ex_int_mul, AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) 1 (by push_cast; field_simp; ring), AdjointGeneratingTriple.ex_zero_2]
  refine (((Polynomial.nthRoots (2 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.image2
    (fun u r => κ * (u * theta_coefficient M X.Ω r)) Set.finite_univ).insert 0).subset ?_
  rintro _ ⟨b, x, hx, rfl⟩
  rcases X.exists_theta_coefficient_phase M₀ d b hx with v | ⟨n, r, v⟩
  · exact .inl (by rw [v, mul_zero])
  refine .inr ⟨ex (1 / M ^ 2) ^ n, ?_, r, trivial, by rw [v]⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots pos, ← zpow_natCast, ← _root_.zpow_mul,
    mul_comm n, _root_.zpow_mul, zpow_natCast, one, _root_.one_zpow]

end

variable {K : Equ_100} [NumberField K] {A : Eff_100.Abe_100 K} {e : Alg_100 →+* ℂ} {F : Com_100 A e g}
  {X : SeparatingFormFamily g k (Eff_100.WittCoordinateLift A (e.comp (algebraMap K Alg_100))) (Eff_100.bou_100 (e '' K))}

omit [NumberField K] in
private theorem Com_100.Isc_100.exists_finite_set_controlling_torsion_action (c : F.Isc_100 X) {N : ℕ} (N₀ : N ≠ 0) : ∃ S : Finset Alg_100,
    ∀ σ : Eff_100.bou_100 (e '' K), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, N • y = 0 → X.action σ y = y := by
  obtain ⟨S, hS⟩ := indexed_polynomial_row.exists_finite_fixing_set_of_finite (s := {P | N • P = 0}) (indexed_polynomial_row.finite_torsion_kernel is_dependent_over_set.encard_ge_of_short_vector (commuting_span_involution_bound A) N₀)
  refine ⟨S, fun σ h y hy => ?_⟩
  obtain ⟨P, hP, rfl⟩ := F.product_geodesic_apply N₀ hy
  obtain ⟨γ, hγ⟩ := exists_lift_complex_automorphism e σ.1
  let s : Eff_100.compatible_group_actions K := ⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩
  exact (c.wit_101 (γ := s) (fun z => (hγ z).symm) P).trans
    (congrArg _ (hS s (fun z m => e.injective ((hγ z).trans (h z m))) P hP))

theorem Com_100.Isc_100.scaled_torsion_value_fixed (c : F.Isc_100 X) (M₀ : M ≠ 0) (d : 16 * k ∣ M) :
    ∃ (B : ℕ) (κ ω : ℂ), κ ≠ 0 ∧ X.finite_lattice_configuration M B ω ∧ ∀ b, X.AlgebraicTorsionValues M B (κ • X.base_estimate_of_norm_transform b) ∧
      ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 → σ (κ * X.base_estimate_of_norm_transform b x) = κ * X.base_estimate_of_norm_transform b x := by
  obtain ⟨S, hS⟩ := c.exists_finite_set_controlling_torsion_action (N := (16 * M) ^ 2) (by positivity)
  obtain ⟨N, hN, map⟩ := c.1
  obtain ⟨ker, exp⟩ := X.period_subgroup_kernel_bounds (u := fun z => F.exp (N *ᵥ z)) map
  obtain ⟨e', ε, _, _, Y, ρ, -, eq, -⟩ := abelian_uniformization_of_dimension (A := commuting_span_involution_bound A) (u := F.exp) F.dim_eq
    ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩ X.exi_130 hN X.ne_zero
    (fun z o => (ker z o).imp fun _ => Eq.symm) fun a => exp _ ⟨a, rfl⟩
  have dyadic_quadratic_valuation_bound := eq ▸ Y.dyadic_quadratic_valuation_bound
  have even : Even M := even_iff_two_dvd.2 (.trans (.mul_right (by decide) _) d)
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (theta_coefficient_ne_zero X.exi_130 even M₀)
  have alg := fun b m x (m₀ : m ≠ 0) => X.is_algebraic_of_torsion M₀ d dyadic_quadratic_valuation_bound n₀ b (x := x) m₀
  have fin := X.finite_scaled_torsion_values M₀ d (theta_coefficient M X.Ω b₀)⁻¹
  generalize hW : {z | ∃ b x, X.map (M • x) = 0 ∧ z = (theta_coefficient M X.Ω b₀)⁻¹ * X.base_estimate_of_norm_transform b x} = W at fin
  have : Finite (W ∪ e '' S : Set ℂ) := fin.union (S.finite_toSet.image e)
  let L := IntermediateField.adjoin ℚ (W ∪ e '' S)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (h | ⟨z, -, rfl⟩)
    · obtain ⟨b, x, hx, rfl⟩ := hW.ge h
      exact (alg b M x M₀ hx).isIntegral
    · exact (((AlgebraicClosure.isAlgebraic ℚ).1 z).algHom e.toRatAlgHom).isIntegral)
  have : NumberField L := {}
  have mem {z} (h : z ∈ W ∪ e '' S) : z ∈ L := IntermediateField.subset_adjoin ℚ _ h
  have val {b x} (hx : X.map (M • x) = 0) : (theta_coefficient M X.Ω b₀)⁻¹ * X.base_estimate_of_norm_transform b x ∈ W := hW.le ⟨b, x, hx, rfl⟩
  obtain ⟨ω, low, orbit, fix⟩ := exists_bounded_orbit_generator (algebraMap L ℂ) (B := finrank ℚ L + (discr L).natAbs)
    le_self_add le_add_self
  generalize finrank ℚ L + (discr L).natAbs = B at low orbit
  obtain ⟨r, hr⟩ := ((fin.preimage (f := algebraMap L ℂ) (algebraMap L ℂ).injective.injOn).image logHeight₁).bddAbove
  obtain ⟨H, hH⟩ := exists_nat_ge r
  refine ⟨B * 2 ^ B + 2 + B + H, (theta_coefficient M X.Ω b₀)⁻¹, ω, inv_ne_zero n₀, ⟨low.mono (Nat.cast_le.2 (by omega)),
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (orbit.trans (Nat.cast_le.2 (by omega))),
    fun σ u => hS σ fun z m => fix _ u ⟨_, mem (.inr ⟨z, m, rfl⟩)⟩⟩, fun b => ⟨⟨alg b, fun x hx => ?_⟩,
    fun σ u x hx => fix σ u ⟨_, mem (.inl (val hx))⟩⟩⟩
  exact ⟨L, _, _, algebraMap L ℂ, ⟨_, mem (.inl (val hx))⟩, rfl, ((hr ⟨_, val hx, rfl⟩).trans hH).trans
    ((Nat.cast_le.2 le_add_self).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩

end NumberFieldEmbeddings_1
