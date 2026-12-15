import Mathlib.Algebra.Category.Grp.AB
import P.TorsionPhaseOfFixedEmbedding_M08743
import P.MemFixerImageOfForall_M52096

section
open ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Module
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K M : padic_galois_group} {A B C : ProperIntegralVariety K} {e : rational_alg_closure →+* ℂ} {ε : ℚ →
    rational_alg_closure} {g : ℕ} {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A}

private theorem exists_bilinear_lift {L R : Type} [AddCommGroup L] [AddCommGroup R] {c : ℤ →+ R}
    (i : Function.Injective c)
    (D : L → L → R) (h₁ : ∀ x x' y, D (x + x') y = D x y + D x' y)
    (h₂ : ∀ x y y', D x (y + y') = D x y + D x y') (h : ∀ x y, ∃ z, D x y = c z) :
    ∃ β : L →ₗ[ℤ] L →ₗ[ℤ] ℤ, ∀ x y, D x y = c (β x y) := by
  choose z hz using h
  exact ⟨(AddMonoidHom.mk' (fun x => (AddMonoidHom.mk' (z x) fun y y' => i (by
    rw [map_add, ← hz, ← hz, ← hz, h₂])).toIntLinearMap) fun x x' => LinearMap.ext fun y => i
      (show c (z (x + x') y) = c (z x y + z x' y) by
        rw [map_add, ← hz, ← hz, ← hz, h₁])).toIntLinearMap,
    hz⟩

theorem complex_phase_congruence {σ : RingAut ℂ} (i : σ Complex.I = Complex.I) {m : ℕ}
    (m0 : m ≠ 0) :
    ∃ (ζ : ℂ) (t : ℤ), (∀ x y : ℤ, σ (ζ ^ x) = ζ ^ y → (m : ℤ) ∣ y - (1 + 4 * t) * x) ∧
      ∀ z : ℤ, complex_phase ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 * (8 * m)) =
        ζ ^ z := by
  have n0 : 8 * m ≠ 0 := by omega
  have : NeZero (8 * m) := ⟨n0⟩
  have c0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m0
  have p := Complex.isPrimitiveRoot_exp _ n0
  have q : Complex.exp (2 * Real.pi * Complex.I / (8 * m : ℕ)) ^ (2 * m) = Complex.I := by
    rw [← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_pi_div_two_mul_I
    push_cast
    field_simp
    ring
  have r : ∀ z : ℤ, complex_phase ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 *
    (8 * m)) =
      Complex.exp (2 * Real.pi * Complex.I / (8 * m : ℕ)) ^ z := fun z => by
    rw [complex_phase, ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    field_simp
  generalize Complex.exp _ = ζ at p q r
  obtain ⟨χ, -, hχ⟩ := p.eq_pow_of_pow_eq_one (ξ := σ ζ) (by rw [← map_pow, p.pow_eq_one, map_one])
  have k : ∀ x y : ℤ, σ (ζ ^ x) = ζ ^ y → ((8 * m : ℕ) : ℤ) ∣ y - χ * x := fun x y e => by
    rw [← p.zpow_eq_one_iff_dvd, zpow_sub₀ (p.ne_zero n0), ← e, map_zpow₀, ← hχ, _root_.zpow_mul,
      zpow_natCast, div_self (zpow_ne_zero _ (pow_ne_zero _ (p.ne_zero n0)))]
  obtain ⟨t, ht⟩ := k (2 * m : ℕ) (2 * m : ℕ) (by rw [zpow_natCast, q, i])
  have : (χ : ℤ) = 1 + 4 * -t := mul_left_cancel₀ (a := 2 * (m : ℤ)) (by omega) (by
    push_cast at ht
    linear_combination -ht)
  exact ⟨ζ, -t, fun x y e => Dvd.dvd.trans ⟨8, by push_cast; ring⟩ (this ▸ k x y e), r⟩

private theorem bilinear_congruence_iteration {L : Type} [AddCommGroup L] {β : ℕ →
    L →ₗ[ℤ] L →ₗ[ℤ] ℤ} {W : L →ₗ[ℤ] L}
    {t : ℤ}
    {r k : ℕ} (h : ∀ n x y, ((2 ^ r : ℕ) : ℤ) ∣
      β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y)) :
    ∃ S : _ →+ _, ∀ i < k, ∃ z, β (i + 1) = β i + 4 • S (β i) + 2 ^ r • z := by
  refine ⟨AddMonoidHom.mk' (fun b => t • b + (1 + 4 * t) • (2 • b.compl₁₂ W .id +
    2 • b.compl₁₂ .id W + 16 • b.compl₁₂ W W)) fun b b' => LinearMap.ext₂ fun x y => by
      simp; ring, fun n _ => ?_⟩
  obtain ⟨z, hz⟩ := exists_bilinear_lift (c := AddMonoidHom.mulLeft ((2 ^ r : ℕ) : ℤ))
    (mul_right_injective₀ (by positivity))
    (fun x y => β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y))
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (h n)
  refine ⟨z, LinearMap.ext₂ fun x y => ?_⟩
  have := hz x y
  simp at this ⊢
  linear_combination this

private theorem period_action_of_fixing_torsion {G : Type} [AddCommGroup G]
    {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : period_coordinate_space (Fin g) →+ G} {φ : fixing_subgroup_1 (e '' K) →* Module.End ℤ G}
      (h : TorsionPhasePermutation.PeriodActionCompatibility Ω j φ)
    (σ : fixing_subgroup_1 (e '' K)) (f : ∀ a, j (8 • a) = 0 → φ σ (j a) = j a) [Module.Free ℤ j.ker]
    {m : ℕ} {c : ℝ} (exists_monic_division_degree_bound : ∀ x : period_coordinate_space (Fin g), (8 * m) • c • x = x) :
    ∃ W : j.ker →ₗ[ℤ] j.ker, ∀ x, TorsionPhasePermutation.period_conjugacy j φ σ.1 (c • (x + 8 • W x).1) (c • x.1) := by
  have exists_valuation_comparison_family : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let v := Module.Free.chooseBasis ℤ j.ker
  choose w hw using fun x : j.ker => show ∃ w : j.ker, φ σ (j (c • (x + 8 • w).1)) = j (c • x.1) by
    obtain ⟨a, ha⟩ := (TorsionPhasePermutation.exists_period_relation_both_sides h exists_valuation_comparison_family (c • x.1)).2
    have := f (m • a) (by
      rw [← mul_smul]; exact (TorsionPhasePermutation.nsmul_kernel_iff exists_valuation_comparison_family ha _).2 ((exists_monic_division_degree_bound _).symm ▸
        x.2))
    refine ⟨⟨m • a - m • c • x.1, ?_⟩, Eq.trans (congrArg _ (congrArg _ ?_)) ha.2⟩
    · rw [AddMonoidHom.mem_ker, map_sub, ← this, map_nsmul, map_nsmul, map_nsmul, ← ha.2, sub_self]
    · change c • (x.1 + 8 • (_ - _)) = a
      rw [smul_sub, ← mul_smul, ← mul_smul, exists_monic_division_degree_bound, add_sub_cancel, smul_comm, exists_monic_division_degree_bound]
  · let p : j.ker →ₗ[ℤ] G :=
      ((j.comp (DistribSMul.toAddMonoidHom _ c)).comp j.ker.subtype).toIntLinearMap
    refine ⟨v.constr ℤ (w ∘ v), fun x => ⟨σ.2, LinearMap.congr_fun (v.ext
      (f₁ := φ σ ∘ₗ p ∘ₗ (.id + 8 • v.constr ℤ (w ∘ v))) (f₂ := p) fun r => ?_) x⟩⟩
    simpa [p] using hw (v r)

theorem period_action_of_fixing_torsion_1 [NumberField K] {G : Type} [AddCommGroup G]
    {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : period_coordinate_space (Fin g) →+ G} {φ : fixing_subgroup_1 (e '' K) →* Module.End ℤ G}
      (h : TorsionPhasePermutation.PeriodActionCompatibility Ω j φ)
    (σ : fixing_subgroup_1 (e '' K)) (f : ∀ a, j (8 • a) = 0 →
      φ σ (j a) = j a) (i : σ.1 Complex.I = Complex.I) :
    TorsionPhasePermutation.period_form_galois_condition j φ (period_pairing_2 g) σ.1 := by
  have exists_valuation_comparison_family : ∀ s : fixing_subgroup_1 (e '' K), ∀ z ∈ K, s.1 (e z) = e z :=
    fun s z hz => s.2 _ ⟨z, hz, rfl⟩
  choose B F a1 _ a3 using fun n : ℕ => TorsionPhasePermutation.exists_integral_period_pairing h (exists_valuation_comparison_family (σ ^ n))
  have pr := fun n => TorsionPhasePermutation.torsion_phase_compatibility (exists_valuation_comparison_family _) (a1 n) fun m m0 =>
    let ⟨U, _, k⟩ := a3 n m m0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩
  obtain ⟨S, hS⟩ := TorsionPhasePermutation.period_action_of_fixing_finite_set h
  obtain ⟨γ, hγ⟩ := exists_induced_field_map e (exists_valuation_comparison_family σ)
  obtain ⟨k, com_109, hk⟩ := exists_pow_fixes_finite_set S γ.1
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ (n : ℕ) z, (σ ^ n).1 (e z) = e ((γ ^ n).1 z) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun z => by rw [pow_succ, pow_succ]; exact (congrArg _ (hγ z)).trans (ih _)
  have exi_122 := TorsionPhasePermutation.matrix_unique h (exists_valuation_comparison_family _) (pr 0) (hS (γ ^ 0) (fun _ _ =>
    rfl) _ (exists_uniform_valuation_bound_of_is_algebraic 0))
  have bilinear_operation_bound := TorsionPhasePermutation.matrix_unique h (exists_valuation_comparison_family _) (pr k) (hS (γ ^ k) hk _ (exists_uniform_valuation_bound_of_is_algebraic k))
  have : Module.Finite ℤ j.ker := by
    have := Module.Finite.span_of_finite ℤ (Set.finite_range (genus_differential_data g))
    exact .of_injective (Submodule.inclusion (p := j.ker.toIntSubmodule)
      (p' := Submodule.span ℤ (Set.range (genus_differential_data g)))
        (h.ker.1.trans (period_lattice_le_of_generators
        (G := (Submodule.span ℤ (Set.range (genus_differential_data g))).toAddSubgroup) fun i =>
          Submodule.subset_span ⟨i, rfl⟩)))
      (Submodule.inclusion_injective _)
  have : Module.Free ℤ j.ker := Module.free_of_finite_type_torsion_free'
  choose β hβ using fun n => exists_bilinear_lift (c := Int.castAddHom ℝ) Int.cast_injective
    (fun x y : j.ker => B n x y) (by simp) (by simp) fun x y => a1 n _ x.2 _ y.2
  have key := orbit_eq_of_congruences β com_109 (LinearMap.ext₂ fun x y => Int.cast_injective (α := ℝ)
    ((hβ k x y).symm.trans (by rw [bilinear_operation_bound, ← exi_122]; exact hβ 0 x y))) fun r => by
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ r := ⟨_, rfl⟩
    have m0 : m ≠ 0 := hm ▸ pow_ne_zero _ two_ne_zero
    have n0 : 8 * m ≠ 0 := by omega
    obtain ⟨ζ, t, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := complex_phase_congruence i m0
    obtain ⟨c, hc⟩ : ∃ c, c = ((8 * m : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
    rw [← hc] at determinant_product_equations_of_fintype
    have exists_monic_division_degree_bound : ∀ x : period_coordinate_space (Fin g), (8 * m) • c • x = x :=
      hc ▸ TorsionPhasePermutation.nsmul_inv_smul_3 n0
    have d0 : ∀ x : j.ker, j ((8 * m) • c • x.1) = 0 := fun x => (exists_monic_division_degree_bound _).symm ▸ x.2
    obtain ⟨W, hW⟩ := period_action_of_fixing_torsion h σ f exists_monic_division_degree_bound
    refine bilinear_congruence_iteration (W := W) (t := t) (hm ▸ fun n x y => map_zeta_ratio_inv_action _ _ ?_)
    obtain ⟨a, ha⟩ :=
      (TorsionPhasePermutation.exists_period_relation_both_sides h (exists_valuation_comparison_family (σ ^ n)) (c • (x + 8 • W x).1)).2
    obtain ⟨b, hb⟩ :=
      (TorsionPhasePermutation.exists_period_relation_both_sides h (exists_valuation_comparison_family (σ ^ n)) (c • (y + 8 • W y).1)).2
    have a0 := (TorsionPhasePermutation.nsmul_kernel_iff (exists_valuation_comparison_family _) ha _).2 (d0 _)
    have exi_122 := (TorsionPhasePermutation.nsmul_kernel_iff (exists_valuation_comparison_family _) hb _).2 (d0 _)
    have e1 := pr n _ _ _ _ _ n0 a0 exi_122 ha hb
    have e2 := pr (n + 1)
    rw [pow_succ'] at e2
    replace e2 :=
      e2 _ _ _ _ _ n0 a0 exi_122 (TorsionPhasePermutation.matrix_relation_comp ha (hW x))
      (TorsionPhasePermutation.matrix_relation_comp hb (hW y))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hβ] at e1 e2
    rw [← determinant_product_equations_of_fintype, ← determinant_product_equations_of_fintype]
    exact (congrArg σ.1 e1).symm.trans e2
  obtain ⟨m, m0, hm⟩ := h.ker.2
  have := pr 1
  rwa [pow_one, genus_matrix_unique (A := B 1) (A' :=
    B 0) m0 fun r s => (hβ 1 ⟨_, hm _ (genus_differential_mem_period_lattice r)⟩
    ⟨_, hm _ (genus_differential_mem_period_lattice s)⟩).trans (by rw [key, ← hβ]), exi_122] at this

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

section
open ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Module
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K M : padic_galois_group} {A B C : ProperIntegralVariety K} {e : rational_alg_closure →+* ℂ} {ε : ℚ →
    rational_alg_closure} {g : ℕ} {X : AlgebraicThetaData M e ε (Fin g)}
  {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A}

variable (ε A) in
def extension_data_condition (γ : number_field_extension_data_1 K) : Prop :=
  (∀ P : weierstrass_representation_space A, 8 • P = 0 → γ • P = P) ∧ γ.1 (ε (1 / 8)) = ε (1 / 8)

variable (X π) in
def number_field_period_condition (γ : number_field_extension_data_1 K) : Prop :=
  ∃ F, period_transformation_law X.Ω 1 F ∧
  (∀ l, π l = 0 → stable_of_integral_pairing 1 (geometric_differential (16 • l)) F = F) ∧
  ∀ N : ℕ, N ≠ 0 → ∃ (U : matrix_parameter_space (Fin g) →ₗ[ℚ] matrix_parameter_space (Fin g)) (d : ℂ), ∀ a, π (N • a) = 0 →
    γ • π a = π (U a) ∧ e (γ.1 (X.θ a)) = d * F (geometric_differential (U a)) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (matrix_parameter_pairing a b)) = ε (matrix_parameter_pairing (U a) (U b))

open CategoryTheory in
theorem TorsionUniformization.period_condition_of_matrix_bound [NumberField K] (h : TorsionUniformization A X π)
    {γ : number_field_extension_data_1 K} (f : extension_data_condition A ε γ) : number_field_period_condition X π γ := by
  obtain ⟨j, t, hπ⟩ := h.ana_103
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := variety_base_change.map_abelian_variety_points A (i := algebraMap K rational_alg_closure) e rfl
  replace hπ : ∀ a, io (π a) = j (geometric_differential a) := hπ
  have inj : Function.Injective io := map_abelian_variety_points_injective A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : complex_realization_1 A e} (q : n • y = 0) : ∃ P, io P = y :=
    exists_point_base_change_preimage
      (field_property_of_nsmul_surjective arithmetic_geometry_principle_1) rfl z q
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
  have ga : TorsionPhasePermutation.PeriodActionCompatibility X.Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := exists_finite_point_stabilizer_support P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_induced_field_map e (fx σ)
      rw [admissible_polynomial_family_estimate σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.torsion_phase_of_fixed_embedding (fx σ)⟩
  obtain ⟨σ, hσ⟩ := exists_complex_automorphism_extending_1 e γ.1
  have exists_valuation_comparison_family : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have pr := period_action_of_fixing_torsion_1 ga ⟨σ, TorsionPhasePermutation.mem_fixer_image_of_forall exists_valuation_comparison_family⟩
    (fun a ha => by
    rw [map_nsmul] at ha
    obtain ⟨P, hP⟩ := alg (by decide) ha
    rw [← hP, admissible_polynomial_family_estimate _ γ hσ, f.1 P (inj (by rw [map_nsmul, hP, ha, map_zero]))]) (by
    have : Complex.I = e (ε (1 / 8)) ^ 4 := by
      rw [X.dyadic_quadratic_valuation_bound.ex, complex_phase, ← Complex.exp_nat_mul, ← Complex.exp_pi_div_two_mul_I]
      congr 1
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      ring
    change σ _ = _
    rw [this, map_pow, hσ, f.2])
  obtain ⟨B, F, a1, a2, a3⟩ := TorsionPhasePermutation.exists_integral_period_pairing ga exists_valuation_comparison_family
  obtain rfl :=
    TorsionPhasePermutation.matrix_unique ga exists_valuation_comparison_family
    (TorsionPhasePermutation.torsion_phase_compatibility exists_valuation_comparison_family a1 fun n n0 => let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) pr
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  refine ⟨F, f1, fun l hl => ?_, fun N is_compatible_lie_extension => ?_⟩
  · rw [geometric_differential_nsmul, Nat.cast_smul_eq_nsmul]
    exact f2 _ ((hπ l).symm.trans (by rw [hl, map_zero]))
  obtain ⟨U, d, hU⟩ := a3 (N * 4) (by positivity)
  have four : ∀ x : period_coordinate_space (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by module
  have l1 : ∀ a, π (N • a) = 0 → j ((N * 4) • (4 : ℝ)⁻¹ • geometric_differential a) = 0 := fun a ha => by
    rw [mul_smul, four, ← Nat.cast_smul_eq_nsmul ℝ, ← geometric_differential_nsmul, ← hπ, ha, map_zero]
  have exists_square_decomposition_of_quartic : ∀ a, j (N • a) = 0 → j ((N * 4) • a) = 0 := fun a ha => by
    rw [mul_smul, smul_comm, map_nsmul, ha, smul_zero]
  obtain ⟨U₁, v₁, -⟩ := exists_lattice_preserving_map (U := m • U) fun l hl => by
    obtain ⟨_, q⟩ := (hU (m • l) (exists_square_decomposition_of_quartic _ (by rw [map_nsmul, k₂ l hl, smul_zero]))).1
    rw [k₂ l hl, map_zero, map_nsmul] at q
    exact k₁ q.symm
  have v : ∀ a, geometric_differential (((m : ℚ)⁻¹ • U₁) a) = U (geometric_differential a) := fun a => by
    rw [LinearMap.smul_apply, geometric_differential_rat_smul, v₁, LinearMap.smul_apply,
      ← Nat.cast_smul_eq_nsmul ℝ,
      Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m0)]
  have c0 : X.c ≠ 0 := fun c => X.dyadic_quadratic_valuation_bound.sg.theta_value_ne_zero
    (X.dyadic_quadratic_valuation_bound.sg.period_matrix_level_one.continuous_of_power_perturbation_bound.ext_on dense_admissible_period_coordinates
      continuous_const fun x hx => by
      obtain ⟨a, rfl⟩ := exists_differential_of_admissible_periods hx
      exact (X.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing a).trans (by rw [c, zero_mul]; rfl))
  refine ⟨(m : ℚ)⁻¹ • U₁, (σ X.c)⁻¹ * d, fun a ha => ⟨inj ?_, ?_, fun b hb => e.injective ?_⟩⟩
  · obtain ⟨_, q⟩ := (hU (geometric_differential a) (exists_square_decomposition_of_quartic _ (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← geometric_differential_nsmul, ← hπ, ha, map_zero]))).1
    rw [hπ, v, ← q, ← hπ]
    exact (admissible_polynomial_family_estimate _ γ hσ _).symm
  · have := (hU _ (l1 a ha)).2.1
    rw [← map_nsmul, four, X.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, map_mul, hσ] at this
    rw [v, mul_assoc, ← this, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]
  · have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [period_pairing_2, LinearMap.mk₂_apply] at this
    simp only [map_smul, real_pairing_smul_left_1, real_pairing_smul_right_2] at this
    rw [← hσ, X.dyadic_quadratic_valuation_bound.ex, X.dyadic_quadratic_valuation_bound.ex, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast,
      ← geometric_differential_pairing,
      ← geometric_differential_pairing, v, v]
    convert this using 3 <;> push_cast <;> ring

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end
