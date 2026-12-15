import P.ExistsAuxiliaryOfOrbitApproximation_M19408

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open MvPolynomial Height Module

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : SeparatingFormFamily g k C Γ}
  {F F' F'' G G' : period_coordinate_space (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → period_coordinate_space (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem SeparatingFormFamily.TranslationInvariantForms.number_field_chart_embedding [Fintype ι] [DecidableEq ι] (s : X.TranslationInvariantForms ψ) {r : ℕ}
    (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M) (h : X.finite_lattice_configuration M B ω) (low : ∀ i,
      X.AlgebraicTorsionValues M B' (ψ i)) {K : Type} [Field K]
    [NumberField K] (e : K →+* ℂ) (fixed : ∀ z, IsAlgebraic ℚ z → (∀ σ : Γ, σ.1 z = z) →
      z ∈ e.range)
    {Q : MvPolynomial ι ℂ} (hQ : Q.IsHomogeneous r) (zero : ∀ x, eval (fun i => ψ i x) Q = 0)
      {y : ι → ℂ}
    (ne : eval y Q ≠ 0) : ∃ v : (Fin r → ι) → K, (∀ x, ∑ μ, e (v μ) * ∏ j, ψ (μ j) x = 0) ∧
      ∑ μ, e (v μ) * ∏ j, y (μ j) ≠ 0 ∧ ∀ μ,
        logHeight₁ (v μ) ≤ ((Fintype.card ι ^ r) ^ 2 * (submodule_bound_of_finite_ring_bounds B (r * B') + 1) * finrank ℚ K :
          ℕ) := by
  obtain ⟨w, rfl⟩ := plane_point_data.exists_fourier_family r Q hQ
  simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
  obtain ⟨n, hn, a, ha⟩ := exists_action_extension h.orbit
  let T := {x // X.map (M • x) = 0}
  let row : T → (Fin r → ι) → ℂ := fun x μ => ∏ j, ψ (μ j) x
  have conj : ∀ (σ : Γ) (x : T), ∃ x' : T, ∀ μ, σ.1 (row x μ) = row x' μ := fun σ x => by
    obtain ⟨x', h₁, h₂⟩ := SeparatingFormFamily.exists_preimage_of_support_lift σ⁻¹ M₀ x.2
    refine ⟨⟨x', h₁⟩, fun μ => (map_prod _ _ _).trans (Finset.prod_congr rfl fun j _ => ?_)⟩
    rw [h₂ _ _ (s.form_transform_self _ _)]
    exact σ.1.apply_symm_apply _
  have traces :=
    fun x : T => ha ((Fin r → ι) → ℂ) (fun σ => σ.1.toAddMonoidHom.compLeft _) (fun _ _ _ => rfl)
    (fun σ c v => funext fun μ => map_mul σ.1 c (v μ)) (row x) fun σ hσ => funext fun μ =>
      (map_prod σ.1 _ _).trans (Finset.prod_congr rfl fun j _ =>
        ((s.form_transform_self σ _).map_eq_of_torsion M₀ (h.fixed σ hσ) x.2).symm)
  let t : T × Fin n → (Fin r → ι) → ℂ := fun l μ => ∑ j, (a j).1 ω ^ (l.2 : ℕ) * (a j).1 (row l.1 μ)
  have ht : ∀ l, t l = ∑ j, (a j).1 ω ^ (l.2 : ℕ) • (a j).1.toAddMonoidHom.compLeft _ (row l.1) :=
    fun l =>
    funext fun μ => by rw [Finset.sum_apply]; rfl
  have h_loc_1242 : ∀ l μ, ArithmeticComplexityBounds (submodule_bound_of_finite_ring_bounds B (r * B')) (t l μ) := fun l μ =>
    ArithmeticComplexityBounds.trace hn (l.2.2.le.trans hn) (fun j => h.low.map _) fun j =>
      (Nat.cast_mul (α := ℝ) r B' ▸ ArithmeticComplexityBounds.witt_filtration_finset_prod fun i => (low (μ i)).low _ l.1.2).map _
  choose ρ hρ using fun l μ => fixed (t l μ) (h_loc_1242 l μ).is_algebraic_of_null_ratios fun σ => by
    have := congrFun ((traces l.1).1 l.2 σ) μ
    rwa [← ht l] at this
  obtain ⟨v, h₁, h₂, ⟨μ₀, h₃⟩, h₄⟩ := plane_point_data.exists_separator_over_field e ρ (by positivity)
    (fun l => log_height_le_of_complexity (i := e) fun μ => hρ l μ ▸ h_loc_1242 l μ) (fun μ => ∏ j,
      y (μ j)) w (fun l => by
      choose x hx using fun j => conj (a j) l.1
      simp only [hρ, t, hx, Finset.mul_sum, mul_left_comm (w _)]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, zero, mul_zero]) ne
  refine ⟨v, fun x => ?_, h₂, fun μ => ?_⟩
  · have hom : (∑ μ, MvPolynomial.C (e (v μ)) * ∏ j,
      MvPolynomial.X (μ j) : MvPolynomial ι ℂ).IsHomogeneous r :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
        simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
          isHomogeneous_X ℂ (μ j)) _
    have sec := Wei_100.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).weighted_frame_of_homogeneous_eval) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (SeparatingFormFamily.eq_zero_of_lattice_vanishing_1 sec M₀ hM fun x hx => ?_) x
    let L : ((Fin r → ι) → ℂ) →ₗ[ℂ] ℂ := Fintype.linearCombination ℂ fun μ => e (v μ)
    have : row ⟨x, hx⟩ ∈ LinearMap.ker L := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      have := congrArg e (h₁ (⟨x, hx⟩, i))
      simp only [map_sum, map_mul, hρ, map_zero] at this
      refine (congrArg L (ht (⟨x, hx⟩, i))).symm.trans ?_
      rw [← this, Fintype.linearCombination_apply]
      exact Finset.sum_congr rfl fun μ _ => mul_comm _ _) (traces ⟨x, hx⟩).2
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at this
    exact (Finset.sum_congr rfl fun μ _ => mul_comm _ _).trans this
  · have e₁ : ![v μ, 1] = v ∘ ![μ, μ₀] := by
      ext i
      fin_cases i <;> simp [h₃]
    rw [logHeight₁_eq_logHeight, e₁]
    refine ((logHeight_comp_le _ _).trans h₄).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1 ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture
namespace NumberFieldEmbeddings_1

open Height Module

theorem polynomial_level_bound_mono {g b N : ℕ} (N₀ : N ≠ 0) (h : g ≤ b) :
    polynomial_level_bound g N ≤ polynomial_level_bound b N :=
  Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _).trans
    (Nat.pow_le_pow_right (by positivity) h))

variable {K : faltings_data} [NumberField K]

theorem mem_embedding_range_of_fixed (e : base_field →+* ℂ) {z : ℂ} (hz : IsAlgebraic ℚ z)
    (h : ∀ σ : fixing_subgroup (e '' K), σ.1 z = z) : z ∈ (e.comp (algebraMap K base_field)).range := by
  obtain ⟨w, rfl⟩ := torsion_conjecture.exists_preimage_of_algebraic_1 e hz
  refine ⟨⟨w, mem_of_fixed_by_galois fun γ => ?_⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_complex_automorphism_extending_2 e γ.1
  exact e.injective ((hσ w).symm.trans (h ⟨σ, by
    rintro _ ⟨x, hx, rfl⟩
    rw [hσ, γ.2 x hx]⟩))

theorem Com_100.Isc_100.period_bound_of_frames (frames : complex_uniformization_condition) (linear : arithmetic_geometry_condition)
    {A : AbelianVariety_2 K} {e : base_field →+* ℂ}
    {g k b n B : ℕ} {F : Com_100 A e g} {X : SeparatingFormFamily g k _ _} (cover : F.Isc_100 X) (hg : g ≤ b)
    (hK : finrank ℚ K ≤ n) {c ω : ℂ} (c₀ : c ≠ 0) (h : X.finite_lattice_configuration (field_count_bound g k) B ω)
    (low : ∀ b, X.AlgebraicTorsionValues (field_count_bound g k) B (c • X.base_estimate_of_norm_transform b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (field_count_bound g k • x) = 0 → σ (c * X.base_estimate_of_norm_transform b x) = c * X.base_estimate_of_norm_transform b x) :
    abelian_variety_height_condition_2 (finite_height_bound b n k B) (logHeight₁ · ≤ finite_height_bound b n k B) A := by
  have k₀ := X.ne_zero
  have M₀ : field_count_bound g k ≠ 0 := by
    unfold field_count_bound polynomial_level_bound
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ :=
    SeparatingFormFamily.norm_transform_of_stabilizer_fixed M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.exists_integral_projective_family
  obtain ⟨A', ch, iso, origin, points⟩ :=
    exists_local_uniform_crt frames linear cover s model fun i => (hψ i).is_algebraic_of_is_integral_adjoin
  have zero : X.map (field_count_bound g k • 0) = 0 := by simp
  choose o ho using fun i =>
    mem_embedding_range_of_fixed (K := K) e ((hψ i).low 0 zero).is_algebraic_of_null_ratios fun σ => by
    simpa using s.form_transform_self σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := polynomial_level_bound_mono (N := 16 * k) (by omega) hg
  have value (v : (Fin (polynomial_level_bound g (16 * k)) → Fin m) → K) (y : Fin m → base_field) :
      e (∑ μ, (v μ : base_field) * ∏ j, y (μ j)) = ∑ μ, e.comp (algebraMap K base_field) (v μ) * ∏ j,
        (e ∘ y) (μ j) := by simp
  refine abelian_variety_height_condition_2.the_101 ⟨m, by unfold finite_height_bound; omega, polynomial_level_bound g (16 * k),
    by unfold finite_height_bound; omega, ch, o, {v | (∀ x, ∑ μ, e.comp (algebraMap K base_field) (v μ) * ∏ j,
      ψ (μ j) x = 0) ∧
      ∀ μ, logHeight₁ (v μ) ≤ finite_height_bound b n k B}, origin _ (funext ho), fun i => ?_, fun _ wed_100 =>
        wed_100.2,
    fun y => (points y).trans (and_congr_right fun y₀ => ⟨?_, fun hy => by_contra fun off =>
      ?_⟩)⟩ iso
  · refine (ArithmeticComplexityBounds.log_height_ratio_le_1 (ho i ▸ (hψ i).low 0 zero)).trans ?_
    have := Nat.mul_le_mul_left (submodule_bound_of_finite_ring_bounds B B) hK
    rw [← Nat.cast_mul, Nat.cast_le, finite_height_bound]
    omega
  · rintro ⟨z, a, hz⟩ v wed_100
    obtain ⟨P, hP⟩ := X.exi_130.exists_period_linear_equiv
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((value v y).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t),
      map_zero,
      ← Finset.mul_sum, wed_100.1, mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.exists_auxiliary_of_orbit_approximation s (y := e ∘ y)
      (fun h0 => y₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun z a
        hz => off ⟨z, a, hz⟩
    obtain ⟨v, v₀, v₁, wed_100⟩ := s.number_field_chart_embedding M₀ dvd_rfl h hψ (e.comp (algebraMap K base_field))
      (fun _ => mem_embedding_range_of_fixed e) hQ Q₀ Q₁
    refine v₁ ((value v y).symm.trans ((map_eq_zero e).2 (hy v ⟨v₀, fun μ =>
      (wed_100 μ).trans (Nat.cast_le.2 ?_)⟩)))
    rw [Fintype.card_fin, finite_height_bound, add_assoc, add_assoc, add_assoc]
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
    · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
    · unfold submodule_bound_of_finite_ring_bounds
      gcongr

end NumberFieldEmbeddings_1

end
