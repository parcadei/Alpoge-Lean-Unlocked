module
public import P.PeriodCoordinateLocus_M72827
public import P.FiniteGeneratorsLocalizationLift_M21600
public import P.SquareZeroLiftAlgebraMap_M35192
public import P.MatrixFunctionBoundHolds_M63911

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Filter Topology

variable {g : ℕ}

open Classical in
private def extend_period_function {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : Der_100 g M}
    (f : period_coordinate_locus M τ b → ℂ) : (Fin g → ℂ) → ℂ :=
  fun w => if h : w ∈ period_coordinate_locus M τ b then f ⟨w, h⟩ else 0

private theorem exists_analytic_theta_extension (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel_1 τ)
    (b : Der_100 g M) {f : period_coordinate_locus M τ b → ℂ} (hf : f ∈ period_function_algebra M τ b) :
    ∃ (N : ℕ) (F : (Fin g → ℂ) → ℂ), AnalyticOnNhd ℂ F Set.univ ∧
      ∀ z : period_coordinate_locus M τ b, the_102 M τ z b ^ N * f z = F z := by
  have hθ := matrix_function_bound_holds g M τ hτ b
  unfold period_function_algebra at hf
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨c, rfl⟩ := hy
    refine ⟨1, fun z => the_102 M τ z c, matrix_function_bound_holds g M τ hτ c, fun z => ?_⟩
    have hz : the_102 M τ z b ≠ 0 := z.2
    simp only [theta_coordinate_function, pow_one]
    exact mul_div_cancel₀ _ hz
  | algebraMap r =>
    exact ⟨0, fun _ => r, analyticOnNhd_const, fun z => by simp⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨N₁, F₁, hF₁, e₁⟩ := h₁
    obtain ⟨N₂, F₂, hF₂, e₂⟩ := h₂
    refine ⟨N₁ + N₂, fun z => the_102 M τ z b ^ N₂ * F₁ z +
      the_102 M τ z b ^ N₁ * F₂ z, ((hθ.pow N₂).mul hF₁).add ((hθ.pow N₁).mul hF₂),
      fun z => ?_⟩
    simp only [Pi.add_apply]
    rw [← e₁ z, ← e₂ z]
    ring
  | mul f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨N₁, F₁, hF₁, e₁⟩ := h₁
    obtain ⟨N₂, F₂, hF₂, e₂⟩ := h₂
    refine ⟨N₁ + N₂, fun z => F₁ z * F₂ z, hF₁.mul hF₂, fun z => ?_⟩
    simp only [Pi.mul_apply]
    rw [← e₁ z, ← e₂ z]
    ring

private theorem period_function_algebra_is_domain (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel_1 τ)
    (b : Der_100 g M) (z₀ : period_coordinate_locus M τ b) : IsDomain (period_function_algebra M τ b) := by
  have hθ := matrix_function_bound_holds g M τ hτ b
  have : Nontrivial (period_function_algebra M τ b) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have := congrArg (fun f : period_function_algebra M τ b => (f : period_coordinate_locus M τ b → ℂ) z₀) h
    simp at this
  have : NoZeroDivisors (period_function_algebra M τ b) := by
    refine ⟨fun {f₁ f₂} h12 => ?_⟩
    by_contra eva_108
    push Not at eva_108
    obtain ⟨h1, h2⟩ := eva_108
    obtain ⟨y, hy⟩ : ∃ y : period_coordinate_locus M τ b, (f₂ : period_coordinate_locus M τ b → ℂ) y ≠ 0 := by
      by_contra szp_100
      push Not at szp_100
      exact h2 (Subtype.ext (funext szp_100))
    obtain ⟨N, F, hF, upper_half_plane_twist⟩ := exists_analytic_theta_extension M τ hτ b f₁.2
    obtain ⟨N', G, hG, h_loc_16674⟩ := exists_analytic_theta_extension M τ hτ b f₂.2
    have height_bound_prod : ∀ w, the_102 M τ w b * F w * G w = 0 := by
      intro w
      by_cases hw : the_102 M τ w b = 0
      · simp [hw]
      · have hfh : (f₁ : period_coordinate_locus M τ b → ℂ) ⟨w, hw⟩ * (f₂ : period_coordinate_locus M τ b → ℂ) ⟨w, hw⟩
            = 0 := by
          have := congrArg
            (fun k : period_function_algebra M τ b => (k : period_coordinate_locus M τ b → ℂ) ⟨w, hw⟩) h12
          simpa using this
        have e1 := upper_half_plane_twist ⟨w, hw⟩
        have e2 := h_loc_16674 ⟨w, hw⟩
        simp only at e1 e2
        rw [← e1, ← e2]
        calc _ = the_102 M τ w b * the_102 M τ w b ^ N * the_102 M τ w b ^ N' *
              ((f₁ : period_coordinate_locus M τ b → ℂ) ⟨w, hw⟩ * (f₂ : period_coordinate_locus M τ b → ℂ) ⟨w, hw⟩) := by
              ring
          _ = 0 := by rw [hfh, mul_zero]
    have h_loc_7876 : G y ≠ 0 := by
      rw [← h_loc_16674 y]
      exact mul_ne_zero (pow_ne_zero _ y.2) hy
    have h_loc_19040 : ∀ᶠ w in 𝓝 (y : Fin g → ℂ), G w ≠ 0 :=
      (hG y (Set.mem_univ _)).continuousAt.eventually_ne h_loc_7876
    have house_zero_2 : (fun w => the_102 M τ w b * F w) =ᶠ[𝓝 (y : Fin g → ℂ)] 0 := by
      filter_upwards [h_loc_19040] with w hw
      exact (mul_eq_zero.mp (height_bound_prod w)).resolve_right hw
    have szp_100 := (hθ.mul hF).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) house_zero_2
    apply h1
    apply Subtype.ext
    funext z
    have hz : the_102 M τ z b ≠ 0 := z.2
    have h0 := szp_100 (Set.mem_univ (z : Fin g → ℂ))
    simp only [Pi.zero_apply] at h0
    have h_loc_4150 : F z = 0 := (mul_eq_zero.mp h0).resolve_left hz
    have e := upper_half_plane_twist z
    rw [h_loc_4150] at e
    simpa using (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hz)
  exact NoZeroDivisors.to_isDomain _

private theorem is_open_period_coordinate_locus (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel_1 τ)
    (b : Der_100 g M) : IsOpen (period_coordinate_locus M τ b) :=
  isOpen_ne_fun (f := fun z => the_102 M τ z b) (g := fun _ => (0 : ℂ))
    (continuousOn_univ.mp (matrix_function_bound_holds g M τ hτ b).continuousOn) continuous_const

private theorem coordinate_extension_apply {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : Der_100 g M}
    (f : period_coordinate_locus M τ b → ℂ) (z : period_coordinate_locus M τ b) : extend_period_function f z = f z := by
  simp [extend_period_function, z.2]

private theorem period_coordinate_map_add {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : Der_100 g M}
    (f f' : period_coordinate_locus M τ b → ℂ) : extend_period_function (f + f') = extend_period_function f + extend_period_function f' := by
  funext w
  simp only [extend_period_function, Pi.add_apply]
  split_ifs <;> simp

private theorem period_coordinate_map_mul {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : Der_100 g M}
    (f f' : period_coordinate_locus M τ b → ℂ) : extend_period_function (f * f') = extend_period_function f * extend_period_function f' := by
  funext w
  simp only [extend_period_function, Pi.mul_apply]
  split_ifs <;> simp

private theorem period_restriction_smul {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : Der_100 g M}
    (r : ℂ) (f : period_coordinate_locus M τ b → ℂ) : extend_period_function (r • f) = r • extend_period_function f := by
  funext w
  simp only [extend_period_function, Pi.smul_apply]
  split_ifs <;> simp

private theorem period_locus_extension {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    {b : Der_100 g M} (f : period_coordinate_locus M τ b → ℂ) (F : (Fin g → ℂ) → ℂ)
    (hF : ∀ w (hw : w ∈ period_coordinate_locus M τ b), f ⟨w, hw⟩ = F w) {z : Fin g → ℂ}
    (hz : z ∈ period_coordinate_locus M τ b) : extend_period_function f =ᶠ[𝓝 z] F := by
  filter_upwards [(is_open_period_coordinate_locus M τ hτ b).mem_nhds hz] with w hw
  simp [extend_period_function, hw, hF w hw]

private theorem analytic_at_period_locus {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    {b : Der_100 g M} {f : period_coordinate_locus M τ b → ℂ} (hf : f ∈ period_function_algebra M τ b)
    {z : Fin g → ℂ} (hz : z ∈ period_coordinate_locus M τ b) : AnalyticAt ℂ (extend_period_function f) z := by
  unfold period_function_algebra at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨c, rfl⟩ := hf
    have hA : AnalyticAt ℂ (fun w => the_102 M τ w c / the_102 M τ w b) z :=
      ((matrix_function_bound_holds g M τ hτ c) z (Set.mem_univ z)).div
        ((matrix_function_bound_holds g M τ hτ b) z (Set.mem_univ z)) hz
    exact hA.congr (period_locus_extension hτ _ _ (fun w hw => rfl) hz).symm
  | algebraMap r =>
    exact (analyticAt_const (v := r)).congr
      (period_locus_extension hτ _ _ (fun w hw => by simp) hz).symm
  | add f f' _ _ hf hf' => rw [period_coordinate_map_add]; exact hf.add hf'
  | mul f f' _ _ hf hf' => rw [period_coordinate_map_mul]; exact hf.mul hf'

private def period_coordinate_operator {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : Der_100 g M}
    (k : Fin g) (f : period_coordinate_locus M τ b → ℂ) : period_coordinate_locus M τ b → ℂ :=
  fun z => fderiv ℂ (extend_period_function f) z (Pi.single k 1)

private theorem eval_theta_coordinate {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {b : Der_100 g M} (P : MvPolynomial (Der_100 g M) ℂ) (z : period_coordinate_locus M τ b) :
    aeval (theta_coordinate_function M τ b) P z =
      eval (fun a => the_102 M τ z a / the_102 M τ z b) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, theta_coordinate_function]

private theorem theta_ratio_derivative_local {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    {b : Der_100 g M}
    (hP : ∀ (c : Der_100 g M) (k : Fin g), ∃ P : MvPolynomial (Der_100 g M) ℂ,
      ∀ z, the_102 M τ z b ≠ 0 →
        fderiv ℂ (fun w => the_102 M τ w c / the_102 M τ w b) z (Pi.single k 1) =
          eval (fun a => the_102 M τ z a / the_102 M τ z b) P)
    (k : Fin g) {f : period_coordinate_locus M τ b → ℂ} (hf : f ∈ period_function_algebra M τ b) :
    period_coordinate_operator k f ∈ period_function_algebra M τ b := by
  unfold period_function_algebra at hf ⊢
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨c, rfl⟩ := hf
    obtain ⟨P, hPc⟩ := hP c k
    have h : period_coordinate_operator k (theta_coordinate_function M τ b c) = aeval (theta_coordinate_function M τ b) P := by
      funext z
      rw [period_coordinate_operator, (period_locus_extension hτ _
        (fun w => the_102 M τ w c / the_102 M τ w b) (fun w hw => rfl) z.2).fderiv_eq,
        hPc z z.2, eval_theta_coordinate]
    rw [h, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  | algebraMap r =>
    have h : period_coordinate_operator k (algebraMap ℂ (period_coordinate_locus M τ b → ℂ) r) = 0 := by
      funext z
      rw [period_coordinate_operator, (period_locus_extension hτ _ (fun _ => r) (fun w hw => by simp)
        z.2).fderiv_eq]
      simp
    rw [h]
    exact zero_mem _
  | add f f' hf hf' h_arg_10129 h_arg_14603 =>
    have h : period_coordinate_operator k (f + f') = period_coordinate_operator k f + period_coordinate_operator k f' := by
      funext z
      simp only [period_coordinate_operator, Pi.add_apply, period_coordinate_map_add]
      rw [fderiv_add (analytic_at_period_locus hτ hf z.2).differentiableAt
        (analytic_at_period_locus hτ hf' z.2).differentiableAt]
      rfl
    rw [h]
    exact add_mem h_arg_10129 h_arg_14603
  | mul f f' hf hf' h_arg_10129 h_arg_14603 =>
    have h : period_coordinate_operator k (f * f') = f * period_coordinate_operator k f' + f' * period_coordinate_operator k f := by
      funext z
      simp only [period_coordinate_operator, Pi.add_apply, Pi.mul_apply, period_coordinate_map_mul]
      rw [fderiv_mul (analytic_at_period_locus hτ hf z.2).differentiableAt
        (analytic_at_period_locus hτ hf' z.2).differentiableAt]
      simp [coordinate_extension_apply]
    rw [h]
    exact add_mem (mul_mem hf h_arg_14603) (mul_mem hf' h_arg_10129)

private def theta_ratio_derivative_condition (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel_1 τ)
    (b : Der_100 g M)
    (hP : ∀ (c : Der_100 g M) (k : Fin g), ∃ P : MvPolynomial (Der_100 g M) ℂ,
      ∀ z, the_102 M τ z b ≠ 0 →
        fderiv ℂ (fun w => the_102 M τ w c / the_102 M τ w b) z (Pi.single k 1) =
          eval (fun a => the_102 M τ z a / the_102 M τ z b) P)
    (k : Fin g) : Derivation ℂ (period_function_algebra M τ b) (period_function_algebra M τ b) :=
  Derivation.mk'
    { toFun := fun f => ⟨period_coordinate_operator k f, theta_ratio_derivative_local hτ hP k f.2⟩
      map_add' := fun f f' => by
        ext z
        change fderiv ℂ (extend_period_function (f + f' : period_coordinate_locus M τ b → ℂ)) z (Pi.single k 1) = _
        rw [period_coordinate_map_add, fderiv_add (analytic_at_period_locus hτ f.2 z.2).differentiableAt
          (analytic_at_period_locus hτ f'.2 z.2).differentiableAt]
        rfl
      map_smul' := fun r f => by
        ext z
        change fderiv ℂ (extend_period_function (r • f : period_coordinate_locus M τ b → ℂ)) z (Pi.single k 1) = _
        rw [period_restriction_smul,
          fderiv_const_smul (analytic_at_period_locus hτ f.2 z.2).differentiableAt]
        rfl }
    fun f f' => by
      ext z
      change fderiv ℂ (extend_period_function (f * f' : period_coordinate_locus M τ b → ℂ)) z (Pi.single k 1) = _
      rw [period_coordinate_map_mul, fderiv_mul (analytic_at_period_locus hτ f.2 z.2).differentiableAt
        (analytic_at_period_locus hτ f'.2 z.2).differentiableAt]
      simp [coordinate_extension_apply, period_coordinate_operator]

private theorem theta_ratio_derivative_chart (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel_1 τ)
    (b : Der_100 g M)
    (hP : ∀ (c : Der_100 g M) (k : Fin g), ∃ P : MvPolynomial (Der_100 g M) ℂ,
      ∀ z, the_102 M τ z b ≠ 0 →
        fderiv ℂ (fun w => the_102 M τ w c / the_102 M τ w b) z (Pi.single k 1) =
          eval (fun a => the_102 M τ z a / the_102 M τ z b) P)
    (k : Fin g) (c : Der_100 g M) (z : period_coordinate_locus M τ b) :
    ((theta_ratio_derivative_condition M τ hτ b hP k
      ⟨theta_coordinate_function M τ b c, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : period_function_algebra M τ b) :
        period_coordinate_locus M τ b → ℂ) z =
      fderiv ℂ (fun w => the_102 M τ w c / the_102 M τ w b) z (Pi.single k 1) := by
  change fderiv ℂ (extend_period_function (theta_coordinate_function M τ b c)) z (Pi.single k 1) = _
  rw [(period_locus_extension hτ _
    (fun w => the_102 M τ w c / the_102 M τ w b) (fun w hw => rfl) z.2).fderiv_eq]

private theorem sub_eval_mem_span_1 {n : Type*} (c : n → ℂ) (P : MvPolynomial n ℂ) :
    P - C (eval c P) ∈ Ideal.span (Set.range fun j => (X j - C (c j) : MvPolynomial n ℂ)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    have h : P + Q - C (eval c (P + Q)) = (P - C (eval c P)) + (Q - C (eval c Q)) := by
      simp only [map_add]; ring
    rw [h]
    exact add_mem hP hQ
  | mul_X P j hP =>
    have hX : (X j - C (c j) : MvPolynomial n ℂ) ∈
        Ideal.span (Set.range fun j => (X j - C (c j) : MvPolynomial n ℂ)) :=
      Ideal.subset_span ⟨j, rfl⟩
    have h : P * X j - C (eval c (P * X j)) =
        P * (X j - C (c j)) + C (c j) * (P - C (eval c P)) := by
      simp only [eval_X, map_mul]; ring
    rw [h]
    exact add_mem (Ideal.mul_mem_left _ _ hX) (Ideal.mul_mem_left _ _ hP)

private theorem localized_coordinate_ideal {C : Type*} [CommRing C] [Algebra ℂ C] {n : Type*}
    (p : Ideal C) [p.IsPrime] (x : n → C) (c : n → ℂ)
    (hxc : ∀ j, x j - algebraMap ℂ C (c j) ∈ p) (u : C) (hu : u ∉ p)
    (het : (MvPolynomial.aeval (fun i ↦ algebraMap C (Localization.Away u) (x i)) :
        MvPolynomial n ℂ →ₐ[ℂ] Localization.Away u).toRingHom.Etale) :
    IsLocalRing.maximalIdeal (Localization.AtPrime p) =
      Ideal.span (Set.range fun j =>
        algebraMap C (Localization.AtPrime p) (x j - algebraMap ℂ C (c j))) := by
  classical
  let pair_eq_code_of_equality : MvPolynomial n ℂ →+* C := (MvPolynomial.aeval x).toRingHom
  have eq_zero_of_rat_mul_integral : ∀ j, pair_eq_code_of_equality (X j - MvPolynomial.C (c j)) = x j - algebraMap ℂ C (c j) := by
    intro j; simp [pair_eq_code_of_equality]
  set J : Ideal (MvPolynomial n ℂ) :=
    Ideal.span (Set.range fun j => (X j - MvPolynomial.C (c j) : MvPolynomial n ℂ)) with blo_104
  have h_le_8361 : J ≤ p.comap pair_eq_code_of_equality := Ideal.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    change pair_eq_code_of_equality _ ∈ p
    rw [eq_zero_of_rat_mul_integral]; exact hxc j)
  have h_le_6852 : p.comap pair_eq_code_of_equality = J := by
    refine le_antisymm (fun P hP => ?_) h_le_8361
    have h1 := sub_eval_mem_span_1 c P
    have h2 : MvPolynomial.C (eval c P) ∈ p.comap pair_eq_code_of_equality := by
      have := sub_mem hP (h_le_8361 h1); simpa using this
    have h3 : eval c P = 0 := by
      by_contra eva_108
      apply (inferInstance : p.IsPrime).ne_top
      have h4 : pair_eq_code_of_equality (MvPolynomial.C (eval c P)) ∈ p := h2
      rw [show pair_eq_code_of_equality (MvPolynomial.C (eval c P)) = algebraMap ℂ C (eval c P) by simp [pair_eq_code_of_equality]]
        at h4
      exact Ideal.eq_top_of_isUnit_mem _ h4 ((IsUnit.mk0 _ eva_108).map _)
    simpa [h3] using h1
  let L := Localization.Away u
  let S := Localization.AtPrime p
  have hle : Submonoid.powers u ≤ p.primeCompl := Submonoid.powers_le.mpr hu
  let : Algebra L S :=
    IsLocalization.localizationAlgebraOfSubmonoidLe L S (Submonoid.powers u) p.primeCompl hle
  have : IsScalarTower C L S :=
    IsLocalization.localization_isScalarTower_of_submonoid_le L S _ _ hle
  have : IsLocalization ((p.primeCompl).map (algebraMap C L)) S :=
    IsLocalization.isLocalization_of_submonoid_le L S _ _ hle
  let fL : MvPolynomial n ℂ →+* L :=
    (MvPolynomial.aeval (fun i ↦ algebraMap C L (x i)) : MvPolynomial n ℂ →ₐ[ℂ] L).toRingHom
  let : Algebra (MvPolynomial n ℂ) L := fL.toAlgebra
  have : Algebra.Etale (MvPolynomial n ℂ) L := het
  let : Algebra (MvPolynomial n ℂ) S := ((algebraMap L S).comp fL).toAlgebra
  have : IsScalarTower (MvPolynomial n ℂ) L S := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FormallyUnramified L S :=
    Algebra.FormallyUnramified.of_isLocalization ((p.primeCompl).map (algebraMap C L))
  have : Algebra.FormallyUnramified (MvPolynomial n ℂ) S :=
    Algebra.FormallyUnramified.comp _ L _
  have : Algebra.EssFiniteType L S :=
    Algebra.EssFiniteType.of_isLocalization _ ((p.primeCompl).map (algebraMap C L))
  have : Algebra.EssFiniteType (MvPolynomial n ℂ) S := Algebra.EssFiniteType.comp _ L _
  have bracket_cartan_lowering : algebraMap (MvPolynomial n ℂ) S = (algebraMap C S).comp pair_eq_code_of_equality := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change algebraMap L S (fL (MvPolynomial.C a)) = algebraMap C S (pair_eq_code_of_equality (MvPolynomial.C a))
      simp only [fL, pair_eq_code_of_equality, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      rw [IsScalarTower.algebraMap_apply ℂ C L, ← IsScalarTower.algebraMap_apply C L S]
    · intro i
      change algebraMap L S (fL (X i)) = algebraMap C S (pair_eq_code_of_equality (X i))
      simp only [fL, pair_eq_code_of_equality, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      rw [← IsScalarTower.algebraMap_apply C L S]
  have : (p.comap pair_eq_code_of_equality).IsPrime := Ideal.comap_isPrime pair_eq_code_of_equality p
  let derivation_order_submodule := Localization.AtPrime (p.comap pair_eq_code_of_equality)
  let φ : derivation_order_submodule →+* S := Localization.localRingHom (p.comap pair_eq_code_of_equality) p pair_eq_code_of_equality rfl
  let : Algebra derivation_order_submodule S := φ.toAlgebra
  have : IsLocalHom (algebraMap derivation_order_submodule S) := Localization.isLocalHom_localRingHom (p.comap pair_eq_code_of_equality) p pair_eq_code_of_equality rfl
  have : IsScalarTower (MvPolynomial n ℂ) derivation_order_submodule S := IsScalarTower.of_algebraMap_eq (fun P => by
    change algebraMap _ S P = φ (algebraMap _ derivation_order_submodule P)
    rw [Localization.localRingHom_to_map, bracket_cartan_lowering]; rfl)
  have : Algebra.FormallyUnramified derivation_order_submodule S :=
    Algebra.FormallyUnramified.of_restrictScalars (MvPolynomial n ℂ) derivation_order_submodule S
  have : Algebra.EssFiniteType derivation_order_submodule S := Algebra.EssFiniteType.of_comp (MvPolynomial n ℂ) derivation_order_submodule S
  have hmax := Algebra.FormallyUnramified.map_maximalIdeal (R := derivation_order_submodule) (S := S)
  change IsLocalRing.maximalIdeal S = _
  rw [← hmax, ← IsLocalization.AtPrime.map_eq_maximalIdeal (p.comap pair_eq_code_of_equality) derivation_order_submodule, Ideal.map_map,
    ← IsScalarTower.algebraMap_eq, h_le_6852, blo_104, Ideal.map_span, ← Set.range_comp]
  refine congrArg Ideal.span (congrArg Set.range (funext fun j => ?_))
  simp only [Function.comp_apply, bracket_cartan_lowering, RingHom.comp_apply, eq_zero_of_rat_mul_integral]
  rfl

private theorem theta_ratio_derivative_algebraic (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel_1 τ)
    (b : Der_100 g M)
    (hP : ∀ (c : Der_100 g M) (k : Fin g), ∃ P : MvPolynomial (Der_100 g M) ℂ,
      ∀ z, the_102 M τ z b ≠ 0 →
        fderiv ℂ (fun w => the_102 M τ w c / the_102 M τ w b) z (Pi.single k 1) =
          eval (fun a => the_102 M τ z a / the_102 M τ z b) P)
    (trace_bound_of_entry_bounds : Algebra.trdeg ℂ (period_function_algebra M τ b) ≤ Fintype.card (Fin g))
    (z₀ : period_coordinate_locus M τ b) (I : Fin g → Der_100 g M)
    (blo_104 : derivation_rank_coordinate M τ b I z₀ ≠ 0) : period_coordinate_rank_condition M τ b z₀ I := by
  classical
  have := period_function_algebra_is_domain M τ hτ b z₀
  let φ : period_function_algebra M τ b →ₐ[ℂ] FractionRing (period_function_algebra M τ b) :=
    IsScalarTower.toAlgHom ℂ _ _
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  let D := theta_ratio_derivative_condition M τ hτ b hP
  let x : Fin g → period_function_algebra M τ b := fun j =>
    ⟨theta_coordinate_function M τ b (I j), Algebra.subset_adjoin ⟨I j, rfl⟩⟩
  let t : period_function_algebra M τ b := (Matrix.of fun a j => D a (x j)).det
  let ev : period_function_algebra M τ b →+* ℂ :=
    (Pi.evalRingHom (fun _ : period_coordinate_locus M τ b => ℂ) z₀).comp (period_function_algebra M τ b).val.toRingHom
  have exc_101 : ev t = derivation_rank_coordinate M τ b I z₀ := by
    rw [RingHom.map_det, derivation_rank_coordinate, ← Matrix.det_transpose]
    congr 1
    ext j k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply]
    exact theta_ratio_derivative_chart M τ hτ b hP k (I j) z₀
  have ht : t ≠ 0 := fun h => blo_104 (by rw [← exc_101, h, map_zero])
  let d : Fin g → Derivation ℂ (FractionRing (period_function_algebra M τ b))
      (FractionRing (period_function_algebra M τ b)) :=
    fun a => w_arith.AnalyticHypotheses.Derivation.extend_derivation_1 (D a)
  have hd : ∀ a y, d a (φ y) = φ (D a y) := fun a y =>
    w_arith.AnalyticHypotheses.Derivation.square_zero_lift_algebra_map (D a) y
  let s : Set (period_function_algebra M τ b) := Subtype.val ⁻¹' Set.range (theta_coordinate_function M τ b)
  have hfin : s.Finite := (Set.finite_range _).preimage Subtype.val_injective.injOn
  have hgen : Algebra.adjoin ℂ s = ⊤ := Algebra.adjoin_adjoin_coe_preimage
  have hφt : φ t ≠ 0 := fun h => ht (hφ (by rw [h, map_zero]))
  have h_mem_2311 : ∀ y, φ y ∈ Algebra.adjoin ℂ (insert (φ t)⁻¹ (φ '' s)) := by
    intro y
    refine Algebra.adjoin_mono (Set.subset_insert _ _) ?_
    rw [← AlgHom.map_adjoin, hgen]
    exact ⟨y, Algebra.mem_top, rfl⟩
  have dif_105 : (φ t)⁻¹ * (Matrix.of fun a j => d a (φ (x j))).det = 1 := by
    have : (Matrix.of fun a j => d a (φ (x j))) =
        (φ : period_function_algebra M τ b →+* FractionRing (period_function_algebra M τ b)).mapMatrix
          (Matrix.of fun a j => D a (x j)) := by
      ext a j
      simp [hd]
    rw [this, ← RingHom.map_det]
    exact inv_mul_cancel₀ hφt
  obtain ⟨a, ha, het⟩ := CoordinateRings.finite_generators_localization_lift (K := ℂ) φ hφ s hfin
    hgen t (φ t)⁻¹ (mul_inv_cancel₀ hφt) x d (φ t)⁻¹
    (Algebra.subset_adjoin (Set.mem_insert _ _)) dif_105 (fun y _ a => by rw [hd]; exact h_mem_2311 _) trace_bound_of_entry_bounds
  refine localized_coordinate_ideal (period_point_ideal M τ b z₀) x
    (fun j => theta_coordinate_function M τ b (I j) z₀) (fun j => ?_) _ ?_ het
  · change ev _ = 0
    simp [ev, x]
  · change ev _ ≠ 0
    rw [map_mul, exc_101]
    simpa [ev] using mul_ne_zero ha blo_104

theorem analytic_polynomial_matrix_criterion : period_coordinate_rank_of_nonvanishing := by
  intro h_loc_4808 h_loc_8922 g
  obtain ⟨M₁, hM₁, hD⟩ := h_loc_4808 g
  obtain ⟨M₂, hM₂, hT⟩ := h_loc_8922 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hdvd τ hτ b z₀ I blo_104 => ?_⟩
  exact theta_ratio_derivative_algebraic M τ hτ b (hD M hM (dvd_trans (dvd_mul_right _ _) hdvd) τ hτ b)
    (hT M hM (dvd_trans (dvd_mul_left _ _) hdvd) τ hτ b) z₀ I blo_104

end w_arith.AbelianHeights_1
