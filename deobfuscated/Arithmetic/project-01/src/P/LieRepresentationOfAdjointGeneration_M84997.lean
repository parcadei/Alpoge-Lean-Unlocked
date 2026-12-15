import P.EventuallyScaleEstimateOfLiftAndShadow_M37447
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.number_field_prime_condition_16
open Matrix Complex Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def ConjugatePeriodLattice (N : ℕ) (A B : Matrix ι ι ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
def lie_representation_of_adjoint_generation (N : ℕ) : Matrix ι ι ℤ →+* Matrix ι ι (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem integer_representation_apply (N : ℕ) (X : Matrix ι ι ℤ) (i j : ι) : lie_representation_of_adjoint_generation N X i j = X i j := rfl
theorem representation_transpose (N : ℕ) (X : Matrix ι ι ℤ) : lie_representation_of_adjoint_generation N Xᵀ = (lie_representation_of_adjoint_generation N X)ᵀ := rfl
theorem lie_representation_zsmul (N : ℕ) (n : ℤ) (X : Matrix ι ι ℤ) : lie_representation_of_adjoint_generation N (n • X) = (n : ZMod N) • lie_representation_of_adjoint_generation N X := by
  ext i j; rw [integer_representation_apply, Matrix.smul_apply, Matrix.smul_apply, integer_representation_apply]; simp
theorem conjugate_period_lattice_iff_local {N : ℕ} {A B : Matrix ι ι ℤ} : ConjugatePeriodLattice N A B ↔ lie_representation_of_adjoint_generation N A = lie_representation_of_adjoint_generation N B := by
  simp only [ConjugatePeriodLattice, ← Matrix.ext_iff, integer_representation_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub,
    sub_eq_zero]
omit [Fintype ι] [DecidableEq ι] in
theorem ConjugatePeriodLattice.integral_condition_of_dvd {N N' : ℕ} {A B : Matrix ι ι ℤ} (h : ConjugatePeriodLattice N' A B) (hd : N ∣ N') : ConjugatePeriodLattice N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 hd).trans (h i j)
theorem ConjugatePeriodLattice.exi_110 {N N' e : ℕ} {A B : Matrix ι ι ℤ} (h : ConjugatePeriodLattice N' A B) (hd : e * N ∣ N') {y : ι → ℂ}
    (hy : (N : ℂ) • y ∈ adjoint_orbit_functions ι) : ∃ v ∈ adjoint_orbit_functions ι, com_124 A *ᵥ y = com_124 B *ᵥ y + (e : ℂ) • v := by
  choose K hK using h.integral_condition_of_dvd hd
  have : A = B + ((e * N : ℕ) : ℤ) • Matrix.of K := by
    ext i j; have := hK i j; rw [Matrix.sub_apply] at this; rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply]; linarith
  refine ⟨_, smul_mul_vec_mem_of_integral (Matrix.of K) hy, ?_⟩
  rw [this, map_add, complexify_matrix_rat_smul_1, add_mulVec, smul_mulVec, smul_smul]; push_cast; rfl
theorem ConjugatePeriodLattice.complex_matrix_vector_shift {N N' : ℕ} {A B : Matrix ι ι ℤ} (h : ConjugatePeriodLattice N' A B) (hd : 2 * N ^ 2 ∣ N') {y : ι → ℂ}
    (hy : (N : ℂ) • y ∈ adjoint_orbit_functions ι) : ∃ v ∈ adjoint_orbit_functions ι, com_124 A *ᵥ y = com_124 B *ᵥ y + (2 * N : ℂ) • v := by
  simpa using h.exi_110 (e := 2 * N) (by rwa [mul_assoc, ← sq]) hy
theorem int_eq_zero_of_all_pos_dvd {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_abs_lt_dvd (h (a.natAbs + 1) (by omega)) (by push_cast; omega)
omit [Fintype ι] [DecidableEq ι] in
theorem vanish_of_conjugate_period_zeros {A B : Matrix ι ι ℤ} (h : ∀ N, 0 < N → ConjugatePeriodLattice N A B) : A = B := by
  ext i j; exact sub_eq_zero.1 (int_eq_zero_of_all_pos_dvd fun N hN => h N hN i j)

theorem automorphism_preserves_roots (σ : ℂ ≃+* ℂ) {N : ℕ} (hN : 0 < N) : ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) := by
  have : NeZero N := ⟨hN.ne'⟩
  have h := isPrimitiveRoot_exp N hN.ne'
  have e : ex (1 / N) = exp (2 * Real.pi * I / N) := by unfold ex; congr 1; ring
  obtain ⟨i, -, hi⟩ := h.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / N))) (by rw [← map_pow, e, h.pow_eq_one, map_one])
  exact ⟨i, by rw [← hi, ← e, ← zpow_natCast, ← ex_zpow]; congr 1; ring⟩
theorem map_ex_int_mul {σ : ℂ ≃+* ℂ} {a b : ℂ} (h : σ (ex a) = ex b) (j : ℤ) : σ (ex (j * a)) = ex (j * b) := by
  rw [ex_zpow, ex_zpow, map_zpow₀, h]
theorem zmod_eq_of_exponential_eq {N : ℕ} (hN : 0 < N) {a b : ℤ} (h : ex (a / N) = ex (b / N)) : (a : ZMod N) = b := by
  obtain ⟨n, hn⟩ := exp_ad_and_neg_eq h
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h2 : a = b + n * N := by
    have : (a : ℂ) = b + n * N := by field_simp at hn; linear_combination hn
    exact_mod_cast this
  simp [h2]

structure ThetaConjugacySystem (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ scale_eq_1 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) : Prop where
  cyclotomic_exponents_compatible : ∀ N N', 0 < N' → N ∣ N' → ConjugatePeriodLattice N (u N) (u N')
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧ ConjugatePeriodLattice N ((u N)ᵀ * Ω * u N) (k • Ω)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ adjoint_orbit_functions ι →
    σ (Θ y) = κ * scale_eq_1 (com_124 (u N') *ᵥ y)

variable {Ω : Matrix ι ι ℤ} {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ scale_eq_1 : (ι → ℂ) → ℂ} {σ : ℂ ≃+* ℂ}
  {u : ℕ → Matrix ι ι ℤ}

theorem ThetaConjugacySystem.exi_104 (h : ThetaConjugacySystem Ω σ Θ scale_eq_1 u) (D : ApproximateRootTranslations Ω χ' J' scale_eq_1) :
    ∃ w, ThetaConjugacySystem Ω σ.symm scale_eq_1 Θ w ∧ ∀ N, 0 < N → lie_representation_of_adjoint_generation N (w N) * lie_representation_of_adjoint_generation N (u N) = 1 ∧ lie_representation_of_adjoint_generation N (u N) * lie_representation_of_adjoint_generation N (w N) = 1 := by
  have : ∀ N, ∃ w, 0 < N → lie_representation_of_adjoint_generation N w * lie_representation_of_adjoint_generation N (u N) = 1 ∧ lie_representation_of_adjoint_generation N (u N) * lie_representation_of_adjoint_generation N w = 1 ∧
      ∃ k : ℤ, σ.symm (ex (1 / N)) = ex (k / N) ∧ ConjugatePeriodLattice N (wᵀ * Ω * w) (k • Ω) := fun N => by
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    obtain ⟨k, hk, hu⟩ := h.mul N hN
    obtain ⟨k', hk'⟩ := automorphism_preserves_roots σ.symm hN
    have h_le_515 : (k' : ZMod N) * k = 1 := by
      have := map_ex_int_mul hk k'
      rw [mul_one_div, ← hk', RingEquiv.apply_symm_apply] at this
      have := zmod_eq_of_exponential_eq hN (a := 1) (b := k' * k) (by push_cast; rw [this, mul_div_assoc])
      push_cast at this; exact this.symm
    rw [conjugate_period_lattice_iff_local, map_mul, map_mul, representation_transpose, lie_representation_zsmul] at hu
    have h_mem_2487 : lie_representation_of_adjoint_generation N Ω * lie_representation_of_adjoint_generation N Ω = -1 := by rw [← map_mul, D.form.sq]; simp
    have h1 : lie_representation_of_adjoint_generation N ((-k') • (Ω * ((u N)ᵀ * Ω))) * lie_representation_of_adjoint_generation N (u N) = 1 := by
      rw [lie_representation_zsmul, map_mul, map_mul, representation_transpose, smul_mul_assoc, mul_assoc, hu, mul_smul_comm, h_mem_2487, smul_smul]
      simp [h_le_515]
    refine ⟨_, fun _ => ⟨h1, mul_eq_one_comm.1 h1, k', hk', ?_⟩⟩
    replace h1 := mul_eq_one_comm.1 h1
    rw [conjugate_period_lattice_iff_local, map_mul, map_mul, representation_transpose, lie_representation_zsmul N k']
    generalize lie_representation_of_adjoint_generation N ((-k') • (Ω * ((u N)ᵀ * Ω))) = W at h1 ⊢
    calc Wᵀ * lie_representation_of_adjoint_generation N Ω * W = (k' : ZMod N) • (Wᵀ * ((k : ZMod N) • lie_representation_of_adjoint_generation N Ω) * W) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, h_le_515, one_smul]
      _ = (k' : ZMod N) • ((lie_representation_of_adjoint_generation N (u N) * W)ᵀ * lie_representation_of_adjoint_generation N Ω * (lie_representation_of_adjoint_generation N (u N) * W)) := by
          rw [← hu, transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [h1]; simp
  choose w hw using this
  obtain ⟨κ, hκ, wed_100⟩ := h.val
  refine ⟨w, ⟨fun N N' hN' hd => ?_, fun N hN => (hw N hN).2.2, σ.symm κ⁻¹, by simpa using hκ,
    fun N N' hN' hd y hy => ?_⟩, fun N hN => ⟨(hw N hN).1, (hw N hN).2.1⟩⟩
  · have hN := Nat.pos_of_dvd_of_pos hd hN'
    have h1 : ConjugatePeriodLattice N' (u N' * w N') 1 := conjugate_period_lattice_iff_local.2 (by simpa using (hw N' hN').2.1)
    have h2 := conjugate_period_lattice_iff_local.1 (h1.integral_condition_of_dvd hd)
    rw [map_mul, map_one, ← conjugate_period_lattice_iff_local.1 (h.cyclotomic_exponents_compatible N N' hN' hd)] at h2
    rw [conjugate_period_lattice_iff_local, ← mul_one (lie_representation_of_adjoint_generation N (w N)), ← h2, ← mul_assoc, (hw N hN).1, one_mul]
  · have h1 : ConjugatePeriodLattice N' (u N' * w N') 1 := conjugate_period_lattice_iff_local.2 (by simpa using (hw N' hN').2.1)
    obtain ⟨v, hv', e⟩ := h1.complex_matrix_vector_shift hd hy
    have := wed_100 N N' hN' hd _ (smul_mul_vec_mem_of_integral (w N') hy)
    rw [mulVec_mulVec, ← map_mul, e, map_one, one_mulVec, D.eve_101 hy hv'] at this
    apply σ.injective
    rw [map_mul, this]; simp [hκ]

theorem ThetaConjugacySystem.quadratic_phase_transform (h : ThetaConjugacySystem Ω σ Θ scale_eq_1 u) {N N' : ℕ} (hN' : 0 < N') (hd : 2 * N ^ 2 ∣ N') {x y : ι → ℂ}
    (hx : (N : ℂ) • x ∈ adjoint_orbit_functions ι) (hy : (N : ℂ) • y ∈ adjoint_orbit_functions ι) :
    σ (ex (-exists_integral_adjoint_separator Ω x y / 2)) = ex (-exists_integral_adjoint_separator Ω (com_124 (u N') *ᵥ x) (com_124 (u N') *ᵥ y) / 2) := by
  obtain ⟨k, hk, hu⟩ := h.mul N' hN'
  obtain ⟨v, wed_100, e⟩ := hu.complex_matrix_vector_shift hd hy
  obtain ⟨n, hn⟩ := adjoint_separator_integral Ω hx hy
  obtain ⟨n', hn'⟩ := adjoint_separator_integral 1 hx wed_100
  obtain ⟨c, hc⟩ := hd
  have h0 : (N' : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
  have hc' : (N' : ℂ) = 2 * N ^ 2 * c := by exact_mod_cast hc
  rw [separator_smul_left, separator_smul_right] at hn
  have h1 : -exists_integral_adjoint_separator Ω x y / 2 = (-(n * c) : ℤ) * (1 / N' : ℂ) := by
    push_cast; field_simp; rw [hc', ← hn]; ring
  rw [h1, map_ex_int_mul hk, quadratic_pairing_congruence, ← complexify_transpose_1, ← map_mul, ← map_mul, e, complexify_matrix_rat_smul_1, smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul]
  refine ex_eq_of_sub_even n' ?_
  simp only [exists_integral_adjoint_separator, map_one, one_mulVec, smul_dotProduct, smul_eq_mul] at hn' h1 ⊢
  linear_combination -k * h1 + hn'

def Bou_100 (Ω : Matrix ι ι ℤ) (J' : Matrix ι ι ℝ) (σ : ℂ ≃+* ℂ) (u : ℕ → Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ f' ∈ period_comparison_family Ω J', ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N N' : ℕ, N₀ ∣ N → 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ adjoint_orbit_functions ι →
    σ (f y) = f' (com_124 (u N') *ᵥ y) ∧ ∀ v ∈ adjoint_orbit_functions ι, f' (y + (2 * N : ℂ) • v) = f' y
theorem ThetaConjugacySystem.bounded_correspondence_of_neighborhood (h : ThetaConjugacySystem Ω σ Θ scale_eq_1 u) (D : ApproximateRootTranslations Ω χ' J' scale_eq_1) {x : ι → ℂ} (hx : bounded_ideal_neighborhood x) :
    Bou_100 Ω J' σ u (L Ω x Θ) := by
  obtain ⟨d, hd, hx⟩ := hx
  obtain ⟨κ, -, wed_100⟩ := h.val
  have hx' := smul_mul_vec_mem_of_integral (u (2 * d ^ 2)) hx
  refine ⟨κ • L Ω (com_124 (u (2 * d ^ 2)) *ᵥ x) scale_eq_1, Submodule.smul_mem _ _ (period_family_closed_under_translation D.form D.integral_of_derivation_valuation_bounds _), d, hd,
    fun N N' h1 h2 h3 y hy => ⟨?_, fun v wed_100 => ?_⟩⟩
  · obtain ⟨v, hv', e⟩ := (h.cyclotomic_exponents_compatible _ N' h2 ((Nat.mul_dvd_mul_left 2 (pow_dvd_pow_of_dvd h1 2)).trans h3)).complex_matrix_vector_shift dvd_rfl hx
    obtain ⟨n, hn⟩ := adjoint_separator_integral Ω hv' (smul_mul_vec_mem_of_integral (u N') hx)
    rw [translation_operator_apply, map_mul, h.quadratic_phase_transform h2 h3 (smul_mem_of_dvd h1 hx) hy,
      wed_100 N N' h2 h3 _ (by rw [smul_add]; exact add_mem hy (smul_mem_of_dvd h1 hx)), Pi.smul_apply, translation_operator_apply, e, ← add_assoc,
      mul_smul, D.theta_add_two_smul (nat_smul_mem_adjoint_orbit d hv'), ← mul_assoc (ex _) (ex _), ← determinant_product_equations_add, mulVec_add, smul_eq_mul, mul_left_comm]
    congr 2
    refine (ex_eq_of_sub_even n ?_).symm
    simp only [quadratic_pairing_add_left, separator_add_right, separator_smul_left, separator_smul_right] at hn ⊢
    linear_combination hn
  · obtain ⟨n, hn⟩ := adjoint_separator_integral Ω (smul_mem_of_dvd h1 hx') wed_100
    rw [Pi.smul_apply, Pi.smul_apply, translation_operator_apply, translation_operator_apply, add_right_comm,
      D.eve_101 (by rw [smul_add]; exact add_mem hy (smul_mem_of_dvd h1 hx')) wed_100]
    congr 2
    refine (ex_eq_of_sub_even n ?_).symm
    simp only [separator_add_right, separator_smul_left, separator_smul_right] at hn ⊢
    linear_combination hn
theorem bounded_correspondence_span {S : Set ((ι → ℂ) → ℂ)} (T : (ι → ℂ) → ι → ℂ) (hS : ∀ f ∈ S, Bou_100 Ω J' σ u fun y => f (T y))
    {f : (ι → ℂ) → ℂ} (hf : f ∈ Submodule.span ℂ S) : Bou_100 Ω J' σ u fun y => f (T y) := by
  induction hf using Submodule.span_induction with
  | mem f h => exact hS f h
  | zero => exact ⟨0, zero_mem _, 1, one_pos, by simp⟩
  | add f g _ _ h h' =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    obtain ⟨g', hg', N₁, h1, h'⟩ := h'
    refine ⟨f' + g', add_mem hf' hg', N₀ * N₁, by positivity, fun N N' a b c y hy => ?_⟩
    obtain ⟨p, q⟩ := h N N' ((Dvd.intro _ rfl).trans a) b c y hy
    obtain ⟨p', q'⟩ := h' N N' ((Dvd.intro_left _ rfl).trans a) b c y hy
    exact ⟨by simp only [Pi.add_apply, map_add, p, p'], fun v wed_100 => by simp only [Pi.add_apply, q v wed_100, q' v wed_100]⟩
  | smul c f _ h =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    refine ⟨σ c • f', Submodule.smul_mem _ _ hf', N₀, h0, fun N N' a b c y hy => ?_⟩
    obtain ⟨p, q⟩ := h N N' a b c y hy
    exact ⟨by simp only [Pi.smul_apply, smul_eq_mul, map_mul, p], fun v wed_100 => by simp only [Pi.smul_apply, q v wed_100]⟩

def GradedFractionGenerators (b : ℕ → Matrix ι ι ℤ) (t t' : ι → ℂ) : Prop :=
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N, 0 < N → N₀ ∣ N → t' - com_124 (b N) *ᵥ t ∈ adjoint_orbit_functions ι
theorem GradedFractionGenerators.add {b : ℕ → Matrix ι ι ℤ} {s s' t t' : ι → ℂ} (h : GradedFractionGenerators b s s') (h' : GradedFractionGenerators b t t') :
    GradedFractionGenerators b (s + t) (s' + t') := by
  obtain ⟨N₀, h0, h⟩ := h
  obtain ⟨N₁, h1, h'⟩ := h'
  refine ⟨N₀ * N₁, by positivity, fun N hN a => ?_⟩
  convert add_mem (h N hN ((Dvd.intro _ rfl).trans a)) (h' N hN ((Dvd.intro_left _ rfl).trans a)) using 1
  rw [mulVec_add]; abel
theorem exists_balanced_residue (a : ℤ) {N : ℕ} (hN : 0 < N) : ∃ r : ℤ, (N : ℤ) ∣ r - a ∧ 2 * |r| ≤ N := by
  have h0 : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 := Int.emod_nonneg a h0.ne'
  have h2 := Int.emod_lt_of_pos a h0
  have h3 := Int.emod_add_mul_ediv a N
  by_cases h : 2 * (a % N) ≤ N
  · exact ⟨a % N, ⟨-(a / N), by linarith⟩, by rwa [abs_of_nonneg h1]⟩
  · exact ⟨a % N - N, ⟨-(a / N) - 1, by linarith⟩, by rw [abs_of_neg (by linarith)]; linarith⟩

theorem ApproximateRootTranslations.continuous_at_gram_of_coordinates (D : ApproximateRootTranslations Ω χ J Θ) {b : ℕ → Matrix ι ι ℤ} (cyclotomic_exponents_compatible : ∀ N N', 0 < N' → N ∣ N' → ConjugatePeriodLattice N (b N) (b N'))
    {G : (ι → ℂ) → ℝ} (hG : Continuous G) (H : ∀ t t', bounded_ideal_neighborhood t → bounded_ideal_neighborhood t' → GradedFractionGenerators b t t' → ‖Θ t'‖ = G t)
    (exists_theta_mem_mul_with_smul_identity : ∀ t', bounded_ideal_neighborhood t' → ∃ t, bounded_ideal_neighborhood t ∧ GradedFractionGenerators b t t') : ∃ B, ∀ N, 0 < N → ConjugatePeriodLattice N B (b N) := by
  suffices h : ∀ i j, ∃ r : ℤ, ∀ N : ℕ, 0 < N → (N : ℤ) ∣ r - b N i j by
    choose B hB using h
    exact ⟨Matrix.of B, fun N hN i j => hB i j N hN⟩
  intro i j
  have A : ∃ K : ℕ, ∀ (N s : ℕ) (z : ι → ℤ), 0 < N → s * (K + 1) ≤ N → (∀ i, (N : ℤ) ∣ z i - b N i j * s) →
      (∀ i, 2 * |z i| ≤ N) → ∀ i, 4 * |z i| < N := by
    by_contra! h
    choose N s z hN hs hz hz' l hl using h
    have log_size_le : ∀ K, (0 : ℝ) < N K := fun K => by exact_mod_cast hN K
    let p : ℕ → ι → ℂ := fun K => (N K : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (z K)
    let t : ℕ → ι → ℂ := fun K => (N K : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j (s K))
    have hpq : ∀ K, bounded_ideal_neighborhood (p K) := fun K => (bounded_neighborhood_of_adjoint (integer_frequency_mem _)).hol_100 (hN K)
    have even_theta_relations_of_arithmetic_data : ∀ K, bounded_ideal_neighborhood (t K) := fun K => (bounded_neighborhood_of_adjoint (integer_frequency_mem _)).hol_100 (hN K)
    have hpn : ∀ K i, ‖p K i‖ = ((|z K i| : ℤ) : ℝ) / N K := fun K i => by
      simp [p, int_family_apply, div_eq_inv_mul]
    have hp1 : ∀ K, p K ∈ Metric.closedBall (0 : ι → ℂ) (1 / 2) := fun K => by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      have : (2 : ℝ) * ((|z K i| : ℤ) : ℝ) ≤ N K := by exact_mod_cast hz' K i
      rw [hpn, div_le_iff₀ (log_size_le K)]; linarith
    have hp2 : ∀ K, 1 / 4 ≤ ‖p K‖ := fun K => by
      refine le_trans ?_ (norm_le_pi_norm _ (l K))
      have : (N K : ℝ) ≤ 4 * ((|z K (l K)| : ℤ) : ℝ) := by exact_mod_cast hl K
      rw [hpn, le_div_iff₀ (log_size_le K)]; linarith
    have hgr : ∀ K, GradedFractionGenerators b (t K) (p K) := fun K => by
      have h0 : (N K : ℂ) ≠ 0 := by exact_mod_cast (hN K).ne'
      refine ⟨N K, hN K, fun N' hN' hd => ?_⟩
      obtain ⟨v, wed_100, e⟩ := (cyclotomic_exponents_compatible _ _ hN' hd).exi_110 (e := 1) (N := N K) (by simp) (y := t K)
        (by simp only [t, smul_inv_smul₀ h0]; exact integer_frequency_mem _)
      choose k hk using hz K
      have : p K - com_124 (b (N K)) *ᵥ t K = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k := by
        simp only [p, t]
        rw [mulVec_smul, complexify_matrix_mul_vec_eq, ← smul_sub, ← map_sub, inv_smul_eq_iff₀ h0, ← Int.cast_natCast (R := ℂ) (N K), ← complex_map_nsmul]
        congr 1; ext i; simpa using hk i
      convert add_mem (integer_frequency_mem k) wed_100 using 1
      rw [← this, e, Nat.cast_one, one_smul]; abel
    have ht : Tendsto t atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun K => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have h1 : (s K : ℝ) * (K + 1) ≤ N K := by exact_mod_cast hs K
      have h2 : (s K : ℝ) / N K ≤ 1 / (K + 1) := by rw [div_le_div_iff₀ (log_size_le K) (by positivity)]; linarith
      by_cases h : i = j
      · subst h; simpa [t, int_family_apply, div_eq_inv_mul] using h2
      · simp [t, int_family_apply, h]; positivity
    obtain ⟨q, hq, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ι → ℂ) (1 / 2)).tendsto_subseq hp1
    have rat_norm_inv_two_le_one : 1 / 4 ≤ ‖q‖ := ge_of_tendsto' hlim.norm fun K => hp2 _
    have hqr : arithmetic_compatibility_of_three_comparisons q := fun i =>
      tendsto_nhds_unique ((continuous_im.tendsto _).comp (tendsto_pi_nhds.1 hlim i))
        (tendsto_const_nhds.congr fun K => ((hpq (φ K)).commute_or_bounded_common_multiple i).symm)
    have tan_101 : q = 0 := by
      ext i
      obtain ⟨n, hn⟩ := D.period_coordinate_is_int hqr (fun y hy => by
        obtain ⟨x, hx, hxy⟩ := exists_theta_mem_mul_with_smul_identity y hy
        have h1 := ((D.integral_of_derivation_valuation_bounds.1.1.tendsto _).comp (hlim.const_add y)).norm
        have h2 := (hG.tendsto _).comp ((ht.comp hφ.tendsto_atTop).const_add x)
        rw [add_zero, ← H _ _ hx hy hxy] at h2
        exact tendsto_nhds_unique h1 (h2.congr fun K =>
          (H _ _ (hx.add (even_theta_relations_of_arithmetic_data _)) (hy.add (hpq _)) (hxy.add (hgr _))).symm)) i
      have h1 := (norm_le_pi_norm q i).trans (mem_closedBall_zero_iff.1 hq)
      rw [hn, norm_intCast] at h1
      have h2 : |n| < 1 := by
        have : ((|n| : ℤ) : ℝ) < 1 := by push_cast; linarith
        exact_mod_cast this
      rw [hn, Int.abs_lt_one_iff.1 h2]; simp
    rw [tan_101, norm_zero] at rat_norm_inv_two_le_one; linarith
  obtain ⟨K, A⟩ := A
  have B : ∀ N : ℕ, 0 < N → ∃ r ∈ Finset.Icc (-(K : ℤ)) K, (N : ℤ) ∣ r - b N i j := fun N hN => by
    have hN' : 0 < N * (K + 1) := by positivity
    choose r hr hr' using fun i => exists_balanced_residue (b (N * (K + 1)) i j) hN'
    have : ∀ s : ℕ, s ≤ N → ∀ i, 4 * (|r i| * s) < (N * (K + 1) : ℕ) := fun s => by
      induction s with
      | zero => intro _ i; simpa using hN
      | succ s ih =>
        intro hs i
        have := A _ (s + 1) (fun i => r i * (s + 1 : ℕ)) hN' (Nat.mul_le_mul_right _ hs)
          (fun i => by rw [← sub_mul]; exact (hr i).mul_right _) (fun i => by
            have h1 := ih (by omega) i
            have h2 := hr' i
            have h3 := abs_nonneg (r i)
            rw [abs_mul, Nat.abs_cast, Nat.cast_succ s]
            rcases s.eq_zero_or_pos with rfl | h
            · simpa using h2
            · have : (1 : ℤ) ≤ s := by exact_mod_cast h
              nlinarith) i
        rwa [abs_mul, Nat.abs_cast] at this
    have h1 := this N le_rfl i
    have h0 : (0 : ℤ) < N := by exact_mod_cast hN
    have h2 : |r i| ≤ K := by
      push_cast at h1
      by_contra! h
      nlinarith [abs_nonneg (r i)]
    refine ⟨r i, Finset.mem_Icc.2 (abs_le.1 h2), ?_⟩
    have h3 := cyclotomic_exponents_compatible N _ hN' (Dvd.intro _ rfl) i j
    have h4 := (Int.natCast_dvd_natCast.2 (Dvd.intro (K + 1) rfl : N ∣ _)).trans (hr i)
    have := dvd_sub h4 h3
    rwa [Matrix.sub_apply, sub_sub_sub_cancel_right] at this
  by_contra! h
  choose N hN hN' using h
  have hp : 0 < ∏ r ∈ Finset.Icc (-(K : ℤ)) K, N r := Finset.prod_pos fun r _ => hN r
  obtain ⟨r, hr, h⟩ := B _ hp
  have hd := Finset.dvd_prod_of_mem N hr
  apply hN' r
  have := dvd_sub ((Int.natCast_dvd_natCast.2 hd).trans h) (cyclotomic_exponents_compatible _ _ hp hd i j)
  rwa [Matrix.sub_apply, sub_sub_sub_cancel_right] at this

end SiegelGeometry.number_field_prime_condition_16
