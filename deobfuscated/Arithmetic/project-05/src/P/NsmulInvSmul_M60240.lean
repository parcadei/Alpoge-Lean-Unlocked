import Mathlib.Data.Rat.Star
import P.ExistsThetaWithPeriods_M17047
import P.FormallyEtaleDerivationExtension_M22665

section
open ExplicitBounds_1.SchemeDifferential_1
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.TorsionPhasePermutation

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω Ω' H N : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
  {G : AddSubgroup ((Fin g → ℂ) × period_coordinate_space (Fin g))} {ϑ : (Fin g → ℂ) → paired_residue_indices (Fin g) 4 → ℂ}

noncomputable def matrix_real_bilinear_form (H : Matrix (Fin g) (Fin g) ℂ) :
    LinearMap.BilinForm ℝ (Fin g → ℂ) :=
  LinearMap.mk₂ ℝ (fun a b => (period_pairing_1 H a b).im) (fun _ _ _ => by
    simp [period_pairing_1, mulVec_add])
    (fun _ _ _ => by simp [period_pairing_1, mulVec_smul]) (fun _ _ _ => by
      simp [period_pairing_1]) fun _ _ _ => by simp [period_pairing_1]

theorem positive_definite_and_integral_pairing (h : ConjugatePeriodLattices Ω σ Λ (period_lattice_1 g) G)
    (t : HermitianThetaLaw Λ H ϑ)
    (k : ∀ z a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (theta_period_value 4 Ω a b)) = c • ϑ z) :
    H.PosDef ∧ ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, matrix_real_bilinear_form H l l' = n := by
  obtain ⟨c₀, h₀⟩ := k 0 0 (zero_mem _)
  have x0 : c₀ • ϑ 0 ≠ 0 := fun e => (theta_projective_addition_law h.sg).ne 0 (funext fun b => by
    simpa using congrFun (h₀.trans e) b)
  obtain ⟨a1, a2, a3⟩ := t.theta_period_form_properties h.exists_kernel_vector_or_bounded_multiplier fun e => x0 (by simp [e])
  refine ⟨a1.posDef_iff_isUnit.2 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero H.mulVecLin).2 fun v wed_100 => ?_)), a2⟩
  obtain ⟨L, l1, exists_square_decomposition_of_quartic⟩ := exists_theta_projective_lattice_embedding h.sg
  have m : ∀ r : ℝ, r • v ∈ Λ := fun r => by
    obtain ⟨a, ha⟩ := h.left (r • v)
    obtain ⟨c, hc⟩ := k _ _ ha
    rw [← zero_add (r • v), a3 _ (by rw [mulVec_smul, show H *ᵥ v = 0 from wed_100, smul_zero]),
      ← inv_smul_smul₀ (left_ne_zero_of_smul x0) (ϑ 0), ← h₀, smul_smul] at hc
    have e : theta_period_value 4 Ω a = σ.symm (c * c₀⁻¹) • theta_period_value 4 Ω 0 :=
      funext fun b => σ.injective (by
      simpa using congrFun hc b)
    rw [h.sg.theta_eq_phase_smul,
      h.sg.theta_eq_phase_smul, smul_smul,
      ← eq_inv_smul_iff₀ (complex_phase_ne_zero _), smul_smul] at e
    have := (exists_square_decomposition_of_quartic.inj _ _).1 ⟨_, e⟩
    rw [show period_vector Ω 0 = 0 by
      ext; simp [period_vector, complexify_vector_1, mulVec, dotProduct], sub_zero, l1, ← h.snd] at this
    simpa [h.fst] using sub_mem ha this
  have := h.exists_kernel_vector_or_bounded_multiplier.1
  simpa using PreconnectedSpace.constant (f := fun r : ℝ => (⟨r • v, m r⟩ : Λ)) inferInstance
    (by fun_prop) (x := 1) (y := 0)

theorem nsmul_inv_smul_3 {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : n ≠ 0)
    (x : E) :
    n • (n : ℝ)⁻¹ • x = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]

theorem exists_period_lattice_generators_mod (h : ConjugatePeriodLattices Ω σ Λ (period_lattice_1 g) G) {n : ℕ}
    (hn : n ≠ 0) {U : period_coordinate_space (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, n • a ∈ period_lattice_1 g → (U a, a) ∈ G) : (∀ l ∈ period_lattice_1 g, U l ∈ Λ) ∧
      ∀ x ∈ Λ, ∃ l ∈ period_lattice_1 g, ∃ y ∈ Λ, x = U l + n • y := by
  refine ⟨fun l hl => by simpa [h.fst] using sub_mem (k l (nsmul_mem hl n)) ((h.snd l).2 hl),
    fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := h.left ((n : ℝ)⁻¹ • x)
  have b : n • a ∈ period_lattice_1 g := by
    simpa [nsmul_inv_smul_3 hn, h.snd] using sub_mem (nsmul_mem ha n) ((h.fst x).2 hx)
  refine ⟨_, b, _, by simpa [h.fst] using sub_mem ha (k a b), ?_⟩
  rw [smul_sub, nsmul_inv_smul_3 hn, map_nsmul, add_sub_cancel]

theorem exists_int_real_pairing {l l' : period_coordinate_space (Fin g)} (h : l ∈ period_lattice_1 g)
    (h' : l' ∈ period_lattice_1 g) : ∃ k : ℤ, real_pairing l l' = k := by
  obtain ⟨l, rfl⟩ := mem_period_lattice_iff_exists_vector_1.1 h
  obtain ⟨l', rfl⟩ := mem_period_lattice_iff_exists_vector_1.1 h'
  exact ⟨_, real_pairing_period_vectors _ _⟩

theorem phase_two_mul_eq_one_iff_integer {t : ℝ} : complex_phase (2 * t) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [complex_phase, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun e => ?_, fun e => by rw [e]; push_cast; ring⟩
  exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
    (show _ * (t : ℂ) = _ * (k : ℂ) by linear_combination e)

theorem lattice_phase_compatibility {p : ℕ} (hp : p ≠ 0) {U : period_coordinate_space (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, (16 * p) • a ∈ period_lattice_1 g → ∀ b, (16 * p) • b ∈ period_lattice_1 g →
      σ (complex_phase (16 * real_pairing a b)) = complex_phase (matrix_real_bilinear_form H (U a) (U b))) {l l'}
        (h : l ∈ period_lattice_1 g) (h' : l' ∈ period_lattice_1 g) :
    (∃ k : ℤ, real_pairing l l' = p * k) ↔ ∃ k : ℤ,
      matrix_real_bilinear_form H (U l) (U l') = 16 * (p * k) := by
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have p1 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have := k (((2 * p : ℕ) : ℝ)⁻¹ • l) (by
    rw [show 16 * p = 8 * (2 * p) by ring, mul_smul, nsmul_inv_smul_3 (by omega)]
    exact nsmul_mem h _) (((4 : ℕ) : ℝ)⁻¹ • l') (by
    rw [show 16 * p = 4 * p * 4 by ring, mul_smul, nsmul_inv_smul_3 (by omega)]
    exact nsmul_mem h' _)
  simp only [map_smul, LinearMap.smul_apply, real_pairing_smul_left_1, real_pairing_smul_right_2,
    smul_eq_mul] at this
  replace this :
    σ (complex_phase (2 * (real_pairing l l' / p : ℝ))) = complex_phase
    (2 * (matrix_real_bilinear_form H (U l) (U l') / (16 * p) : ℝ)) := by
    convert this using 2
    · congr 1
      push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  have e := phase_two_mul_eq_one_iff_integer.symm.trans
    (((EmbeddingLike.map_eq_one_iff (f := σ)).symm.trans
    (by rw [this])).trans phase_two_mul_eq_one_iff_integer)
  simp only [div_eq_iff p0, div_eq_iff (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) p0)] at e
  simpa only [mul_comm, mul_left_comm, mul_assoc] using e

theorem lattice_divisible_of_pairing_divisible {p : ℕ} {l : period_coordinate_space (Fin g)} (h : l ∈ period_lattice_1 g)
    (k : ∀ l' ∈ period_lattice_1 g, ∃ k : ℤ, real_pairing l l' = p * k) :
      ∃ l' ∈ period_lattice_1 g, l = p • l' := by
  obtain ⟨x, rfl⟩ := mem_period_lattice_iff_exists_vector_1.1 h
  choose a ha using fun i => k _ (mem_period_lattice_iff_exists_vector_1.2 ⟨(0, Pi.single i 1), rfl⟩)
  choose b hb using fun i => k _ (mem_period_lattice_iff_exists_vector_1.2 ⟨(-Pi.single i 1, 0), rfl⟩)
  simp only [real_pairing_period_vectors] at ha hb
  refine ⟨_, mem_period_lattice_iff_exists_vector_1.2 ⟨(a, b), rfl⟩, Prod.ext (funext fun i => ?_) (funext fun i =>
    ?_)⟩
  · simpa [period_lattice_vector] using ha i
  · simpa [period_lattice_vector] using hb i

theorem period_law_of_gaussian_twist (s : is_period_matrix Ω) (h : H.IsHermitian)
    (k : ∀ a b, matrix_real_bilinear_form H (N *ᵥ period_vector Ω a) (N *ᵥ period_vector Ω b) = 16 * real_pairing
      a b) {f : (Fin g → ℂ) → ℂ}
    (d : Differentiable ℂ f) : period_transformation_law Ω 1 fun a => Complex.exp (-(Real.pi / 2) *
      period_pairing_1 H (N *ᵥ period_vector Ω ((4⁻¹ : ℝ) • a)) (N *ᵥ period_vector Ω ((4⁻¹ : ℝ) • a))) *
        f (N *ᵥ period_vector Ω ((4⁻¹ : ℝ) • a)) := by
  have e : ∀ z y, period_pairing_1 (Nᴴ * H * N) z y = period_pairing_1 H (N *ᵥ z) (N *ᵥ y) :=
    fun z y => by
    simp only [period_pairing_1, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ :=
    exists_differentiable_period_interpolant s (isHermitian_conjTranspose_mul_mul N h) fun a b =>
    e _ _ ▸ k a b
  obtain ⟨P, hP⟩ := s.exists_period_linear_equiv
  have n : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z :=
    N.mulVecLin.toContinuousLinearMap.differentiable
  refine ⟨fun z => Complex.exp (-(Real.pi / 2) * q ((4⁻¹ : ℝ) • z)) * f (N *ᵥ (4⁻¹ : ℝ) • z),
    by fun_prop, fun a => ?_⟩
  have e1 : period_vector Ω ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℝ) • period_vector Ω a := hP ▸ map_smul P _ _
  have e2 : complexify_vector_1 ((4⁻¹ : ℝ) • a).1 = (4⁻¹ : ℝ) • complexify_vector_1 a.1 := by
    ext; simp [complexify_vector_1]
  simp only [← e1, definable_formula_exists_arrays, e, complex_phase, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [e2, e1, smul_dotProduct, dotProduct_smul]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem gaussian_translation_identity (h : H.IsHermitian) {z l : Fin g → ℂ} :
    Complex.exp (-(Real.pi / 2) * period_pairing_1 H (z + l) (z + l)) *
      Complex.exp (Real.pi * (period_pairing_1 H z l + period_pairing_1 H l l / 2)) =
    complex_phase (matrix_real_bilinear_form H z l) * Complex.exp (-(Real.pi / 2) * period_pairing_1 H z z) := by
  rw [complex_phase, ← Complex.exp_add, ← Complex.exp_add, period_pairing_add_add, period_pairing_conj_symm h z l]
  congr 1
  have := Complex.sub_conj (period_pairing_1 H z l)
  push_cast at this
  change _ = _ * ((period_pairing_1 H z l).im : ℂ) + _
  linear_combination (Real.pi / 2 : ℂ) * this

def period_map_condition (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (F : period_coordinate_space (Fin g) → ℂ) (n : ℕ)
    (U : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)) : Prop :=
  (∀ l ∈ period_lattice_1 g, U l ∈ period_lattice_1 g) ∧ (∀ x ∈ period_lattice_1 g, ∃ l ∈ period_lattice_1 g,
    ∃ y ∈ period_lattice_1 g, x = U l + (4 * n) • y) ∧
    ∀ a, n • a ∈ period_lattice_1 g → σ (theta_value_1 Ω a) = F (U a) ∧
      ∀ b, n • b ∈ period_lattice_1 g →
        σ (complex_phase (real_pairing a b)) = complex_phase (real_pairing (U a) (U b))

theorem exists_transformed_period_function (s : is_period_matrix Ω) (σ : RingAut ℂ) :
    ∃ (Ω' : _) (F : period_coordinate_space (Fin g) → ℂ)
    (Γ : AddSubgroup (period_coordinate_space (Fin g) × period_coordinate_space (Fin g))), is_period_matrix Ω' ∧
      period_transformation_law Ω' 1 F ∧
    (∀ l ∈ period_lattice_1 g, ∀ x, F (x + 4 • l) = complex_phase (4 * real_pairing x l) * F x) ∧
      (∀ x, (x, 0) ∈ Γ → x ∈ period_lattice_1 g) ∧
    ∀ n, n ≠ 0 → ∃ (U : _) (d : ℂ), period_map_condition Ω σ (d • F) n U ∧ ∀ a, n • a ∈ period_lattice_1 g →
      (U a, a) ∈ Γ := by
  obtain ⟨Λ, G, h⟩ := exists_conjugate_period_lattices s σ
  obtain ⟨H, ϑ, t, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := h.exists_theta_with_periods
  obtain ⟨pd, it⟩ := positive_definite_and_integral_pairing h t definable_formula_exists_arrays
  have sc : ∀ z y, (period_pairing_1 ((16⁻¹ : ℝ) • H) z y).im = 16⁻¹ * matrix_real_bilinear_form H z y :=
    fun z y => by
    simp [period_pairing_1, matrix_real_bilinear_form, smul_mulVec]
  obtain ⟨Ω', N, m, x, s', n0, -, evr_100, blm_100, def_100, par_102⟩ := integral_period_pairing_bound h.exists_kernel_vector_or_bounded_multiplier
    (pd.smul (show (0 : ℝ) < 16⁻¹ by norm_num)) fun l hl l' hl' => by
      obtain ⟨U, d, hU⟩ := eva_104 (16 * 1) (by omega)
      obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := exists_period_lattice_generators_mod h (by omega) fun a ha => (hU a ha).1
      obtain ⟨a, a1, b, a2, rfl⟩ := mem_subfield_of_algebraic_sequence l hl
      obtain ⟨i, hi⟩ := it b a2 l' hl'
      obtain ⟨a', a3, b', le_one_sub_inv_mul, e⟩ := mem_subfield_of_algebraic_sequence l' hl'
      obtain ⟨j, hj⟩ := it _ (u1 a a1) b' le_one_sub_inv_mul
      obtain ⟨k, hk⟩ :=
        (lattice_phase_compatibility one_ne_zero (fun a ha => (hU a ha).2.2) a1 a3).1
        (by simpa using exists_int_real_pairing a1 a3)
      refine ⟨i + j + k, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hi, e, map_add,
        map_nsmul, hj, hk]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨rfl, rfl⟩ := par_102 fun p hp l hl k => by
    obtain ⟨U, d, hU⟩ := eva_104 (16 * p) (by have := hp.pos; omega)
    obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := exists_period_lattice_generators_mod h (by have := hp.pos; omega) fun a ha =>
      (hU a ha).1
    obtain ⟨a, a1, b, a2, rfl⟩ := mem_subfield_of_algebraic_sequence l hl
    obtain ⟨a', a3, rfl⟩ := lattice_divisible_of_pairing_divisible (p := p) a1 fun l' hl' => by
      obtain ⟨i, hi⟩ := k _ (u1 l' hl')
      obtain ⟨j, hj⟩ := it b a2 _ (u1 l' hl')
      refine (lattice_phase_compatibility hp.ne_zero (fun a ha => (hU a ha).2.2) a1 hl').2 ⟨i - j,
        ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hj,
        nsmul_eq_mul] at hi
      push_cast at hi ⊢
      linarith
    exact ⟨_, add_mem (u1 a' a3) (nsmul_mem a2 16), by rw [map_nsmul, smul_add, mul_comm, mul_smul]⟩
  obtain ⟨P, hP⟩ := s'.exists_period_linear_equiv
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : period_coordinate_space (Fin g) ≃ₗ[ℝ] Fin g → ℂ, ∀ a, N *ᵥ period_vector Ω' a = Ψ a :=
    ⟨P.toLinearEquiv.trans ((N.toLinearEquiv' (N.invertibleOfIsUnitDet n0.isUnit)).restrictScalars
      ℝ), fun a => hP ▸ rfl⟩
  have c1 : ∀ a b,
    matrix_real_bilinear_form H (N *ᵥ period_vector Ω' a) (N *ᵥ period_vector Ω' b) = 16 * real_pairing a b :=
    fun a b => by
    rw [def_100, sc]
    ring
  have ho := period_law_of_gaussian_twist s' t.norm_pairing_le_of_orthogonal c1 (differentiable_pi.1 t.diff 0)
  simp only [hΨ, one_smul] at ho c1 evr_100 blm_100
  have four : ∀ x : period_coordinate_space (Fin g), (4⁻¹ : ℝ) • 4 • x = x := fun x => by
    rw [smul_comm]
    exact nsmul_inv_smul_3 four_ne_zero x
  refine ⟨Ω', _, G.comap (Ψ.toAddEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id _)), s', ho,
    fun l hl x => ?_, fun x hx => evr_100 x ((h.fst _).1 hx), fun n hn => ?_⟩
  · rw [smul_add, four, map_add, bracket_quadratic_form_le _ (blm_100 l hl), Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      gaussian_translation_identity t.norm_pairing_le_of_orthogonal, c1, real_pairing_smul_left_1, mul_assoc]
    congr 2
    push_cast
    ring
  obtain ⟨U, d, hU⟩ := eva_104 (4 * n) (by omega)
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := exists_period_lattice_generators_mod h (by omega) fun a ha => (hU a ha).1
  have r : ∀ a, n • a ∈ period_lattice_1 g → (4 * n) • (4⁻¹ : ℝ) • a ∈ period_lattice_1 g := fun a ha => by
    rwa [smul_comm, mul_smul, four]
  refine ⟨Ψ.symm.toLinearMap ∘ₗ U, d, ⟨fun l hl => evr_100 _ (by simpa using u1 l hl), fun x hx => ?_,
    fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun a ha => by
      simpa using (hU a (by rw [mul_smul]; exact nsmul_mem ha 4)).1⟩
  · obtain ⟨l, l1, y, mixed_anticommutator_eq_scaled_delta, e⟩ := mem_subfield_of_algebraic_sequence _ (blm_100 x hx)
    exact ⟨l, l1, Ψ.symm y, evr_100 _ (by simpa using mixed_anticommutator_eq_scaled_delta), Ψ.injective (by
      simpa [-nsmul_eq_mul] using e)⟩
  · have := congrFun (hU _ (r a ha)).2.1 0
    rw [theta_period_value, stable_of_integral_pairing, show residue_period_coordinates (0 : paired_residue_indices (Fin g) 4) = 0 by
      ext <;> simp [residue_period_coordinates], smul_smul] at this
    simpa [real_pairing, complex_phase_zero, mul_assoc] using this
  · have := (hU _ (r a ha)).2.2 _ (r b hb)
    change _ = complex_phase (matrix_real_bilinear_form H _ _) at this
    rw [← Ψ.apply_symm_apply (U _), ← Ψ.apply_symm_apply (U ((4⁻¹ : ℝ) • b)), c1] at this
    simp only [map_smul, real_pairing_smul_left_1, real_pairing_smul_right_2] at this
    convert this using 2
    · congr 1
      push_cast
      ring
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      push_cast
      ring

end ExplicitBounds_1.ArithmeticLinearAlgebra.TorsionPhasePermutation

end

section
open ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.TorsionPhasePermutation

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : padic_galois_group}
  {e : rational_alg_closure →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (period_coordinate_space (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × period_coordinate_space (Fin g))}
variable {Ω' : Matrix (Fin g) (Fin g) ℂ} {F : period_coordinate_space (Fin g) → ℂ}

theorem exists_nsmul_mem_period_lattice {a : period_coordinate_space (Fin g)} (h : admissible_period_coordinates a) :
    ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ period_lattice_1 g :=
  let ⟨m, l, a, b⟩ := h
  ⟨m, a, mem_period_lattice_iff_exists_vector_1.2 ⟨l, by rw [← b, Nat.cast_smul_eq_nsmul]⟩⟩

theorem exists_nonvanishing_period_function (s : is_period_matrix Ω) (σ : RingAut ℂ) :
    ∃ (Ω' : _) (F : period_coordinate_space (Fin g) → ℂ), is_period_matrix Ω' ∧
    period_transformation_law Ω' 1 F ∧ (∀ l ∈ period_lattice_1 g, ∀ x,
      F (x + 4 • l) = complex_phase (4 * real_pairing x l) * F x) ∧
    (∃ x, admissible_period_coordinates x ∧ F x ≠ 0) ∧ ∀ n, n ≠ 0 → ∃ U, period_map_condition Ω σ F n U := by
  obtain ⟨Ω', F, Γ, s', h, p, z, k⟩ := exists_transformed_period_function s σ
  obtain ⟨a, a1, a2⟩ :=
    dense_admissible_period_coordinates.exists_mem_open
    (isOpen_ne_fun s.period_matrix_level_one.continuous_of_power_perturbation_bound
    (continuous_const (y := 0))) (Function.ne_iff.1 s.theta_value_ne_zero)
  obtain ⟨m, m0, hm⟩ := exists_nsmul_mem_period_lattice a1
  have local_congruence_of_intertwining : ∀ {n : ℕ} (k : ℕ) {a}, n • a ∈ period_lattice_1 g → (k * n) • a ∈ period_lattice_1 g :=
    fun k a e => by
    rw [mul_smul]
    exact nsmul_mem e k
  obtain ⟨U₀, d₀, ⟨u1, -, mem_subfield_of_algebraic_sequence⟩, triple_sub_one_mul_eq_zero⟩ := k (m * (4 * m)) (by positivity)
  have e0 := (mem_subfield_of_algebraic_sequence a (by rw [mul_comm]; exact local_congruence_of_intertwining _ hm)).1
  have ne : (d₀ • F) (U₀ a) ≠ 0 := e0 ▸ (map_ne_zero σ).2 a2
  refine ⟨Ω', d₀ • F, s', h.smul _, fun l hl x => by
    simp only [Pi.smul_apply, p l hl, smul_eq_mul]; ring,
    ⟨_, (mem_period_lattice_iff_exists_vector_1.1 (u1 _ hm)).elim fun l e => ⟨m, l, m0, by
      rw [e, map_nsmul, Nat.cast_smul_eq_nsmul]⟩, ne⟩, fun n n0 => ?_⟩
  obtain ⟨U, d, ⟨v1, v2, v3⟩, le_mul_pow_succ_of_div_le⟩ := k (n * (m * (4 * m))) (by positivity)
  obtain ⟨c, rfl⟩ : ∃ c, a = (4 * m) • c := ⟨_, (nsmul_inv_smul_3 (by omega) a).symm⟩
  rw [← mul_smul] at hm
  have l1 := z (U c - U₀ c) (by simpa using sub_mem (le_mul_pow_succ_of_div_le c (local_congruence_of_intertwining n hm)) (triple_sub_one_mul_eq_zero c hm))
  have e1 := (v3 ((4 * m) • c) (local_congruence_of_intertwining n (by
    rw [smul_comm]; exact nsmul_mem hm _))).1
  obtain ⟨i, hi⟩ := exists_int_real_pairing (u1 _ hm) l1
  rw [show U ((4 * m) • c) = U₀ ((4 * m) • c) + 4 • m • (U c - U₀ c) by
    rw [map_nsmul, map_nsmul, ← mul_smul, smul_sub, add_sub_cancel], e0, Pi.smul_apply,
    Pi.smul_apply, p _ (nsmul_mem l1 m), complex_phase_eq_of_even_shift_1 (t := 0) (2 * i) (by
      rw [mul_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, real_pairing_smul_left_1] at hi
      rw [← Nat.cast_smul_eq_nsmul ℝ m, real_pairing_smul_right_2, hi]
      push_cast
      ring), complex_phase_zero, one_mul] at e1
  obtain rfl : d₀ = d := mul_right_cancel₀ (right_ne_zero_of_mul ne) e1
  have exists_projective_image_data : ∀ {a}, n • a ∈ period_lattice_1 g → (n * (m * (4 * m))) • a ∈ period_lattice_1 g := fun e => by
    rw [mul_comm]
    exact local_congruence_of_intertwining _ e
  refine ⟨U, v1, fun x hx => ?_, fun a ha => ⟨(v3 a (exists_projective_image_data ha)).1, fun b hb =>
    (v3 a (exists_projective_image_data ha)).2 b (exists_projective_image_data hb)⟩⟩
  obtain ⟨l, evr_100, y, blm_100, e⟩ := v2 x hx
  exact ⟨l, evr_100, _, nsmul_mem blm_100 (m * (4 * m)), by rw [e, smul_smul, mul_assoc 4 n]⟩

theorem exists_sign_of_period_translation (s : is_period_matrix Ω) (p : ∀ l ∈ period_lattice_1 g,
    ∀ x, F (x + 4 • l) = complex_phase (4 * real_pairing x l) * F x)
    {n : ℕ} (hn : n ≠ 0) {U} (h : period_map_condition Ω σ F n U) {b} (hb : b ∈ period_lattice_1 g) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ x, n • x ∈ period_lattice_1 g → stable_of_integral_pairing 1 b F x = ε * F x := by
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := h
  obtain ⟨l, a1, l₂, a2, rfl⟩ := mem_subfield_of_algebraic_sequence b hb
  obtain ⟨k, rfl⟩ := mem_period_lattice_iff_exists_vector_1.1 a1
  refine ⟨(-1) ^ (k.1 ⬝ᵥ k.2), by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp,
    fun x hx => ?_⟩
  obtain ⟨a, a3, l₁, le_one_sub_inv_mul, e⟩ := mem_subfield_of_algebraic_sequence _ hx
  obtain ⟨a, rfl⟩ : ∃ c, a = n • c := ⟨_, (nsmul_inv_smul_3 hn a).symm⟩
  obtain rfl : x = U a + 4 • l₁ := nsmul_right_injective hn (by
    simp only [e, smul_add, map_nsmul, smul_smul, mul_comm])
  have c1 := congrArg σ (congrFun (s.theta_parity_transformation k) a)
  rw [stable_of_integral_pairing, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, Complex.ofReal_one, one_mul,
    (triple_sub_one_mul_eq_zero a a3).1,
    (triple_sub_one_mul_eq_zero _ (nsmul_mem a1 n)).2 a a3, (triple_sub_one_mul_eq_zero _ (by
      rw [smul_add]; exact add_mem a3 (nsmul_mem a1 n))).1, map_add, map_zpow₀, map_neg,
    map_one] at c1
  have m := u1 _ a1
  have dot_product_singleton_words := nsmul_mem a2 n
  rw [mul_smul]
  generalize U (period_lattice_vector k) = β, U a = y, n • l₂ = l₃ at c1 m dot_product_singleton_words ⊢
  obtain ⟨i, hi⟩ := exists_int_real_pairing m le_one_sub_inv_mul
  obtain ⟨j, hj⟩ := exists_int_real_pairing m dot_product_singleton_words
  obtain ⟨o, ho⟩ := exists_int_real_pairing dot_product_singleton_words le_one_sub_inv_mul
  rw [stable_of_integral_pairing, add_add_add_comm, ← smul_add, p _ (add_mem le_one_sub_inv_mul dot_product_singleton_words), p _ le_one_sub_inv_mul,
    mul_left_comm ((-1) ^ _), ← c1,
    ← mul_assoc, ← mul_assoc, ← complex_phase_add, ← complex_phase_add]
  congr 1
  refine complex_phase_eq_of_even_shift_1 (4 * i + 2 * j + 8 * o) ?_
  simp only [← Nat.cast_smul_eq_nsmul ℝ, real_pairing_add_left, real_pairing_add_right_1,
    real_pairing_smul_left_1,
    real_pairing_smul_right_2, hi, hj, ho, real_pairing_skew_2 (a := l₃) (b := y)]
  push_cast
  ring

theorem exists_conjugate_period_matrix (h : is_period_matrix Ω) (σ : RingAut ℂ) :
    ∃ Ω' F, is_period_matrix Ω' ∧ period_function_condition_3 Ω' (prime_matrix_lattice _) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : matrix_parameter_space (Fin g) →ₗ[ℚ] matrix_parameter_space (Fin g), (∀ l ∈ prime_matrix_lattice _,
      U l ∈ prime_matrix_lattice _) ∧ ∀ a, N • a ∈ prime_matrix_lattice _ →
      σ (theta_value_1 Ω (geometric_differential a)) = F (geometric_differential (U a)) ∧
        ∀ b, N • b ∈ prime_matrix_lattice _ →
          σ (complex_phase (matrix_parameter_pairing a b : ℚ)) = complex_phase (matrix_parameter_pairing (U a) (U b) : ℚ) := by
  obtain ⟨Ω', F, s, h1, p, ⟨x, x1, deformed_anticommutator⟩, k⟩ := exists_nonvanishing_period_function h σ
  refine ⟨Ω', F, s, ⟨h1, fun b hb => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨m, m0, hm⟩ := exists_nsmul_mem_period_lattice x1
    refine ⟨stable_of_integral_pairing 1 (geometric_differential b) F x / F x, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := k m m0
      obtain ⟨ε, e1, e2⟩ :=
        exists_sign_of_period_translation h p m0 hU (differential_mem_period_lattice_iff.2 hb)
      rwa [e2 x hm, mul_div_cancel_right₀ _ deformed_anticommutator]
    · refine Continuous.ext_on dense_admissible_period_coordinates (h1.stable_of_integral_pairing s _).continuous_of_power_perturbation_bound
        (h1.smul _).continuous_of_power_perturbation_bound
        fun y hy => ?_
      obtain ⟨n, n0, hn⟩ := exists_nsmul_mem_period_lattice hy
      obtain ⟨U, hU⟩ := k (m * n) (by positivity)
      obtain ⟨ε, -, e2⟩ := exists_sign_of_period_translation h p (by
        positivity) hU (differential_mem_period_lattice_iff.2 hb)
      rw [e2 x (by rw [mul_comm, mul_smul]; exact nsmul_mem hm _), mul_div_cancel_right₀ _ deformed_anticommutator]
      exact e2 y (by rw [mul_smul]; exact nsmul_mem hn _)
  · obtain ⟨U, u1, -, mem_subfield_of_algebraic_sequence⟩ := k N hN
    obtain ⟨U', v1, v2⟩ := exists_lattice_preserving_map u1
    have e : ∀ a b : matrix_parameter_space (Fin g),
      ((matrix_parameter_pairing a b : ℚ) : ℂ) = (real_pairing (geometric_differential a) (geometric_differential b) : ℝ) :=
      fun a b => by
      simp [real_pairing, matrix_parameter_pairing, geometric_differential, dotProduct]
    exact ⟨U', v2, fun a ha => ⟨v1 a ▸ (mem_subfield_of_algebraic_sequence _ (smul_differential_mem_lattice_iff.2 ha)).1, fun b hb => by
      rw [e, e, v1, v1,
        (mem_subfield_of_algebraic_sequence _ (smul_differential_mem_lattice_iff.2 ha)).2 _ (smul_differential_mem_lattice_iff.2 hb)]⟩⟩

theorem action_trivial_on_two_primary_torsion {c E θ} {Φ : number_field_extension_data_1 M →* AddMonoid.End
    (matrix_parameter_space (Fin g) ⧸ prime_matrix_lattice (Fin g))} (h : ComplexThetaRealization e Ω c E θ)
    (hc : c ≠ 0) (k : MatrixQuotientAction E θ Φ)
    (u : ∃ m, ∀ g : number_field_extension_data_1 M, galois_level_condition m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    AlgebraicPeriodLaws E θ Φ := by
  refine ⟨fun r hr => EvenMatrixThetaRelations.matrix_bound_of_split_map e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.exists_rational_intertwiner_of_weight_vanishing] using even_theta_relations h.sg (r := r) (by
      omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable rational_alg_closure := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ rational_alg_closure := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ rational_alg_closure).trans (by simp))
  obtain ⟨σ, hσ⟩ := exists_aut_mapping_embeddings e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, map_ring_bifiltration_exp_mul_exp⟩ := exists_conjugate_period_matrix h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q =>
    ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [stable_of_integral_pairing, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (map_ring_bifiltration_exp_mul_exp N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.exists_rational_intertwiner_of_weight_vanishing, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end ExplicitBounds_1.ArithmeticLinearAlgebra.TorsionPhasePermutation

end
