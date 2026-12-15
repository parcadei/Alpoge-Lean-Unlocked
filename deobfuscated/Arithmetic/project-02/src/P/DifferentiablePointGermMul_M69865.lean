import P.BaseEstimateOfNormTransform_M98897
import P.AdmissiblePeriodInvSmul_M40162
import P.TwistedHolomorphicRepresentation_M47095

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : period_coordinate_space (Fin h)}
  {B B' : period_coordinate_space (Fin h) → period_coordinate_space (Fin h) → ℝ} {F G : period_coordinate_space (Fin h) →
    ℂ} {v w : period_coordinate_space (Fin h) →ₗ[ℝ] period_coordinate_space (Fin h)}

namespace period_subring_compatibility

theorem mono {R' : Subring ℂ} (b : period_subring_compatibility r W κ R) (le : R ≤ R') : period_subring_compatibility r W κ R' :=
  ⟨le b.1, fun t => le (b.2.1 t), fun a => have ⟨h₀, h₁, j, h₂, h₃⟩ := b.2.2 a
    ⟨h₀, fun i => le (h₁ i), j, h₂, le h₃⟩⟩

theorem phase_pairing_mem (b : period_subring_compatibility r W κ R) (hx : admissible_period_coordinates x)
    (hz : admissible_period_coordinates z) (t : ℤ) : complex_phase (t * real_pairing x z) ∈ R := by
  obtain ⟨q, e⟩ := real_pairing_rational hx hz
  simpa [e] using b.2.1 (t * q)

theorem weighted_phase_mem (b : period_subring_compatibility r W κ R) (hx : admissible_period_coordinates x) : κ * theta_value_1 W x ∈ R := by
  obtain ⟨a, rfl⟩ := exists_preimage_of_nsmul_kernel hx
  obtain ⟨-, -, c, -⟩ := b.2.2 a
  simpa using (b.2.2 (a - matrix_parameter_of_residues c)).2.1 c

theorem exists_commuting_lattice_unit (b : period_subring_compatibility r W κ R) (hx : admissible_period_coordinates x) :
    ∃ l, ∃ u ∈ R, u * (κ * theta_value_1 W (x + torsion_card_le_degree_pow r l)) = 1 := by
  obtain ⟨a, rfl⟩ := exists_preimage_of_nsmul_kernel hx
  obtain ⟨-, -, c, h₀, h₁⟩ := b.2.2 a
  refine ⟨integer_series_to_laurent c, _, h₁, ?_⟩
  rw [torsion_card_le_degree_pow, ← residue_vector_eq_inv_smul_period, ← differential_of_residues,
    ← reindex_add]
  exact div_mul_cancel₀ _ h₀

theorem period_lattice_membership (b : period_subring_compatibility r W κ R) (k₀ : k ≠ 0) (hx : admissible_period_coordinates x) (l) :
    period_lattice_term W κ k x l ∈ R := by
  have u : admissible_period_coordinates (torsion_card_le_degree_pow k l) := admissible_period_inv_smul (period_lattice_vector_condition l) k₀
  rw [period_lattice_term, stable_of_integral_pairing, mul_left_comm]
  exact R.mul_mem (by
    simpa using b.phase_pairing_mem u hx 1) (b.weighted_phase_mem (admissible_coordinates_add hx u))

theorem exists_rational_derivation_eigenvalue (b : period_subring_compatibility r W κ R) (hW : is_period_matrix W) (k₀ : k ≠ 0) (l) :
    ∃ u ∈ R, ∃ c : paired_residue_indices (Fin h) k,
    ∀ z, period_lattice_term W κ k z l = u * period_lattice_term W κ k z (integer_series_to_laurent c) := by
  have := NeZero.mk k₀
  obtain ⟨c, hc⟩ := exists_laurent_congruence (m := k) l
  obtain ⟨m, hm⟩ := hc 0
  rw [show integer_series_to_laurent (0 : paired_residue_indices (Fin h) k) = 0 by
    ext <;> simp [integer_series_to_laurent], zero_add, zero_add] at hm
  have e₁ : torsion_card_le_degree_pow k l = residue_period_coordinates c + period_lattice_vector m := by
    rw [torsion_card_le_degree_pow, hm, period_lattice_vector_add, period_lattice_vector_zsmul, smul_add,
      residue_vector_eq_inv_smul_period, Int.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 k₀)]
  have e₂ := phase_translate_comp 1 (residue_period_coordinates c) (period_lattice_vector m) (theta_value_1 W)
  rw [hW.theta_parity_transformation, period_operator_smul, ← complex_phase_eq_neg_one_pow,
    ← inv_smul_eq_iff₀ (complex_phase_ne_zero _)] at e₂
  refine ⟨_, R.mul_mem (b.phase_pairing_mem (period_lattice_vector_condition m)
    (residue_coordinates_admissible c) (-1)) (b.2.1 (m.1 ⬝ᵥ m.2 : ℤ)), c, fun z => ?_⟩
  rw [period_lattice_term, period_lattice_term, e₁, ← e₂, torsion_card_le_degree_pow,
    ← residue_vector_eq_inv_smul_period]
  simp only [Pi.smul_apply, smul_eq_mul, complex_phase, ← Complex.exp_neg]
  push_cast
  ring_nf

end period_subring_compatibility

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : period_coordinate_space (Fin h)}
  {B B' : period_coordinate_space (Fin h) → period_coordinate_space (Fin h) → ℝ} {F G : period_coordinate_space (Fin h) →
    ℂ} {v w : period_coordinate_space (Fin h) →ₗ[ℝ] period_coordinate_space (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {N Q' : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space
    (Fin h)} {Q : period_coordinate_space (Fin h) →ₗ[ℝ] period_coordinate_space (Fin g)}
  {q : ℕ}

private theorem complex_phase_nat_mul (n : ℕ) (s : ℂ) : complex_phase (n * s) = complex_phase s ^ n := by
  rw [complex_phase, mul_left_comm, Complex.exp_nat_mul, complex_phase]

private theorem period_lattice_vector_nsmul (k : ℕ) (m : (Fin h → ℤ) × (Fin h → ℤ)) :
    period_lattice_vector (k • m) = k • period_lattice_vector m := by
  ext <;> simp [period_lattice_vector]

private theorem differentiable_point_germ_mul_1 {d d' : ℝ} (hF : period_transformation_law W d F)
    (hG : period_transformation_law W d' G) : period_transformation_law W (d + d') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, complex_phase_add]
  ring

private theorem differentiable_germ_pow_1 (hF : period_transformation_law W 1 F) (n : ℕ) :
    period_transformation_law W n (F ^ n) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨f ^ n, hf.pow n, fun a => ?_⟩
  rw [Pi.pow_apply, Pi.pow_apply, e, mul_pow, Complex.ofReal_natCast, complex_phase_nat_mul,
    Complex.ofReal_one, one_mul]

private theorem differentiable_germ_period_lattice_term (hW : is_period_matrix W) (κ : ℂ) (k : ℕ) (l) :
    period_transformation_law W 1 (period_lattice_term W κ k · l) :=
  (hW.period_matrix_level_one.stable_of_integral_pairing hW _).smul κ

private theorem matrix_representation_preserves_form {Ω : Matrix (Fin g) (Fin g) ℂ} (h_mem_2487 : is_period_matrix Ω) {d : ℝ}
    {H : period_coordinate_space (Fin g) → ℂ} (hH : period_transformation_law Ω d H)
    {T : period_coordinate_space (Fin h) → period_coordinate_space (Fin g)} {M : Matrix (Fin g) (Fin h) ℂ} (hM : ∀ a,
      period_vector Ω (T a) = M *ᵥ period_vector W a)
    (hB : ∀ a b, B a b = d * real_pairing (T a) (T b)) :
      ∃ (v : period_coordinate_space (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ),
      Differentiable ℂ f ∧ (∀ a, H (T a) = complex_phase (v a ⬝ᵥ period_vector W a) * f (period_vector W a)) ∧
        ∀ a b, v a ⬝ᵥ period_vector W b = v b ⬝ᵥ period_vector W a + B a b := by
  obtain ⟨f, hf, e⟩ := hH
  refine ⟨fun a => (d : ℂ) • (complexify_vector_1 (T a).1 ᵥ* M), fun z => f (M *ᵥ z),
    hf.comp (differentiable_pi.2 fun j => ?_),
    fun a => ?_, fun a b => ?_⟩
  · simp only [mulVec, dotProduct]
    fun_prop
  · simp only [e, smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul]
  · simp only [smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul, hB]
    rw [period_vector_pairing_identity h_mem_2487.1 (T a), Complex.ofReal_mul, mul_add]

private theorem period_lattice_term_translate (hW : is_period_matrix W) (k₀ : k ≠ 0) (z : period_coordinate_space (Fin h))
    (l m) :
    complex_phase (real_pairing (k • period_lattice_vector m) z) * period_lattice_term W κ k
      (z + k • period_lattice_vector m) l =
      (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * period_lattice_term W κ k z l := by
  have e₁ : complex_phase ((2 * real_pairing (torsion_card_le_degree_pow k l) (period_lattice_vector (k • m)) : ℝ) : ℂ) = 1 := by
    rw [torsion_card_le_degree_pow, period_lattice_vector_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, real_pairing_smul_left_1,
      real_pairing_smul_right_2,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 k₀), real_pairing_period_vectors,
        ← complex_phase_even (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1)]
    norm_cast
  have e₂ : (k • m).1 ⬝ᵥ (k • m).2 = k ^ 2 * (m.1 ⬝ᵥ m.2) := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul,
      sq, mul_assoc]
  have e₃ : complex_phase (real_pairing (period_lattice_vector (k • m)) z) * complex_phase
    (-(real_pairing (period_lattice_vector (k • m)) z : ℝ)) = 1 := by
      rw [← complex_phase_add, add_neg_cancel, complex_phase_zero]
  rw [← period_lattice_vector_nsmul, period_lattice_term, period_lattice_term, theta_translate_lattice_shift hW,
    e₁, e₂]
  linear_combination (κ * (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * stable_of_integral_pairing 1 (torsion_card_le_degree_pow k l)
    (theta_value_1 W) z) * e₃

private theorem IntegralPeriodEndomorphism.torsion_coordinates_admissible (wed_100 : IntegralPeriodEndomorphism W v) (k₀ : k ≠ 0) (l) :
    admissible_period_coordinates (v (torsion_card_le_degree_pow k l)) := by
  obtain ⟨m, hm⟩ := wed_100.integral l
  exact ⟨k, m, k₀, by rw [← map_smul, torsion_card_le_degree_pow, smul_inv_smul₀ (Nat.cast_ne_zero.2 k₀), hm]⟩

theorem TwistedHolomorphicRepresentation.mul (hF : TwistedHolomorphicRepresentation W R r t B F) (hG : TwistedHolomorphicRepresentation W R r t' B' G) :
    TwistedHolomorphicRepresentation W R r (t + t') (B + B') (F * G) := by
  obtain ⟨v, f, hf, e, s⟩ := hF.integral_of_derivation_valuation_bounds
  obtain ⟨v', f', hf', e', s'⟩ := hG.integral_of_derivation_valuation_bounds
  refine ⟨⟨v + v', f * f', hf.mul hf', fun a => ?_, fun a b => ?_⟩, fun l x => ?_,
    fun i l => R.mul_mem (hF.value i l) (hG.value i l)⟩
  · rw [Pi.mul_apply, Pi.mul_apply, Pi.add_apply, add_dotProduct, complex_phase_add, e, e']
    ring
  · simp only [Pi.add_apply, add_dotProduct, s a b, s' a b, Complex.ofReal_add]
    ring
  · simp only [Pi.add_apply, Pi.mul_apply, Complex.ofReal_add, complex_phase_add, pow_add]
    rw [mul_mul_mul_comm, hF.period, hG.period, mul_mul_mul_comm]

theorem TwistedHolomorphicRepresentation.pow (hF : TwistedHolomorphicRepresentation W R r t B F) (n : ℕ) : TwistedHolomorphicRepresentation W R r (n * t) (n • B) (F ^ n) := by
  induction n with
  | zero =>
    exact ⟨⟨0, 1, differentiable_const _, by simp [complex_phase_zero], by simp⟩, by
      simp [complex_phase_zero], by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul, succ_nsmul, pow_succ]
    exact ih.mul hF

theorem TwistedHolomorphicRepresentation.period_transformation (hF : TwistedHolomorphicRepresentation W R r t B F) (hW : is_period_matrix W) (hB : ∀ a b,
    B a b = n * real_pairing a b) : period_transformation_law W n F := by
  obtain ⟨v, f, hf, e, s⟩ := hF.integral_of_derivation_valuation_bounds
  obtain ⟨P, hP⟩ := hW.exists_period_linear_equiv
  let u : period_coordinate_space (Fin h) → Fin h → ℂ := fun a => v a - (n : ℂ) • complexify_vector_1 a.1
  have symm (a b) : u a ⬝ᵥ period_vector W b = u b ⬝ᵥ period_vector W a := by
    simp only [u, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [s a b, hB, period_vector_pairing_identity hW.1 a b]
    push_cast
    ring
  let c : (Fin h → ℂ) → ℂ := fun z => ∑ j, (u (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hc (a) : c (period_vector W a) = u a ⬝ᵥ period_vector W a := Finset.sum_congr rfl fun j _ => by
    rw [← symm, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => complex_phase (c z) * f z, (differentiable_complex_phase.comp ?_).mul hf, fun a => ?_⟩
  · simp only [c, dotProduct]
    fun_prop
  · rw [e, ← mul_assoc, ← complex_phase_add, hc, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      Complex.ofReal_natCast,
      add_sub_cancel]

theorem IntegralPeriodEndomorphism.period_lattice_comparison (wed_100 : IntegralPeriodEndomorphism W v) (hW : is_period_matrix W)
    (b : period_subring_compatibility r W κ R) (r₀ : r ≠ 0) (n : ℕ)
    (l) : TwistedHolomorphicRepresentation W R r (r * n) (fun a c => real_pairing (n • a - 2 • v a) (n • c - 2 • v c))
      fun a => period_lattice_term W κ (r ^ 2) (n • a - 2 • v a) l := by
  obtain ⟨M, hM⟩ := wed_100.complex
  let u : period_coordinate_space (Fin h) →ₗ[ℝ] period_coordinate_space (Fin h) := n • LinearMap.id - 2 • v
  have lin (m m') (e : v (period_lattice_vector m) = period_lattice_vector m') :
    u (period_lattice_vector m) = period_lattice_vector (n • m - 2 • m') := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, e]
    ext <;> simp [period_lattice_vector]
  have hu : IntegralPeriodEndomorphism W u := by
    refine ⟨⟨n • 1 - 2 • M, fun a => ?_⟩, fun m => (wed_100.integral m).elim fun m' e => ⟨_, lin m m' e⟩⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, sub_mulVec, smul_mulVec,
      smul_mulVec,
      one_mulVec, ← hM, sub_eq_add_neg, period_vector_add, period_vector_neg, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ, period_map_real_smul, period_map_real_smul, Complex.ofReal_natCast,
        Complex.ofReal_natCast,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← sub_eq_add_neg, LinearMap.id_apply]
  change TwistedHolomorphicRepresentation W R r (r * n) (fun a c => real_pairing (u a) (u c)) fun a =>
    period_lattice_term W κ (r ^ 2) (u a) l
  clear_value u
  obtain ⟨M', hM'⟩ := hu.complex
  refine ⟨matrix_representation_preserves_form hW (differentiable_germ_period_lattice_term hW κ _ l) hM' fun a c => (one_mul _).symm,
    fun m x => ?_,
    fun i m => b.period_lattice_membership (pow_ne_zero 2 r₀) (hu.torsion_coordinates_admissible (pow_ne_zero i r₀) m) l⟩
  obtain ⟨m', e⟩ := wed_100.integral m
  obtain ⟨c, hc⟩ : Even ((r : ℤ) ^ 4 * n ^ 2 - r * n) := by
    simp only [Int.even_sub, Int.even_mul, Int.even_pow]
    tauto
  rw [map_add, map_nsmul, lin m m' e, period_lattice_term_translate hW (pow_ne_zero 2 r₀), ← zpow_natCast,
    ← _root_.zpow_mul,
    ← complex_phase_eq_neg_one_pow, ← complex_phase_eq_neg_one_pow]
  congr 1
  refine complex_phase_eq_of_even_shift_1 (c * (m.1 ⬝ᵥ m.2) + r ^ 4 * (2 * (m'.1 ⬝ᵥ m'.2) - n *
    (m.1 ⬝ᵥ m'.2 + m'.1 ⬝ᵥ m.2))) ?_
  norm_cast
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, sub_dotProduct,
    dotProduct_sub,
    smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linear_combination (m.1 ⬝ᵥ m.2) * hc

theorem IntegralPeriodEndomorphism.twisted_holomorphic_of_period_matrix (wed_100 : IntegralPeriodEndomorphism W v) (hW : is_period_matrix W)
    (b : period_subring_compatibility r W κ R) (r₀ : r ≠ 0) (l) :
    TwistedHolomorphicRepresentation W R r 0 (fun a c => 2 * real_pairing (v a) (v c)) fun a =>
      period_lattice_term W κ (r ^ 2) (v a) l ^ 2 := by
  obtain ⟨M, hM⟩ := wed_100.complex
  refine ⟨matrix_representation_preserves_form hW (differentiable_germ_pow_1 (differentiable_germ_period_lattice_term hW κ _ l) 2) hM fun a c => by
    norm_num, fun m x => ?_,
    fun i m => R.pow_mem (b.period_lattice_membership (pow_ne_zero 2 r₀) (wed_100.torsion_coordinates_admissible (pow_ne_zero i r₀) m)
      l) 2⟩
  obtain ⟨m', e⟩ := wed_100.integral m
  rw [map_add, map_nsmul, e, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Nat.cast_ofNat (R := ℂ),
    complex_phase_nat_mul, ← mul_pow,
    period_lattice_term_translate hW (pow_ne_zero 2 r₀), mul_pow, ← zpow_natCast, ← _root_.zpow_mul,
      mul_comm _ ((2 : ℕ) : ℤ),
    _root_.zpow_mul]
  simp

theorem ComplexTorusAction.CompatibleTorusMaps.symmetric_form_representation (e : X.CompatibleTorusMaps W N Q' Q q n) (r₀ : r ≠ 0) {d : ℕ}
    {F : period_coordinate_space (Fin g) → ℂ}
    (hF : period_function_condition_1 X.Ω X.lattice (r ^ 4 * q * d) F) (int : X.IntegralAt_1 r R F) :
    TwistedHolomorphicRepresentation W R r 0 (fun a c => d * real_pairing (N (Q a)) (N (Q c))) fun a =>
      F (((r ^ 2 : ℕ) : ℝ)⁻¹ • Q a) := by
  obtain ⟨M, hM⟩ := e.exists_bounded_rational_representation.2.2.1
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨matrix_representation_preserves_form X.exi_130 hF.1 (M := (((r ^ 2 : ℕ) : ℝ)⁻¹ : ℝ) • M) (fun a =>
    ?_) fun a c => ?_,
    fun m x => ?_, fun i m => ?_⟩
  · rw [period_map_real_smul, hM, smul_mulVec, Complex.coe_smul]
  · rw [e.pullback, real_pairing_smul_left_1, real_pairing_smul_right_2]
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.exists_theta_mem_mul_with_smul_identity m
    rw [pow_zero, one_mul, ← congrFun (hF.2 l hl) (_ • Q x), stable_of_integral_pairing, e.pullback, map_add,
      map_nsmul, el, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero 2 r₀)),
        real_pairing_smul_left_1,
      real_pairing_smul_right_2]
    congr 2
    norm_cast
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.exists_theta_mem_mul_with_smul_identity m
    have r₂ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have := int (2 + i) (((r ^ (2 + i) : ℕ) : ℚ)⁻¹ • l) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ r₀))])
    rw [reindex_smul_1, ← el, pow_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_mul, mul_inv,
      mul_smul] at this
    rwa [torsion_card_le_degree_pow, map_smul]

theorem ComplexTorusAction.CompatibleTorusMaps.odd_power_product_relation (e : X.CompatibleTorusMaps W N Q' Q q n) (b : period_subring_compatibility r W κ R)
    (r₀ : r ≠ 0) (l l')
    {d : ℕ} (odd : Odd d) {F : period_coordinate_space (Fin g) → ℂ} (hF : F = fun a =>
      period_lattice_term W κ (r ^ 2) (N (r ^ 2 • a)) l * period_lattice_term W κ (r ^ 2)
        (N (r ^ 2 • a)) l' ^ d) :
    period_function_condition_1 X.Ω X.lattice (r ^ 4 * q * (d + 1)) F ∧ X.IntegralAt_1 r R F := by
  obtain ⟨M, hM⟩ := e.exists_bounded_rational_representation.1.1
  have k₀ := pow_ne_zero 2 r₀
  have form (a c) :
    real_pairing (r ^ 2 • N a) (N (r ^ 2 • c)) = (r ^ 4 * q : ℕ) * real_pairing a c := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, real_pairing_smul_left_1,
      real_pairing_smul_right_2, e.pullback]
    push_cast
    ring
  subst hF
  refine ⟨⟨?_, fun m hm => funext fun a => ?_⟩, fun i a ha => ?_⟩
  · have := period_transformation_law.witt_filtration_finset_prod (k := (r ^ 4 * q * (d + 1) : ℕ)) X.exi_130 (α := Unit)
      (fun _ => e.exi_130)
      (fun _ => differentiable_point_germ_mul_1 (differentiable_germ_period_lattice_term e.exi_130 κ (r ^ 2) l)
        (differentiable_germ_pow_1 (differentiable_germ_period_lattice_term e.exi_130 κ (r ^ 2) l') d))
      (fun _ => r ^ 2 • N) (fun _ => r ^ 2 • M) (fun _ a => by
        rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, period_map_real_smul, hM,
          Complex.ofReal_natCast,
          Nat.cast_smul_eq_nsmul, smul_mulVec]) fun a c => by
        rw [Fintype.sum_unique, LinearMap.smul_apply, LinearMap.smul_apply, ← map_nsmul N _ c, form]
        push_cast
        ring
    simpa only [Fintype.prod_unique, Pi.mul_apply, Pi.pow_apply, LinearMap.smul_apply,
      map_nsmul] using this
  · obtain ⟨u, hu⟩ := e.lie_comparison_of_sequence_inclusion m hm
    have s : ((r ^ 4 * q * (d + 1) : ℕ) : ℝ) * (real_pairing (geometric_differential m) a : ℂ) =
        real_pairing (r ^ 2 • period_lattice_vector u) (N (r ^ 2 • a)) + d * real_pairing
          (r ^ 2 • period_lattice_vector u) (N (r ^ 2 • a)) := by
      rw [← hu, form]
      push_cast
      ring
    have sign : ((-1 : ℂ) ^ ((r ^ 2 : ℕ) ^ 2 * (u.1 ⬝ᵥ u.2) : ℤ)) ^ (d + 1) = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        odd.add_one.neg_one_pow,
        _root_.one_zpow]
    rw [stable_of_integral_pairing, s, complex_phase_add, complex_phase_nat_mul, smul_add, map_add,
      map_nsmul N _ (geometric_differential m), hu, mul_mul_mul_comm, ← mul_pow,
      period_lattice_term_translate e.exi_130 k₀, period_lattice_term_translate e.exi_130 k₀, mul_pow, mul_mul_mul_comm,
        ← pow_succ', sign,
      one_mul]
  · obtain ⟨u, hu⟩ := e.lie_comparison_of_sequence_inclusion _ ha
    have rat : admissible_period_coordinates (N (r ^ 2 • geometric_differential a)) :=
      ⟨r ^ i, r ^ 2 • u, pow_ne_zero i r₀, by
      rw [period_lattice_vector_nsmul, ← hu, ← Nat.cast_smul_eq_nsmul ℚ _ a, reindex_smul_1, Rat.cast_natCast,
        map_nsmul, map_smul, smul_comm]⟩
    exact R.mul_mem (b.period_lattice_membership k₀ rat l) (R.pow_mem (b.period_lattice_membership k₀ rat l') d)

end NumberFieldEmbeddings_1

end
