import P.TrdegOfIndependentCoordinatePolynomial_M58264
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.number_field_prime_condition_16
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ scale_eq_1 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}

def norm_kronecker_eq_mul (N : ℕ) (c : ι → Fin N) : ι → ℂ := (N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero fun i => (c i : ℕ)
def theta_residue_value (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) (N : ℕ) (y : ι → ℂ) (c : ι → Fin N) : ℂ := L Ω (norm_kronecker_eq_mul N c) Θ y
structure ThetaSeparation (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) : Prop where
  nz : ∀ y, arithmetic_compatibility_of_three_comparisons y → theta_residue_value Ω Θ 2 y ≠ 0
  inj : ∀ N, 0 < N → ∀ y y', arithmetic_compatibility_of_three_comparisons y → arithmetic_compatibility_of_three_comparisons y' → HomogeneousEliminationData (theta_residue_value Ω Θ (2 * N) y) (theta_residue_value Ω Θ (2 * N) y') →
    ∃ v ∈ adjoint_orbit_functions ι, y' = y + (2 * N : ℂ) • v
  prime_degree_bounds_map_cast_int_matrix : ∀ N, 0 < N → ∀ x : (ι → Fin (2 * N)) → ℂ, x ≠ 0 → (∀ k (P : MvPolynomial (ι → Fin (2 * N)) ℂ), P.IsHomogeneous k →
    (∀ y, arithmetic_compatibility_of_three_comparisons y → MvPolynomial.eval (theta_residue_value Ω Θ (2 * N) y) P = 0) → MvPolynomial.eval x P = 0) →
    ∃ y, arithmetic_compatibility_of_three_comparisons y ∧ HomogeneousEliminationData (theta_residue_value Ω Θ (2 * N) y) x
omit [Fintype ι] [DecidableEq ι] in
theorem scaled_character_mem_orbit {N : ℕ} (hN : 0 < N) (c : ι → Fin N) : (N : ℂ) • norm_kronecker_eq_mul N c ∈ adjoint_orbit_functions ι := by
  rw [norm_kronecker_eq_mul, smul_inv_smul₀ (by exact_mod_cast hN.ne')]; exact integer_frequency_mem _
omit [Fintype ι] [DecidableEq ι] in
theorem exists_level_decomposition {N : ℕ} (hN : 0 < N) {x : ι → ℂ} (hx : (N : ℂ) • x ∈ adjoint_orbit_functions ι) : ∃ c m, x = norm_kronecker_eq_mul N c + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m := by
  obtain ⟨a, ha⟩ := hx
  have h0 : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have : ∀ i, ∃ (b : Fin N) (k : ℤ), a i = (b : ℕ) + N * k := fun i => by
    have p := Int.emod_nonneg (a i) h0.ne'
    have q := Int.emod_lt_of_pos (a i) h0
    exact ⟨⟨(a i % N).toNat, by omega⟩, a i / N, by rw [Int.toNat_of_nonneg p, Int.emod_add_mul_ediv]⟩
  choose b k e using this
  refine ⟨b, k, smul_right_injective _ h1 ?_⟩
  change (N : ℂ) • x = _
  rw [← ha]; ext i; simp [norm_kronecker_eq_mul, int_family_apply, e i, h1, mul_add]
theorem ThetaSeparation.eval_ne_zero_iff_eventually (F : ThetaSeparation Ω Θ) (N : ℕ) {y : ι → ℂ} (hy : arithmetic_compatibility_of_three_comparisons y) : ∃ x, ((2 * N : ℕ) : ℂ) • x ∈ adjoint_orbit_functions ι ∧ L Ω x Θ y ≠ 0 :=
  let ⟨c, hc⟩ := Function.ne_iff.1 (F.nz y hy)
  ⟨_, smul_mem_of_dvd (Dvd.intro _ rfl) (scaled_character_mem_orbit two_pos c), hc⟩
theorem complex_condition_eval_mv_polynomial {κ' : Type} {f : (ι → ℂ) → κ' → ℂ} (h : ∀ c, complex_function_condition_2 fun y => f y c) (P : MvPolynomial κ' ℂ) :
    complex_function_condition_2 fun y => MvPolynomial.eval (f y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using complex_function_condition_const a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (h i)
theorem automorphism_eval_map_inverse {κ' : Type} (σ : ℂ ≃+* ℂ) (x : κ' → ℂ) (P : MvPolynomial κ' ℂ) :
    σ (MvPolynomial.eval x (MvPolynomial.map (σ.symm : ℂ →+* ℂ) P)) = MvPolynomial.eval (fun c => σ (x c)) P := by
  induction P using MvPolynomial.induction_on <;> simp [*, -MvPolynomial.eval_map]
theorem eval_split_polynomial_substitution {κ' : Type} {P : MvPolynomial κ' ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ' → ℂ) :
    MvPolynomial.eval (fun c => s * x c) P = s ^ k * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← h.degree_eq_sum_deg_support hd]; ring
omit [Fintype ι] [DecidableEq ι] in
theorem arithmetic_compatibility_of_three_comparisons.add {x y : ι → ℂ} (hx : arithmetic_compatibility_of_three_comparisons x) (hy : arithmetic_compatibility_of_three_comparisons y) : arithmetic_compatibility_of_three_comparisons (x + y) := fun i => by simp [hx i, hy i]
omit [Fintype ι] [DecidableEq ι] in
theorem arithmetic_compatibility_of_three_comparisons.fg_adjoin_and_is_transcendence_basis {x y : ι → ℂ} (hx : arithmetic_compatibility_of_three_comparisons x) (hy : arithmetic_compatibility_of_three_comparisons y) : arithmetic_compatibility_of_three_comparisons (x - y) := fun i => by simp [hx i, hy i]
omit [Fintype ι] [DecidableEq ι] in
theorem arithmetic_compatibility_of_three_comparisons.hol_100 {x : ι → ℂ} (hx : arithmetic_compatibility_of_three_comparisons x) (n : ℕ) : arithmetic_compatibility_of_three_comparisons ((n : ℂ)⁻¹ • x) := fun i => by simp [hx i]

def eventually_det_norm_controls_sum (ι : Type) [DecidableEq ι] : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℤ :=
  fromBlocks (fromBlocks 1 1 1 (-1)) (fromBlocks 1 1 1 (-1)) (fromBlocks 1 1 1 (-1)) (fromBlocks (-1) (-1) (-1) 1)
theorem quadruple_block_congruence (Ω : Matrix ι ι ℤ) : (eventually_det_norm_controls_sum ι)ᵀ * fromBlocks (fromBlocks Ω 0 0 Ω) 0 0 (fromBlocks Ω 0 0 Ω) * eventually_det_norm_controls_sum ι =
    (((2 : ℕ) : ℤ) ^ 2) • fromBlocks (fromBlocks Ω 0 0 Ω) 0 0 (fromBlocks Ω 0 0 Ω) := by
  have : (((2 : ℕ) : ℤ) ^ 2) • Ω = Ω + Ω + (Ω + Ω) := by module
  simp only [fromBlocks_smul, this, smul_zero]
  simp [eventually_det_norm_controls_sum, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add]
theorem lift_from_blocks (a b c d : Matrix ι ι ℤ) : bifiltration_and_deriv_compatibility_of_over (fromBlocks a b c d) = fromBlocks (bifiltration_and_deriv_compatibility_of_over a) (bifiltration_and_deriv_compatibility_of_over b) (bifiltration_and_deriv_compatibility_of_over c) (bifiltration_and_deriv_compatibility_of_over d) := by
  ext (i | i) (j | j) <;> rfl
theorem lift_commutes_with_block_form (J : Matrix ι ι ℝ) : bifiltration_and_deriv_compatibility_of_over (eventually_det_norm_controls_sum ι) * fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) =
    fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) * bifiltration_and_deriv_compatibility_of_over (eventually_det_norm_controls_sum ι) := by
  simp [eventually_det_norm_controls_sum, lift_from_blocks, fromBlocks_multiply]
theorem double_block_form_commutes (J : Matrix ι ι ℤ) : fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) * eventually_det_norm_controls_sum ι =
    eventually_det_norm_controls_sum ι * fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) := by
  simp [eventually_det_norm_controls_sum, fromBlocks_multiply]
theorem sum_difference_transform (p q : ι → ℂ) : ((2 : ℕ) : ℂ)⁻¹ • com_124 (eventually_det_norm_controls_sum ι) *ᵥ Sum.elim (Sum.elim p q) (Sum.elim p q) =
    Sum.elim (Sum.elim (p + q) (p - q)) (Sum.elim 0 0) := by
  simp only [eventually_det_norm_controls_sum, complexify_from_blocks, map_neg, map_one, fromBlocks_mulVec, neg_mulVec, one_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  ext ((i | i) | (i | i)) <;> simp <;> ring
def norm_sub_sq_le {ι : Type} (Θ : (ι → ℂ) → ℂ) (y : ι ⊕ ι → ℂ) : ℂ := Θ (y ∘ .inl) * Θ (y ∘ .inr)
def exists_bounded_germ_expression {ι : Type} (u : ℕ → Matrix ι ι ℤ) (N : ℕ) := fromBlocks (u N) 0 0 (u N)
theorem germ_expression_sum_bound {N : ℕ} {y y' q q' : ι → ℂ} {c d : ℂ} (h : theta_conjugation_relation Ω σ Θ scale_eq_1 u N y y' c) (h' : theta_conjugation_relation Ω σ Θ scale_eq_1 u N q q' d) :
    theta_conjugation_relation (fromBlocks Ω 0 0 Ω) σ (norm_sub_sq_le Θ) (norm_sub_sq_le scale_eq_1) (exists_bounded_germ_expression u) N (Sum.elim y q) (Sum.elim y' q') (c * d) := h.witt_filtration_finset_prod h'
theorem exists_nonvanishing_theta_translate {N : ℕ} {p p' q q' : ι → ℂ} {c : ℂ}
    (h : theta_conjugation_relation (fromBlocks Ω 0 0 Ω) σ (norm_sub_sq_le Θ) (norm_sub_sq_le scale_eq_1) (exists_bounded_germ_expression u) N (Sum.elim p q) (Sum.elim p' q') c)
    (h1 : ∃ x, (N : ℂ) • x ∈ adjoint_orbit_functions ι ∧ L Ω x Θ p ≠ 0) (h2 : ∃ x, (N : ℂ) • x ∈ adjoint_orbit_functions ι ∧ L Ω x Θ q ≠ 0) :
    ∃ a b, theta_conjugation_relation Ω σ Θ scale_eq_1 u N p p' a ∧ theta_conjugation_relation Ω σ Θ scale_eq_1 u N q q' b ∧ a * b = c := theta_conjugation_block_product h h1 h2
theorem ThetaSeparation.exists_nonzero_block_orbit (F : ThetaSeparation Ω Θ) (N : ℕ) {p q : ι → ℂ} (hp : arithmetic_compatibility_of_three_comparisons p) (hq : arithmetic_compatibility_of_three_comparisons q) : ∃ x, ((2 * N : ℕ) : ℂ) • x ∈ adjoint_orbit_functions (ι ⊕ ι) ∧
    L (fromBlocks Ω 0 0 Ω) x (norm_sub_sq_le Θ) (Sum.elim p q) ≠ 0 := by
  obtain ⟨x, ⟨m, hm⟩, a⟩ := F.eval_ne_zero_iff_eventually N hp
  obtain ⟨z, ⟨n, hn⟩, b⟩ := F.eval_ne_zero_iff_eventually N hq
  refine ⟨Sum.elim x z, ⟨Sum.elim m n, ?_⟩, (theta_block_diagonal_factorization Θ Θ _ _).trans_ne (mul_ne_zero a b)⟩
  ext (i | i)
  exacts [congrFun hm i, congrFun hn i]
structure ThetaTranslationData (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ scale_eq_1 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (κ : ℂ) : Prop where
  D : ∃ χ J, ApproximateRootTranslations Ω χ J Θ
  D' : ∃ χ J, ApproximateRootTranslations Ω χ J scale_eq_1
  h : ThetaConjugacySystem Ω σ Θ scale_eq_1 u
  v : Val σ Θ scale_eq_1 u κ
  F : ThetaSeparation Ω Θ
  F' : ThetaSeparation Ω scale_eq_1
namespace ThetaTranslationData
variable (S : ThetaTranslationData Ω σ Θ scale_eq_1 u κ) {N : ℕ} (hN : 0 < N)
include S hN
theorem exists_theta_conjugate {y : ι → ℂ} (hy : arithmetic_compatibility_of_three_comparisons y) : ∃ y' c, arithmetic_compatibility_of_three_comparisons y' ∧ theta_conjugation_relation Ω σ Θ scale_eq_1 u (2 * N) y y' c := by
  obtain ⟨⟨χ, J, D⟩, ⟨χ', J', D'⟩, h, v, F, F'⟩ := S
  obtain ⟨w, -, hw⟩ := h.exi_104 D'
  have hM : 0 < 2 * N := by omega
  have hK : 0 < 2 * (2 * N) ^ 2 := by positivity
  set W := w (2 * (2 * N) ^ 2)
  have distinguished_exponent_value : ConjugatePeriodLattice (2 * (2 * N) ^ 2) (u (2 * (2 * N) ^ 2) * W) 1 := conjugate_period_lattice_iff_local.2 (by simpa using (hw _ hK).2)
  have mem_weight_of_fixed_of_mem_weight : ConjugatePeriodLattice (2 * (2 * N) ^ 2) (W * u (2 * (2 * N) ^ 2)) 1 := conjugate_period_lattice_iff_local.2 (by simpa using (hw _ hK).1)
  have rat : ∀ t, bounded_ideal_neighborhood t → ∃ t' a, arithmetic_compatibility_of_three_comparisons t' ∧ ∀ z, ((2 * N : ℕ) : ℂ) • z ∈ adjoint_orbit_functions ι →
      σ (L Ω (com_124 W *ᵥ z) Θ t) = a * L Ω z scale_eq_1 t' := by
    rintro t ⟨n, hn, ht⟩
    have h1 : 0 < n * (2 * N) := by positivity
    have p := ((v.pm h1).trdeg_of_independent_coordinate_polynomials h D.form h1 (smul_mem_of_dvd (Dvd.intro _ rfl) ht)).galois_prime_set_estimate h D' h1 (Dvd.intro_left _ rfl)
    rw [zero_add, zero_add] at p
    generalize κ * _ / _ = a at p
    refine ⟨_, a, (bounded_ideal_neighborhood.mul ⟨n, hn, ht⟩ (u (2 * (n * (2 * N)) ^ 2))).commute_or_bounded_common_multiple, fun z hz => (p _ (smul_mul_vec_mem_of_integral W hz)).trans ?_⟩
    rw [mulVec_mulVec, ← map_mul, D'.linear_form_complexification_eq distinguished_exponent_value dvd_rfl hz, map_one, one_mulVec]
  have ext : ∀ x, ((2 * N : ℕ) : ℂ) • x ∈ adjoint_orbit_functions ι → ∃ (c : _) (ρ : ℂ), L Ω x Θ = ρ • L Ω (com_124 W *ᵥ norm_kronecker_eq_mul (2 * N) c) Θ ∧
      L Ω (com_124 (u (2 * (2 * N) ^ 2)) *ᵥ x) scale_eq_1 = σ ρ • L Ω (norm_kronecker_eq_mul (2 * N) c) scale_eq_1 := fun x hx => by
    have hz := smul_mul_vec_mem_of_integral (u (2 * (2 * N) ^ 2)) hx
    obtain ⟨c, m, e⟩ := exists_level_decomposition hM hz
    have e1 := D.linear_form_complexification_eq mem_weight_of_fixed_of_mem_weight dvd_rfl hx
    rw [map_one, one_mulVec, map_mul, ← mulVec_mulVec] at e1
    rw [← e1]
    have e2 := D.twisted_lattice_series_formula (com_124 W *ᵥ norm_kronecker_eq_mul (2 * N) c) (W *ᵥ m)
    have spe_100 := D'.twisted_lattice_series_formula (norm_kronecker_eq_mul (2 * N) c) m
    rw [← complexify_matrix_mul_vec_eq, ← mulVec_add] at e2
    rw [← e] at e2 spe_100
    refine ⟨c, _, e2, spe_100.trans (congrArg (· • _) ?_)⟩
    obtain ⟨t, ht, h0⟩ : ∃ t, bounded_ideal_neighborhood t ∧ L Ω (com_124 W *ᵥ norm_kronecker_eq_mul (2 * N) c) Θ t ≠ 0 := by
      by_contra! hn
      exact linear_transform_ne_zero _ D.ne (funext ((period_family_closed_under_translation D.form D.integral_of_derivation_valuation_bounds _).1.rank_correction_bound (complex_function_condition_const 0) hn))
    obtain ⟨t', a, -, r⟩ := rat t ht
    have r1 := r _ hz
    rw [← map_ne_zero σ] at h0
    rw [e2, spe_100, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul σ, mul_left_comm,
      ← r _ (scaled_character_mem_orbit hM c)] at r1
    exact (mul_right_cancel₀ h0 r1).symm
  obtain ⟨y', hy', s, -, e⟩ := F'.prime_degree_bounds_map_cast_int_matrix N hN (fun c => σ (L Ω (com_124 W *ᵥ norm_kronecker_eq_mul (2 * N) c) Θ y)) (fun h0 => by
      obtain ⟨x, hx, h1⟩ := F.eval_ne_zero_iff_eventually N hy
      obtain ⟨c, ρ, e1, -⟩ := ext x hx
      exact h1 (by rw [e1, Pi.smul_apply, (map_eq_zero σ).1 (congrFun h0 c), smul_zero])) fun k P hP h0 => by
    rw [← automorphism_eval_map_inverse, map_eq_zero]
    refine (complex_condition_eval_mv_polynomial (fun c => (period_family_closed_under_translation D.form D.integral_of_derivation_valuation_bounds _).1) _).rank_correction_bound (complex_function_condition_const 0) (fun t ht => ?_) y
    obtain ⟨t', a, ht', r⟩ := rat t ht
    rw [← map_eq_zero σ, automorphism_eval_map_inverse]
    simp only [r _ (scaled_character_mem_orbit hM _)]
    exact (eval_split_polynomial_substitution hP a _).trans (mul_eq_zero_of_right _ (h0 t' ht'))
  refine ⟨y', s, hy', fun x hx => ?_⟩
  obtain ⟨c, ρ, e1, e2⟩ := ext x hx
  rw [e2, e1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, congrFun e c, mul_left_comm]; rfl
theorem lift_unique_of_jacobian {y p q : ι → ℂ} {a b : ℂ} (hy : arithmetic_compatibility_of_three_comparisons y) (hp : arithmetic_compatibility_of_three_comparisons p) (hq : arithmetic_compatibility_of_three_comparisons q) (h1 : theta_conjugation_relation Ω σ Θ scale_eq_1 u (2 * N) y p a)
    (h2 : theta_conjugation_relation Ω σ Θ scale_eq_1 u (2 * N) y q b) : ∃ v ∈ adjoint_orbit_functions ι, q = p + (2 * N : ℂ) • v ∧ b = a * ex (-(N * exists_integral_adjoint_separator Ω v p)) := by
  obtain ⟨-, ⟨χ', J', D'⟩, h, -, F, F'⟩ := S
  obtain ⟨w, -, hw⟩ := h.exi_104 D'
  have hK : 0 < 2 * (2 * N) ^ 2 := by positivity
  have distinguished_exponent_value : ConjugatePeriodLattice (2 * (2 * N) ^ 2) (u (2 * (2 * N) ^ 2) * w (2 * (2 * N) ^ 2)) 1 :=
    conjugate_period_lattice_iff_local.2 (by simpa using (hw _ hK).2)
  have exi_122 := (h2.const h2 (F.eval_ne_zero_iff_eventually N hy)).1
  obtain ⟨v, wed_100, rfl⟩ := F'.inj N hN p q hp hq ⟨a / b, div_ne_zero (h1.const h1 (F.eval_ne_zero_iff_eventually N hy)).1 exi_122, funext fun c => by
    have hz := scaled_character_mem_orbit (by omega) c
    have := (h1 _ (smul_mul_vec_mem_of_integral (w (2 * (2 * N) ^ 2)) hz)).symm.trans (h2 _ (smul_mul_vec_mem_of_integral _ hz))
    rw [mulVec_mulVec, ← map_mul, D'.linear_form_complexification_eq distinguished_exponent_value dvd_rfl hz, map_one, one_mulVec] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff exi_122, mul_comm]; exact this.symm⟩
  exact ⟨v, wed_100, rfl, (h2.const (h1.shift D' wed_100) (F.eval_ne_zero_iff_eventually N hy)).2⟩
omit hN in
theorem elimination_on_chart_overlap : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) (p q p' q' : ι → ℂ) (a b : ℂ), 0 < N → arithmetic_compatibility_of_three_comparisons p → arithmetic_compatibility_of_three_comparisons q →
    theta_conjugation_relation Ω σ Θ scale_eq_1 u (2 * N * N₀) p p' a → theta_conjugation_relation Ω σ Θ scale_eq_1 u (2 * N * N₀) q q' b → ∃ c d,
      theta_conjugation_relation Ω σ Θ scale_eq_1 u (2 * N) (p + q) (p' + q') c ∧ theta_conjugation_relation Ω σ Θ scale_eq_1 u (2 * N) (p - q) (p' - q') d ∧
        c * d * (κ * κ) = a * b * (a * b) := by
  obtain ⟨⟨χ, J, D⟩, ⟨χ', J', D'⟩, h, v, F, -⟩ := S
  have h2 : ThetaConjugacySystem _ σ (norm_sub_sq_le Θ) (norm_sub_sq_le scale_eq_1) (exists_bounded_germ_expression u) := h.witt_filtration_finset_prod
  have h4 : ThetaConjugacySystem _ σ (norm_sub_sq_le (norm_sub_sq_le Θ)) (norm_sub_sq_le (norm_sub_sq_le scale_eq_1)) (exists_bounded_germ_expression (exists_bounded_germ_expression u)) := h2.witt_filtration_finset_prod
  have D2 : ApproximateRootTranslations _ _ _ (norm_sub_sq_le Θ) := D.witt_filtration_finset_prod
  have PolynomialDifferentials_2 : ApproximateRootTranslations _ _ _ (norm_sub_sq_le (norm_sub_sq_le Θ)) := D2.witt_filtration_finset_prod
  have E2 : ApproximateRootTranslations _ _ _ (norm_sub_sq_le scale_eq_1) := D'.witt_filtration_finset_prod
  have finitary_prime_condition : ApproximateRootTranslations _ _ _ (norm_sub_sq_le (norm_sub_sq_le scale_eq_1)) := E2.witt_filtration_finset_prod
  obtain ⟨k, hk⟩ := h4.val
  obtain ⟨N₀, h0, H⟩ := approximate_root_translation_comparison PolynomialDifferentials_2 PolynomialDifferentials_2 finitary_prime_condition finitary_prime_condition h4 h4 hk hk two_pos
    (quadruple_block_congruence Ω) (lift_commutes_with_block_form J) (quadruple_block_congruence Ω) fun N _ => conjugate_period_lattice_iff_local.2 (congrArg _ (double_block_form_commutes (u N)))
  refine ⟨N₀, h0, fun N p q p₁ q₁ a b hN hp hq s1 s2 => ?_⟩
  have hM : 0 < 2 * N := by omega
  have H1 := H _ _ _ _ hM (germ_expression_sum_bound (germ_expression_sum_bound s1 s2) (germ_expression_sum_bound s1 s2))
  have tendsto_inv_pow_at_top_zero : arithmetic_compatibility_of_three_comparisons (0 : ι → ℂ) := fun _ => rfl
  rw [sum_difference_transform, sum_difference_transform, mul_div_cancel_right₀ _ hk.1] at H1
  obtain ⟨c₁, c₂, t1, t2, matrix_submodule_bound_combined⟩ := exists_nonvanishing_theta_translate H1 (F.exists_nonzero_block_orbit N (hp.add hq) (hp.fg_adjoin_and_is_transcendence_basis hq)) (F.exists_nonzero_block_orbit N tendsto_inv_pow_at_top_zero tendsto_inv_pow_at_top_zero)
  have polynomial_criterion_of_valuation_reduction := (t2.const (germ_expression_sum_bound (v.pm hM) (v.pm hM)) (F.exists_nonzero_block_orbit N tendsto_inv_pow_at_top_zero tendsto_inv_pow_at_top_zero)).2
  obtain ⟨c, d, integral_base_of_positive_level, valuation_of_lie_reduction_1, prime_condition_of_torsion_uniformization⟩ := exists_nonvanishing_theta_translate t1 (F.eval_ne_zero_iff_eventually N (hp.add hq)) (F.eval_ne_zero_iff_eventually N (hp.fg_adjoin_and_is_transcendence_basis hq))
  exact ⟨c, d, integral_base_of_positive_level, valuation_of_lie_reduction_1, by rw [prime_condition_of_torsion_uniformization, ← polynomial_criterion_of_valuation_reduction, matrix_submodule_bound_combined]⟩
theorem exists_bounded_integral_realization {p q p' q' : ι → ℂ} {a b : ℂ} (hp : arithmetic_compatibility_of_three_comparisons p) (hq : arithmetic_compatibility_of_three_comparisons q) (hp' : arithmetic_compatibility_of_three_comparisons p') (hq' : arithmetic_compatibility_of_three_comparisons q')
    (h1 : theta_conjugation_relation Ω σ Θ scale_eq_1 u (2 * N) p p' a) (h2 : theta_conjugation_relation Ω σ Θ scale_eq_1 u (2 * N) q q' b) : ∃ c d,
      theta_conjugation_relation Ω σ Θ scale_eq_1 u (2 * N) (p + q) (p' + q') c ∧ theta_conjugation_relation Ω σ Θ scale_eq_1 u (2 * N) (p - q) (p' - q') d ∧
        c * d * κ ^ 2 = a ^ 2 * b ^ 2 := by
  obtain ⟨χ', J', D'⟩ := S.D'
  obtain ⟨N₀, h0, H⟩ := S.elimination_on_chart_overlap
  have h_loc_21736 : 0 < N * N₀ := by positivity
  obtain ⟨p₁, a₁, r1, s1⟩ := S.exists_theta_conjugate h_loc_21736 hp
  obtain ⟨q₁, b₁, r2, s2⟩ := S.exists_theta_conjugate h_loc_21736 hq
  obtain ⟨l, hl, rfl, rfl⟩ := S.lift_unique_of_jacobian hN hp r1 hp' (s1.galois_prime_set_estimate S.h D' (by omega) ⟨N₀, by ring⟩) h1
  obtain ⟨m, hm, rfl, rfl⟩ := S.lift_unique_of_jacobian hN hq r2 hq' (s2.galois_prime_set_estimate S.h D' (by omega) ⟨N₀, by ring⟩) h2
  rw [← mul_assoc] at s1 s2
  obtain ⟨c, d, integral_base_of_positive_level, valuation_of_lie_reduction_1, matrix_submodule_bound_combined⟩ := H N _ _ _ _ _ _ hN hp hq s1 s2
  have polynomial_criterion_of_valuation_reduction := integral_base_of_positive_level.shift D' (add_mem hl hm)
  have prime_condition_of_torsion_uniformization := valuation_of_lie_reduction_1.shift D' (sub_mem hl hm)
  rw [smul_add, add_add_add_comm] at polynomial_criterion_of_valuation_reduction
  rw [smul_sub, ← add_sub_add_comm] at prime_condition_of_torsion_uniformization
  refine ⟨_, _, polynomial_criterion_of_valuation_reduction, prime_condition_of_torsion_uniformization, ?_⟩
  have : ex (-(N * exists_integral_adjoint_separator Ω (l + m) (p₁ + q₁))) * ex (-(N * exists_integral_adjoint_separator Ω (l - m) (p₁ - q₁))) =
      ex (-(N * exists_integral_adjoint_separator Ω l p₁)) ^ 2 * ex (-(N * exists_integral_adjoint_separator Ω m q₁)) ^ 2 := by
    simp only [pow_two, ← determinant_product_equations_add, exists_integral_adjoint_separator, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
    congr 1; ring
  linear_combination c * d * κ ^ 2 * this + ex (-(N * exists_integral_adjoint_separator Ω l p₁)) ^ 2 * ex (-(N * exists_integral_adjoint_separator Ω m q₁)) ^ 2 * matrix_submodule_bound_combined
def rel_index_bound_and_finite_cover : AddSubgroup ((ι → ℂ) × (ι → ℂ)) where
  carrier := {p | arithmetic_compatibility_of_three_comparisons p.1 ∧ arithmetic_compatibility_of_three_comparisons p.2 ∧ ∃ c, theta_conjugation_relation Ω σ Θ scale_eq_1 u (2 * N) p.1 p.2 c}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, κ, S.v.pm (by omega)⟩
  add_mem' := fun ⟨a, b, _, h⟩ ⟨a', b', _, h'⟩ =>
    let ⟨c, _, h, _⟩ := S.exists_bounded_integral_realization hN a a' b b' h h'; ⟨a.add a', b.add b', c, h⟩
  neg_mem' := fun ⟨a, b, _, h⟩ => by
    obtain ⟨_, c, -, h, -⟩ := S.exists_bounded_integral_realization hN (fun _ => rfl) a (fun _ => rfl) b (S.v.pm (by omega)) h
    exact ⟨fun i => by simpa using a i, fun i => by simpa using b i, c, by simpa using h⟩
theorem local_integrality_bound {n K : ℕ} (hK : 0 < K) (hd : N * n ∣ K) {y y' : ι → ℂ} (h : (y, y') ∈ S.rel_index_bound_and_finite_cover hK) :
    ((n : ℂ)⁻¹ • y, (n : ℂ)⁻¹ • y') ∈ S.rel_index_bound_and_finite_cover hN := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨χ', J', D'⟩ := S.D'
  obtain ⟨e, rfl⟩ := hd
  have h0 : (n : ℂ) ≠ 0 := by rw [Nat.cast_ne_zero]; rintro rfl; simp at hK
  obtain ⟨w, d, r, s⟩ := S.exists_theta_conjugate hK (a.hol_100 n)
  obtain ⟨-, r', d', s'⟩ := (S.rel_index_bound_and_finite_cover hK).nsmul_mem (x := (_, w)) ⟨a.hol_100 n, r, d, s⟩ n
  simp only [Prod.smul_mk, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ h0] at r' s'
  obtain ⟨v, wed_100, e1, -⟩ := S.lift_unique_of_jacobian hK a r' b s' h
  refine ⟨a.hol_100 n, b.hol_100 n, d * ex (-(N * exists_integral_adjoint_separator Ω ((e : ℂ) • v) w)), ?_⟩
  convert (s.galois_prime_set_estimate S.h D' (by omega) (M := 2 * N) ⟨n * e, by ring⟩).shift D' (nat_smul_mem_adjoint_orbit e wed_100) using 1
  change _ • y' = _
  rw [show y' = _ from e1, smul_add, inv_smul_smul₀ h0, smul_smul, smul_smul]
  congr 2; push_cast; field_simp
end ThetaTranslationData

theorem character_eq_exp_dot_product {κ' : Type} [Fintype κ'] [DecidableEq κ'] {φ : (κ' → ℤ) → ℂ} (h0 : ∀ x, φ x ≠ 0)
    (h : ∀ x z, φ (x + z) = φ x * φ z) {a : κ' → ℂ} (ha : ∀ i, φ (Pi.single i 1) = ex (a i)) (x : κ' → ℤ) :
    φ x = ex (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x ⬝ᵥ a) := by
  have z : φ 0 = 1 := mul_left_cancel₀ (h0 0) (by rw [← h, add_zero, mul_one])
  induction x using Pi.single_induction with
  | zero => simp [z, ex_zero_2]
  | add x y p q => rw [h, p, q, map_add, add_dotProduct, determinant_product_equations_add]
  | single i n =>
    have : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i n) ⬝ᵥ a = n * a i := by simp [dotProduct, int_family_apply, Pi.single_apply]
    rw [this]; clear this
    induction n using Int.induction_on with
    | zero => simp [z, ex_zero_2]
    | succ n ih => rw [Pi.single_add, h, ih, ha, ← determinant_product_equations_add]; congr 1; push_cast; ring
    | pred n ih =>
      refine mul_right_cancel₀ (ex_pow_succ_ne_zero (a i)) ?_
      rw [← determinant_product_equations_add, ← ha, ← h, ← Pi.single_add, sub_add_cancel, ih]; congr 1; push_cast; ring
theorem exists_hermitian_quadratic_potential {κ' : Type} [Fintype κ'] [DecidableEq κ'] {f : (κ' → ℤ) → ℂ} (h0 : ∀ x, f x ≠ 0) (h1 : f 0 = 1)
    (h : ∀ x y, f (x + y) * f (x - y) = f x ^ 2 * f y ^ 2) :
    ∃ a : Matrix κ' κ' ℂ, a.IsSymm ∧ ∀ x, f ((4 : ℤ) • x) = ex (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x ⬝ᵥ a *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) := by
  have ev : ∀ y, f (-y) = f y := fun y => mul_left_cancel₀ (h0 y) (by simpa [h1, pow_two] using h 0 y)
  have two : ∀ x, f (x + x) = f x ^ 4 := fun x => by have := h x x; rw [sub_self, h1] at this; linear_combination this
  let p : (κ' → ℤ) → (κ' → ℤ) → ℂ := fun x y => f (x + y) / f (x - y)
  have p0 : ∀ x y, p x y ≠ 0 := fun x y => div_ne_zero (h0 _) (h0 _)
  have zero_free_polydisc_iff_ring_bifiltration : ∀ x y, p x y = p y x := fun x y => by simp only [p]; rw [add_comm, ← ev (x - y), neg_sub]
  have pa : ∀ x z y, p (x + z) y * p (x - z) y = p x y ^ 2 := fun x z y => by
    simp only [p]
    rw [div_mul_div_comm, add_right_comm, sub_add_eq_add_sub, h, add_sub_right_comm, sub_right_comm, h, div_pow,
      mul_div_mul_right _ _ (pow_ne_zero 2 (h0 z))]
  have pd : ∀ x y, p (x + x) y = p x y ^ 2 := fun x y => by
    have := pa x x y
    rwa [sub_self, zero_free_polydisc_iff_ring_bifiltration 0, show p y 0 = 1 by simp [p, h0], mul_one] at this
  have pb : ∀ x z y, p (x + z) y ^ 4 = p x y ^ 4 * p z y ^ 4 := fun x z y => by
    have := pa (x + z) (x - z) y
    rw [add_add_sub_cancel, add_sub_sub_cancel, pd, pd] at this
    linear_combination -(p (x + z) y ^ 2 + p x y ^ 2 * p z y ^ 2) * this
  have eta_100 : ∀ z : ℂ, z ≠ 0 → z = ex (log z / (2 * Real.pi * I)) := fun z hz => by
    rw [ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log hz]
  refine ⟨Matrix.of fun i j => log (p (Pi.single i 1) (Pi.single j 1) ^ 4) / (2 * Real.pi * I),
    by ext i j; simp only [transpose_apply, of_apply, zero_free_polydisc_iff_ring_bifiltration (Pi.single j 1)], fun x => ?_⟩
  rw [show (4 : ℤ) • x = x + x + (x + x) by module, two, show f (x + x) = p x x by simp [p, h1]]
  refine character_eq_exp_dot_product (φ := fun z => p z x ^ 4) (fun z => pow_ne_zero 4 (p0 _ _)) (fun a b => pb a b x) (fun i => ?_) x
  refine (character_eq_exp_dot_product (φ := fun z => p (Pi.single i 1) z ^ 4) (fun z => pow_ne_zero 4 (p0 _ _))
    (fun a b => by simp only [zero_free_polydisc_iff_ring_bifiltration (Pi.single i 1), pb]) (fun j => eta_100 _ (pow_ne_zero 4 (p0 _ _))) x).trans ?_
  rw [dotProduct_comm]; rfl

end SiegelGeometry.number_field_prime_condition_16
