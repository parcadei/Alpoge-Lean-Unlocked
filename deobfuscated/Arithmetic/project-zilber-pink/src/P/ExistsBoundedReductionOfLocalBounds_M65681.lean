import P.FgAdjoinAndIsTranscendenceBasis_M66661
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.number_field_prime_condition_16
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J₀ J' : Matrix ι ι ℝ} {Θ scale_eq_1 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ}

abbrev modular_matrix_family (ι ρ : Type) := ι ⊕ (ρ ⊕ ρ)
abbrev lie_word_functional_list (ι ρ R : Type) := Matrix (modular_matrix_family ι ρ) (modular_matrix_family ι ρ) R
def matrix_index_list_1 {R : Type} [CommRing R] (ρ : Type) [DecidableEq ρ] (Ω : Matrix ι ι R) : lie_word_functional_list ι ρ R :=
  fromBlocks Ω 0 0 (fromBlocks 0 (-1) 1 0)
def block_matrix_data {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R) (c : Matrix ρ ρ R) :
    lie_word_functional_list ι ρ R := fromBlocks a (fromCols 0 b) (fromRows q 0) (fromBlocks (k • 1) c 0 1)
abbrev ratio_lt_one_of_pow_lt {ι ρ R : Type} (x : ι → R) (t n : ρ → R) : modular_matrix_family ι ρ → R := Sum.elim x (Sum.elim t n)
def rel_101 (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) (v : Matrix ι ρ ℂ) (s : Matrix ρ ρ ℂ) (y : modular_matrix_family ι ρ → ℂ) : ℂ :=
  L Ω (y ∘ .inl) Θ (v *ᵥ (-(y ∘ .inr ∘ .inr))) *
    ex ((-(y ∘ .inr ∘ .inr)) ⬝ᵥ (s *ᵥ (-(y ∘ .inr ∘ .inr)) + y ∘ .inr ∘ .inl) / 2)
omit [DecidableEq ρ] in
theorem translated_locus_formula (x : ι → ℂ) (t m : ρ → ℂ) :
    rel_101 Ω Θ v s (ratio_lt_one_of_pow_lt x t (-m)) = L Ω x Θ (v *ᵥ m) * ex (m ⬝ᵥ (s *ᵥ m + t) / 2) := by
  have : -((ratio_lt_one_of_pow_lt x t (-m)) ∘ Sum.inr ∘ Sum.inr) = m := neg_neg m
  rw [rel_101, this]; rfl
theorem exists_modular_family_representation {ι ρ : Type} (y : modular_matrix_family ι ρ → ℂ) : ∃ x t m, y = ratio_lt_one_of_pow_lt x t (-m) :=
  ⟨y ∘ .inl, y ∘ .inr ∘ .inl, -(y ∘ .inr ∘ .inr), by ext (i | i | i) <;> simp⟩
theorem exists_common_integral_multiple {ι ρ : Type} {c : ℂ} {x : ι → ℂ} {t m : ρ → ℂ} :
    c • ratio_lt_one_of_pow_lt x t (-m) ∈ adjoint_orbit_functions (modular_matrix_family ι ρ) ↔ c • x ∈ adjoint_orbit_functions ι ∧ c • t ∈ adjoint_orbit_functions ρ ∧ c • m ∈ adjoint_orbit_functions ρ := by
  refine ⟨fun ⟨a, h⟩ => ⟨⟨a ∘ .inl, funext fun i => congrFun h (.inl i)⟩, ⟨a ∘ .inr ∘ .inl,
    funext fun i => congrFun h (.inr (.inl i))⟩, neg_mem_iff.1 ⟨a ∘ .inr ∘ .inr, funext fun i =>
      (congrFun h (.inr (.inr i))).trans (by simp)⟩⟩, fun ⟨⟨a, h⟩, ⟨b, h'⟩, h''⟩ => ?_⟩
  obtain ⟨d, h''⟩ := neg_mem h''
  refine ⟨ratio_lt_one_of_pow_lt a b d, ?_⟩
  ext (i | i | i)
  exacts [congrFun h i, congrFun h' i, (congrFun h'' i).trans (by simp)]
omit [DecidableEq ι] in
theorem block_mul_vector {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R)
    (c : Matrix ρ ρ R) (x : ι → R) (t m : ρ → R) :
    block_matrix_data a b q k c *ᵥ ratio_lt_one_of_pow_lt x t (-m) = ratio_lt_one_of_pow_lt (a *ᵥ x - b *ᵥ m) (q *ᵥ x + k • t - c *ᵥ m) (-m) := by
  simp [block_matrix_data, fromBlocks_mulVec, smul_mulVec, mulVec_neg, sub_eq_add_neg, ← Sum.elim_add_add, add_assoc]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem map_matrix_mul_2 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : Matrix ι ι R) (b : Matrix ι ρ R)
    (q : Matrix ρ ι R) (k : R) (c : Matrix ρ ρ R) :
    (block_matrix_data a b q k c).map f = block_matrix_data (a.map f) (b.map f) (q.map f) (f k) (c.map f) := by
  ext (i | i | i) (j | j | j) <;> simp [block_matrix_data, one_apply, apply_ite f]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem map_matrix_index_list {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : Matrix ι ι R) :
    (matrix_index_list_1 ρ a).map f = matrix_index_list_1 ρ (a.map f) := by
  ext (i | i | i) (j | j | j) <;> simp [matrix_index_list_1, one_apply, apply_ite f]
theorem CommonFormallyEtaleHypersurfaceChart.matrix_criterion_of_valuation_reduction (F : CommonFormallyEtaleHypersurfaceChart Ω) : CommonFormallyEtaleHypersurfaceChart (matrix_index_list_1 ρ Ω) :=
  ⟨by simp [matrix_index_list_1, fromBlocks_transpose, F.ad_kernel_stable, fromBlocks_neg], by
    rw [← fromBlocks_one, ← fromBlocks_one (l := ρ), fromBlocks_neg, fromBlocks_neg]
    simp [matrix_index_list_1, fromBlocks_multiply, F.sq]⟩
theorem quadratic_pairing_transform (b : Matrix ι ρ ℂ) (a : Matrix ι ι ℂ) (m : ρ → ℂ) (x : ι → ℂ) :
    m ⬝ᵥ (bᵀ * com_124 Ω * a) *ᵥ x = exists_integral_adjoint_separator Ω (b *ᵥ m) (a *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, exists_integral_adjoint_separator]
theorem relation_witness_block_action (F : CommonFormallyEtaleHypersurfaceChart Ω) (a : Matrix ι ι ℂ) (b : Matrix ι ρ ℂ) (k : ℂ) (c : Matrix ρ ρ ℂ) (x : ι → ℂ) (t m : ρ → ℂ) :
    rel_101 Ω Θ v s (block_matrix_data a b (-(bᵀ * com_124 Ω * a)) k c *ᵥ ratio_lt_one_of_pow_lt x t (-m)) = L Ω (a *ᵥ x) Θ ((v - b) *ᵥ m) *
      (ex ((m ⬝ᵥ (s - c) *ᵥ m + exists_integral_adjoint_separator Ω (b *ᵥ m) (v *ᵥ m)) / 2) * ex (k * (m ⬝ᵥ t) / 2)) := by
  rw [block_mul_vector, translated_locus_formula, translation_operator_apply, translation_operator_apply, sub_mulVec, sub_add_eq_add_sub, add_sub_assoc (v *ᵥ m), mul_right_comm, mul_right_comm _ (Θ _),
    ← determinant_product_equations_add, ← determinant_product_equations_add, ← determinant_product_equations_add]
  congr 2
  have := F.commute_local_parameter_pow (b *ᵥ m) (a *ᵥ x)
  simp only [neg_mulVec, dotProduct_add, dotProduct_sub, dotProduct_neg, quadratic_pairing_transform, dotProduct_smul, smul_eq_mul, sub_mulVec]
  simp only [exists_integral_adjoint_separator, mulVec_sub, sub_dotProduct, dotProduct_sub] at this ⊢
  linear_combination (-1 / 2) * this
def bounded_block_product_decomposition {R : Type} [CommRing R] (U : lie_word_functional_list ι ρ R) : Prop := ∀ j, U (.inr (.inr j)) = Pi.single (.inr (.inr j)) 1
omit [Fintype ι] [Fintype ρ] in
theorem block_matrix_height_condition {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R)
    (c : Matrix ρ ρ R) : bounded_block_product_decomposition (block_matrix_data a b q k c) := fun j => by
  ext (i | i | i) <;> simp [block_matrix_data, one_apply, Pi.single_apply, eq_comm]
theorem bounded_block_product_decomposition.exi_110 {U : lie_word_functional_list ι ρ ℤ} (h : bounded_block_product_decomposition U) (y : modular_matrix_family ι ρ → ℂ) (j : ρ) : (com_124 U *ᵥ y) (.inr (.inr j)) = y (.inr (.inr j)) := by
  simp [mulVec, dotProduct, complexify_quadratic_matrix_apply, h j, Pi.single_apply]
theorem bounded_block_product_decomposition.mul {R : Type} [CommRing R] {U : lie_word_functional_list ι ρ R} (h : bounded_block_product_decomposition U) (V : lie_word_functional_list ι ρ R) (j : ρ) :
    (U * V) (.inr (.inr j)) = V (.inr (.inr j)) := by
  ext a; simp [mul_apply, h j, Pi.single_apply]
omit [Fintype ι] [Fintype ρ] in
theorem bounded_block_product_decomposition.map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {U : lie_word_functional_list ι ρ R} (h : bounded_block_product_decomposition U) : bounded_block_product_decomposition (U.map f) :=
  fun j => by ext a; simp [h j, Pi.single_apply, apply_ite f]
theorem theta_period_shift_1 (D : ApproximateRootTranslations Ω χ J₀ Θ) {N : ℕ} {y w : modular_matrix_family ι ρ → ℂ} (hy : (N : ℂ) • y ∈ adjoint_orbit_functions _) (hw : w ∈ adjoint_orbit_functions _)
    (h0 : ∀ j, ((2 * N : ℂ) • w) (.inr (.inr j)) = 0) : rel_101 Ω Θ v s (y + (2 * N : ℂ) • w) = rel_101 Ω Θ v s y := by
  obtain ⟨x, t, m, rfl⟩ := exists_modular_family_representation y
  obtain ⟨x', t', m', rfl⟩ := exists_modular_family_representation w
  rw [← one_smul ℂ (ratio_lt_one_of_pow_lt _ _ _), exists_common_integral_multiple, one_smul, one_smul] at hw
  obtain ⟨a, -, c⟩ := exists_common_integral_multiple.1 hy
  obtain ⟨n, hn⟩ := adjoint_separator_integral 1 c hw.2.1
  have : ratio_lt_one_of_pow_lt x t (-m) + (2 * N : ℂ) • ratio_lt_one_of_pow_lt x' t' (-m') = ratio_lt_one_of_pow_lt (x + (2 * N : ℂ) • x') (t + (2 * N : ℂ) • t') (-m) := by
    ext (i | i | i)
    exacts [rfl, rfl, by rw [Pi.add_apply, h0, add_zero]; rfl]
  rw [this, translated_locus_formula, translated_locus_formula, D.theta_periodic_even_lattice a hw.1]
  congr 1; refine ex_eq_of_sub_even n ?_
  simp only [exists_integral_adjoint_separator, map_one, one_mulVec, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul] at hn ⊢
  linear_combination hn
theorem witness_locus_matrix_action (D : ApproximateRootTranslations Ω χ J₀ Θ) {N K : ℕ} {X Y : lie_word_functional_list ι ρ ℤ} (hX : bounded_block_product_decomposition X) (hY : bounded_block_product_decomposition Y) (h : ConjugatePeriodLattice K X Y) (hd : 2 * N ^ 2 ∣ K)
    {y : modular_matrix_family ι ρ → ℂ} (hy : (N : ℂ) • y ∈ adjoint_orbit_functions _) : rel_101 Ω Θ v s (com_124 X *ᵥ y) = rel_101 Ω Θ v s (com_124 Y *ᵥ y) := by
  obtain ⟨w, hw, e⟩ := h.complex_matrix_vector_shift hd hy
  rw [e, theta_period_shift_1 D (smul_mul_vec_mem_of_integral Y hy) hw fun j => ?_]
  have := congrFun e (.inr (.inr j))
  rwa [Pi.add_apply, hX.exi_110, hY.exi_110, left_eq_add] at this
def index_matrix {ι ρ R : Type} (U : lie_word_functional_list ι ρ R) : Matrix ι ρ R := U.submatrix .inl (.inr ∘ .inr)
def analytic_index_matrix {ι ρ R : Type} (U : lie_word_functional_list ι ρ R) : Matrix ρ ρ R := U.submatrix (.inr ∘ .inl) (.inr ∘ .inr)
omit [DecidableEq ι] in
theorem transpose_mul_index_form_mul_blocks {R : Type} [CommRing R] (O a : Matrix ι ι R) (p b : Matrix ι ρ R) (q : Matrix ρ ι R) (t c : Matrix ρ ρ R)
    (k : R) : (fromBlocks a (fromCols p b) (fromRows q 0) (fromBlocks t c 0 1))ᵀ * matrix_index_list_1 ρ O *
      fromBlocks a (fromCols p b) (fromRows q 0) (fromBlocks t c 0 1) = k • matrix_index_list_1 ρ O ↔
    aᵀ * O * a = k • O ∧ (aᵀ * O * p = 0 ∧ aᵀ * O * b - qᵀ = 0) ∧ (pᵀ * O * a = 0 ∧ bᵀ * O * a + q = 0) ∧
      (pᵀ * O * p = 0 ∧ pᵀ * O * b - tᵀ = -(k • 1)) ∧ bᵀ * O * p + t = k • 1 ∧ bᵀ * O * b + (c - cᵀ) = 0 := by
  simp [← Matrix.ext_iff, matrix_index_list_1, mul_apply, one_apply, forall_and, sub_eq_add_neg, and_assoc, apply_ite (Neg.neg : R → R)]
  tauto
theorem exists_extension_matrix_data {R : Type} [CommRing R] {O : Matrix ι ι R} (hO : O * O = -1) {U : lie_word_functional_list ι ρ R} (h : bounded_block_product_decomposition U) {k k' : R}
    (hk : k' * k = 1) (e : Uᵀ * matrix_index_list_1 ρ O * U = k • matrix_index_list_1 ρ O) :
    U = block_matrix_data U.toBlocks₁₁ (index_matrix U) (-((index_matrix U)ᵀ * O * U.toBlocks₁₁)) k (analytic_index_matrix U) ∧
      U.toBlocks₁₁ᵀ * O * U.toBlocks₁₁ = k • O ∧ analytic_index_matrix U - (analytic_index_matrix U)ᵀ = -((index_matrix U)ᵀ * O * index_matrix U) := by
  have h1 : U = fromBlocks U.toBlocks₁₁ (fromCols (U.submatrix .inl (.inr ∘ .inl)) (index_matrix U))
      (fromRows (U.submatrix (.inr ∘ .inl) .inl) 0) (fromBlocks (U.submatrix (.inr ∘ .inl) (.inr ∘ .inl)) (analytic_index_matrix U) 0 1) := by
    ext (i | i | i) (j | j | j) <;> first | rfl | simp [h i, one_apply, Pi.single_apply, eq_comm]
  rw [h1, transpose_mul_index_form_mul_blocks] at e
  obtain ⟨e1, ⟨e2, -⟩, ⟨-, spe_100⟩, -, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := e
  have ist_101 : (U.toBlocks₁₁ * ((-k') • O)) * (U.toBlocks₁₁ᵀ * O) = 1 := mul_eq_one_comm.1 (by
    rw [← mul_assoc, e1, smul_mul_assoc, mul_smul_comm, hO, smul_smul]; simp [mul_comm k, hk])
  have p0 : U.submatrix .inl (.inr ∘ .inl) = 0 := by rw [← Matrix.one_mul (U.submatrix _ _), ← ist_101, Matrix.mul_assoc, e2]; simp
  rw [p0, Matrix.mul_zero, zero_add] at finite_prime_condition_of_max_valuation_diff
  refine ⟨?_, e1, eq_neg_of_add_eq_zero_right integral_polynomial_hypothesis_of_aux_conditions⟩
  rw [block_matrix_data, ← finite_prime_condition_of_max_valuation_diff, ← p0, ← eq_neg_of_add_eq_zero_right spe_100]; exact h1
theorem galois_ex_half_dot_product {N K : ℕ} (hK : 0 < K) (hd : 2 * N ^ 2 ∣ K) {k : ℤ} (h : σ (ex (1 / K)) = ex (k / K)) {m t : ρ → ℂ}
    (hm : (N : ℂ) • m ∈ adjoint_orbit_functions ρ) (ht : (N : ℂ) • t ∈ adjoint_orbit_functions ρ) : σ (ex (m ⬝ᵥ t / 2)) = ex (k * (m ⬝ᵥ t) / 2) := by
  obtain ⟨n, hn⟩ := adjoint_separator_integral 1 hm ht
  obtain ⟨c, hc⟩ := hd
  have h0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hc' : (K : ℂ) = 2 * N ^ 2 * c := by exact_mod_cast hc
  rw [separator_smul_left, separator_smul_right, exists_integral_adjoint_separator, map_one, one_mulVec] at hn
  have h1 : m ⬝ᵥ t / 2 = (n * c : ℤ) * (1 / K : ℂ) := by push_cast; field_simp; rw [hc', ← hn]; ring
  rw [mul_div_assoc, h1, map_ex_int_mul h]; congr 1; ring
theorem inverse_cyclotomic_exponents_mul {N : ℕ} (hN : 0 < N) {k k' : ℤ} (h : σ (ex (1 / N)) = ex (k / N))
    (h' : σ.symm (ex (1 / N)) = ex (k' / N)) : (k' : ZMod N) * k = 1 := by
  have := map_ex_int_mul h k'
  rw [mul_one_div, ← h', RingEquiv.apply_symm_apply] at this
  have := zmod_eq_of_exponential_eq hN (a := 1) (b := k' * k) (by push_cast; rw [this, mul_div_assoc])
  push_cast at this; exact this.symm
theorem cyclotomic_action_of_dvd {N N' : ℕ} (hN' : 0 < N') (hd : N ∣ N') {k : ℤ} (h : σ (ex (1 / N')) = ex (k / N')) :
    σ (ex (1 / N)) = ex (k / N) := by
  obtain ⟨e, rfl⟩ := hd
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hN').ne'
  have h2 : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hN').ne'
  convert map_ex_int_mul h e using 2
  · congr 1; push_cast; field_simp
  · push_cast; field_simp
theorem matrix_congruent_iff_map_eq {a b : Type} {N : ℕ} {X Y : Matrix a b ℤ} :
    integer_matrix_congruence N X Y ↔ X.map (Int.castRingHom (ZMod N)) = Y.map (Int.castRingHom (ZMod N)) := by
  simp only [integer_matrix_congruence, ← Matrix.ext_iff, map_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub,
    sub_eq_zero, eq_intCast]
theorem lie_representation_comparison (N : ℕ) (X : Matrix ι ι ℤ) : lie_representation_of_adjoint_generation N X = X.map (Int.castRingHom (ZMod N)) := rfl
theorem map_neg_transpose_mul {a b c d R : Type} [Fintype b] [Fintype c] [CommRing R] (f : ℤ →+* R) (X : Matrix b a ℤ) (Y : Matrix b c ℤ)
    (Z : Matrix c d ℤ) : (-(Xᵀ * Y * Z)).map f = -((X.map f)ᵀ * Y.map f * Z.map f) := by
  ext; simp [mul_apply]
def integral_block_form (Ω a : Matrix ι ι ℤ) (b : Matrix ι ρ ℤ) (k : ℤ) (c : Matrix ρ ρ ℤ) : lie_word_functional_list ι ρ ℤ := block_matrix_data a b (-(bᵀ * Ω * a)) k c
theorem complexify_integral_block_form (a : Matrix ι ι ℤ) (b : Matrix ι ρ ℤ) (k : ℤ) (c : Matrix ρ ρ ℤ) :
    com_124 (integral_block_form Ω a b k c) = block_matrix_data (com_124 a) (prime_ideal_matrix_lift b) (-((prime_ideal_matrix_lift b)ᵀ * com_124 Ω * com_124 a)) k (prime_ideal_matrix_lift c) :=
  (map_matrix_mul_2 (Int.castRingHom ℂ) _ _ _ _ _).trans (by rw [map_neg_transpose_mul]; rfl)
theorem galois_integral_block_action (F : CommonFormallyEtaleHypersurfaceChart Ω) {N K : ℕ} (hK : 0 < K) (hd : 2 * N ^ 2 ∣ K) {k : ℤ} (h : σ (ex (1 / K)) = ex (k / K))
    {a : Matrix ι ι ℤ} {b : Matrix ι ρ ℤ} {c : Matrix ρ ρ ℤ} {x : ι → ℂ} {t m : ρ → ℂ} (hm : (N : ℂ) • m ∈ adjoint_orbit_functions ρ)
    (ht : (N : ℂ) • t ∈ adjoint_orbit_functions ρ) : σ (rel_101 Ω Θ v s (ratio_lt_one_of_pow_lt x t (-m))) = κ * rel_101 Ω scale_eq_1 v' s' (com_124 (integral_block_form Ω a b k c) *ᵥ ratio_lt_one_of_pow_lt x t (-m)) ↔
      σ (L Ω x Θ (v *ᵥ m)) = κ * ex ((m ⬝ᵥ (s' - prime_ideal_matrix_lift c) *ᵥ m + exists_integral_adjoint_separator Ω (prime_ideal_matrix_lift b *ᵥ m) (v' *ᵥ m)) / 2) / σ (ex (m ⬝ᵥ s *ᵥ m / 2)) *
        L Ω (com_124 a *ᵥ x) scale_eq_1 ((v' - prime_ideal_matrix_lift b) *ᵥ m) := by
  rw [complexify_integral_block_form, relation_witness_block_action F, translated_locus_formula, dotProduct_add, add_div, determinant_product_equations_add, map_mul, map_mul, galois_ex_half_dot_product hK hd h hm ht, ← mul_assoc,
    ← mul_assoc _ (ex _), ← mul_assoc κ, mul_left_inj' (ex_pow_succ_ne_zero _), div_mul_eq_mul_div,
    eq_div_iff ((map_ne_zero σ).2 (ex_pow_succ_ne_zero _)), mul_assoc κ, mul_comm (ex _)]

structure intertwining_condition (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ scale_eq_1 : (ι → ℂ) → ℂ) (v v' : Matrix ι ρ ℂ) (s s' : Matrix ρ ρ ℂ)
    (U : ℕ → lie_word_functional_list ι ρ ℤ) : Prop where
  am : ThetaConjugacySystem (matrix_index_list_1 ρ Ω) σ (rel_101 Ω Θ v s) (rel_101 Ω scale_eq_1 v' s') U
  row : ∀ N, bounded_block_product_decomposition (U N)
variable {U : ℕ → lie_word_functional_list ι ρ ℤ}
theorem intertwining_condition.exists_extension_matrix_data (M : intertwining_condition Ω σ Θ scale_eq_1 v v' s s' U) (F : CommonFormallyEtaleHypersurfaceChart Ω) {K : ℕ} (hK : 0 < K) : ∃ k : ℤ, σ (ex (1 / K)) = ex (k / K) ∧
    ConjugatePeriodLattice K (U K) (integral_block_form Ω (U K).toBlocks₁₁ (index_matrix (U K)) k (analytic_index_matrix (U K))) ∧ ConjugatePeriodLattice K ((U K).toBlocks₁₁ᵀ * Ω * (U K).toBlocks₁₁) (k • Ω) ∧
    integer_matrix_congruence K (analytic_index_matrix (U K) - (analytic_index_matrix (U K))ᵀ) (-((index_matrix (U K))ᵀ * Ω * index_matrix (U K))) := by
  obtain ⟨k, h1, h2⟩ := M.am.mul K hK
  obtain ⟨k', h3⟩ := automorphism_preserves_roots σ.symm hK
  rw [conjugate_period_lattice_iff_local, map_mul, map_mul, representation_transpose, lie_representation_zsmul, lie_representation_comparison K (matrix_index_list_1 _ _), map_matrix_index_list] at h2
  obtain ⟨a, b, c⟩ := number_field_prime_condition_16.exists_extension_matrix_data (by rw [← lie_representation_comparison, ← map_mul, F.sq]; simp) ((M.row K).map _) (inverse_cyclotomic_exponents_mul hK h1 h3) h2
  refine ⟨k, h1, conjugate_period_lattice_iff_local.2 ?_, conjugate_period_lattice_iff_local.2 ?_, matrix_congruent_iff_map_eq.2 ?_⟩
  · rw [integral_block_form, lie_representation_comparison K (block_matrix_data _ _ _ _ _), map_matrix_mul_2, map_neg_transpose_mul]; exact a
  · rw [map_mul, map_mul, lie_representation_zsmul]; exact b
  · rw [map_neg_transpose_mul, Matrix.map_sub _ (map_sub _)]; exact c
theorem intertwining_condition.period_embedding_of_projective_criterion (M : intertwining_condition Ω σ Θ scale_eq_1 v v' s s' U) (D' : ApproximateRootTranslations Ω χ' J' scale_eq_1) (V : Val σ (rel_101 Ω Θ v s) (rel_101 Ω scale_eq_1 v' s') U κ) :
    Val σ Θ scale_eq_1 (fun N => (U N).toBlocks₁₁) κ ∧ ThetaConjugacySystem Ω σ Θ scale_eq_1 (fun N => (U N).toBlocks₁₁) ∧
      theta_matrix_compatibility Ω σ Θ scale_eq_1 (fun N => (U N).toBlocks₁₁) κ v v' s s' (fun N => index_matrix (U N)) fun N => analytic_index_matrix (U N) := by
  have z : ∀ c : ℂ, c • (0 : ρ → ℂ) ∈ adjoint_orbit_functions ρ := fun c => by simpa using zero_mem (adjoint_orbit_functions ρ)
  have a : ∀ N K : ℕ, 0 < K → 2 * N ^ 2 ∣ K → ∀ x m, (N : ℂ) • x ∈ adjoint_orbit_functions ι → (N : ℂ) • m ∈ adjoint_orbit_functions ρ → _ := fun N K hK hd x m hx hm =>
    (galois_integral_block_action D'.form hK hd (M.exists_extension_matrix_data D'.form hK).choose_spec.1 hm (z _)).1 ((V.2 N K hK hd _ (exists_common_integral_multiple.2 ⟨hx, z _, hm⟩)).trans
      (congrArg _ (witness_locus_matrix_action D' (M.row K) (block_matrix_height_condition _ _ _ _ _) (M.exists_extension_matrix_data D'.form hK).choose_spec.2.1 hd (exists_common_integral_multiple.2 ⟨hx, z _, hm⟩))))
  have b : Val σ Θ scale_eq_1 (fun N => (U N).toBlocks₁₁) κ := ⟨V.1, fun N K hK hd x hx => by
    simpa [translation_operator_apply, projective_pairing_eq, ex_zero_2] using a N K hK hd x 0 hx (z _)⟩
  have c : ∀ N N', 0 < N' → N ∣ N' → ConjugatePeriodLattice N (U N).toBlocks₁₁ (U N').toBlocks₁₁ := fun N N' p q i j =>
    M.am.cyclotomic_exponents_compatible N N' p q (.inl i) (.inl j)
  exact ⟨b, ⟨c, fun K hK => let ⟨k, p, _, q, _⟩ := M.exists_extension_matrix_data D'.form hK; ⟨k, p, q⟩, κ, b⟩, fun N K hK hd m hm x hx => by
    rw [a N K hK hd x m hx hm, D'.linear_form_complexification_eq (c _ _ hK hd) dvd_rfl hx]⟩
theorem compatible_matrix_sequence (h : ThetaConjugacySystem Ω σ Θ scale_eq_1 u) (D' : ApproximateRootTranslations Ω χ' J' scale_eq_1) (hκ : κ ≠ 0) {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}
    (cyclotomic_exponents_compatible : ∀ N N', 0 < N' → N ∣ N' → integer_matrix_congruence N (B N) (B N') ∧ integer_matrix_congruence N (C N) (C N'))
    (sk : ∀ N, 0 < N → integer_matrix_congruence N (C N - (C N)ᵀ) (-((B N)ᵀ * Ω * B N))) (l : theta_matrix_compatibility Ω σ Θ scale_eq_1 u κ v v' s s' B C) :
    ∃ k : ℕ → ℤ, intertwining_condition Ω σ Θ scale_eq_1 v v' s s' fun N => integral_block_form Ω (u N) (B N) (k N) (C N) := by
  choose! k h1 h2 using h.mul
  refine ⟨k, ⟨fun N N' a b => conjugate_period_lattice_iff_local.2 ?_, fun N hN => ⟨k N, h1 N hN, conjugate_period_lattice_iff_local.2 ?_⟩, κ, hκ, fun N K hK hd y hy => ?_⟩,
    fun N => block_matrix_height_condition _ _ _ _ _⟩
  · have hN := Nat.pos_of_dvd_of_pos b a
    have e := zmod_eq_of_exponential_eq hN ((h1 N hN).symm.trans (cyclotomic_action_of_dvd a b (h1 N' a)))
    simp only [integral_block_form, lie_representation_comparison, map_matrix_mul_2, map_neg_transpose_mul, matrix_congruent_iff_map_eq.1 (cyclotomic_exponents_compatible N N' a b).1, matrix_congruent_iff_map_eq.1 (cyclotomic_exponents_compatible N N' a b).2,
      matrix_congruent_iff_map_eq.1 (h.cyclotomic_exponents_compatible N N' a b), eq_intCast, e]
  · have e1 := conjugate_period_lattice_iff_local.1 (h2 N hN)
    have e2 := matrix_congruent_iff_map_eq.1 (sk N hN)
    have spe_100 : (lie_representation_of_adjoint_generation N Ω)ᵀ = -lie_representation_of_adjoint_generation N Ω := by rw [← representation_transpose, D'.form.ad_kernel_stable, map_neg]
    rw [map_neg_transpose_mul, Matrix.map_sub _ (map_sub _), transpose_map] at e2
    rw [map_mul, map_mul, representation_transpose, lie_representation_zsmul] at e1 ⊢
    simp only [lie_representation_comparison] at e1 spe_100
    simp only [integral_block_form, lie_representation_comparison, map_matrix_mul_2, map_matrix_index_list, map_neg_transpose_mul, eq_intCast]
    rw [block_matrix_data, transpose_mul_index_form_mul_blocks]
    generalize Int.castRingHom (ZMod N) = f at e1 e2 spe_100 ⊢
    simp [e1, e2, spe_100, ← Matrix.mul_assoc]
  · obtain ⟨x, t, m, rfl⟩ := exists_modular_family_representation y
    obtain ⟨a, b, c⟩ := exists_common_integral_multiple.1 hy
    have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hd; omega)
    exact (galois_integral_block_action D'.form hK hd (h1 K hK) c b).2 ((l N K hK hd m c).at h D' hN dvd_rfl hK hd a)
theorem intertwining_condition.exi_104 (M : intertwining_condition Ω σ Θ scale_eq_1 v v' s s' U) (D' : ApproximateRootTranslations Ω χ' J' scale_eq_1) :
    ∃ W, intertwining_condition Ω σ.symm scale_eq_1 Θ v' v s' s W ∧ ∀ N, 0 < N → lie_representation_of_adjoint_generation N (W N) * lie_representation_of_adjoint_generation N (U N) = 1 ∧ lie_representation_of_adjoint_generation N (U N) * lie_representation_of_adjoint_generation N (W N) = 1 := by
  have F := D'.form.matrix_criterion_of_valuation_reduction (ρ := ρ)
  have : ∀ N, ∃ w, bounded_block_product_decomposition w ∧ (0 < N → lie_representation_of_adjoint_generation N (U N) * lie_representation_of_adjoint_generation N w = 1) := fun N => by
    rcases N.eq_zero_or_pos with rfl | hN
    · exact ⟨_, M.row 0, by simp⟩
    obtain ⟨k, hk, hu⟩ := M.am.mul N hN
    obtain ⟨k', hk'⟩ := automorphism_preserves_roots σ.symm hN
    rw [conjugate_period_lattice_iff_local, map_mul, map_mul, representation_transpose, lie_representation_zsmul] at hu
    have h1 : lie_representation_of_adjoint_generation N (U N) * lie_representation_of_adjoint_generation N ((-k') • (matrix_index_list_1 ρ Ω * ((U N)ᵀ * matrix_index_list_1 ρ Ω))) = 1 := mul_eq_one_comm.1 (by
      rw [lie_representation_zsmul, map_mul, map_mul, representation_transpose, smul_mul_assoc, mul_assoc, hu, mul_smul_comm, ← map_mul, F.sq, smul_smul]
      simp [inverse_cyclotomic_exponents_mul hN hk hk'])
    generalize (-k') • (matrix_index_list_1 ρ Ω * ((U N)ᵀ * matrix_index_list_1 ρ Ω)) = w at h1
    refine ⟨Matrix.of (ratio_lt_one_of_pow_lt (fun i => w (.inl i)) (fun i => w (.inr (.inl i))) fun j => Pi.single (.inr (.inr j)) 1),
      fun j => rfl, fun _ => Eq.trans (congrArg _ ?_) h1⟩
    ext (i | i | i) a
    exacts [rfl, rfl, by
      rw [← ((M.row N).map _).mul (lie_representation_of_adjoint_generation N w) i, ← lie_representation_comparison, h1]; simp [integer_representation_apply, one_apply, Pi.single_apply, eq_comm]]
  choose w r hw using this
  have hw' := fun N hN => mul_eq_one_comm.1 (hw N hN)
  have cg : ∀ N, 0 < N → ConjugatePeriodLattice N (U N * w N) 1 := fun N hN => conjugate_period_lattice_iff_local.2 (by simpa using hw N hN)
  obtain ⟨κ, hκ, wed_100⟩ := M.am.val
  refine ⟨w, ⟨⟨fun N N' hN' hd => ?_, fun N hN => ?_, σ.symm κ⁻¹, by simpa using hκ, fun N N' hN' hd y hy => ?_⟩, r⟩,
    fun N hN => ⟨hw' N hN, hw N hN⟩⟩
  · have h2 := conjugate_period_lattice_iff_local.1 ((cg N' hN').integral_condition_of_dvd hd)
    rw [map_mul, map_one, ← conjugate_period_lattice_iff_local.1 (M.am.cyclotomic_exponents_compatible N N' hN' hd)] at h2
    rw [conjugate_period_lattice_iff_local, ← mul_one (lie_representation_of_adjoint_generation N (w N)), ← h2, ← mul_assoc, hw' N (Nat.pos_of_dvd_of_pos hd hN'), one_mul]
  · obtain ⟨k, hk, hu⟩ := M.am.mul N hN
    obtain ⟨k', hk'⟩ := automorphism_preserves_roots σ.symm hN
    refine ⟨k', hk', ?_⟩
    rw [conjugate_period_lattice_iff_local, map_mul, map_mul, representation_transpose, lie_representation_zsmul] at hu ⊢
    calc _ = (k' : ZMod N) • ((lie_representation_of_adjoint_generation N (w N))ᵀ * ((k : ZMod N) • lie_representation_of_adjoint_generation N (matrix_index_list_1 ρ Ω)) * lie_representation_of_adjoint_generation N (w N)) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, inverse_cyclotomic_exponents_mul hN hk hk', one_smul]
      _ = (k' : ZMod N) • ((lie_representation_of_adjoint_generation N (U N) * lie_representation_of_adjoint_generation N (w N))ᵀ * lie_representation_of_adjoint_generation N (matrix_index_list_1 ρ Ω) * (lie_representation_of_adjoint_generation N (U N) * lie_representation_of_adjoint_generation N (w N))) := by
          rw [← hu, transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [hw N hN]; simp
  · have := wed_100 N N' hN' hd _ (smul_mul_vec_mem_of_integral (w N') hy)
    rw [mulVec_mulVec, ← map_mul, witness_locus_matrix_action D' (fun j => ((M.row N').mul _ j).trans (r N' j))
      (fun j => by ext; simp [one_apply, Pi.single_apply, eq_comm]) (cg N' hN') hd hy, map_one, one_mulVec] at this
    apply σ.injective
    rw [map_mul, this]; simp [hκ]
theorem symplectic_translation_correction (F : CommonFormallyEtaleHypersurfaceChart Ω) {γ : Matrix ι ι ℂ} (hγ : γᵀ * com_124 Ω * γ = com_124 Ω) (b : Matrix ι ρ ℂ) (c : Matrix ρ ρ ℂ)
    (y : modular_matrix_family ι ρ → ℂ) : rel_101 Ω Θ (γ * v + b) (s + (c + (2 : ℂ)⁻¹ • ((γ * v)ᵀ * com_124 Ω * b - bᵀ * com_124 Ω * (γ * v))))
      (block_matrix_data γ b (-(bᵀ * com_124 Ω * γ)) 1 (c - (2 : ℂ)⁻¹ • (bᵀ * com_124 Ω * b)) *ᵥ y) = rel_101 Ω (fun y => Θ (γ *ᵥ y)) v s y := by
  obtain ⟨x, t, m, rfl⟩ := exists_modular_family_representation y
  have d : ∀ p q : Matrix ι ρ ℂ, m ⬝ᵥ (pᵀ * com_124 Ω * q) *ᵥ m = exists_integral_adjoint_separator Ω (p *ᵥ m) (q *ᵥ m) := fun p q => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, exists_integral_adjoint_separator]
  rw [relation_witness_block_action F, translated_locus_formula, translate_comp_mul_vec hγ, add_sub_cancel_right, mulVec_mulVec, ← determinant_product_equations_add]
  congr 2
  simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, d, separator_add_right, F.self,
    smul_eq_mul]
  linear_combination (1 / 4) * F.commute_local_parameter_pow (b *ᵥ m) ((γ * v) *ᵥ m)

end SiegelGeometry.number_field_prime_condition_16
