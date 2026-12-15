import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace arithmetic_polynomial_integral_matrix_witness_1

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def integral_matrix_of_top_bound (u : Kˣ) : LaurentPolynomial k →ₗ[k] K where
  toFun f := LaurentPolynomial.eval₂ (algebraMap k K) u f
  map_add' := map_add _
  map_smul' r f := by
    rw [LaurentPolynomial.smul_eq_C_mul, map_mul, LaurentPolynomial.eval₂_C, RingHom.id_apply,
      Algebra.smul_def]

lemma injective_of_transcendental_unit (u : Kˣ) (ht : Transcendental k (u : K)) :
    Function.Injective (integral_matrix_of_top_bound (k := k) u) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, f', hf'⟩ := LaurentPolynomial.exists_T_pow f
  have h1 : aeval (u : K) f' = 0 := by
    have := congrArg (LaurentPolynomial.eval₂ (algebraMap k K) u) hf'
    rw [LaurentPolynomial.eval₂_toLaurent, map_mul] at this
    rw [aeval_def, this]
    simp only [integral_matrix_of_top_bound, LinearMap.coe_mk, AddHom.coe_mk] at hf
    rw [hf, zero_mul]
  have h2 : f' = 0 := (injective_iff_map_eq_zero _).1 (transcendental_iff_injective.1 ht) f' h1
  subst h2
  have h3 : f * LaurentPolynomial.T n = 0 := by rw [← hf']; simp
  exact (LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_eq_zero.1 h3

def laurent_residue : LaurentPolynomial k →ₗ[k] k where
  toFun f := f.coeff (-1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def exists_residue_specialization (u : Kˣ) (ht : Transcendental k (u : K)) : K →ₗ[k] k :=
  Classical.choose (LinearMap.exists_extend (laurent_residue.comp
    (LinearEquiv.ofInjective (integral_matrix_of_top_bound u) (injective_of_transcendental_unit u ht)).symm.toLinearMap))

lemma laurent_residue_eq_coeff_neg_one (u : Kˣ) (ht : Transcendental k (u : K)) (f : LaurentPolynomial k) :
    exists_residue_specialization u ht (integral_matrix_of_top_bound u f) = f.coeff (-1) := by
  have h := Classical.choose_spec (LinearMap.exists_extend (laurent_residue.comp
    (LinearEquiv.ofInjective (integral_matrix_of_top_bound u) (injective_of_transcendental_unit u ht)).symm.toLinearMap))
  have := LinearMap.congr_fun h ⟨integral_matrix_of_top_bound u f, f, rfl⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply] at this
  rw [exists_residue_specialization, this]
  have e : (LinearEquiv.ofInjective (integral_matrix_of_top_bound u) (injective_of_transcendental_unit u ht)).symm ⟨integral_matrix_of_top_bound u f, f, rfl⟩ = f :=
    (LinearEquiv.ofInjective (integral_matrix_of_top_bound u) (injective_of_transcendental_unit u ht)).symm_apply_apply f
  rw [LinearEquiv.coe_coe, e]
  rfl

lemma residue_zpow_2 (u : Kˣ) (ht : Transcendental k (u : K)) (n : ℤ) :
    exists_residue_specialization u ht ((u : K) ^ n) = if n = -1 then 1 else 0 := by
  have : ((u : K) ^ n) = integral_matrix_of_top_bound u (LaurentPolynomial.T n : LaurentPolynomial k) := by
    simp [integral_matrix_of_top_bound, Units.val_zpow_eq_zpow_val]
  rw [this, laurent_residue_eq_coeff_neg_one, LaurentPolynomial.T_apply]

lemma transcendental_ne_zero_1 {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  rintro rfl
  exact ht isAlgebraic_zero

def transcendental_coordinate_functional (t : K) (ht : Transcendental k t) : K →ₗ[k] k :=
  exists_residue_specialization (Units.mk0 t (transcendental_ne_zero_1 ht)) ht

lemma residue_zpow_3 {t : K} (ht : Transcendental k t) (n : ℤ) :
    transcendental_coordinate_functional t ht (t ^ n) = if n = -1 then 1 else 0 :=
  residue_zpow_2 (Units.mk0 t (transcendental_ne_zero_1 ht)) ht n

lemma residue_zpow_mul_aeval {t : K} (ht : Transcendental k t) (n : ℤ) (q : k[X]) :
    transcendental_coordinate_functional t ht (t ^ n * aeval t q) = if n + 1 ≤ 0 then q.coeff (-1 - n).toNat else 0 := by
  have exc_101 := transcendental_ne_zero_1 ht
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, map_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial i a =>
    rw [aeval_monomial, show t ^ n * (algebraMap k K a * t ^ i) = a • t ^ (n + i) by
      rw [zpow_add₀ exc_101, zpow_natCast, Algebra.smul_def]; ring, map_smul, residue_zpow_3, coeff_monomial]
    by_cases h1 : n + i = -1
    · have h2 : n + 1 ≤ 0 := by omega
      have h3 : i = (-1 - n).toNat := by omega
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, smul_eq_mul, mul_one]
    · by_cases h2 : n + 1 ≤ 0
      · have h3 : i ≠ (-1 - n).toNat := by omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, smul_zero]
      · rw [ite_eq_right h1, ite_eq_right h2, smul_zero]

lemma residue_inv_pow_mul_aeval {t : K} (ht : Transcendental k t) (j : ℕ) (q : k[X]) :
    transcendental_coordinate_functional t ht (t⁻¹ ^ (j + 1) * aeval t q) = q.coeff j := by
  have e : t⁻¹ ^ (j + 1) = t ^ (-((j + 1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [e, residue_zpow_mul_aeval]
  simp

lemma residue_polynomial_eq_zero {t : K} (ht : Transcendental k t) (q : k[X]) : transcendental_coordinate_functional t ht (aeval t q) = 0 := by
  simpa using residue_zpow_mul_aeval ht 0 q

lemma residue_inverse_sq_mul_polynomial {t : K} (ht : Transcendental k t) (q : k[X]) :
    transcendental_coordinate_functional t ht (t⁻¹ ^ 2 * aeval t⁻¹ q) = 0 := by
  have exc_101 := transcendental_ne_zero_1 ht
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, add_zero]
  | monomial i a =>
    rw [aeval_monomial,
      show t⁻¹ ^ 2 * (algebraMap k K a * t⁻¹ ^ i) = a • t ^ (-((i + 2 : ℕ) : ℤ)) by
      rw [zpow_neg, zpow_natCast, Algebra.smul_def, ← inv_pow, pow_add]; ring, map_smul, residue_zpow_3]
    have : -((i + 2 : ℕ) : ℤ) ≠ -1 := by omega
    rw [ite_eq_right this, smul_zero]

def scalar_linear_map (t : K) : K →ₗ[k] K :=
  ((k⟮t⟯ : IntermediateField k K).val.toLinearMap).comp ((Algebra.trace k⟮t⟯ K).restrictScalars k)

lemma adjoin_order_relation (t x : K) : scalar_linear_map (k := k) t x = (Algebra.trace k⟮t⟯ K x : K) := rfl

lemma rational_function_scalar_action {t c : K} (hc : c ∈ k⟮t⟯) (x : K) :
    scalar_linear_map (k := k) t (c * x) = c * scalar_linear_map (k := k) t x := by
  rw [adjoin_order_relation, adjoin_order_relation]
  have := (Algebra.trace k⟮t⟯ K).map_smul ⟨c, hc⟩ x
  rw [Algebra.smul_def] at this
  change (Algebra.trace k⟮t⟯ K (c * x) : K) = _
  have e : (algebraMap k⟮t⟯ K ⟨c, hc⟩) = c := rfl
  rw [e] at this
  rw [this]
  rfl

lemma adjoin_inv_eq_adjoin_1 (t : K) : k⟮t⁻¹⟯ = k⟮t⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self k t)
  · rw [adjoin_simple_le_iff]
    have := inv_mem (mem_adjoin_simple_self k t⁻¹)
    rwa [inv_inv] at this

lemma trace_congr_intermediate_field_1 (E₁ E₂ : IntermediateField k K) (h : E₁ = E₂) (x : K) :
    (Algebra.trace E₁ K x : K) = Algebra.trace E₂ K x := by
  subst h; rfl

lemma trace_adjoin_inv (t x : K) : (Algebra.trace k⟮t⁻¹⟯ K x : K) = scalar_linear_map (k := k) t x :=
  trace_congr_intermediate_field_1 _ _ (adjoin_inv_eq_adjoin_1 t) x

lemma aeval_mem_adjoin_simple (t : K) (q : k[X]) : aeval t q ∈ k⟮t⟯ := by
  rw [← AdjoinSimple.coe_aeval_gen_apply]; exact SetLike.coe_mem _

lemma differential_mem_closure_of_uniformizer {t f : K} : f ∈ exists_seq_lift_with_algebraic_extension k t ↔ IsIntegral (Algebra.adjoin k {t}) f := Iff.rfl

lemma adjoin_mem_generated_ring {t f : K} (h : f ∈ Algebra.adjoin k {t}) : f ∈ exists_seq_lift_with_algebraic_extension k t :=
  differential_mem_closure_of_uniformizer.2 (isIntegral_algebraMap (x := (⟨f, h⟩ : Algebra.adjoin k {t})))

lemma mem_generated_coordinate_algebra (t : K) : t ∈ exists_seq_lift_with_algebraic_extension k t :=
  adjoin_mem_generated_ring (Algebra.subset_adjoin rfl)

lemma aeval_int_mem_subring_closure (t : K) (q : k[X]) : aeval t q ∈ exists_seq_lift_with_algebraic_extension k t :=
  adjoin_mem_generated_ring (aeval_mem_adjoin_singleton k t)

lemma inv_pow_mem_adjoin (t : K) (n : ℕ) : t⁻¹ ^ n ∈ k⟮t⟯ :=
  pow_mem (inv_mem (mem_adjoin_simple_self k t)) n

def exi_114 (t : K) (ht : Transcendental k t) : K →ₗ[k] K →ₗ[k] k :=
  (LinearMap.mul k K).compr₂ ((transcendental_coordinate_functional t ht).comp (scalar_linear_map (k := k) t))

lemma trace_bound_eq_sum_coeff_eval (t : K) (ht : Transcendental k t) (s f : K) :
    exi_114 t ht s f = transcendental_coordinate_functional t ht (scalar_linear_map (k := k) t (s * f)) := rfl

lemma trace_pairing_vanishes_on_inverse_adjoin {t : K} (ht : Transcendental k t) {s : K} (h0 : derivation_coordinate_condition k t s)
    (h1 : derivation_coordinate_condition k t⁻¹ (t ^ 2 * s)) {f : K}
    (hf : f ∈ (exists_seq_lift_with_algebraic_extension k t).toSubmodule ⊔ (exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule) : exi_114 t ht s f = 0 := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
  have exc_101 := transcendental_ne_zero_1 ht
  rw [map_add, trace_bound_eq_sum_coeff_eval, trace_bound_eq_sum_coeff_eval]
  have hy' := h0 y hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨q, hq⟩ := hy'
  change aeval t q = _ at hq
  have hz' := h1 z hz
  rw [Algebra.adjoin_singleton_eq_range_aeval, trace_adjoin_inv] at hz'
  obtain ⟨q', hq'⟩ := hz'
  change aeval t⁻¹ q' = _ at hq'
  have e : s * z = t⁻¹ ^ 2 * (t ^ 2 * s * z) := by field_simp
  rw [adjoin_order_relation, ← hq, residue_polynomial_eq_zero, e, rational_function_scalar_action (inv_pow_mem_adjoin t 2), ← hq', residue_inverse_sq_mul_polynomial, add_zero]

def Φ (t : K) (ht : Transcendental k t) (N : Submodule k K)
    (hN : ∀ s ∈ N, derivation_coordinate_condition k t s ∧ derivation_coordinate_condition k t⁻¹ (t ^ 2 * s)) :
    N →ₗ[k] Module.Dual k (H (exists_seq_lift_with_algebraic_extension k t) (exists_seq_lift_with_algebraic_extension k t⁻¹)) where
  toFun s := Submodule.liftQ _ ((exi_114 t ht s.1).comp (Submodule.subtype _)) (by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    exact trace_pairing_vanishes_on_inverse_adjoin ht (hN s.1 s.2).1 (hN s.1 s.2).2 hx)
  map_add' s s' := by
    ext x
    simp
  map_smul' c s := by
    ext x
    simp

lemma quotient_map_apply_mk (t : K) (ht : Transcendental k t) (N : Submodule k K)
    (hN : ∀ s ∈ N, derivation_coordinate_condition k t s ∧ derivation_coordinate_condition k t⁻¹ (t ^ 2 * s)) (s : N) (x : K)
    (hx : x ∈ exists_seq_lift_with_algebraic_extension k t ⊔ exists_seq_lift_with_algebraic_extension k t⁻¹) :
    Φ t ht N hN s (Submodule.Quotient.mk ⟨x, hx⟩) = exi_114 t ht s.1 x := rfl

lemma trace_pairing_of_integral_scaling {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    [Algebra.IsSeparable k⟮t⟯ K]
    (hM : ∀ f, f ∈ exists_seq_lift_with_algebraic_extension k t ⊔ exists_seq_lift_with_algebraic_extension k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ exists_seq_lift_with_algebraic_extension k t)
    (h_loc_20170 : ∀ f : K, ∃ c ∈ Algebra.adjoin k {t}, c ≠ 0 ∧
      IsIntegral (Algebra.adjoin k {t}) (c * f))
    (N : Submodule k K) (hN : ∀ s ∈ N, derivation_coordinate_condition k t s ∧ derivation_coordinate_condition k t⁻¹ (t ^ 2 * s)) :
    Function.Injective (Φ t ht N hN) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro s hs
  have h1 : ∀ x (hx : x ∈ exists_seq_lift_with_algebraic_extension k t ⊔ exists_seq_lift_with_algebraic_extension k t⁻¹), exi_114 t ht s.1 x = 0 := by
    intro x hx
    rw [← quotient_map_apply_mk t ht N hN s x hx, hs]
    rfl
  have h2 : ∀ b ∈ exists_seq_lift_with_algebraic_extension k t, scalar_linear_map (k := k) t (s.1 * b) = 0 := by
    intro b hb
    have hd := (hN s.1 s.2).1 b hb
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hd
    obtain ⟨q, hq⟩ := hd
    change aeval t q = _ at hq
    rw [adjoin_order_relation, ← hq]
    have tan_101 : q = 0 := by
      ext j
      rw [coeff_zero, ← residue_inv_pow_mul_aeval ht j q, hq, ← adjoin_order_relation, ← rational_function_scalar_action (inv_pow_mem_adjoin t _),
        show t⁻¹ ^ (j + 1) * (s.1 * b) = s.1 * (t⁻¹ ^ (j + 1) * b) by ring]
      refine h1 _ ((hM _).2 ⟨j + 1, ?_⟩)
      rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (transcendental_ne_zero_1 ht), one_pow, one_mul]
    rw [tan_101, map_zero]
  have h3 : ∀ z, scalar_linear_map (k := k) t (s.1 * z) = 0 := by
    intro z
    obtain ⟨c, h_loc_24499, hc0, hci⟩ := h_loc_20170 z
    have hcF : c ∈ k⟮t⟯ := algebra_adjoin_le_adjoin k {t} h_loc_24499
    have := h2 (c * z) hci
    rw [show s.1 * (c * z) = c * (s.1 * z) by ring, rational_function_scalar_action hcF] at this
    exact (mul_eq_zero.1 this).resolve_left hc0
  have h4 : s.1 = 0 := by
    apply (traceForm_nondegenerate k⟮t⟯ K).1 s.1
    intro z
    rw [Algebra.traceForm_apply]
    exact Subtype.ext (h3 z)
  exact Subtype.ext h4

open Classical in
def φ (t : K) (Λ : K →ₗ[k] k) (z : K) : k[X] :=
  if h : ∃ n : ℕ, ∀ j, n ≤ j → Λ (t⁻¹ ^ (j + 1) * z) = 0 then
    ∑ j ∈ Finset.range (Classical.choose h),
      Polynomial.C (Λ (t⁻¹ ^ (j + 1) * z)) * (Polynomial.X : k[X]) ^ j
  else 0

lemma coeff_phi_eq_functional {t : K} {Λ : K →ₗ[k] k} {z : K}
    (h : ∃ n : ℕ, ∀ j, n ≤ j → Λ (t⁻¹ ^ (j + 1) * z) = 0) (j : ℕ) :
    (φ t Λ z).coeff j = Λ (t⁻¹ ^ (j + 1) * z) := by
  rw [φ, dite_eq_left h, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · exact (Classical.choose_spec h j (by simpa using hj)).symm

def Num_100 (t : K) (Λ : K →ₗ[k] k) : Prop :=
  (∀ b ∈ exists_seq_lift_with_algebraic_extension k t, Λ b = 0) ∧ (∀ b ∈ exists_seq_lift_with_algebraic_extension k t⁻¹, Λ b = 0) ∧
    ∀ b ∈ exists_seq_lift_with_algebraic_extension k t, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → t⁻¹ ^ m * b ∈ exists_seq_lift_with_algebraic_extension k t⁻¹

lemma Num_100.coeff {t : K} {Λ : K →ₗ[k] k} (hG : Num_100 t Λ) {b : K} (hb : b ∈ exists_seq_lift_with_algebraic_extension k t)
    (j : ℕ) : (φ t Λ b).coeff j = Λ (t⁻¹ ^ (j + 1) * b) := by
  obtain ⟨m₀, hm⟩ := hG.2.2 b hb
  exact coeff_phi_eq_functional ⟨m₀, fun j hj => hG.2.1 _ (hm _ (by omega))⟩ j

lemma Num_100.add {t : K} {Λ : K →ₗ[k] k} (hG : Num_100 t Λ) {b b' : K} (hb : b ∈ exists_seq_lift_with_algebraic_extension k t)
    (hb' : b' ∈ exists_seq_lift_with_algebraic_extension k t) : φ t Λ (b + b') = φ t Λ b + φ t Λ b' := by
  ext j
  rw [coeff_add, hG.coeff (add_mem hb hb'), hG.coeff hb, hG.coeff hb', mul_add, map_add]

lemma Num_100.phi_algebra_map_mul {t : K} {Λ : K →ₗ[k] k} (hG : Num_100 t Λ) {b : K} (hb : b ∈ exists_seq_lift_with_algebraic_extension k t)
    (a : k) : φ t Λ (algebraMap k K a * b) = Polynomial.C a * φ t Λ b := by
  ext j
  rw [coeff_C_mul, hG.coeff (mul_mem (Subalgebra.algebraMap_mem _ a) hb), hG.coeff hb,
    mul_left_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]

lemma Num_100.exists_coeffs_mul_coordinate {t : K} {Λ : K →ₗ[k] k} (hG : Num_100 t Λ) (exc_101 : t ≠ 0) {b : K}
    (hb : b ∈ exists_seq_lift_with_algebraic_extension k t) : φ t Λ (t * b) = Polynomial.X * φ t Λ b := by
  ext j
  rw [hG.coeff (mul_mem (mem_generated_coordinate_algebra t) hb)]
  cases j with
  | zero =>
    rw [coeff_X_mul_zero, zero_add, pow_one, ← mul_assoc, inv_mul_cancel₀ exc_101, one_mul]
    exact hG.1 b hb
  | succ j =>
    rw [coeff_X_mul, hG.coeff hb, pow_succ, mul_assoc, ← mul_assoc t⁻¹, inv_mul_cancel₀ exc_101,
      one_mul]

lemma Num_100.phi_aeval_mul {t : K} {Λ : K →ₗ[k] k} (hG : Num_100 t Λ) (exc_101 : t ≠ 0) {b : K}
    (hb : b ∈ exists_seq_lift_with_algebraic_extension k t) (q : k[X]) : φ t Λ (aeval t q * b) = q * φ t Λ b := by
  refine Polynomial.induction_on q ?_ ?_ ?_
  · intro a
    rw [aeval_C, hG.phi_algebra_map_mul hb]
  · intro p q hp hq
    rw [map_add, add_mul, hG.add (mul_mem (aeval_int_mem_subring_closure t p) hb)
      (mul_mem (aeval_int_mem_subring_closure t q) hb), hp, hq, add_mul]
  · intro n a ih
    rw [show Polynomial.aeval t (Polynomial.C a * Polynomial.X ^ (n + 1)) * b =
        t * (Polynomial.aeval t (Polynomial.C a * Polynomial.X ^ n) * b) by
          simp only [map_mul, aeval_C, aeval_X, map_pow]; ring,
      hG.exists_coeffs_mul_coordinate exc_101 (mul_mem (aeval_int_mem_subring_closure t _) hb), ih]
    ring

lemma Num_100.pol_100 {t : K} {Λ : K →ₗ[k] k} (hG : Num_100 t Λ) {ι : Type} (S : Finset ι) (f : ι → K)
    (hf : ∀ i, f i ∈ exists_seq_lift_with_algebraic_extension k t) : φ t Λ (∑ i ∈ S, f i) = ∑ i ∈ S, φ t Λ (f i) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · ext j
    rw [Finset.sum_empty, Finset.sum_empty, hG.coeff (zero_mem _), mul_zero, map_zero, coeff_zero]
  · intro a S ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hG.add (hf a) (Subalgebra.sum_mem _ fun i _ => hf i), ih]

lemma exists_denominator_of_simple_extension {t : K} (y : k⟮t⟯) :
    ∃ d r : k[X], d ≠ 0 ∧ aeval t d * (y : K) = aeval t r := by
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff k (y : K)).1 y.2
  by_cases hs : aeval t s = 0
  · refine ⟨1, 0, one_ne_zero, ?_⟩
    rw [hrs, hs, div_zero, mul_zero, map_zero]
  · refine ⟨s, r, ?_, ?_⟩
    · rintro rfl
      exact hs (map_zero _)
    · rw [hrs]
      field_simp

lemma exists_common_denominator_of_finset {t : K} {ι : Type} (S : Finset ι) (y : ι → k⟮t⟯) :
    ∃ d : k[X], d ≠ 0 ∧ ∀ i ∈ S, ∃ r : k[X], aeval t d * (y i : K) = aeval t r := by
  classical
  refine Finset.induction_on S ⟨1, one_ne_zero, by simp⟩ ?_
  intro a S ha ih
  obtain ⟨d, has_matrix_derivative_at_ratio, hd⟩ := ih
  obtain ⟨d', r', h_le_4058, hd'⟩ := exists_denominator_of_simple_extension (y a)
  refine ⟨d * d', mul_ne_zero has_matrix_derivative_at_ratio h_le_4058, fun i hi => ?_⟩
  rcases Finset.mem_insert.1 hi with rfl | hi
  · exact ⟨d * r', by rw [map_mul, map_mul, mul_assoc, hd']⟩
  · obtain ⟨r, hr⟩ := hd i hi
    exact ⟨d' * r, by rw [map_mul, map_mul, mul_comm (aeval t d), mul_assoc, hr]⟩

lemma functional_window_integral_bound {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    [Algebra.IsSeparable k⟮t⟯ K]
    (h_loc_20170 : ∀ f : K, ∃ c ∈ Algebra.adjoin k {t}, c ≠ 0 ∧
      IsIntegral (Algebra.adjoin k {t}) (c * f))
    {Λ : K →ₗ[k] k} (hG : Num_100 t Λ) :
    ∃ s : K, ∀ b ∈ exists_seq_lift_with_algebraic_extension k t, scalar_linear_map (k := k) t (s * b) = Polynomial.aeval t (φ t Λ b) := by
  have exc_101 := transcendental_ne_zero_1 ht
  let v := Module.finBasis k⟮t⟯ K
  choose c h_loc_24499 hc0 h_mem_2316 using fun i => h_loc_20170 (v i)
  have hcF : ∀ i, c i ∈ k⟮t⟯ := fun i => algebra_adjoin_le_adjoin k {t} (h_loc_24499 i)
  let w : _ → k⟮t⟯ := fun i => ⟨c i, hcF i⟩
  have hw : ∀ i, IsUnit (w i) :=
    fun i => isUnit_iff_ne_zero.2 (fun h => hc0 i (congrArg Subtype.val h))
  let e := v.isUnitSMul hw
  have he : ∀ i, (e i : K) = c i * v i := fun i => by
    simp only [e, Module.Basis.isUnitSMul_apply, Algebra.smul_def]; rfl
  have heB : ∀ i, e i ∈ exists_seq_lift_with_algebraic_extension k t := fun i => by rw [he]; exact h_mem_2316 i
  let g : k[X] →ₐ[k] k⟮t⟯ := Polynomial.aeval (AdjoinSimple.gen k t)
  have hg : ∀ q, ((g q : k⟮t⟯) : K) = Polynomial.aeval t q :=
    fun q => by simp [g]
  let ψ : Module.Dual k⟮t⟯ K := e.constr k⟮t⟯ (fun i => g (φ t Λ (e i)))
  let s := ((Algebra.traceForm k⟮t⟯ K).toDual (traceForm_nondegenerate k⟮t⟯ K)).symm ψ
  have hs : ∀ z, Algebra.trace k⟮t⟯ K (s * z) = ψ z := fun z => by
    rw [← Algebra.traceForm_apply]
    exact LinearMap.BilinForm.apply_toDual_symm_apply ..
  refine ⟨s, fun b hb => ?_⟩
  obtain ⟨d, has_matrix_derivative_at_ratio, hd⟩ := exists_common_denominator_of_finset Finset.univ (fun i => e.repr b i)
  choose r hr using fun i => hd i (Finset.mem_univ i)
  have hgd : Polynomial.aeval t d ≠ 0 := fun h =>
    has_matrix_derivative_at_ratio ((injective_iff_map_eq_zero _).1 (transcendental_iff_injective.1 ht) d h)
  have exists_root_action_scalar : Polynomial.aeval t d * b = ∑ i, Polynomial.aeval t (r i) * e i := by
    conv_lhs => rw [← e.sum_repr b]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, ← mul_assoc, ← hr i]
    rfl
  have h1 : g d • b = ∑ i, g (r i) • e i := by
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, hg]
    exact exists_root_action_scalar
  have grading_compatibility_of_conjugation : g d * ψ b = g (d * φ t Λ b) := by
    calc g d * ψ b = ψ (g d • b) := by rw [map_smul, smul_eq_mul]
    _ = ∑ i, g (r i) * g (φ t Λ (e i)) := by
        rw [h1, map_sum]
        simp only [map_smul, smul_eq_mul, ψ, Module.Basis.constr_basis]
    _ = g (∑ i, r i * φ t Λ (e i)) := by simp only [map_sum, map_mul]
    _ = g (φ t Λ (∑ i, Polynomial.aeval t (r i) * e i)) := by
        rw [hG.pol_100 _ _ (fun i => mul_mem (aeval_int_mem_subring_closure t _) (heB i))]
        simp only [hG.phi_aeval_mul exc_101 (heB _)]
    _ = g (d * φ t Λ b) := by rw [← exists_root_action_scalar, hG.phi_aeval_mul exc_101 hb]
  have h_le_516 : ψ b = g (φ t Λ b) := by
    rw [map_mul] at grading_compatibility_of_conjugation
    refine mul_left_cancel₀ (fun h => hgd ?_) grading_compatibility_of_conjugation
    rw [← hg d, h]
    rfl
  rw [adjoin_order_relation, hs, h_le_516, hg]

lemma inv_pow_mul_aeval_mem {t : K} (exc_101 : t ≠ 0) {n : ℕ} {q : k[X]}
    (hq : ∀ j, n + 1 ≤ j → q.coeff j = 0) :
    t⁻¹ ^ n * Polynomial.aeval t q ∈ Algebra.adjoin k {t⁻¹} := by
  have exists_weighted_homogeneous_monic_relation : q.natDegree < n + 1 := by
    have : q.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.2 fun j hj => hq j hj
    omega
  rw [aeval_eq_sum_range' exists_weighted_homogeneous_monic_relation, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun i hi => ?_
  have hi' : i ≤ n := by
    have := Finset.mem_range.1 hi
    omega
  have e : t⁻¹ ^ n * (q.coeff i • t ^ i) = q.coeff i • t⁻¹ ^ (n - i) := by
    rw [mul_smul_comm]
    congr 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi'
    rw [Nat.add_sub_cancel_left, pow_add, mul_comm (t⁻¹ ^ i) (t⁻¹ ^ m), mul_assoc, ← mul_pow,
      inv_mul_cancel₀ exc_101, one_pow, mul_one]
  rw [e]
  exact Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _) _

lemma trace_duality_of_finite_separable_extension {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    [Algebra.IsSeparable k⟮t⟯ K]
    (hM : ∀ f, f ∈ exists_seq_lift_with_algebraic_extension k t ⊔ exists_seq_lift_with_algebraic_extension k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ exists_seq_lift_with_algebraic_extension k t)
    (h_loc_20170 : ∀ f : K, ∃ c ∈ Algebra.adjoin k {t}, c ≠ 0 ∧
      IsIntegral (Algebra.adjoin k {t}) (c * f))
    (h_loc_23654 : ∀ b ∈ exists_seq_lift_with_algebraic_extension k t, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → t⁻¹ ^ m * b ∈ exists_seq_lift_with_algebraic_extension k t⁻¹)
    (N : Submodule k K) (hN : ∀ s ∈ N, derivation_coordinate_condition k t s ∧ derivation_coordinate_condition k t⁻¹ (t ^ 2 * s))
    (hN' : ∀ s, derivation_coordinate_condition k t s ∧ derivation_coordinate_condition k t⁻¹ (t ^ 2 * s) → s ∈ N) :
    Function.Surjective (Φ t ht N hN) := by
  intro l
  have exc_101 := transcendental_ne_zero_1 ht
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend (l.comp (Submodule.mkQ _) :
    (exists_seq_lift_with_algebraic_extension k t ⊔ exists_seq_lift_with_algebraic_extension k t⁻¹).toSubmodule →ₗ[k] k)
  have h_loc_14853 : ∀ x (hx : x ∈ exists_seq_lift_with_algebraic_extension k t ⊔ exists_seq_lift_with_algebraic_extension k t⁻¹),
      Λ x = l (Submodule.Quotient.mk ⟨x, hx⟩) := fun x hx => LinearMap.congr_fun hΛ ⟨x, hx⟩
  have hB0 : exists_seq_lift_with_algebraic_extension k t ≤ exists_seq_lift_with_algebraic_extension k t ⊔ exists_seq_lift_with_algebraic_extension k t⁻¹ := le_sup_left
  have hB1 : exists_seq_lift_with_algebraic_extension k t⁻¹ ≤ exists_seq_lift_with_algebraic_extension k t ⊔ exists_seq_lift_with_algebraic_extension k t⁻¹ := le_sup_right
  have hG : Num_100 t Λ := by
    refine ⟨fun b hb => ?_, fun b hb => ?_, h_loc_23654⟩
    · rw [h_loc_14853 b (hB0 hb), (Submodule.Quotient.mk_eq_zero _).2, map_zero]
      exact Submodule.mem_sup_left hb
    · rw [h_loc_14853 b (hB1 hb), (Submodule.Quotient.mk_eq_zero _).2, map_zero]
      exact Submodule.mem_sup_right hb
  obtain ⟨s, hs⟩ := functional_window_integral_bound ht h_loc_20170 hG
  have hsN : s ∈ N := by
    apply hN'
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · rw [← adjoin_order_relation, hs f hf]
      exact aeval_mem_adjoin_singleton k t
    · rw [trace_adjoin_inv]
      obtain ⟨n, hn⟩ := (hM f).1 (hB1 hf)
      have hn2 : t ^ (n + 2) * f ∈ exists_seq_lift_with_algebraic_extension k t := by
        rw [pow_add, mul_comm (t ^ n), mul_assoc]
        exact mul_mem (pow_mem (mem_generated_coordinate_algebra t) 2) hn
      have h0 : t⁻¹ ^ n * t ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ exc_101, one_pow]
      have e1 : t ^ 2 * s * f = t⁻¹ ^ n * (s * (t ^ (n + 2) * f)) := by
        linear_combination (-(t ^ 2 * s * f)) * h0
      rw [e1, rational_function_scalar_action (inv_pow_mem_adjoin t n), hs _ hn2]
      refine inv_pow_mul_aeval_mem exc_101 fun j hj => ?_
      rw [hG.coeff hn2]
      apply hG.2.1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
      have h2 : t⁻¹ ^ (n + 2) * t ^ (n + 2) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ exc_101, one_pow]
      have e2 : t⁻¹ ^ (n + 1 + m + 1) * (t ^ (n + 2) * f) = t⁻¹ ^ m * f := by
        linear_combination (t⁻¹ ^ m * f) * h2
      rw [e2]
      exact mul_mem (pow_mem (mem_generated_coordinate_algebra t⁻¹) m) hf
  refine ⟨⟨s, hsN⟩, ?_⟩
  ext ⟨x, hx⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, quotient_map_apply_mk, ← h_loc_14853 x hx,
    trace_bound_eq_sum_coeff_eval]
  obtain ⟨n, hn⟩ := (hM x).1 hx
  have hn1 : t ^ (n + 1) * x ∈ exists_seq_lift_with_algebraic_extension k t := by
    rw [pow_succ, mul_comm (t ^ n), mul_assoc]
    exact mul_mem (mem_generated_coordinate_algebra t) hn
  have h1 : t⁻¹ ^ (n + 1) * t ^ (n + 1) = 1 := by rw [← mul_pow, inv_mul_cancel₀ exc_101, one_pow]
  have e1 : s * x = t⁻¹ ^ (n + 1) * (s * (t ^ (n + 1) * x)) := by
    linear_combination (-(s * x)) * h1
  rw [e1, rational_function_scalar_action (inv_pow_mem_adjoin t _), hs _ hn1, residue_inv_pow_mul_aeval, hG.coeff hn1, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ exc_101, one_pow, one_mul]

end arithmetic_polynomial_integral_matrix_witness_1

theorem arithmetic_polynomial_integral_matrix_witness_1 : modular_independence_condition_2 := by
  intro hE hS hSt k K _ _ _ _ h_loc_12620 t N ht hN
  have hfin := (hS k K h_loc_12620).1 t ht.1
  have := ht.2
  have nonvanishing_on_closed_ball_of_frequently := hE.closure k K t ht.1 hfin
  have hM := (hSt k K h_loc_12620 t ht.1).2.2.1
  have h_loc_23654 : ∀ b ∈ exists_seq_lift_with_algebraic_extension k t, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → t⁻¹ ^ m * b ∈ exists_seq_lift_with_algebraic_extension k t⁻¹ := by
    intro b hb
    obtain ⟨m₀, hm⟩ := Filter.eventually_atTop.1 (nonvanishing_on_closed_ball_of_frequently.2.2.2.2 b hb)
    refine ⟨m₀, fun m hm' => ?_⟩
    have := ((nonvanishing_on_closed_ball_of_frequently.2.2.2.1 m b).1 (hm m hm')).2
    rw [div_eq_mul_inv, mul_comm, ← inv_pow] at this
    exact this
  have hN1 : ∀ s ∈ N, derivation_coordinate_condition k t s ∧ derivation_coordinate_condition k t⁻¹ (t ^ 2 * s) := fun s hs => (hN s).1 hs
  exact ⟨LinearEquiv.ofBijective (arithmetic_polynomial_integral_matrix_witness_1.Φ t ht.1 N hN1)
    ⟨arithmetic_polynomial_integral_matrix_witness_1.trace_pairing_of_integral_scaling ht.1 hM nonvanishing_on_closed_ball_of_frequently.2.2.1 N hN1,
      arithmetic_polynomial_integral_matrix_witness_1.trace_duality_of_finite_separable_extension ht.1 hM nonvanishing_on_closed_ball_of_frequently.2.2.1 h_loc_23654 N hN1 fun s hs => (hN s).2 hs⟩⟩

end w_arith.SmoothCurve_1
