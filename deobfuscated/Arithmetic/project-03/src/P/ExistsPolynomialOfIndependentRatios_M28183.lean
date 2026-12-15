module
public import P.MatrixActionSmul_M94703
public import P.DerivationDimensionEq_M52652

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open IntermediateField Module has_bounded_polynomial_representation.V IntermediateFieldArithmetic

variable (F : Type) {K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L]

def exists_polynomial_of_independent_ratios (x : K) (n : ℕ) : Submodule F K :=
  ((power_span_1 k (algebraMap K L x) n).restrictScalars F).comap (IsScalarTower.toAlgHom F K L).toLinearMap

variable {F k L}

theorem symmetric_product_mem_polynomial_space {x h : K} {n : ℕ} :
    h ∈ exists_polynomial_of_independent_ratios F k L x n ↔ algebraMap K L h ∈ power_span_1 k (algebraMap K L x) n := Iff.rfl

variable [IsAlgClosed k] [Mie_100 k L]

omit [IsAlgClosed k] [Mie_100 k L] in
theorem mul_mem_degree_filtration {x h h' : K} {m n : ℕ} (hh : h ∈ exists_polynomial_of_independent_ratios F k L x m) (hh' : h' ∈ exists_polynomial_of_independent_ratios F k L x n) :
    h * h' ∈ exists_polynomial_of_independent_ratios F k L x (m + n) := by
  rw [symmetric_product_mem_polynomial_space, map_mul]
  unfold power_span_1 at *
  rw [Nat.cast_add, add_smul]
  exact mul_mem_divisor_space_add hh hh'

omit [IsAlgClosed k] [Mie_100 k L] in
theorem prod_mem_degree_mul {x : K} {m n : ℕ} {h : Fin m → K} (hh : ∀ i, h i ∈ exists_polynomial_of_independent_ratios F k L x n) :
    ∏ i, h i ∈ exists_polynomial_of_independent_ratios F k L x (n * m) := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_zero, symmetric_product_mem_polynomial_space, map_one]
    exact fun P => by simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, show n * (m + 1) = n + n * m by ring]
    exact mul_mem_degree_filtration (hh 0) (ih fun i => hh i.succ)

variable [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F]

omit [IsGalois F k] [CharZero F] in
variable (F K k L) in
include k L in
theorem exists_transcendental_element : ∃ x : K, Transcendental F x := by
  by_contra hK
  push Not at hK
  obtain ⟨t, ht, -⟩ := exists_minimal_prime_separators (k := k) (F := L)
  have hle : ⊤ ≤ algebraicClosure k L := by
    rw [← adjoin_image_eq_top k L (adjoin_univ F K), adjoin_le_iff]
    rintro _ ⟨y, -, rfl⟩
    rw [SetLike.mem_coe, mem_algebraicClosure_iff]
    by_contra h
    exact hK y ((transcendental_algebra_map_iff k L).1 h)
  exact ht (mem_algebraicClosure_iff.1 (hle (mem_top (x := t))))

omit [IsAlgClosed k] [IsGalois F k] in
variable (k L) in
theorem algebra_map_condition_of_transcendental {x : K} (hx : Transcendental F x) : valuation_tuple_condition k (algebraMap K L x) := by
  have ht := (transcendental_algebra_map_iff k L).2 hx
  have := finite_dimensional_adjoin_transcendental ht
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : CharZero k⟮algebraMap K L x⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  exact ⟨ht, inferInstance⟩

omit [IsAlgClosed k] [IsGalois F k] [CharZero F] in
variable (k L) in
include k L in
theorem finite_dimensional_adjoin_transcendental_1 {x : K} (hx : Transcendental F x) : FiniteDimensional F⟮x⟯ K := by
  have := finite_dimensional_adjoin_transcendental ((transcendental_algebra_map_iff k L).2 hx)
  refine Module.finite_of_finrank_pos ?_
  rw [finrank_simple_extension_base_change k L hx]
  exact Module.finrank_pos

omit [IsGalois F k] in
private theorem derivation_eq_zero_of_generator_1 {x : K} [FiniteDimensional F⟮x⟯ K] (d : Derivation F K K)
    (hd : d x = 0) : d = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : CharZero F⟮x⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮x⟯).injective
  let E : IntermediateField F K :=
    { carrier := {y | d y = 0}
      mul_mem' := fun {a b} (ha : d a = 0) (hb : d b = 0) => by simp [Derivation.leibniz, ha, hb]
      add_mem' := fun {a b} (ha : d a = 0) (hb : d b = 0) => by simp [ha, hb]
      algebraMap_mem' := fun c => d.map_algebraMap c
      inv_mem' := fun a (ha : d a = 0) => by simp [Derivation.leibniz_inv, ha] }
  have hE : ∀ c : F⟮x⟯, d c = 0 := fun c => (adjoin_simple_le_iff.2 (show x ∈ E from hd)) c.2
  let d' : Derivation F⟮x⟯ K K := Derivation.mk'
    { toFun := d, map_add' := d.map_add,
      map_smul' := fun c y => by simp [Algebra.smul_def, Derivation.leibniz, hE] }
    (fun a b => d.leibniz a b)
  ext y
  have hy := d'.map_aeval (minpoly F⟮x⟯ y) y
  rw [minpoly.aeval, map_zero] at hy
  exact (smul_eq_zero.1 hy.symm).resolve_left
    ((Algebra.IsSeparable.isSeparable F⟮x⟯ y).aeval_derivative_ne_zero (minpoly.aeval _ _))

variable (k L) in
theorem map_rat_func_derivation {x : K} (hx : Transcendental F x) (f : K) :
    algebraMap K L (rat_func_derivation F x f) = rat_func_derivation k (algebraMap K L x) (algebraMap K L f) := by
  have hsep := algebra_map_condition_of_transcendental k L hx
  have := finite_dimensional_adjoin_transcendental_1 k L hx
  set inst_normalized_inverse_data_linear := rat_func_derivation k (algebraMap K L x)
  obtain ⟨act, hact⟩ := exists_galois_action_lift F K k L
  have hfix (f : K) : ∃ g : K, algebraMap K L g = inst_normalized_inverse_data_linear (algebraMap K L f) := by
    refine (fixed_iff_mem_base_range hact).1 fun s => ?_
    set φ := act s
    have hφ (c : k) : φ.symm (algebraMap k L c) = algebraMap k L (s.symm c) :=
      φ.injective (by rw [AlgEquiv.apply_symm_apply, hact, AlgEquiv.apply_symm_apply])
    have hφ' (c : k) : φ (algebraMap k L c) = algebraMap k L (s c) := hact s c
    let d' : Derivation k L L := Derivation.mk'
      { toFun := fun u => φ (inst_normalized_inverse_data_linear (φ.symm u))
        map_add' := fun u v => by simp
        map_smul' := fun c u => by
          simp [Algebra.smul_def, hφ, hφ', Derivation.leibniz] }
      (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
    have h1 : d' = inst_normalized_inverse_data_linear := by
      have h0 : d' (algebraMap K L x) = 1 := by
        simp [d', AlgEquiv.commutes, inst_normalized_inverse_data_linear, rat_func_derivation_self_1 hsep]
      rw [derivation_eq_smul_rat_func hsep d', h0, one_smul]
    have h2 : d' (algebraMap K L f) = inst_normalized_inverse_data_linear (algebraMap K L f) := by rw [h1]
    simpa [d', AlgEquiv.commutes] using h2
  choose g hg using hfix
  have hc (c : F) : inst_normalized_inverse_data_linear (algebraMap K L (algebraMap F K c)) = 0 := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F k L, Derivation.map_algebraMap]
  let D : Derivation F K K := Derivation.mk'
    { toFun := g
      map_add' := fun a b => (algebraMap K L).injective (by simp [hg])
      map_smul' := fun c a => (algebraMap K L).injective (by
        simp [hg, Algebra.smul_def, Derivation.leibniz, hc]) }
    (fun a b => (algebraMap K L).injective (by simp [hg, Derivation.leibniz, smul_eq_mul]))
  have hD : D x = 1 := (algebraMap K L).injective (by simp [D, hg, inst_normalized_inverse_data_linear, rat_func_derivation_self_1 hsep])
  have hex : ∃ d : Derivation F K K, d x = 1 := ⟨D, hD⟩
  have hdx : rat_func_derivation F x = D := by
    rw [rat_func_derivation, dite_eq_left_of_eq_true (eq_true hex)]
    exact sub_eq_zero.1 (derivation_eq_zero_of_generator_1 (hex.choose - D)
      (by rw [Derivation.coe_sub, Pi.sub_apply, hex.choose_spec, hD, sub_self]))
  rw [hdx]
  exact hg f

theorem mem_iff_derivation_power_mul_mem {x z : K} (hx : Transcendental F x) (hz : Transcendental F z) {h : K} {n : ℕ} :
    h ∈ exists_polynomial_of_independent_ratios F k L x n ↔ h * rat_func_derivation F z x ^ n ∈ exists_polynomial_of_independent_ratios F k L z n := by
  have hxs := algebra_map_condition_of_transcendental k L hx
  have hzs := algebra_map_condition_of_transcendental k L hz
  set b := rat_func_derivation k (algebraMap K L z) (algebraMap K L x)
  have hab : b * rat_func_derivation k (algebraMap K L x) (algebraMap K L z) = 1 := by
    have := rat_func_derivation_chain_rule hzs hxs (algebraMap K L z)
    rw [rat_func_derivation_self_1 hzs] at this
    exact this.symm
  have hb : b ≠ 0 := left_ne_zero_of_mul_eq_one hab
  rw [symmetric_product_mem_polynomial_space, symmetric_product_mem_polynomial_space, map_mul, map_pow, map_rat_func_derivation k L hz]
  rcases eq_or_ne (algebraMap K L h) 0 with h0 | h0
  · rw [h0, zero_mul]
    exact iff_of_true (zero_mem _) (zero_mem _)
  have admissible_forms_criterion : b ^ n ≠ 0 := pow_ne_zero _ hb
  have e1 : exists_monic_division_degree_bound k (b ^ n) = (n : ℤ) • exists_monic_division_degree_bound k b := by rw [← zpow_natCast, divisor_pow_1]
  have e2 : exists_monic_division_degree_bound k b⁻¹ = -exists_monic_division_degree_bound k b := by rw [← zpow_neg_one, divisor_pow_1, neg_one_smul]
  unfold power_span_1
  rw [mem_divisor_space_iff_1 h0, mem_divisor_space_iff_1 (mul_ne_zero h0 admissible_forms_criterion), deriv_mul_eventually h0 admissible_forms_criterion, relative_derivation_change hxs hzs,
    eq_inv_of_mul_eq_one_right hab, e1, e2, smul_add, smul_neg, add_add_add_comm, add_neg_cancel, add_zero]

end w_arith.scalar_extension_condition_1
