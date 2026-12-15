module
public import P.WeightedFiltrationOfAbsoluteValue_M16056

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

section Merge

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma submodule_limit_model_mono_1 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : SubmoduleLimitModel F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    SubmoduleLimitModel F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_le_2249.trans hg,
    fun i j => (h_loc_8034 i j).trans hH, fun j => (h_ne_zero_85 j).trans hH, he⟩

private lemma quot_size_mono (h_le_2249 : bombieri_lang_height_conjecture_1) {τ τ' L : Type} [CommRing L] {w : τ' → L} (e : τ → τ')
    {g g' : ℕ} {x : L} (h : Quo_100 g (w ∘ e) x) (hg : g ≤ g') : Quo_100 g' w x := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, he⟩ := h
  have hr := fun (P : MvPolynomial τ ℤ) (hP : Bounded_1 g P) =>
    (h_le_2249 τ' τ' g g' (MvPolynomial.rename e P) 0).1 hg ((h_le_2249 τ τ' g g' P 0).2.2.2.2.2.2.2.2.2.1 hP e)
  refine ⟨MvPolynomial.rename e a, MvPolynomial.rename e b, hr a ha, hr b hb, ?_, ?_⟩
  · rwa [MvPolynomial.aeval_rename]
  · rwa [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]

private lemma abc_height_nonneg (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma binary_height_nonneg (P : F[X][X]) : 0 ≤ height_1 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abc_height_nonneg _

end Merge

section Values

variable {L F : Type} [Field L] [Field F] (z : FieldValuedPoint L F)

private lemma val_eq_hom_of_mem {x : L} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := by
  simp [FieldValuedPoint.val, h]

private lemma mem_domain_of_value_ne_zero {x : L} (h : z.val x ≠ 0) : x ∈ z.A := by
  by_contra hx
  exact h (by simp [FieldValuedPoint.val, hx])

private lemma point_val_mul_1 {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, val_eq_hom_of_mem z (z.A.mul_mem hx hy), ← map_mul]
  rfl

private lemma value_sub_2 {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, val_eq_hom_of_mem z (z.A.sub_mem hx hy), ← map_sub]
  rfl

private lemma val_mul_ne_zero {x y : L} (hx : z.val x ≠ 0) (hy : z.val y ≠ 0) : z.val (x * y) ≠ 0 := by
  rw [point_val_mul_1 z (mem_domain_of_value_ne_zero z hx) (mem_domain_of_value_ne_zero z hy)]
  exact mul_ne_zero hx hy

private lemma value_pow_ne_zero {x : L} (hx : z.val x ≠ 0) (n : ℕ) : z.val (x ^ n) ≠ 0 := by
  induction n with
  | zero =>
    rw [pow_zero, val_eq_hom_of_mem z z.A.one_mem]
    exact fun h => one_ne_zero ((map_one z.φ).symm.trans h)
  | succ n ih => rw [pow_succ]; exact val_mul_ne_zero z ih hx

private lemma value_inv_ne_zero (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {x : L} (hx : z.val x ≠ 0) :
    z.val x⁻¹ ≠ 0 := by
  have hm := mem_domain_of_value_ne_zero z hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx ((val_eq_hom_of_mem z z.A.zero_mem).trans (map_zero z.φ))
  have h := point_val_mul_1 z hm (hinv x hm hx)
  rw [mul_inv_cancel₀ hx0, val_eq_hom_of_mem z z.A.one_mem] at h
  intro h0
  rw [h0, mul_zero] at h
  exact one_ne_zero ((map_one z.φ).symm.trans h)

private lemma value_div_ne_zero (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {x y : L} (hx : z.val x ≠ 0)
    (hy : z.val y ≠ 0) : z.val (x / y) ≠ 0 := by
  rw [div_eq_mul_inv]
  exact val_mul_ne_zero z hx (value_inv_ne_zero z hinv hy)

private lemma det_mem_and_map_1 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι L) (h : ∀ b c, A b c ∈ z.A) :
    z.val A.det = (Matrix.of fun b c => z.val (A b c)).det := by
  let N : Matrix ι ι z.A := fun b c => ⟨_, h b c⟩
  have hN : z.A.subtype.mapMatrix N = A := by ext b c; rfl
  have hmem : A.det ∈ z.A := by rw [← hN, ← RingHom.map_det]; exact (N.det).2
  rw [val_eq_hom_of_mem z hmem]
  have : (⟨A.det, hmem⟩ : z.A) = N.det := by
    apply Subtype.ext
    change A.det = z.A.subtype N.det
    rw [RingHom.map_det, hN]
  rw [this, RingHom.map_det]
  congr 1
  ext b c
  simp only [Matrix.of_apply, val_eq_hom_of_mem z (h b c)]
  rfl

end Values

section affine_ratio_cover_point_coordinates

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : Med_100 F K} {M : Type} [DecidableEq M]
  (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M)

private def matrix_of_coordinates : Matrix 𝓑.sta_100 𝓑.sta_100 P.L := Matrix.of fun b c => exi_110 P (.inr (j c)) b

private def auxiliary_variable_polynomial_transform (a : 𝓑.sta_100) (i : M) : P.L := ∑ b, (matrix_of_coordinates P j).adjugate a b * exi_110 P (.inr i) b

private def standard_monomial_coordinate (a : 𝓑.sta_100) (i : M) : P.L :=
  ∑ b, (matrix_of_coordinates P j).adjugate a b * P.x (.inr i) (𝓑.D (𝓑.s b))

private def constants_1 (δ : Derivation F P.L P.L) : Subring P.L where
  carrier := {a | δ a = 0}
  mul_mem' {a b} ha hb := by simp_all [Derivation.leibniz]
  one_mem' := δ.map_one_eq_zero
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := δ.map_zero
  neg_mem' {a} ha := by simp_all

private lemma dual_eval_eq_inv_det_mul (a : 𝓑.sta_100) (i : M) :
    dual_number_eval_1 P j a i = (matrix_of_coordinates P j).det⁻¹ * auxiliary_variable_polynomial_transform P j a i := by
  simp only [dual_number_eval_1, complex_matrix_coefficient, auxiliary_variable_polynomial_transform, matrix_of_coordinates, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma partial_adjugate_and_det_eq_zero {i : M} (hi : i ∉ Set.range j) (a b : 𝓑.sta_100) :
    P.pd (.inr i) ((matrix_of_coordinates P j).adjugate a b) = 0 ∧ P.pd (.inr i) (matrix_of_coordinates P j).det = 0 := by
  let S := constants_1 P (P.pd (.inr i))
  have hmem : ∀ b c, matrix_of_coordinates P j b c ∈ S := fun b c => by
    change P.pd (.inr i) (P.x (.inr (j c)) (𝓑.s b)) = 0
    rw [P.partial_coordinate]
    have : (Sum.inr i : 𝓑.sta_100 ⊕ M) ≠ .inr (j c) := fun h => hi ⟨c, (Sum.inr_injective h).symm⟩
    simp [this]
  let N : Matrix 𝓑.sta_100 𝓑.sta_100 S := fun b c => ⟨_, hmem b c⟩
  have hN : S.subtype.mapMatrix N = matrix_of_coordinates P j := by ext b c; rfl
  constructor
  · have h := congrFun (congrFun (RingHom.map_adjugate S.subtype N) a) b
    rw [hN] at h
    rw [← h]
    exact (N.adjugate a b).2
  · rw [← hN, ← RingHom.map_det]
    exact (N.det).2

private lemma partial_auxiliary_polynomial {i : M} (hi : i ∉ Set.range j) (a : 𝓑.sta_100) :
    P.pd (.inr i) (auxiliary_variable_polynomial_transform P j a i) = standard_monomial_coordinate P j a i := by
  simp [auxiliary_variable_polynomial_transform, standard_monomial_coordinate, map_sum, Derivation.leibniz, (partial_adjugate_and_det_eq_zero P j hi a _).1, exi_110, P.partial_coordinate]

private lemma partial_auxiliary_of_ne {i o : M} (hi : i ∉ Set.range j) (h_loc_3846 : i ≠ o) (a : 𝓑.sta_100) :
    P.pd (.inr i) (auxiliary_variable_polynomial_transform P j a o) = 0 := by
  have : (Sum.inr i : 𝓑.sta_100 ⊕ M) ≠ .inr o := fun h => h_loc_3846 (Sum.inr_injective h)
  simp [auxiliary_variable_polynomial_transform, map_sum, Derivation.leibniz, (partial_adjugate_and_det_eq_zero P j hi a _).1, exi_110, P.partial_coordinate, this]

private lemma supremum_eq_max_value {o : M} {a₀ a : 𝓑.sta_100} {i : M} (hd : (matrix_of_coordinates P j).det ≠ 0)
    (h₁ : auxiliary_variable_polynomial_transform P j a o ≠ 0) (h₂ : auxiliary_variable_polynomial_transform P j a₀ i ≠ 0) (h₃ : auxiliary_variable_polynomial_transform P j a₀ o ≠ 0) :
    tangent_minor_cross_identity P j o a₀ a i = auxiliary_variable_polynomial_transform P j a i * auxiliary_variable_polynomial_transform P j a₀ o / (auxiliary_variable_polynomial_transform P j a o * auxiliary_variable_polynomial_transform P j a₀ i) := by
  simp only [tangent_minor_cross_identity, dual_eval_eq_inv_det_mul]
  field_simp

private lemma fiber_sum_eq_coordinate {o i : M} {a₀ a₁ : 𝓑.sta_100} (hi : i ∉ Set.range j) (h_loc_3846 : i ≠ o)
    (hd : (matrix_of_coordinates P j).det ≠ 0) (h₁ : auxiliary_variable_polynomial_transform P j a₁ o ≠ 0) (h₂ : auxiliary_variable_polynomial_transform P j a₀ i ≠ 0)
    (h₃ : auxiliary_variable_polynomial_transform P j a₀ o ≠ 0) :
    finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i = (matrix_of_coordinates P j).det * auxiliary_variable_polynomial_transform P j a₀ o *
      (standard_monomial_coordinate P j a₁ i * auxiliary_variable_polynomial_transform P j a₀ i - auxiliary_variable_polynomial_transform P j a₁ i * standard_monomial_coordinate P j a₀ i) /
        (auxiliary_variable_polynomial_transform P j a₁ o * auxiliary_variable_polynomial_transform P j a₀ i ^ 3) := by
  rw [finsum_over_fiber_eq_base_add_ite, supremum_eq_max_value P j hd h₁ h₂ h₃, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz,
    partial_auxiliary_polynomial P j hi, partial_auxiliary_polynomial P j hi, partial_auxiliary_of_ne P j hi h_loc_3846, partial_auxiliary_of_ne P j hi h_loc_3846, dual_eval_eq_inv_det_mul]
  simp only [smul_eq_mul]
  field_simp
  ring

private lemma tangent_minor_difference {o i i' : M} {a₀ a₁ : 𝓑.sta_100} (hd : (matrix_of_coordinates P j).det ≠ 0)
    (h₁ : auxiliary_variable_polynomial_transform P j a₁ o ≠ 0) (h₂ : auxiliary_variable_polynomial_transform P j a₀ i ≠ 0) (h₂' : auxiliary_variable_polynomial_transform P j a₀ i' ≠ 0)
    (h₃ : auxiliary_variable_polynomial_transform P j a₀ o ≠ 0) :
    tangent_minor_cross_identity P j o a₀ a₁ i - tangent_minor_cross_identity P j o a₀ a₁ i' = auxiliary_variable_polynomial_transform P j a₀ o *
      (auxiliary_variable_polynomial_transform P j a₁ i * auxiliary_variable_polynomial_transform P j a₀ i' - auxiliary_variable_polynomial_transform P j a₁ i' * auxiliary_variable_polynomial_transform P j a₀ i) /
        (auxiliary_variable_polynomial_transform P j a₁ o * auxiliary_variable_polynomial_transform P j a₀ i * auxiliary_variable_polynomial_transform P j a₀ i') := by
  rw [supremum_eq_max_value P j hd h₁ h₂ h₃, supremum_eq_max_value P j hd h₁ h₂' h₃]
  field_simp

end affine_ratio_cover_point_coordinates

section CommonModulusApproximation_1

variable (h_le_2249 : bombieri_lang_height_conjecture_1) {σ : Type}
include h_le_2249

private lemma normalized_inverse_mono {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : Bounded_1 g p) : Bounded_1 g' p :=
  (h_le_2249 σ σ g g' p 0).1 h hp

private lemma normalized_inverse_zero (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) := (h_le_2249 σ σ g g 0 0).2.1

private lemma normalized_inverse_data_variable (i : σ) : Bounded_1 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := (h_le_2249 σ σ 0 0 0 0).2.2.1 i

private lemma bounded_one : Bounded_1 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (h_le_2249 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

private lemma normalized_inverse_sub {g : ℕ} {p q : MvPolynomial σ ℤ} (hp : Bounded_1 g p) (hq : Bounded_1 g q) :
    Bounded_1 (g + 1) (p - q) := by
  rw [sub_eq_add_neg]
  exact (h_le_2249 σ σ g g p (-q)).2.2.2.2.2.1 hp ((h_le_2249 σ σ g g q 0).2.2.2.2.1 hq)

private lemma normalized_inverse_data_mul_2 {g g' : ℕ} {p q : MvPolynomial σ ℤ} (hp : Bounded_1 g p) (hq : Bounded_1 g' q) :
    Bounded_1 (g + g') (p * q) := (h_le_2249 σ σ g g' p q).2.2.2.2.2.2.1 hp hq

private lemma norm_bound_le_triple_sum {ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded_1 g (f i)) :
    Bounded_1 (g + s.card) (∑ i ∈ s, f i) := ((h_le_2249 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

private lemma iterate_invariant_of_fixed_coordinates {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ} (A : Matrix ι ι (MvPolynomial σ ℤ))
    (h : ∀ b c, Bounded_1 g (A b c)) : Bounded_1 (Fintype.card ι * (g + Fintype.card ι)) A.det :=
  (h_le_2249 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 A h

end CommonModulusApproximation_1

section h_arg_3523

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : Med_100 F K} {M : Type} [DecidableEq M]
  (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M)

private def theta_coordinate_products (p : M × (𝓑.sta_100 ⊕ 𝓑.sta_100)) : P.L :=
  P.x (.inr p.1) (Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) p.2)

private def period_polynomial_family : Matrix 𝓑.sta_100 𝓑.sta_100 (MvPolynomial (M × (𝓑.sta_100 ⊕ 𝓑.sta_100)) ℤ) :=
  Matrix.of fun b c => MvPolynomial.X (j c, .inl b)

private def paired_monomial_relation (a : 𝓑.sta_100) (i : M) : MvPolynomial (M × (𝓑.sta_100 ⊕ 𝓑.sta_100)) ℤ :=
  ∑ b, (period_polynomial_family j).adjugate a b * MvPolynomial.X (i, .inl b)

private def standard_monomial_variable (a : 𝓑.sta_100) (i : M) : MvPolynomial (M × (𝓑.sta_100 ⊕ 𝓑.sta_100)) ℤ :=
  ∑ b, (period_polynomial_family j).adjugate a b * MvPolynomial.X (i, .inr b)

private lemma aeval_coordinate_matrix : (MvPolynomial.aeval (theta_coordinate_products P)).mapMatrix (period_polynomial_family j) = matrix_of_coordinates P j := by
  ext b c
  simp [period_polynomial_family, matrix_of_coordinates, theta_coordinate_products, exi_110]

private lemma aeval_matrix_det : MvPolynomial.aeval (theta_coordinate_products P) (period_polynomial_family j).det = (matrix_of_coordinates P j).det := by
  rw [AlgHom.map_det, aeval_coordinate_matrix]

private lemma aeval_adjugate_entry (a b : 𝓑.sta_100) :
    MvPolynomial.aeval (theta_coordinate_products P) ((period_polynomial_family j).adjugate a b) = (matrix_of_coordinates P j).adjugate a b := by
  rw [← aeval_coordinate_matrix P j, ← AlgHom.map_adjugate]
  rfl

private lemma coordinate_product_eval_eq_transform (a : 𝓑.sta_100) (i : M) :
    MvPolynomial.aeval (theta_coordinate_products P) (paired_monomial_relation j a i) = auxiliary_variable_polynomial_transform P j a i := by
  simp [paired_monomial_relation, auxiliary_variable_polynomial_transform, aeval_adjugate_entry, theta_coordinate_products, exi_110]

private lemma eval_coordinate_product (a : 𝓑.sta_100) (i : M) :
    MvPolynomial.aeval (theta_coordinate_products P) (standard_monomial_variable j a i) = standard_monomial_coordinate P j a i := by
  simp [standard_monomial_variable, standard_monomial_coordinate, aeval_adjugate_entry, theta_coordinate_products]

omit [DecidableEq M] in
private lemma bounded_adjugate_entry (h_le_2249 : bombieri_lang_height_conjecture_1) (a b : 𝓑.sta_100) :
    Bounded_1 (Fintype.card 𝓑.sta_100 * (1 + Fintype.card 𝓑.sta_100)) ((period_polynomial_family (M := M) j).adjugate a b) := by
  rw [Matrix.adjugate_apply]
  apply iterate_invariant_of_fixed_coordinates h_le_2249
  intro r s
  by_cases hr : r = b
  · subst hr
    rw [Matrix.updateRow_self]
    by_cases hs : s = a
    · subst hs; simpa using bounded_one h_le_2249
    · simpa [Pi.single_apply, hs] using normalized_inverse_zero h_le_2249 1
  · rw [Matrix.updateRow_ne hr]
    exact normalized_inverse_data_variable h_le_2249 _

omit [DecidableEq M] in
private lemma standard_monomial_bound (h_le_2249 : bombieri_lang_height_conjecture_1) (a : 𝓑.sta_100) (i : M) :
    Bounded_1 (Fintype.card 𝓑.sta_100 * (1 + Fintype.card 𝓑.sta_100) + 1 + Fintype.card 𝓑.sta_100) (paired_monomial_relation j a i) ∧
    Bounded_1 (Fintype.card 𝓑.sta_100 * (1 + Fintype.card 𝓑.sta_100) + 1 + Fintype.card 𝓑.sta_100)
      (standard_monomial_variable j a i) := by
  constructor
  · simpa [paired_monomial_relation] using norm_bound_le_triple_sum h_le_2249 Finset.univ _ fun b _ => normalized_inverse_data_mul_2 h_le_2249 (bounded_adjugate_entry j h_le_2249 a b) (normalized_inverse_data_variable h_le_2249 _)
  · simpa [standard_monomial_variable] using norm_bound_le_triple_sum h_le_2249 Finset.univ _ fun b _ => normalized_inverse_data_mul_2 h_le_2249 (bounded_adjugate_entry j h_le_2249 a b) (normalized_inverse_data_variable h_le_2249 _)

end h_arg_3523

section ParameterFamilyControl

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma submodule_limit_model_pow {t y : K} {g m : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm : m ≤ g) : SubmoduleLimitModel F t y g H (t ^ m) := by
  have hei_103 : ∀ x : F, (x = 0 ∨ x = 1) → ht x ≤ H := by
    rintro x (rfl | rfl) <;> simp [AbcStatement_1.ht, hH]
  refine ⟨Polynomial.C (Polynomial.X ^ m), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
    fun j => ?_, by rw [map_one, one_mul, Polynomial.eval₂_C]; simp⟩
  · rw [Polynomial.coeff_C]
    split_ifs <;> simp [hm]
  · apply hei_103
    rw [Polynomial.coeff_C]
    split_ifs
    · rw [Polynomial.coeff_X_pow]; split_ifs <;> simp
    · simp
  · apply hei_103
    rw [Polynomial.coeff_one]
    split_ifs <;> simp

private lemma standard_monomial_model_bound (h_loc_12207 : iterate_and_jump_growth_laws) {G : ℕ → ℕ} (hG : Num_100 G) (h_loc_8440 : chart_representation_and_extension_laws G) {𝓑 : Med_100 F K}
    {P₀ : F[X][X]} {y : K} {g : ℕ} {H₀ H : ℝ} (hS : Sized_1 𝓑 P₀ y g H₀) (hH : H₀ ≤ H) (b : 𝓑.sta_100) :
    SubmoduleLimitModel F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H)) (𝓑.s b) ∧
      SubmoduleLimitModel F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H)) (𝓑.D (𝓑.s b)) := by
  obtain ⟨hlt, -, -, hmono, h_loc_9726, -⟩ := h_loc_12207 G hG
  have h_loc_107 : 0 ≤ H₀ := (binary_height_nonneg P₀).trans hS.height_le
  have hm : (b.2 : ℕ) ≤ g := by have := b.2.2; have := hS.degree_le_card_standard_monomials b.1; omega
  have hs : SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s b) :=
    ((h_loc_8440 F K P₀ 𝓑.t y 𝓑.D g H₀ hS.model 𝓑.derivation_eq hS.degree hS.height_le).2 _ _ (submodule_limit_model_pow h_loc_107 hm)
      (hS.basis b.1).2).1 _ (Or.inr (Or.inl rfl))
  have h_le_422 : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hlt g; omega)
  have exists_weighted_homogeneous_monic_relation : DegreeLe_1 P₀ (G g) := ⟨hS.degree.1.trans (hlt g).le, fun i => (hS.degree.2 i).trans (hlt g).le⟩
  have h_loc_19600 : height_1 P₀ ≤ G g * (1 + H₀) := hS.height_le.trans (by nlinarith)
  have hD : SubmoduleLimitModel F 𝓑.t y (G (G g)) (G (G g) * (1 + G g * (1 + H₀))) (𝓑.D (𝓑.s b)) :=
    ((h_loc_8440 F K P₀ 𝓑.t y 𝓑.D (G g) _ hS.model 𝓑.derivation_eq exists_weighted_homogeneous_monic_relation h_loc_19600).2 _ _ hs hs).1 _ (Or.inr (Or.inr (Or.inr rfl)))
  have h1 : G g ≤ G^[10] g := by simpa using hmono 1 10 g g (by norm_num) le_rfl
  have h2 : G (G g) ≤ G^[2] g := le_rfl
  have h3 : G (G g) * (1 + G g) ≤ G^[3] g :=
    (h_loc_9726 2 g _ _ h2 (by have := hlt (G g); change 1 + G g ≤ G (G g); omega)).2.1
  have h4 : G^[3] g ≤ G^[10] g := hmono 3 10 g g (by norm_num) le_rfl
  constructor
  · exact submodule_limit_model_mono_1 hs h1 (mul_le_mul (by exact_mod_cast h1) (by linarith) (by linarith) (by positivity))
  · refine submodule_limit_model_mono_1 hD (h2.trans ((hmono 2 10 g g (by norm_num) le_rfl))) ?_
    have h5 : ((G (G g) * (1 + G g) : ℕ) : ℝ) ≤ G^[10] g := by exact_mod_cast h3.trans h4
    push_cast at h5
    have hA : (0 : ℝ) ≤ G (G g) := by positivity
    have abv_100 : (G (G g) : ℝ) * (1 + G g * (1 + H₀)) ≤ G (G g) * (1 + G g) * (1 + H) := by
      nlinarith [mul_nonneg hA (mul_nonneg (Nat.cast_nonneg (G g)) (sub_nonneg.2 hH)),
        mul_nonneg hA (h_loc_107.trans hH)]
    exact abv_100.trans (mul_le_mul_of_nonneg_right h5 (by linarith))

private theorem period_matrix_height_estimate_1 (h_loc_12207 : iterate_and_jump_growth_laws) (h_loc_9608 : absolute_value_valuation_compatibility_13) (h_mem_389 : absolute_height_condition_2)
    (h_le_2249 : bombieri_lang_height_conjecture_1) {G : ℕ → ℕ} (hG : Num_100 G) (h_loc_8440 : chart_representation_and_extension_laws G) (𝓑 : Med_100 F K) (P₀ : F[X][X]) (y : K)
    (g : ℕ) (H₀ H : ℝ) (q : 𝓑.sta_100 → poi_100 F K) (M : Type) [Fintype M] [DecidableEq M]
    (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M) (o : M) (a₀ a₁ : 𝓑.sta_100) (hS : Sized_1 𝓑 P₀ y g H₀)
    (hind : LinearIndependent F 𝓑.s) (hM : Fintype.card M ≤ g) (ho : o ∉ Set.range j) (ha : a₀ ≠ a₁) :
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L), n + 𝒰.card ≤ G^[10] g ∧
      (∀ f, SubmoduleLimitModel F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H₀)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ Quo_100 (G^[10] g) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      ∀ (x : M → poi_100 F K) (z : FieldValuedPoint P.L F), (∀ i, Int_103 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        CompatiblePointEvaluation P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
          (Matrix.of fun b c => value_1 (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (dual_number_eval_1 P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (dual_number_eval_1 P j a₀ i) ≠ 0 ∧ z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) ≠ 0 ∧
            ∀ i' ∉ insert o (Set.range j), i ≠ i' → z.val (tangent_minor_cross_identity P j o a₀ a₁ i) ≠ z.val (tangent_minor_cross_identity P j o a₀ a₁ i') := by
  classical
  obtain ⟨-, -, -, hmono, -, -⟩ := h_loc_12207 G hG
  have hK := hS.has_100
  let e := Fintype.equivFin (𝓑.sta_100 ⊕ 𝓑.sta_100)
  let Φ : Fin (Fintype.card (𝓑.sta_100 ⊕ 𝓑.sta_100)) → K := fun f => Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) (e.symm f)
  have h_loc_2247 : (matrix_of_coordinates P j).det ≠ 0 := by
    have h := h_loc_9608 F K 𝓑.D (𝓑.sta_100 ⊕ M) 𝓑.sta_100 P (j.trans ⟨Sum.inr, Sum.inr_injective⟩) 𝓑.s hind
    rwa [← Matrix.det_transpose] at h
  have h_loc_13973 : ∀ a, ∀ i ∉ Set.range j, auxiliary_variable_polynomial_transform P j a i ≠ 0 := fun a i hi h => by
    have := (h_mem_389 F K hK 𝓑 M P j).1 a i hi
    rw [dual_eval_eq_inv_det_mul, h, mul_zero] at this
    exact this rfl
  have hout : ∀ {i}, i ∉ insert o (Set.range j) → i ∉ Set.range j ∧ i ≠ o := fun hi =>
    ⟨fun h => hi (Set.mem_insert_of_mem _ h), fun h => hi (h ▸ Set.mem_insert _ _)⟩
  have h_le_7000 : ∀ i ∉ insert o (Set.range j), finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i = (matrix_of_coordinates P j).det * auxiliary_variable_polynomial_transform P j a₀ o *
      (standard_monomial_coordinate P j a₁ i * auxiliary_variable_polynomial_transform P j a₀ i - auxiliary_variable_polynomial_transform P j a₁ i * standard_monomial_coordinate P j a₀ i) /
        (auxiliary_variable_polynomial_transform P j a₁ o * auxiliary_variable_polynomial_transform P j a₀ i ^ 3) := fun i hi =>
    fiber_sum_eq_coordinate P j (hout hi).1 (hout hi).2 h_loc_2247 (h_loc_13973 a₁ o ho) (h_loc_13973 a₀ i (hout hi).1) (h_loc_13973 a₀ o ho)
  have h_ne_zero_368 : ∀ i ∉ insert o (Set.range j),
      standard_monomial_coordinate P j a₁ i * auxiliary_variable_polynomial_transform P j a₀ i - auxiliary_variable_polynomial_transform P j a₁ i * standard_monomial_coordinate P j a₀ i ≠ 0 := fun i hi h => by
    have := ((h_mem_389 F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i hi).1
    rw [h_le_7000 i hi, h, mul_zero, zero_div] at this
    exact this rfl
  have h_loc_12721 : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j),
      tangent_minor_cross_identity P j o a₀ a₁ i - tangent_minor_cross_identity P j o a₀ a₁ i' = auxiliary_variable_polynomial_transform P j a₀ o *
        (auxiliary_variable_polynomial_transform P j a₁ i * auxiliary_variable_polynomial_transform P j a₀ i' - auxiliary_variable_polynomial_transform P j a₁ i' * auxiliary_variable_polynomial_transform P j a₀ i) /
          (auxiliary_variable_polynomial_transform P j a₁ o * auxiliary_variable_polynomial_transform P j a₀ i * auxiliary_variable_polynomial_transform P j a₀ i') := fun i hi i' hi' =>
    tangent_minor_difference P j h_loc_2247 (h_loc_13973 a₁ o ho) (h_loc_13973 a₀ i (hout hi).1) (h_loc_13973 a₀ i' (hout hi').1) (h_loc_13973 a₀ o ho)
  have hlo_118 : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j), i ≠ i' →
      auxiliary_variable_polynomial_transform P j a₁ i * auxiliary_variable_polynomial_transform P j a₀ i' - auxiliary_variable_polynomial_transform P j a₁ i' * auxiliary_variable_polynomial_transform P j a₀ i ≠ 0 := fun i hi i' hi' hii h => by
    have hsub := h_loc_12721 i hi i' hi'
    rw [h, mul_zero, zero_div, sub_eq_zero] at hsub
    have h1 := ((h_mem_389 F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i' hi').2 i hi hii
    have h2 := ((h_mem_389 F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i hi).1
    rw [finsum_over_fiber_eq_base_add_ite, hsub, h1, zero_div] at h2
    exact h2 rfl
  let complex_growth_condition : M → MvPolynomial (M × (𝓑.sta_100 ⊕ 𝓑.sta_100)) ℤ := fun i =>
    standard_monomial_variable j a₁ i * paired_monomial_relation j a₀ i - paired_monomial_relation j a₁ i * standard_monomial_variable j a₀ i
  let intermediate_field_polynomial_condition_22 : M × M → MvPolynomial (M × (𝓑.sta_100 ⊕ 𝓑.sta_100)) ℤ := fun p =>
    paired_monomial_relation j a₁ p.1 * paired_monomial_relation j a₀ p.2 - paired_monomial_relation j a₁ p.2 * paired_monomial_relation j a₀ p.1
  let poly : Unit ⊕ (𝓑.sta_100 × M) ⊕ M ⊕ (M × M) → MvPolynomial (M × (𝓑.sta_100 ⊕ 𝓑.sta_100)) ℤ :=
    Sum.elim (fun _ => (period_polynomial_family j).det) (Sum.elim (fun p => paired_monomial_relation j p.1 p.2) (Sum.elim complex_growth_condition intermediate_field_polynomial_condition_22))
  let valid : Unit ⊕ (𝓑.sta_100 × M) ⊕ M ⊕ (M × M) → Prop :=
    Sum.elim (fun _ => True) (Sum.elim (fun p => p.2 ∉ Set.range j) (Sum.elim (fun i => i ∉ insert o (Set.range j))
      fun p => p.1 ∉ insert o (Set.range j) ∧ p.2 ∉ insert o (Set.range j) ∧ p.1 ≠ p.2))
  let 𝒰 : Finset P.L := (Finset.univ.filter valid).image fun τ => MvPolynomial.aeval (theta_coordinate_products P) (poly τ)
  have h_mem_1970 : ∀ τ, valid τ → MvPolynomial.aeval (theta_coordinate_products P) (poly τ) ∈ 𝒰 := fun τ h =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hQ : ∀ i, MvPolynomial.aeval (theta_coordinate_products P) (complex_growth_condition i) =
      standard_monomial_coordinate P j a₁ i * auxiliary_variable_polynomial_transform P j a₀ i - auxiliary_variable_polynomial_transform P j a₁ i * standard_monomial_coordinate P j a₀ i := fun i => by
    simp [complex_growth_condition, coordinate_product_eval_eq_transform, eval_coordinate_product]
  have hR : ∀ p : M × M, MvPolynomial.aeval (theta_coordinate_products P) (intermediate_field_polynomial_condition_22 p) =
      auxiliary_variable_polynomial_transform P j a₁ p.1 * auxiliary_variable_polynomial_transform P j a₀ p.2 - auxiliary_variable_polynomial_transform P j a₁ p.2 * auxiliary_variable_polynomial_transform P j a₀ p.1 := fun p => by
    simp [intermediate_field_polynomial_condition_22, coordinate_product_eval_eq_transform]
  have eva_108 : ∀ τ, valid τ → MvPolynomial.aeval (theta_coordinate_products P) (poly τ) ≠ 0 := by
    rintro (_ | ⟨a, i⟩ | i | ⟨i, i'⟩) h
    · simpa [poly, aeval_matrix_det] using h_loc_2247
    · simpa [poly, coordinate_product_eval_eq_transform] using h_loc_13973 a i h
    · simpa [poly, hQ] using h_ne_zero_368 i h
    · simpa [poly, hR] using hlo_118 i h.1 i' h.2.1 h.2.2
  have hc : Fintype.card 𝓑.sta_100 ≤ g := hS.card_le
  have nor_101 : 2 ≤ Fintype.card 𝓑.sta_100 := Fintype.one_lt_card_iff.2 ⟨a₀, a₁, ha⟩
  have lift_compatibility_1 : (g + 2) ^ 3 ≤ G^[10] g := by
    have h1 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : G g ≤ G^[10] g := by simpa using hmono 1 10 g g (by norm_num) le_rfl
    exact h1.trans ((hG.2 g).trans h2)
  have hcg : Fintype.card 𝓑.sta_100 * (1 + Fintype.card 𝓑.sta_100) ≤ g * (1 + g) := Nat.mul_le_mul hc (by omega)
  have thr_100 : 2 * (g * (1 + g)) + 2 * g + 3 ≤ (g + 2) ^ 3 := by nlinarith [Nat.zero_le (g * g * g)]
  have hsize : Fintype.card 𝓑.sta_100 * (1 + Fintype.card 𝓑.sta_100) + 1 + Fintype.card 𝓑.sta_100 +
      (Fintype.card 𝓑.sta_100 * (1 + Fintype.card 𝓑.sta_100) + 1 + Fintype.card 𝓑.sta_100) + 1 ≤ G^[10] g := by omega
  have exists_mvpolynomial_of_bivariate : ∀ τ, Bounded_1 (Fintype.card 𝓑.sta_100 * (1 + Fintype.card 𝓑.sta_100) + 1 + Fintype.card 𝓑.sta_100 +
      (Fintype.card 𝓑.sta_100 * (1 + Fintype.card 𝓑.sta_100) + 1 + Fintype.card 𝓑.sta_100) + 1) (poly τ) := by
    rintro (_ | ⟨a, i⟩ | i | ⟨i, i'⟩)
    · exact normalized_inverse_mono h_le_2249 (by omega) (iterate_invariant_of_fixed_coordinates h_le_2249 (period_polynomial_family (M := M) j) fun b c => normalized_inverse_data_variable h_le_2249 _)
    · exact normalized_inverse_mono h_le_2249 (by omega) (standard_monomial_bound j h_le_2249 a i).1
    · exact normalized_inverse_sub h_le_2249 (normalized_inverse_data_mul_2 h_le_2249 (standard_monomial_bound j h_le_2249 a₁ i).2 (standard_monomial_bound j h_le_2249 a₀ i).1)
        (normalized_inverse_data_mul_2 h_le_2249 (standard_monomial_bound j h_le_2249 a₁ i).1 (standard_monomial_bound j h_le_2249 a₀ i).2)
    · exact normalized_inverse_sub h_le_2249 (normalized_inverse_data_mul_2 h_le_2249 (standard_monomial_bound j h_le_2249 a₁ i).1 (standard_monomial_bound j h_le_2249 a₀ i').1)
        (normalized_inverse_data_mul_2 h_le_2249 (standard_monomial_bound j h_le_2249 a₁ i').1 (standard_monomial_bound j h_le_2249 a₀ i).1)
  have extended_function_family : (fun p : M × Fin (Fintype.card (𝓑.sta_100 ⊕ 𝓑.sta_100)) => P.x (.inr p.1) (Φ p.2)) ∘
      (fun p : M × (𝓑.sta_100 ⊕ 𝓑.sta_100) => (p.1, e p.2)) = theta_coordinate_products P := by
    funext p
    simp [Φ, theta_coordinate_products]
  refine ⟨Fintype.card (𝓑.sta_100 ⊕ 𝓑.sta_100), Φ, 𝒰, ?_, ?_, ?_, ?_⟩
  · have h1 : 𝒰.card ≤ Fintype.card (Unit ⊕ (𝓑.sta_100 × M) ⊕ M ⊕ (M × M)) :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit] at h1 ⊢
    have h2 : Fintype.card 𝓑.sta_100 * Fintype.card M ≤ g * g := Nat.mul_le_mul hc hM
    have h3 : Fintype.card M * Fintype.card M ≤ g * g := Nat.mul_le_mul hM hM
    have h4 : 2 * (g * g) + 3 * g + 1 ≤ (g + 2) ^ 3 := by nlinarith [Nat.zero_le (g * g * g)]
    omega
  · intro f
    change SubmoduleLimitModel F 𝓑.t y _ _ (Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) (e.symm f))
    generalize e.symm f = s
    rcases s with b | b
    exacts [(standard_monomial_model_bound h_loc_12207 hG h_loc_8440 hS le_rfl b).1, (standard_monomial_model_bound h_loc_12207 hG h_loc_8440 hS le_rfl b).2]
  · intro u hu
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hu
    have wed_100 := (Finset.mem_filter.1 hτ).2
    refine ⟨eva_108 τ wed_100, quot_size_mono h_le_2249 (fun p : M × (𝓑.sta_100 ⊕ 𝓑.sta_100) => (p.1, e p.2)) ?_ hsize⟩
    rw [extended_function_family]
    exact ⟨poly τ, 1, exists_mvpolynomial_of_bivariate τ, normalized_inverse_mono h_le_2249 (by omega) (bounded_one h_le_2249), by simp, by simp⟩
  · intro x z hx hz hU
    have wed_100 : ∀ τ, valid τ → z.val (MvPolynomial.aeval (theta_coordinate_products P) (poly τ)) ≠ 0 := fun τ h => hU _ (h_mem_1970 τ h)
    have nonarchimedean_det_le_prod : z.val (matrix_of_coordinates P j).det ≠ 0 := by
      have := wed_100 (Sum.inl ()) trivial
      simpa [poly, aeval_matrix_det] using this
    have h_ne_zero_578 : ∀ a, ∀ i ∉ Set.range j, z.val (auxiliary_variable_polynomial_transform P j a i) ≠ 0 := fun a i hi => by
      have := wed_100 (Sum.inr (Sum.inl (a, i))) hi
      simpa [poly, coordinate_product_eval_eq_transform] using this
    have h_loc_2068 : ∀ i ∉ insert o (Set.range j), z.val (standard_monomial_coordinate P j a₁ i * auxiliary_variable_polynomial_transform P j a₀ i -
        auxiliary_variable_polynomial_transform P j a₁ i * standard_monomial_coordinate P j a₀ i) ≠ 0 := fun i hi => by
      have := wed_100 (Sum.inr (Sum.inr (Sum.inl i))) hi
      simpa [poly, hQ] using this
    have coordinate_function_1 : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j), i ≠ i' →
        z.val (auxiliary_variable_polynomial_transform P j a₁ i * auxiliary_variable_polynomial_transform P j a₀ i' - auxiliary_variable_polynomial_transform P j a₁ i' * auxiliary_variable_polynomial_transform P j a₀ i) ≠ 0 :=
      fun i hi i' hi' hii => by
        have := wed_100 (Sum.inr (Sum.inr (Sum.inr (i, i')))) ⟨hi, hi', hii⟩
        simpa [poly, hR] using this
    refine ⟨?_, fun a => ?_, fun i hi => ⟨?_, ?_, fun i' hi' hii => ?_⟩⟩
    · have h_loc_576 : ∀ b c, matrix_of_coordinates P j b c ∈ z.A ∧ z.val (matrix_of_coordinates P j b c) = value_1 (x (j c)) (𝓑.s b) :=
        fun b c => by
          have hs : 𝓑.s b ∈ (x (j c)).1 := by simpa [Φ] using (hx (j c)).2 (e (Sum.inl b))
          simpa [matrix_of_coordinates, exi_110] using hz.mem (.inr (j c)) (𝓑.s b) hs
      have hm : (Matrix.of fun b c => z.val (matrix_of_coordinates P j b c)) = Matrix.of fun b c => value_1 (x (j c)) (𝓑.s b) := by
        ext b c
        simp [(h_loc_576 b c).2]
      intro h0
      apply nonarchimedean_det_le_prod
      rw [det_mem_and_map_1 z (matrix_of_coordinates P j) fun b c => (h_loc_576 b c).1, hm]
      exact h0
    · rw [dual_eval_eq_inv_det_mul]
      exact val_mul_ne_zero z (value_inv_ne_zero z hz.inv nonarchimedean_det_le_prod) (h_ne_zero_578 a o ho)
    · rw [dual_eval_eq_inv_det_mul]
      exact val_mul_ne_zero z (value_inv_ne_zero z hz.inv nonarchimedean_det_le_prod) (h_ne_zero_578 a₀ i (hout hi).1)
    · rw [h_le_7000 i hi]
      exact value_div_ne_zero z hz.inv (val_mul_ne_zero z (val_mul_ne_zero z nonarchimedean_det_le_prod (h_ne_zero_578 a₀ o ho)) (h_loc_2068 i hi))
        (val_mul_ne_zero z (h_ne_zero_578 a₁ o ho) (value_pow_ne_zero z (h_ne_zero_578 a₀ i (hout hi).1) 3))
    · intro heq
      have hr : ∀ l ∉ insert o (Set.range j), z.val (tangent_minor_cross_identity P j o a₀ a₁ l) ≠ 0 := fun l hl => by
        rw [supremum_eq_max_value P j h_loc_2247 (h_loc_13973 a₁ o ho) (h_loc_13973 a₀ l (hout hl).1) (h_loc_13973 a₀ o ho)]
        exact value_div_ne_zero z hz.inv (val_mul_ne_zero z (h_ne_zero_578 a₁ l (hout hl).1) (h_ne_zero_578 a₀ o ho))
          (val_mul_ne_zero z (h_ne_zero_578 a₁ o ho) (h_ne_zero_578 a₀ l (hout hl).1))
      have hd : z.val (tangent_minor_cross_identity P j o a₀ a₁ i - tangent_minor_cross_identity P j o a₀ a₁ i') ≠ 0 := by
        rw [h_loc_12721 i hi i' hi']
        exact value_div_ne_zero z hz.inv (val_mul_ne_zero z (h_ne_zero_578 a₀ o ho) (coordinate_function_1 i hi i' hi' hii))
          (val_mul_ne_zero z (val_mul_ne_zero z (h_ne_zero_578 a₁ o ho) (h_ne_zero_578 a₀ i (hout hi).1)) (h_ne_zero_578 a₀ i' (hout hi').1))
      rw [value_sub_2 z (mem_domain_of_value_ne_zero z (hr i hi)) (mem_domain_of_value_ne_zero z (hr i' hi')), heq, sub_self] at hd
      exact hd rfl

private lemma linear_independent_standard_monomials (h_subset_62 : ded_100) {𝓑 : Med_100 F K} {y : K} {H : ℝ}
    {q : 𝓑.sta_100 → poi_100 F K} (hq : Moc_102 𝓑 q) (hp : ∀ b, Int_103 𝓑 y H (q b)) :
    LinearIndependent F 𝓑.s := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have wed_100 : Matrix.mulVec (Matrix.of fun r b => value_1 (q r) (𝓑.s b)) c = 0 := by
    funext r
    obtain ⟨φ, hφ, hconst, -⟩ := (h_subset_62 F K).1 (q r)
    have ht : 𝓑.t ∈ (q r).1 := ((hp r).2.2 𝓑.t (Or.inl rfl)).1
    have hs : ∀ a, 𝓑.s a ∈ (q r).1 := fun a =>
      mul_mem (pow_mem ht _) ((hp r).2.2 _ (Or.inr (Or.inr (Or.inr ⟨a.1, rfl⟩)))).1
    have commute_adjoin_of_commute_pow : ∀ a, algebraMap F K (c a) ∈ (q r).1 := fun a => (q r).2.1 (c a)
    let v : (q r).1 := ∑ a, ⟨algebraMap F K (c a), commute_adjoin_of_commute_pow a⟩ * ⟨𝓑.s a, hs a⟩
    have hvc : (v : K) = ∑ a, c a • 𝓑.s a := by simp [v, Algebra.smul_def]
    have height_cons_one_le_sum : v = 0 := Subtype.ext (by rw [hvc, hc]; rfl)
    have h := congrArg φ height_cons_one_le_sum
    rw [map_zero, map_sum] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, hφ, hφ]
    simp only [hconst]
    ring
  intro b
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hq.2.2 wed_100) b

end ParameterFamilyControl

theorem absolute_value_model_bound : number_field_norm_condition_3 := by
  intro h_loc_12207 h_le_2249 h_subset_62 h_loc_9608 h_mem_389 G G' hL h_loc_8440 F K _ _ _ _ 𝓑 P₀ y g H₀ H q M _ _ P j o a₀ a₁ hS _ hq hn hM ho ha
  classical
  have hG : Num_100 G := hL.1
  obtain ⟨-, -, -, hmono, -, -⟩ := h_loc_12207 G hG
  have hle : G^[10] g ≤ G' g := (hmono 10 99 g g (by norm_num) le_rfl).trans (hL.2 g)
  have h_loc_107 : 0 ≤ H₀ := (binary_height_nonneg P₀).trans hS.height_le
  obtain ⟨n, Φ, 𝒰, hc, hR, hU, hA⟩ := period_matrix_height_estimate_1 h_loc_12207 h_loc_9608 h_mem_389 h_le_2249 hG h_loc_8440 𝓑 P₀ y g H₀ H q M P j o a₀ a₁
    hS (linear_independent_standard_monomials h_subset_62 hn hq) hM ho ha
  refine ⟨n, Φ, 𝒰, ∅, hc.trans hle, fun f => submodule_limit_model_mono_1 (hR f) hle ?_, fun u hu => by
    obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, he⟩ := (hU u hu).2
    exact ⟨(hU u hu).1, a, b, normalized_inverse_mono h_le_2249 hle ha, normalized_inverse_mono h_le_2249 hle hb, analytic_polynomial_condition_of_special_linear, he⟩, by simp, fun x z hx hz hu =>
      hA x z (fun i => (hx i).2) hz hu⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by linarith)

end Corollaries_1.Curves_1
