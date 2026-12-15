import P.MulHeightIntVectorLe_M03770
import P.ExistsComplexHomOfKerEq_M11762
import P.DifferentiableAtLine_M56379
import P.FiniteMonomialFamilyBound_M31320

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K is_dependent_over_set Height Module

variable {g k N c c' : ℕ} {L κ : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype κ] {δ ω : κ → L} {i : L →+* ℂ}
  {X : ComplexTorusAction g k ⊤} (D : X.GaloisThetaForms N i) {a a' : V (Fin g)} {p y : FiniteRelationWitnesses (Fin g) N → L}

private theorem period_function_prod {α : Type} {Ω : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (auxiliary_index_type (Fin g))} {q : ℕ}
    {F : α → V (Fin g) → ℂ} (h : ∀ s, period_function_condition_1 Ω Λ q (F s)) (t : Finset α) :
    period_function_condition_1 Ω Λ (t.card * q) fun a => ∏ s ∈ t, F s a := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨⟨fun _ => 1, differentiable_const _, fun a => by simp [ex]⟩, fun l _ => funext fun a => by simp [trdeg_of_independent_coordinate_polynomials, ex]⟩
  | insert s t hs ih =>
    simp only [Finset.prod_insert hs, Finset.card_insert_of_notMem hs, add_mul, one_mul, add_comm (_ * q)]
    exact (h s).mul ih

open Classical in
private noncomputable def exists_countable_compatible_extension {β : Type} (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} → β) (b : β) (s : L ≃ₐ[ℚ] L) : β :=
  if h : s = 1 then b else J ⟨s, h⟩

omit [IsGalois ℚ L] in
open Classical in
private theorem product_coordinate_ratio {β : Type} (F : (L ≃ₐ[ℚ] L) → β → ℂ) (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} → β) (b : β) :
    ∏ s, F s (exists_countable_compatible_extension J b s) = F 1 b * ∏ s, F s.1 (J s) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ 1, exists_countable_compatible_extension, dite_eq_left rfl]
  exact congrArg _ (Finset.prod_congr rfl fun s _ => by rw [exists_countable_compatible_extension, dite_eq_right s.2])

namespace ComplexTorusAction.GaloisThetaForms

theorem period_function_prod_1 (u : L ≃ₐ[ℚ] L) (J : (L ≃ₐ[ℚ] L) → FiniteRelationWitnesses (Fin g) N) :
    period_function_condition_1 X.Ω X.lattice (finrank ℚ L * N ^ 2) fun a => ∏ s, D.form (u * s) (J s) a := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  exact period_function_prod (fun s => D.odd_power_product_relation (u * s) (J s)) _

omit [Fintype κ] in
theorem trace_period_condition (δ : κ → L) (v) : period_function_condition_1 X.Ω X.lattice (finrank ℚ L * N ^ 2) (D.trace δ v) := by
  have := (theta_function_space X.Ω X.lattice (finrank ℚ L * N ^ 2)).sum_mem (t := Finset.univ) fun u _ =>
    (theta_function_space _ _ _).smul_mem (i (u (δ v.1))) (D.period_function_prod_1 u v.2)
  convert this using 1
  refine Iff.of_eq (congrArg _ (funext fun a => ?_))
  simp [trace]

omit [Fintype κ] in
theorem trace_etale_presentation (δ : κ → L) (hp : ∀ s : L ≃ₐ[ℚ] L, is_etale_polynomial_presentation i (s ∘ p) fun b => D.form s b a) :
    is_etale_polynomial_presentation (algebraMap ℚ ℂ) (galois_product_coefficient δ p) (D.trace δ · a) := by
  choose e e₀ he using hp
  refine ⟨∏ s, e s, Finset.prod_ne_zero_iff.2 fun s _ => e₀ s, funext fun v => ?_⟩
  have h : algebraMap ℚ ℂ (galois_product_coefficient δ p v) = i (algebraMap ℚ L (galois_product_coefficient δ p v)) := by simp
  rw [Pi.smul_apply, Function.comp_apply, h, galois_product_coefficient, trace_eq_sum_automorphisms, map_sum, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [fun s b => congrFun (he s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Finset.prod_mul_distrib,
    map_mul, map_prod, AlgEquiv.mul_apply]
  rw [← Equiv.prod_comp (Equiv.mulLeft u) e]
  exact mul_left_comm _ _ _

private noncomputable def galois_coordinate_matrix (a : V (Fin g)) (u : L ≃ₐ[ℚ] L) :
    Matrix ((L ≃ₐ[ℚ] L) → FiniteRelationWitnesses (Fin g) N) (Option (Fin g)) ℂ :=
  augmented_derivative_matrix_2 (fun J x => ∏ s, D.form (u * s) (J s) x) a

omit [Fintype κ] in
private theorem extension_matrix_eq_sum_conjugates (δ : κ → L) (a : V (Fin g)) : augmented_derivative_matrix_2 (D.trace δ) a =
    Matrix.of fun v j => ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * D.galois_coordinate_matrix a u v.2 j := by
  ext v j
  exact augmented_derivative_weighted_sum (φ := fun u (v : κ × ((L ≃ₐ[ℚ] L) → FiniteRelationWitnesses (Fin g) N)) x => ∏ s, D.form (u * s) (v.2 s) x)
    (fun u v => (D.period_function_prod_1 u v.2).1) (fun u v => i (u (δ v.1))) a v j

omit [IsGalois ℚ L] in
open Classical in
private theorem tangent_extension_factorization (N₀ : N ≠ 0) (a : V (Fin g)) : ∃ e : ℂ, e ≠ 0 ∧ ∀ J I,
    factorial_smul_alternating_expansion (D.galois_coordinate_matrix a 1) (fun t => exists_countable_compatible_extension J (I t)) =
      (∏ s, D.form s.1 (J s) a) ^ (g + 1) * (e * tangent_1 N X.Ω ((N : ℝ) • a) I) := by
  obtain ⟨e, e₀, he⟩ := tangent_scaled_argument X.exi_130 N₀ a
  refine ⟨e, e₀, fun J I => ?_⟩
  have h := congrFun (alternating_derivative_scaling (fun b => (D.odd_power_product_relation 1 b).1)
    (period_function_prod (fun s => D.odd_power_product_relation s.1 (J s)) Finset.univ).1 a) I
  rw [show D.form 1 = fun b x => exi_109 N X.Ω ((N : ℝ) • x) b from funext₂ D.gram_form_ones_eq_zero, he] at h
  refine Eq.trans (congrArg Matrix.det ?_) h
  ext t j
  simp only [galois_coordinate_matrix, augmented_derivative_matrix_2, Matrix.submatrix_apply, Matrix.of_apply, one_mul, ← D.gram_form_ones_eq_zero,
    fun x => product_coordinate_ratio fun s b => D.form s b x]

theorem exists_nonzero_augmented_determinant (h : BoundedTraceDualSystem c δ ω) (N₀ : N ≠ 0) (hN : Even N) (ne : ∀ s, ∃ b, D.form s b a ≠ 0) :
    factorial_smul_alternating_expansion (augmented_derivative_matrix_2 (D.trace δ) a) ≠ 0 := by
  classical
  choose J blo_104 using ne
  obtain ⟨e, e₀, he⟩ := D.tangent_extension_factorization N₀ a
  obtain ⟨I, hI⟩ := Function.ne_iff.1 (matrix_condition_of_even N₀ hN X.Ω X.exi_130 ((N : ℝ) • a))
  rw [extension_matrix_eq_sum_conjugates]
  refine h.trace_alternating_expansion_ne_zero_1 i (Function.ne_iff.2 ⟨fun t => exists_countable_compatible_extension (fun s => J s.1) (I t), ?_⟩)
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun s _ => blo_104 s)) (mul_ne_zero e₀ hI)

omit [IsGalois ℚ L] in
private theorem trace_dual_reconstruct_product (h : BoundedTraceDualSystem c δ ω) (J a) :
    ∑ j, i (ω j) * D.trace δ (j, J) a = ∏ s, D.form s (J s) a := by
  classical
  have key (u : L ≃ₐ[ℚ] L) : ∑ j, i (ω j) * i (u (δ j)) = if u = 1 then 1 else 0 := by
    refine (h.sum_eq i (i.comp u)).trans (if_congr ⟨fun e => AlgEquiv.ext fun x => ?_, fun e => ?_⟩ rfl rfl)
    · exact i.injective (DFunLike.congr_fun e x).symm
    · rw [e]
      rfl
  simp only [trace, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, key]

omit [IsGalois ℚ L] in
theorem exi_124 (h : BoundedTraceDualSystem c δ ω) (ne : ∀ s, ∃ b, D.form s b a ≠ 0) {z : ℂ}
    (e : (D.trace δ · a) = z • (D.trace δ · a')) :
    ∃ z' : ℂ, exi_109 N X.Ω ((N : ℝ) • a) = z' • exi_109 N X.Ω ((N : ℝ) • a') := by
  classical
  choose J blo_104 using ne
  have E₀ : ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => blo_104 s
  refine ⟨z * (∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a') / ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a,
    funext fun b => ?_⟩
  have h₁ := D.trace_dual_reconstruct_product h (exists_countable_compatible_extension (fun s => J s.1) b) a
  simp only [fun v => congrFun e v, Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, ← Finset.mul_sum,
    D.trace_dual_reconstruct_product h, product_coordinate_ratio fun s b => D.form s b a, product_coordinate_ratio fun s b => D.form s b a', D.gram_form_ones_eq_zero] at h₁
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff E₀, ← h₁]
  ring

theorem etale_alternating_expansion (h : BoundedTraceDualSystem c δ ω) (N₀ : N ≠ 0) (hN : Even N) (local_exponent_sum_sub_correction : tangent_log_height_inequality g N c')
    (hy : is_etale_polynomial_presentation i y (theta_coefficient N X.Ω)) (hp : ∀ s : L ≃ₐ[ℚ] L, is_etale_polynomial_presentation i (s ∘ p) fun b => D.form s b a) {π}
    (hπ : is_etale_polynomial_presentation (algebraMap ℚ ℂ) π (factorial_smul_alternating_expansion (augmented_derivative_matrix_2 (D.trace δ) a))) :
    logHeight y / finrank ℚ L - (c' + (g + 1) * ((Fintype.card κ + finrank ℚ L) * c) : ℕ) +
      (g + 1) * logHeight (galois_product_coefficient δ p) ≤ logHeight π := by
  classical
  rw [extension_matrix_eq_sum_conjugates] at hπ
  obtain ⟨Y, ⟨u, u₀, hu⟩, hY⟩ := h.trace_alternating_expansion_formula i (D.galois_coordinate_matrix a) hπ
  obtain ⟨e, e₀, he⟩ := D.tangent_extension_factorization N₀ a
  have hx : is_etale_polynomial_presentation i p (exi_109 N X.Ω ((N : ℝ) • a)) := by simpa only [D.gram_form_ones_eq_zero] using! hp 1
  choose f f₀ hf using hp
  have t₀ := matrix_condition_of_even N₀ hN X.Ω X.exi_130 ((N : ℝ) • a)
  have p₀ : p ≠ 0 := by
    rintro rfl
    obtain ⟨r, -, hr⟩ := hx
    refine t₀ (funext fun I => Matrix.det_eq_zero_of_column_eq_zero none fun t => ?_)
    simpa [exi_109] using congrFun hr (I t)
  obtain ⟨b, hb⟩ := Function.ne_iff.1 p₀
  let E (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} → FiniteRelationWitnesses (Fin g) N) : L :=
    ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, s.1 (p (J s))
  have E₀ : E (fun _ => b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by simpa using hb
  have F₀ : ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => f₀ s
  have h₁ (J I) : u * i (Y fun t => exists_countable_compatible_extension J (I t)) =
      ((∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1) * i (E J)) ^ (g + 1) * (e * tangent_1 N X.Ω ((N : ℝ) • a) I) := by
    refine (congrFun hu _).symm.trans ((he J I).trans ?_)
    simp only [fun s b => congrFun (hf s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Finset.prod_mul_distrib,
      E, map_prod]
  let w (I : Option (Fin g) → FiniteRelationWitnesses (Fin g) N) : L := (Y fun t => exists_countable_compatible_extension (fun _ => b) (I t)) / E (fun _ => b) ^ (g + 1)
  have h₂ (I) : tangent_1 N X.Ω ((N : ℝ) • a) I =
      u / ((∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1) ^ (g + 1) * e) * i (w I) := by
    have := (map_ne_zero i).2 E₀
    rw [map_div₀, map_pow, div_mul_div_comm, h₁, mul_pow]
    field_simp
  have w₀ : w ≠ 0 := fun z => t₀ (funext fun I => by simp [h₂, z])
  have h₃ (J I) : (Y fun t => exists_countable_compatible_extension J (I t)) = (E ^ (g + 1)) J * w I := by
    refine i.injective (mul_left_cancel₀ u₀ ?_)
    rw [h₁, h₂, map_mul, Pi.pow_apply, map_pow, mul_pow]
    field_simp
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have h₄ : logHeight E + logHeight p = finrank ℚ L * logHeight p := by
    have k (s : L ≃ₐ[ℚ] L) : logHeight (fun b => s (p b)) = logHeight p :=
      (div_left_inj' d₀.ne').1 (ind_102.HeightAxioms.normalized_log_height_map_1 (s : L →+* L) p)
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      Fintype.sum_eq_add_sum_subtype_ne _ 1, add_comm,
      logHeight_fun_prod_eq (x := fun (s : {s : L ≃ₐ[ℚ] L // s ≠ 1}) b => s.1 (p b))
        fun s => Function.ne_iff.2 ⟨b, by simpa using hb⟩]
    simp only [k]
  have h₅ := logHeight_comp_le (fun (q : (_ → FiniteRelationWitnesses (Fin g) N) × (_ → FiniteRelationWitnesses (Fin g) N)) t => exists_countable_compatible_extension q.1 (q.2 t)) Y
  simp only [Function.comp_def, h₃] at h₅
  rw [logHeight_fun_mul_eq (Function.ne_iff.2 ⟨fun _ => b, pow_ne_zero _ E₀⟩) w₀, logHeight_pow] at h₅
  have h₆ := local_exponent_sum_sub_correction L i X.Ω _ y p w X.exi_130 hy hx ⟨_, div_ne_zero u₀ (mul_ne_zero (pow_ne_zero _ F₀) e₀), funext h₂⟩
  have h₇ := mul_le_mul_of_nonneg_left (h.log_height_galois_product_le p) (show (0 : ℝ) ≤ finrank ℚ L * (g + 1) by positivity)
  rw [sub_add_eq_add_sub, sub_le_iff_le_add, ← le_sub_iff_add_le, div_le_iff₀ d₀]
  rw [Fintype.card_option, Fintype.card_fin] at hY
  push_cast at h₅ h₇ hY ⊢
  linear_combination h₅ + h₆ + h₇ + hY - (g + 1) * h₄

end ComplexTorusAction.GaloisThetaForms

end NumberFieldEmbeddings_1
