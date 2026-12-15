import P.MemAndValuationLtOneOfSpecialization_M09867
import P.ExistsChartForParameterFiber_M57298

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_arithmetic_condition_71

open ComplexArithmetic.K is_dependent_over_set Eff_100 CategoryTheory

variable {K : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} {m g k : ℕ} {c : AffineRatioCover A.X (Fin m)}
  {u : (Fin g → ℂ) →+ WittCoordinateLift A (e.comp (algebraMap K Alg_100))}

private abbrev exists_geometric_bound_of_generators (c : AffineRatioCover A.X (Fin m)) : SmoothCoordinateFrame A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private theorem ex_add_2 (s t : ℂ) : ex (s + t) = ex s * ex t := by rw [ex, ex, ex, mul_add, Complex.exp_add]

private theorem ex_mul_ex_neg (t : ℂ) : ex t * ex (-t) = 1 := by
  rw [← ex_add_2, add_neg_cancel, ex, mul_zero, Complex.exp_zero]

private theorem ex_zero : ex 0 = 1 := by rw [ex, mul_zero, Complex.exp_zero]

private theorem ex_four_mul (t : ℂ) : ex (4 * t) = ex t ^ 4 := by
  rw [show (4 : ℂ) * t = t + t + t + t by ring]
  simp only [ex_add_2]
  ring

private theorem sym_skew (a b : V (Fin g)) : sym a b = -sym b a := by simp [sym, dotProduct_comm]

private theorem sym_neg_neg (a b : V (Fin g)) : sym (-a) (-b) = sym a b := by simp [sym]

theorem gram_form_ne_zero_of_algebraic_independent (Z : PeriodCoverData c u k) (a : V (Fin g)) : (fun i => Z.form i a) ≠ 0 := by
  obtain ⟨j, -, hj, -⟩ := Z.exists_derivation_test_family a
  intro h
  exact hj.ne_zero (congrFun h j)

theorem cover_eq_of_proportional_forms (Z : PeriodCoverData c u k) {a b : V (Fin g)} {κ : ℂ} (h : ∀ i, Z.form i a = κ * Z.form i b) :
    Z.cover a = Z.cover b := by
  have infinite_place_bounds_1 : κ ≠ 0 := by
    rintro rfl
    exact gram_form_ne_zero_of_algebraic_independent Z a (funext fun i => by simpa using h i)
  have hb : (exists_geometric_bound_of_generators c).EtaleSolution (Z.cover b).derivation_compatibility_of_realizations fun i => Z.form i a :=
    (SmoothCoordinateFrame.EtaleSolution.smul (exists_geometric_bound_of_generators c) (Z.exists_derivation_test_family b)).2 ⟨Units.mk0 κ infinite_place_bounds_1, funext fun i => by
      simp [h i, Units.smul_def]⟩
  exact WittCoordinateLift.ext (congrArg (·.left) (SmoothCoordinateFrame.EtaleSolution.ext (exists_geometric_bound_of_generators c) (P := (Z.cover a).hom) (Q := (Z.cover b).hom)
    (Z.exists_derivation_test_family a) hb))

theorem translated_frame_forms_proportional (Z : PeriodCoverData c u k) {σ : RingAut ℂ} {a a' : V (Fin g)}
    (h : Z.TranslatedFrame σ a a') : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i, σ (Z.form i a) = κ * Z.form i a' := by
  have k₁ := SmoothCoordinateFrame.EtaleSolution.map (exists_geometric_bound_of_generators c) (σ : ℂ →+* ℂ) (Z.exists_derivation_test_family a)
  have k₂ : (exists_geometric_bound_of_generators c).EtaleSolution (Z.cover a').derivation_compatibility_of_realizations fun i => (σ : ℂ →+* ℂ) (Z.form i a) := by
    unfold PeriodCoverData.TranslatedFrame at h
    rw [h]
    exact k₁
  obtain ⟨κ, hκ⟩ := (SmoothCoordinateFrame.EtaleSolution.smul (exists_geometric_bound_of_generators c) (Z.exists_derivation_test_family a')).1 k₂
  exact ⟨κ, κ.ne_zero, fun i => by simpa [Units.smul_def] using congrFun hκ i⟩

private theorem form_add_period (Z : PeriodCoverData c u k) {l : V (Fin g)} {χ : ℂ} (hχ : ∀ i, trdeg_of_independent_coordinate_polynomials 1 l (Z.form i) = χ • Z.form i)
    (i : Fin m) (x : V (Fin g)) : Z.form i (x + l) = χ * ex (sym x l) * Z.form i x := by
  have e₁ := congrFun (hχ i) x
  simp only [trdeg_of_independent_coordinate_polynomials, Complex.ofReal_one, one_mul, Pi.smul_apply, smul_eq_mul] at e₁
  rw [sym_skew l x, Complex.ofReal_neg] at e₁
  have e₂ := ex_mul_ex_neg (sym x l : ℂ)
  linear_combination ex (sym x l : ℂ) * e₁ - Z.form i (x + l) * e₂

theorem embedding_add_period (Z : PeriodCoverData c u k) {l : V (Fin g)} (hl : Z.cover l = 0) (i : Fin 4 → Fin m) (a : V (Fin g)) :
    Z.embedding_comparison_of_local_bounds i (a + l) = ex (4 * sym a l) * Z.embedding_comparison_of_local_bounds i a := by
  obtain ⟨χ, hχ⟩ := Z.periodic l hl
  obtain ⟨χ', hχ'⟩ := Z.periodic (-l) (by rw [map_neg, hl, neg_zero])
  have one : χ * χ' = 1 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (gram_form_ne_zero_of_algebraic_independent Z 0)
    have e₁ := form_add_period Z hχ' j l
    have e₂ := form_add_period Z hχ j 0
    rw [add_neg_cancel] at e₁
    rw [zero_add] at e₂
    have s₁ : sym l (-l) = 0 := by
      unfold sym
      rw [Prod.snd_neg, Prod.fst_neg, dotProduct_neg, dotProduct_neg, dotProduct_comm l.2 l.1]
      ring
    have s₂ : sym (0 : V (Fin g)) l = 0 := by simp [sym]
    rw [s₁, Complex.ofReal_zero, ex_zero] at e₁
    rw [s₂, Complex.ofReal_zero, ex_zero] at e₂
    have : (χ * χ' - 1) * Z.form j 0 = 0 := by linear_combination -e₁ - χ' * e₂
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hj)
  have fa (x : Fin m) : Z.form x (a + l) = χ * ex (sym a l) * Z.form x a := form_add_period Z hχ x a
  have fb (x : Fin m) : Z.form x (-(a + l)) = χ' * ex (sym a l) * Z.form x (-a) := by
    rw [neg_add, form_add_period Z hχ' x (-a), sym_neg_neg]
  simp only [PeriodCoverData.embedding_comparison_of_local_bounds, fa, fb, ex_four_mul]
  linear_combination (χ * χ' + 1) * ex (sym a l) ^ 4 * (Z.form (i 0) a * Z.form (i 1) (-a) *
    (Z.form (i 2) a * Z.form (i 3) (-a))) * one

theorem exists_embedding_coordinate_ne_zero (Z : PeriodCoverData c u k) (a : V (Fin g)) : ∃ i, Z.embedding_comparison_of_local_bounds i a ≠ 0 := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 (gram_form_ne_zero_of_algebraic_independent Z a)
  obtain ⟨i₁, h₁⟩ := Function.ne_iff.1 (gram_form_ne_zero_of_algebraic_independent Z (-a))
  refine ⟨![i₀, i₁, i₀, i₁], ?_⟩
  simp only [PeriodCoverData.embedding_comparison_of_local_bounds, Matrix.cons_val] at *
  simp_all

theorem cover_eq_of_embedding_proportional (Z : PeriodCoverData c u k) {a b : V (Fin g)} {μ : ℂ}
    (h : ∀ i, Z.embedding_comparison_of_local_bounds i a = μ * Z.embedding_comparison_of_local_bounds i b) : Z.cover a = Z.cover b := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 (gram_form_ne_zero_of_algebraic_independent Z b)
  obtain ⟨i₁, h₁⟩ := Function.ne_iff.1 (gram_form_ne_zero_of_algebraic_independent Z (-b))
  have hx (x : Fin m) : Z.form x a * (Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a)) =
      μ * (Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b)) * Z.form x b := by
    have := h ![x, i₁, i₀, i₁]
    simp only [PeriodCoverData.embedding_comparison_of_local_bounds, Matrix.cons_val] at this
    linear_combination this
  have β₀ : Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b) ≠ 0 := by simp_all
  have μ₀ : μ ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := exists_embedding_coordinate_ne_zero Z a
    exact hi (by simpa using h i)
  have α₀ : Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a) ≠ 0 := by
    refine right_ne_zero_of_mul (a := Z.form i₀ a) fun q => ?_
    rw [hx i₀] at q
    simp_all
  refine cover_eq_of_proportional_forms Z (κ := μ * (Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b)) /
    (Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a))) fun x => ?_
  rw [div_mul_eq_mul_div, eq_div_iff α₀]
  exact hx x

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_arithmetic_condition_71
