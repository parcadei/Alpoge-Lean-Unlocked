import P.ChartedDeformationData_M21939

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial Module V.SchemeSetting_1

namespace polynomial_zero_condition_1

variable {K : Type} [Field K] [CharZero K] {n m : ℕ}

def gram_form_eq_quadratic_of_sum {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) : PluriForm_1 ℚ K n m :=
  ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD_1 ℚ n (z a e) : PluriForm_1 ℚ K n m)

theorem wedge_determinant_product (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : PluriForm_1 ℚ K n m →ₗ[K] K)
    (exi_115 : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD_1 ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det)
    {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) :
    ev (gram_form_eq_quadratic_of_sum c z) = ∑ a, c a * ∏ e, complement_jacobian δ (z a e) := by
  simp [gram_form_eq_quadratic_of_sum, map_sum, map_smul, exi_115, complement_jacobian]

theorem analytic_bidisc_bound (δ : Basis (Fin n) K (Derivation ℚ K K)) (O : ValuationSubring K) {y : K}
    (h : y ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, complement_jacobian δ fun a => z e a}) :
    ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ O) ∧
      (∀ a e i, z a e i ∈ O) ∧ y = ∑ a, c a * ∏ e, complement_jacobian δ (z a e) := by
  obtain ⟨t, c, g, hg⟩ := Submodule.mem_span_set'.1 h
  choose adjoint_conjugate_bracket_coordinates h_loc_20426 using fun a => (g a).2
  refine ⟨t, fun a => c a, fun a e i => adjoint_conjugate_bracket_coordinates a e i, fun a => (c a).2, fun a e i => (adjoint_conjugate_bracket_coordinates a e i).2, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h_loc_20426 a, Algebra.smul_def]
  rfl

open Classical in
def exists_embedding_tensor_retraction {N : ℕ} (η : Fin N → K) : Fin (N + 1) → K := Fin.cons 1 fun i => if η i = 0 then 1 else η i

omit [CharZero K] in
theorem tensor_retraction_ne_zero {N : ℕ} (η : Fin N → K) (b : Fin (N + 1)) : exists_embedding_tensor_retraction η b ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) b
  · simp [exists_embedding_tensor_retraction]
  · by_cases h : η i = 0 <;> simp [exists_embedding_tensor_retraction, h]

theorem coordinate_mem_adjoin_retraction {N : ℕ} (η : Fin N → K) (i : Fin N) :
    η i ∈ IntermediateField.adjoin ℚ (Set.range (exists_embedding_tensor_retraction η)) := by
  by_cases h : η i = 0
  · rw [h]
    exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [exists_embedding_tensor_retraction, h]⟩

def projective_image_of_principal_kernel {N : ℕ} (η : Fin N → K) (hη : IntermediateField.adjoin ℚ (Set.range η) = ⊤) :
    ProjectiveImageCriterion ℚ K where
  M := N
  x := exists_embedding_tensor_retraction η
  x_zero := by simp [exists_embedding_tensor_retraction]
  x_ne := tensor_retraction_ne_zero η
  integral_comparison_eq := by
    rw [eq_top_iff, ← hη, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact coordinate_mem_adjoin_retraction η i

theorem exists_common_homogeneous_denominator (exi_115 : bombieri_lang_conjecture_15) (δ : Basis (Fin n) K (Derivation ℚ K K))
    (f : Fin (n + 1) → K) (hreg : ∀ i (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) →
      f i ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, complement_jacobian δ fun a => z e a}) :
    ∃ (ev : PluriForm_1 ℚ K n m →ₗ[K] K) (ω : Fin (n + 1) → PluriForm_1 ℚ K n m),
      (∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD_1 ℚ n (z e)) =
        ∏ e, (Matrix.of fun i j => δ j (z e i)).det) ∧ (∀ i, ev (ω i) = f i) ∧
      ∀ i (O : ValuationSubring K), (∀ a : ℚ, algebraMap ℚ K a ∈ O) →
        IsRegularOn_1 ℚ n m (O : Set K) (ω i) := by
  choose t c z hc hz hf using fun i => analytic_bidisc_bound δ ⊤ (hreg i ⊤ fun _ => trivial)
  obtain ⟨ev, hinj, h_arg_9941⟩ := exi_115 ℚ K n m δ
  have hω : ∀ i, ev (gram_form_eq_quadratic_of_sum (c i) (z i)) = f i := fun i => (wedge_determinant_product δ ev h_arg_9941 _ _).trans (hf i).symm
  refine ⟨ev, fun i => gram_form_eq_quadratic_of_sum (c i) (z i), h_arg_9941, hω, fun i O hO => ?_⟩
  obtain ⟨t', c', z', hc', hz', hf'⟩ :=
    analytic_bidisc_bound δ O (hreg i O fun q => by simpa using hO q)
  exact ⟨t', c', z', hc', hz', hinj ((hω i).trans (hf'.trans (wedge_determinant_product δ ev h_arg_9941 c' z').symm))⟩

omit [CharZero K] in
theorem exists_surjective_product_index {N M : ℕ} (y : Fin (M + 1) → K) (hy : ∀ b, y b ≠ 0)
    (η : Fin N → K) : ∃ (M' : ℕ) (x : Fin (M' + 1) → K) (e : Fin (M + 1) × Fin (N + 1) → Fin (M' + 1)),
      Function.Surjective e ∧ e (0, 0) = 0 ∧ (∀ b, x b ≠ 0) ∧
        ∀ a d, x (e (a, d)) = y a * exists_embedding_tensor_retraction η d := by
  have hcard : (M + 1) * (N + 1) = M * (N + 1) + N + 1 := by ring
  let e : Fin (M + 1) × Fin (N + 1) ≃ Fin (M * (N + 1) + N + 1) :=
    finProdFinEquiv.trans (finCongr hcard)
  refine ⟨M * (N + 1) + N, fun j => y (e.symm j).1 * exists_embedding_tensor_retraction η (e.symm j).2, e, e.surjective,
    Fin.ext ?_, fun b => mul_ne_zero (hy _) (tensor_retraction_ne_zero η _), fun a d => ?_⟩
  · simp [e]
  · simp

theorem pluriform_eval_on_generators (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : PluriForm_1 ℚ K n m →ₗ[K] K)
    (h_arg_9941 : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD_1 ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det) {S : Set K} {ω : PluriForm_1 ℚ K n m}
    (h : IsRegularOn_1 ℚ n m S ω) : ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K),
      (∀ a, c a ∈ S) ∧ (∀ a e i, z a e i ∈ S) ∧ ev ω = ∑ a, c a * ∏ e, complement_jacobian δ (z a e) := by
  obtain ⟨t, c, z, hc, hz, hω⟩ := h
  exact ⟨t, c, z, hc, hz, (congrArg ev hω).trans (wedge_determinant_product δ ev h_arg_9941 c z)⟩

def contract_prime {A B : Subalgebra ℚ K} (hle : A ≤ B) (q : PrimeSpectrum B) : PrimeSpectrum A :=
  ⟨q.asIdeal.comap (Subalgebra.inclusion hle), inferInstance⟩

theorem charted_deformation_of_local_ring (Y : ProjectiveImageCriterion ℚ K) (b₁ : Fin (Y.M + 1)) {B : Subalgebra ℚ K}
    (hle : Y.exists_chart_for_parameter_fiber b₁ ≤ B) (q : PrimeSpectrum B) {y : K}
    (hy : y ∈ Y.localRing_1 b₁ (contract_prime hle q)) : ChartedDeformationData B q y := by
  obtain ⟨s, hs, hsy⟩ := hy
  exact ⟨Subalgebra.inclusion hle s, hs, hle hsy⟩

theorem projective_pluriform_eval (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : PluriForm_1 ℚ K n m →ₗ[K] K)
    (h_arg_9941 : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD_1 ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det) (Y : ProjectiveImageCriterion ℚ K) (ω : PluriForm_1 ℚ K n m)
    (hY : ∀ b (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)), IsRegularOn_1 ℚ n m (Y.localRing_1 b q) ω)
    {M : ℕ} (x : Fin (M + 1) → K) (b : Fin (M + 1)) (b₁ : Fin (Y.M + 1))
    (hle : Y.exists_chart_for_parameter_fiber b₁ ≤ Algebra.adjoin ℚ (Set.range fun j => x j / x b)) :
    ev ω ∈ Submodule.span (Algebra.adjoin ℚ (Set.range fun j => x j / x b))
      (Set.range fun I : Fin m → Fin n → Fin (M + 1) => ∏ e, complement_jacobian δ fun a => x (I e a) / x b) := by
  refine mem_submodule_of_local_mem _ _ fun q' => ?_
  obtain ⟨t', c', z', hc', hz', h_loc_10146⟩ := pluriform_eval_on_generators δ ev h_arg_9941 (hY b₁ (contract_prime hle q'))
  rw [h_loc_10146]
  exact local_jacobian_product_sum δ (fun j => x j / x b) q' c' z'
    (fun a => charted_deformation_of_local_ring Y b₁ hle q' (hc' a))
    fun a e' j => charted_deformation_of_local_ring Y b₁ hle q' (hz' a e' j)

end polynomial_zero_condition_1

open polynomial_zero_condition_1 in
theorem polynomial_zero_condition_holds : polynomial_zero_condition_1 := by
  intro exi_115 orbit_height K _ _ n N δ η hn hη hgen
  obtain ⟨m, f, hind, hreg⟩ := hgen n δ hn
  obtain ⟨ev, ω, h_arg_9941, hω, com_102⟩ := exists_common_homogeneous_denominator exi_115 δ f hreg
  obtain ⟨Y, hY⟩ := orbit_height ℚ K n m (n + 1) ω ⟨projective_image_of_principal_kernel η hη⟩ com_102
  obtain ⟨M, x, e, he, he0, h_loc_7303, hx⟩ := exists_surjective_product_index Y.x Y.x_ne η
  refine ⟨M, m, x, f, ?_, h_loc_7303, fun i => ?_, hind, fun i b => ?_⟩
  · rw [← he0, hx, Y.x_zero]
    simp [exists_embedding_tensor_retraction]
  · by_cases h : η i = 0
    · exact Or.inl h
    · refine Or.inr ⟨e (0, i.succ), ?_⟩
      rw [hx, Y.x_zero]
      simp [exists_embedding_tensor_retraction, h]
  · obtain ⟨⟨b₁, d₁⟩, rfl⟩ := he b
    rw [← hω i]
    refine projective_pluriform_eval δ ev h_arg_9941 Y (ω i) (hY i) x _ b₁ (Algebra.adjoin_le ?_)
    rintro _ ⟨a, rfl⟩
    refine Algebra.subset_adjoin ⟨e (a, d₁), ?_⟩
    show x (e (a, d₁)) / x (e (b₁, d₁)) = Y.x a / Y.x b₁
    rw [hx, hx]
    exact mul_div_mul_right _ _ (tensor_retraction_ne_zero η d₁)

end w_arith.SearchHeights_1
