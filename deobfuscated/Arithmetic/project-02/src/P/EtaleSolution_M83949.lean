import P.HeightTransfer_M94682

noncomputable section

namespace w_arith.EffectiveForm_1.NumberFieldAbsoluteValue_3

open Module DynamicalSetting_1 ValuedFieldExtensions_5 SearchHeights_1
open scoped Classical

def exists_finite_bihomogeneous_relations {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (i j u : ℕ) : k :=
  if u % 2 = 0 then mat_100 r x u / x (2 * i) else bound_of_adjoint_spectral_condition 1 (mat_100 r x) (u / 2) / bound_of_adjoint_spectral_condition 1 x j

def EtaleSolution {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (m n N : ℕ) (f : k) : Prop :=
  ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, x (2 * i) * bound_of_adjoint_spectral_condition 1 x j = 0 ∨
    ValuationOperatorBounds N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * bound_of_adjoint_spectral_condition 1 x j ^ n)) (exists_finite_bihomogeneous_relations r x i j)

theorem polynomial_system_bounds {k : Type} [Field k] {r : ℕ} {x : ℕ → k} {m n N : ℕ} :
    AlgebraicCoordinateData r x m n N ↔ ∃ f ≠ (0 : k), EtaleSolution r x m n N f := Iff.rfl

section
variable {k k' : Type} [Field k] [Field k'] (σ : k →+* k') {r : ℕ} {x : ℕ → k} {x' : ℕ → k'}

theorem det_map_compatibility (h : ∀ u < 2 * r, x' u = σ (x u)) (u : ℕ) : mat_100 r x' u = σ (mat_100 r x u) := by
  unfold mat_100
  split_ifs with hu
  · exact h u hu
  · simp

theorem map_inverse_spectral_bound (h : ∀ u < 2 * r, x' u = σ (x u)) {j : ℕ} (hj : j ≤ 2 * r) : bound_of_adjoint_spectral_condition 1 x' j = σ (bound_of_adjoint_spectral_condition 1 x j) := by
  cases j with
  | zero => exact (map_one σ).symm
  | succ j => exact h j hj

theorem bihomogeneous_relations_map (h : ∀ u < 2 * r, x' u = σ (x u)) {i j : ℕ} (hi : i < r) (hj : j ≤ 2 * r) :
    exists_finite_bihomogeneous_relations r x' i j = σ ∘ exists_finite_bihomogeneous_relations r x i j := by
  funext u
  simp only [exists_finite_bihomogeneous_relations, Function.comp]
  split_ifs
  · rw [map_div₀, det_map_compatibility σ h, h _ (by omega)]
  · rw [map_div₀, map_inverse_spectral_bound σ h hj]
    congr 1
    cases u / 2 with
    | zero => exact (map_one σ).symm
    | succ j => exact det_map_compatibility σ h j

theorem etale_solution_map_iff (hC : ValuationBoundMonotonicity) (h : ∀ u < 2 * r, x' u = σ (x u)) {m n N : ℕ} {f : k} :
    EtaleSolution r x' m n N (σ f) ↔ EtaleSolution r x m n N f := by
  refine forall₂_congr fun i hi => forall₂_congr fun j hj => forall₂_congr fun l hl => ?_
  rw [bihomogeneous_relations_map σ h hi hj, map_inverse_spectral_bound σ h hj, h (2 * i) (by omega), h (2 * l + 1) (by omega), ← hC.map σ, ← map_mul,
    map_eq_zero]
  simp only [map_div₀, map_mul, map_pow]

end

theorem truncated_coefficient_eq {k : Type} [Field k] {r : ℕ} (x : ℕ → k) {j : ℕ} (hj : j ≤ 2 * r) :
    bound_of_adjoint_spectral_condition 1 (mat_100 r x) j = bound_of_adjoint_spectral_condition 1 x j := by
  cases j with
  | zero => rfl
  | succ j => exact ite_eq_left hj

theorem truncated_coefficient_eq_zero {k : Type} [Field k] {r : ℕ} (x : ℕ → k) {j : ℕ} (hj : 2 * r < j) :
    bound_of_adjoint_spectral_condition 1 (mat_100 r x) j = 0 := by
  cases j with
  | zero => omega
  | succ j => exact ite_eq_right (by omega)

theorem exists_common_field_of_definition (hP : valued_extension_condition.AbsoluteValueExtensionLaws) (ι : Type) [Finite ι] (a : ι → base_field) : ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra E base_field) (_ : Ext E), ∀ i, GeneratedFunctionAlgebra E (a i) := by
  have := Fintype.ofFinite ι
  obtain ⟨E, _, _, _, -, h⟩ := (hP.plain ℚ).2.1 (Finset.univ.image a)
  obtain ⟨T, -⟩ := hP.ext E
  exact ⟨E, _, inferInstance, _, T, fun i => h _ (Finset.mem_image_of_mem a (Finset.mem_univ i))⟩

theorem bound_of_disjoint_prime_supports (exists_injective_matrix_extension : Data_1.translated_threshold_height_condition) {E : Type} [Field E] [NumberField E] [Algebra E base_field] (T : Ext E)
    {A B C : AbsoluteValue base_field ℝ → ℝ} {a b c p q n e : ℝ} {g : base_field} (hg : GeneratedFunctionAlgebra E g)
    (hA : T.lie_word_functional_of_graph_condition A = finrank ℚ E * a ∧ Data_1.absolute_value_profile_condition T A) (hB : T.lie_word_functional_of_graph_condition B = finrank ℚ E * b ∧ Data_1.absolute_value_profile_condition T B)
    (hC : T.lie_word_functional_of_graph_condition C = finrank ℚ E * c ∧ Data_1.absolute_value_profile_condition T C)
    (h : ∀ v : AbsoluteValue base_field ℝ, Real.log (v g) + p * A v ≤ q * B v + n * C v + e ∧
      (IsNonarchimedean v → Real.log (v g) + p * A v ≤ q * B v + n * C v)) : p * a ≤ q * b + n * c + e := by
  obtain ⟨nonarchimedean_sum_le_one_mul, s1, s2, -, determinant_product_equations_of_pos⟩ := exists_injective_matrix_extension E T
  obtain ⟨g1, g2⟩ := determinant_product_equations_of_pos g hg
  obtain ⟨a1, a2⟩ := s2 A p hA.2
  obtain ⟨evr_100, blm_100⟩ := s2 B q hB.2
  obtain ⟨c1, c2⟩ := s2 C n hC.2
  obtain ⟨l1, exists_square_decomposition_of_quartic, -⟩ := s1 _ _ g1 a1
  obtain ⟨r1, r2, -⟩ := s1 _ _ evr_100 c1
  have := (s1 _ _ l1 r1).2.2 e (fun v => (h _).1) fun v => (h _).2 (nonarchimedean_sum_le_one_mul v)
  rw [exists_square_decomposition_of_quartic, r2, g2, a2, blm_100, c2, hA.1, hB.1, hC.1] at this
  have hd : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  exact le_of_mul_le_mul_left (by linarith) hd

theorem lie_word_height_nonneg {ι : Type} [Finite ι] (a : ι → base_field) : 0 ≤ height_1 a :=
  div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

end w_arith.EffectiveForm_1.NumberFieldAbsoluteValue_3
