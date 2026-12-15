import P.LinearSystemSolutionQuotSizeBound_M25056

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
open w_arith MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.FiltrationBreakpoints NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open Fintype (card)

namespace polynomial_image_bound

theorem eval_nested_clear_denominators {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_sum_vars c x P = aeval (Sum.elim c x) P := by
  rw [eval_sum_vars, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aeval_substitution {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (MultivariateArithmetic.exponential_integrability_inequality.subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [MultivariateArithmetic.exponential_integrability_inequality.subst]
  | add q q' hq hq' => simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem pderiv_aeval_sum_inr {γ ι : Type} (c : γ → ℚ) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (MultivariateArithmetic.exponential_integrability_inequality.subst c q) = MultivariateArithmetic.exponential_integrability_inequality.subst c (pderiv (Sum.inr l)
        q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [MultivariateArithmetic.exponential_integrability_inequality.subst]
  | add q q' hq hq' => simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem aeval_pderiv_subst {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (MultivariateArithmetic.exponential_integrability_inequality.subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l)
        q) := by
  rw [pderiv_aeval_sum_inr, aeval_substitution]

theorem quot_of_size_mono (hB : bombieri_lang_height_conjecture_1) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → ℚ} {y : ℚ}
    (hy : Quo_100 g w y) : Quo_100 g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩

theorem bounded_zero_1 (hB : bombieri_lang_height_conjecture_1) {τ : Type} (g : ℕ) : Bounded_1 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

theorem bounded_pderiv_3 (hB : bombieri_lang_height_conjecture_1) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : Bounded_1 g P) (i : τ) :
    Bounded_1 (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i

theorem bounded_rename_of_le (hB : bombieri_lang_height_conjecture_1) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : Bounded_1 g P)
    (f : τ → τ') : Bounded_1 g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f

theorem bounded_ite_one_zero (hB : bombieri_lang_height_conjecture_1) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    Bounded_1 g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact bounded_zero_1 hB g

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : PointedFieldExtension σ r)

def extended_polynomial_matrix : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0)
      (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def sum_indexed_coordinate_substitution (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

def augmented_polynomial_matrix : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def indexed_variable_substitution (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0

theorem tangent_eq_zero_of_etale {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
    (h_loc_14065 : 𝓛.EtaleSolution x V A) (u : σ ⊕ Fin r → ℚ) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim 𝓛.c x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) ℚ :=
    Matrix.of fun i m => aeval (Sum.elim 𝓛.c x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with blo_104
  have dif_105 : J.det ≠ 0 := by
    have h := h_loc_14065.jacobian_ne_zero
    rw [complement_jacobian, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [blo_104, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom]
    rw [aeval_pderiv_subst]
  have wed_100 : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := htan i
    rw [Fintype.sum_sum_type] at h
    simpa [hσ, blo_104, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero dif_105 wed_100
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

variable {𝓛} {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}

omit [Fintype σ] in
theorem extended_matrix_entry_bounded (hB : bombieri_lang_height_conjecture_1) {g : ℕ} (hS : 𝓛.Pol_100 g) (a l : σ ⊕ Fin r) :
    Bounded_1 (2 * g) (extended_polynomial_matrix 𝓛 a l) := by
  rcases a with j | i
  · simp only [extended_polynomial_matrix, Matrix.of_apply, Sum.elim_inl]
    exact bounded_ite_one_zero hB _ _
  · exact bounded_pderiv_3 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem coordinate_polynomial_bounded_2 (hB : bombieri_lang_height_conjecture_1) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    Bounded_1 (2 * g) (sum_indexed_coordinate_substitution 𝓛 i a) := by
  rcases a with j | i'
  · exact bounded_ite_one_zero hB _ _
  · exact bounded_zero_1 hB _

omit [Fintype σ] in
theorem augmented_matrix_entry_bounded (hB : bombieri_lang_height_conjecture_1) {g : ℕ} (hS : 𝓛.Pol_100 g) (a l : σ ⊕ Fin r) :
    Bounded_1 (2 * g) (augmented_polynomial_matrix 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [augmented_polynomial_matrix, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact bounded_ite_one_zero hB _ _
    · simp only [augmented_polynomial_matrix, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact bounded_rename_of_le hB (bounded_pderiv_3 hB (hS.2.1 j) (.inr l')) _
      · exact bounded_zero_1 hB _
  · exact bounded_pderiv_3 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem indexed_substitution_bounded (hB : bombieri_lang_height_conjecture_1) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    Bounded_1 (2 * g) (indexed_variable_substitution 𝓛 k a) := by
  rcases a with j | i'
  · exact bounded_ite_one_zero hB _ _
  · exact bounded_zero_1 hB _

theorem extended_matrix_mul_coordinate (h_loc_14065 : 𝓛.EtaleSolution x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (extended_polynomial_matrix 𝓛 a l) * V i l =
        aeval (Sum.elim 𝓛.c x) (sum_indexed_coordinate_substitution 𝓛 i a) := by
  rcases a with j | i'
  · simp [extended_polynomial_matrix, sum_indexed_coordinate_substitution, apply_ite, h_loc_14065.dual i j]
  · simpa [extended_polynomial_matrix, sum_indexed_coordinate_substitution, eval_nested_clear_denominators] using h_loc_14065.tangent i i'

theorem extended_matrix_kernel_trivial (h_loc_14065 : 𝓛.EtaleSolution x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (extended_polynomial_matrix 𝓛 a l) * u l = 0) : u = 0 := by
  refine tangent_eq_zero_of_etale 𝓛 h_loc_14065 u (fun j => ?_) (fun i => ?_)
  · simpa [extended_polynomial_matrix, apply_ite] using hu (.inl j)
  · simpa only [extended_polynomial_matrix, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)

theorem augmented_matrix_mul_coordinate (h_loc_14065 : 𝓛.EtaleSolution x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (augmented_polynomial_matrix 𝓛 a l) * A k l =
        aeval (Sum.elim 𝓛.c x) (indexed_variable_substitution 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [augmented_polynomial_matrix, indexed_variable_substitution, apply_ite, h_loc_14065.exists_log_in_span k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have eva_108 : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (h_loc_14065.sequence_conditions k).2 j hj
      simp only [eval_nested_clear_denominators] at h
      simp only [augmented_polynomial_matrix, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [indexed_variable_substitution, eva_108, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [augmented_polynomial_matrix, indexed_variable_substitution, eval_nested_clear_denominators] using (h_loc_14065.sequence_conditions k).1 i'

theorem augmented_matrix_kernel_trivial (h_loc_14065 : 𝓛.EtaleSolution x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (augmented_polynomial_matrix 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine h_loc_14065.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [augmented_polynomial_matrix, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [augmented_polynomial_matrix, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type,
        Sum.elim_inr, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
        aeval_rename, Sum.elim_comp_map] at h
      simp only [aeval_pderiv_subst, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact tangent_eq_zero_of_etale 𝓛 h_loc_14065 u (fun j => congrFun hσ j)
    (fun i => by simpa only [augmented_polynomial_matrix, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))

end polynomial_image_bound

open polynomial_image_bound in
theorem bound_polynomial_image : polynomial_image_bound := by
  intro hB hC σ _ _ r g 𝓛 x V A hS h_loc_14065 l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤
      polynomial_degree_bound (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, polynomial_degree_bound]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact quot_of_size_mono hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (extended_polynomial_matrix 𝓛)
      (sum_indexed_coordinate_substitution 𝓛 i) (V i) (extended_matrix_entry_bounded hB hS) (coordinate_polynomial_bounded_2 hB g i) (extended_matrix_kernel_trivial h_loc_14065)
          (extended_matrix_mul_coordinate h_loc_14065 i) l)
  · exact quot_of_size_mono hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (augmented_polynomial_matrix 𝓛)
      (indexed_variable_substitution 𝓛 k) (A k) (augmented_matrix_entry_bounded hB hS) (indexed_substitution_bounded hB g k) (augmented_matrix_kernel_trivial h_loc_14065)
          (augmented_matrix_mul_coordinate h_loc_14065 k) l)

end ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
