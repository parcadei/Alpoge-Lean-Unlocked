module
public import P.AugmentedMatrix_M31977
public import P.OneLeVectorValueConsOne_M26198

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem finite_mul_support_vector_norm {m : ℕ} (y : Fin m → F) :
    (fun v : FinitePlace F => finite_place_vector_value v (Fin.cons 1 y : Fin (m + 1) → F)).HasFiniteMulSupport := by
  have h : (fun v : FinitePlace F => finite_place_vector_value v (Fin.cons 1 y : Fin (m + 1) → F)) =
      fun v => ⨆ i : Fin (m + 1), max (v ((Fin.cons 1 y : Fin (m + 1) → F) i)) 1 := by
    funext v
    apply le_antisymm
    · exact ciSup_mono (Finite.bddAbove_range _) fun i => le_max_left _ _
    · exact ciSup_le fun i => max_le (Finite.le_ciSup_of_le i le_rfl) (one_le_vector_value_cons_one v y)
  rw [h]
  refine Function.HasFiniteMulSupport.iSup fun i => ?_
  rcases eq_or_ne ((Fin.cons 1 y : Fin (m + 1) → F) i) 0 with h0 | h0
  · simp only [h0, map_zero]
    have : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
    simp only [this]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one

theorem linear_forms_local_bound {m k : ℕ} (l : Fin m → F) (α : Fin k → F)
    (hI : ∀ w : InfinitePlace F,
      infiniteNorm_1 w (Fin.cons 1 l : Fin (m + 1) → F) ≤ infiniteNorm_1 w (Fin.cons 1 α : Fin (k + 1) → F))
    (hF : ∀ v : FinitePlace F,
      finite_place_vector_value v (Fin.cons 1 l : Fin (m + 1) → F) ≤ finite_place_vector_value v (Fin.cons 1 α : Fin (k + 1) → F)) :
    formHeight_1 l ≤ formHeight_1 α := by
  have hR : relativeLogHeight_1 (Fin.cons 1 l : Fin (m + 1) → F) ≤ relativeLogHeight_1 (Fin.cons 1 α : Fin (k + 1) → F) := by
    unfold relativeLogHeight_1
    refine mul_le_mul ?_ ?_ ?_ ?_
    · exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (zero_le_one.trans (one_le_infinite_norm_cons_one w l)) _)
        (fun w _ => pow_le_pow_left₀ (zero_le_one.trans (one_le_infinite_norm_cons_one w l)) (hI w) _)
    · exact finprod_le_finprod₀ (finite_mul_support_vector_norm l)
        (fun v => zero_le_one.trans (one_le_vector_value_cons_one v l))
        (finite_mul_support_vector_norm α) hF
    · exact finprod_nonneg fun v => zero_le_one.trans (one_le_vector_value_cons_one v l)
    · exact Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_one.trans (one_le_infinite_norm_cons_one w α)) _
  unfold formHeight_1 affineHeight_1
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (zero_lt_one.trans_le (one_le_relative_height_cons_one l)) hR) (Nat.cast_nonneg _)

theorem sup_augmented_matrix_le (f : F → ℝ) (h1 : f 1 = 1) (hm : f (-1) ≤ 1) (h0 : f 0 ≤ 1)
    {n : ℕ} (α : Fin n → F) (i : Fin n) :
    ⨆ k : Fin (n + 1 + 1), f ((Fin.cons 1 (augmented_matrix α i.succ) : Fin (n + 1 + 1) → F) k) ≤
      ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → F) k) := by
  classical
  have hb := (Set.finite_range fun k : Fin (n + 1) => f ((Fin.cons 1 α : Fin (n + 1) → F) k)).bddAbove
  have bounded_field_representation_one : 1 ≤ ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → F) k) :=
    le_ciSup_of_le hb 0 (by simp [h1])
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun k' => ?_) k
  · simpa [h1] using bounded_field_representation_one
  · refine Fin.cases ?_ (fun j => ?_) k'
    · exact le_ciSup_of_le hb i.succ (by simp [augmented_matrix])
    · by_cases hj : j = i
      · subst hj
        simpa [augmented_matrix] using hm.trans bounded_field_representation_one
      · simpa [augmented_matrix, Pi.single_apply, hj] using h0.trans bounded_field_representation_one

theorem map_neg_one_le_one {G : Type*} [FunLike G F ℝ] [MonoidWithZeroHomClass G F ℝ]
    [NonnegHomClass G F ℝ] (g : G) : g (-1) ≤ 1 := by
  have h : g (-1) * g (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
  nlinarith [apply_nonneg g (-1 : F)]

theorem form_height_augmented_succ {n : ℕ} (α : Fin n → F) (i : Fin n) :
    formHeight_1 (augmented_matrix α i.succ) ≤ formHeight_1 α := by
  refine linear_forms_local_bound _ _ (fun w => ?_) (fun v => ?_)
  · exact sup_augmented_matrix_le (fun y => w y) (by simp) (map_neg_one_le_one w) (by simp) α i
  · exact sup_augmented_matrix_le (fun y => v y) (by simp) (map_neg_one_le_one v) (by simp) α i

theorem list_height_augmented {n : ℕ} (α : Fin n → F) : listHeight_1 (augmented_matrix α) ≤ formHeight_1 α := by
  unfold listHeight_1
  refine ciSup_le fun r => ?_
  refine Fin.cases ?_ (fun i => ?_) r
  · have h0 : augmented_matrix α 0 = Pi.single 0 1 := by simp [augmented_matrix]
    rw [h0, form_height_singleton]
    exact form_height_nonneg_1 α
  · exact form_height_augmented_succ α i

theorem linear_forms_height_augmented {n : ℕ} (α : Fin n → F) : linear_forms_height_1 (augmented_matrix α) ≤ field_tuple_height α := by
  unfold linear_forms_height_1 field_tuple_height
  linarith [list_height_augmented α]

theorem linear_independent_augmented_rows {n : ℕ} (α : Fin n → F) :
    LinearIndependent F (fun i => augmented_matrix α (id i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ k, ∑ r, c r * augmented_matrix α r k = 0 := by
    intro k
    have hk := congrFun hc k
    rw [Finset.sum_apply] at hk
    simpa only [id, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk
  have hs : ∀ j : Fin n, c j.succ = 0 := by
    intro j
    have h := key j.succ
    rw [Fin.sum_univ_succ] at h
    simpa [augmented_matrix, Pi.single_apply] using h
  have h0 : c 0 = 0 := by
    have h := key 0
    rw [Fin.sum_univ_succ] at h
    simpa [augmented_matrix, hs] using h
  intro r
  exact Fin.cases h0 hs r

theorem augmented_eval_zero (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) :
    ∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (augmented_matrix α 0 j) * (integer_approximation_vector σ α q j : ℂ) =
      (q : ℂ) := by
  rw [Fin.sum_univ_succ]
  simp [augmented_matrix, integer_approximation_vector]

theorem augmented_eval_succ (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) (i : Fin n) :
    ∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (augmented_matrix α i.succ j) * (integer_approximation_vector σ α q j : ℂ) =
      (((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i)) : ℝ) : ℂ) := by
  classical
  rw [Fin.sum_univ_succ]
  have hs : ∑ j : Fin n, (Complex.ofRealHom.comp σ) (augmented_matrix α i.succ j.succ) *
      (integer_approximation_vector σ α q j.succ : ℂ) = -(round ((q : ℝ) * σ (α i)) : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [augmented_matrix, integer_approximation_vector]
    · intro j _ hj
      simp [augmented_matrix, Pi.single_apply, hj]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hs]
  push_cast [augmented_matrix, integer_approximation_vector, Fin.cons_zero, Fin.cons_succ, RingHom.comp_apply, Complex.ofRealHom_eq_coe]
  ring

theorem prod_norm_augmented_eval (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) :
    ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (augmented_matrix α (id i) j) *
        (integer_approximation_vector σ α q j : ℂ)‖ = |(q : ℝ)| * ∏ i, abc_error_term (q * σ (α i)) := by
  rw [Fin.prod_univ_succ]
  simp only [id]
  rw [augmented_eval_zero, Complex.norm_intCast]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [augmented_eval_succ, Complex.norm_real, Real.norm_eq_abs, abc_error_term]

theorem number_field_independence_1 : linear_independence_degree_condition := fun _ _ _ _ α σ q =>
  ⟨linear_independent_augmented_rows α, linear_forms_height_augmented α, prod_norm_augmented_eval σ α q⟩

end w_arith.Roth_1.Subspace_1
