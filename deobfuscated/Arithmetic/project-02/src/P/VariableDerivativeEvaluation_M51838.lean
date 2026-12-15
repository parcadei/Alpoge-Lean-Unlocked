module
public import P.CoordinateMinor_M82343
public import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]

abbrev truncated_polynomial_index (ι : Type) (T : Finset ι) (r : ℕ) : Type :=
  {i : ι // i ∉ T} ⊕ (Fin (r + 1) × Fin (r + 1) × Bool)

def original_variable_index (T : Finset ι) (r : ℕ) (i : ι) : T ⊕ truncated_polynomial_index ι T r :=
  if h : i ∈ T then .inl ⟨i, h⟩ else .inr (.inl ⟨i, h⟩)

def auxiliary_variable_index (T : Finset ι) {r : ℕ} (b l : Fin (r + 1)) (β : Bool) : T ⊕ truncated_polynomial_index ι T r :=
  .inr (.inr (b, l, β))

open Classical in
def extended_coordinate_polynomials (T : Finset ι) (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ) {r : ℕ} (definable_exists_of_reindexing : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) : truncated_polynomial_index ι T r → MvPolynomial (T ⊕ truncated_polynomial_index ι T r) ℤ
  | .inl i => rename (original_variable_index T r) (coordinate_polynomials_1 i)
  | .inr (b, l, false) => if z b = 0 then X (auxiliary_variable_index T b l false) else
      X (original_variable_index T r (definable_exists_of_reindexing b)) * X (auxiliary_variable_index T b l false) - X (original_variable_index T r (definable_exists_of_reindexing l))
  | .inr (b, l, true) => X (auxiliary_variable_index T b l true) - 1 - X (auxiliary_variable_index T b l false)

def augmented_ratio_coordinates (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F) : T ⊕ truncated_polynomial_index ι T r → F
  | .inl t => x t
  | .inr (.inl i) => x i
  | .inr (.inr (b, l, false)) => z l / z b
  | .inr (.inr (b, l, true)) => 1 + z l / z b

def extended_evaluation_vector (T : Finset ι) {r : ℕ} (v : T → ι → F) (definable_exists_of_reindexing : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) (s : T) : T ⊕ truncated_polynomial_index ι T r → F
  | .inl t => if s = t then 1 else 0
  | .inr (.inl i) => v s i
  | .inr (.inr (b, l, _)) => (v s (definable_exists_of_reindexing l) - z l / z b * v s (definable_exists_of_reindexing b)) / z b

omit [Fintype ι] in
private theorem augmented_coordinates_original (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F)
    (i : ι) : augmented_ratio_coordinates T x z (original_variable_index T r i) = x i := by
  unfold original_variable_index; split_ifs <;> rfl

omit [Fintype ι] in
private theorem augmented_ratio_coordinates_restrict (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F) :
    augmented_ratio_coordinates T x z ∘ original_variable_index T r = x :=
  funext (augmented_coordinates_original T x z)

omit [Fintype ι] in
private theorem variable_embedding_injective (T : Finset ι) (r : ℕ) : Function.Injective (original_variable_index T r) := by
  intro i j h
  unfold original_variable_index at h
  split_ifs at h <;> simp_all

omit [Fintype ι] in
private theorem variable_embedding_ne_aux (T : Finset ι) (r : ℕ) (i : ι)
    (k : Fin (r + 1) × Fin (r + 1) × Bool) : original_variable_index T r i ≠ .inr (.inr k) := by
  unfold original_variable_index; split_ifs <;> simp

omit [Fintype ι] in
private theorem reindex_of_mem (T : Finset ι) (r : ℕ) (t : T) : original_variable_index T r (t : ι) = .inl t := by
  simp [original_variable_index, t.2]

omit [Fintype ι] in
private theorem reindex_of_not_mem (T : Finset ι) (r : ℕ) (i : {i : ι // i ∉ T}) :
    original_variable_index T r (i : ι) = .inr (.inl i) := by
  simp [original_variable_index, i.2]

omit [Fintype ι] in
private theorem reindexed_coordinates_apply (T : Finset ι) {r : ℕ} (v : T → ι → F) (definable_exists_of_reindexing : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0) (s : T) (i : ι) :
    extended_evaluation_vector T v definable_exists_of_reindexing z s (original_variable_index T r i) = v s i := by
  unfold original_variable_index
  split_ifs with h
  · exact (hv1 s ⟨i, h⟩).symm
  · rfl

private theorem partial_rename_outside_range {σ τ : Type} (f : σ → τ) (k : τ) (hk : ∀ i, f i ≠ k)
    (p : MvPolynomial σ ℤ) : pderiv k (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a h => simp [Derivation.leibniz, h, hk a]

private theorem variable_derivative_evaluation {σ : Type} [DecidableEq σ] (y : σ → F) (j k : σ) :
    aeval y (pderiv j (X k : MvPolynomial σ ℤ)) = if k = j then 1 else 0 := by
  rw [pderiv_X, Pi.single_apply]; split_ifs <;> simp

omit [Fintype ι] in
private theorem aeval_pderiv_rename_1 (T : Finset ι) {r : ℕ} (x : ι → F)
    (z : Fin (r + 1) → F) (P : MvPolynomial ι ℤ) (t : T) :
    aeval (augmented_ratio_coordinates T x z) (pderiv (.inl t) (rename (original_variable_index T r) P)) =
      aeval x (pderiv (t : ι) P) := by
  rw [← reindex_of_mem T r t, pderiv_rename (variable_embedding_injective T r), aeval_rename, augmented_ratio_coordinates_restrict]

omit [Fintype ι] in
private theorem aeval_pderiv_rename (T : Finset ι) {r : ℕ} (x : ι → F)
    (z : Fin (r + 1) → F) (P : MvPolynomial ι ℤ) (k : {i : ι // i ∉ T}) :
    aeval (augmented_ratio_coordinates T x z) (pderiv (.inr (.inl k)) (rename (original_variable_index T r) P)) =
      aeval x (pderiv (k : ι) P) := by
  rw [← reindex_of_not_mem T r k, pderiv_rename (variable_embedding_injective T r), aeval_rename,
    augmented_ratio_coordinates_restrict]

omit [Fintype ι] in
private theorem pderiv_rename_aux_eq_zero (T : Finset ι) {r : ℕ} (P : MvPolynomial ι ℤ)
    (k : Fin (r + 1) × Fin (r + 1) × Bool) :
    pderiv (.inr (.inr k)) (rename (original_variable_index T r) P) = 0 :=
  partial_rename_outside_range _ _ (fun i => variable_embedding_ne_aux T r i k) P

theorem coordinate_solution_of_reindex (T : Finset ι) (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : polynomial_coordinate_family_condition T coordinate_polynomials_1 x) {r : ℕ} (definable_exists_of_reindexing : Fin (r + 1) → ι) (z : Fin (r + 1) → F)
    (hxc : ∀ l, x (definable_exists_of_reindexing l) = z l) (v : T → ι → F)
    (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0)
    (wed_100 : ∀ s, ∀ i ∉ T, ∑ j, v s j * aeval x (pderiv j (coordinate_polynomials_1 i)) = 0) :
    w_arith.V.EffectiveForm_1.Tangent_1 (extended_coordinate_polynomials T coordinate_polynomials_1 definable_exists_of_reindexing z) (augmented_ratio_coordinates T x z) (extended_evaluation_vector T v definable_exists_of_reindexing z) := by
  have hcomp := augmented_ratio_coordinates_restrict T (r := r) x z
  refine ⟨?_, ?_, fun s t => rfl, ?_⟩
  · rintro (i | ⟨b, l, _ | _⟩)
    · simp [extended_coordinate_polynomials, aeval_rename, hcomp, hx.1 i i.2]
    · by_cases hb : z b = 0
      · simp [extended_coordinate_polynomials, hb, auxiliary_variable_index, augmented_ratio_coordinates]
      · simp only [extended_coordinate_polynomials, hb, ↓reduceIte, map_sub, map_mul, aeval_X, augmented_coordinates_original, hxc,
          auxiliary_variable_index]
        change z b * (z l / z b) - z l = 0
        rw [mul_div_cancel₀ _ hb, sub_self]
    · simp [extended_coordinate_polynomials, auxiliary_variable_index, augmented_ratio_coordinates]
  · intro dif_105
    obtain ⟨u, hu, h_loc_8730⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr dif_105
    apply hu
    have height_bihomogeneous_le : ∀ j,
        ∑ k, aeval (augmented_ratio_coordinates T x z) (pderiv (.inr k) (extended_coordinate_polynomials T coordinate_polynomials_1 definable_exists_of_reindexing z j)) * u k = 0 :=
      fun j => by simpa [Matrix.mulVec, dotProduct] using congrFun h_loc_8730 j
    have valuation_transfer_of_weights : ∀ i, u (.inl i) = 0 := by
      have hw := hx.2 (fun l => if h : l ∈ T then 0 else u (.inl ⟨l, h⟩))
        (fun l hl => by simp [hl])
        (fun i hi => by
          have h := height_bihomogeneous_le (.inl ⟨i, hi⟩)
          rw [Fintype.sum_sum_type] at h
          simp only [extended_coordinate_polynomials, aeval_pderiv_rename, pderiv_rename_aux_eq_zero, map_zero, zero_mul,
            Finset.sum_const_zero, add_zero] at h
          rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
            Finset.sum_eq_zero (fun k _ => by simp [k.2]), zero_add, ← h]
          exact Fintype.sum_equiv (Equiv.refl _) _ _ fun k => by simp [k.2, mul_comm])
      intro i
      simpa [i.2] using congrFun hw i
    have hquot : ∀ b l, u (.inr (b, l, false)) = 0 := by
      intro b l
      have h := height_bihomogeneous_le (.inr (b, l, false))
      rw [Fintype.sum_sum_type] at h
      by_cases hb : z b = 0
      · simpa [extended_coordinate_polynomials, hb, auxiliary_variable_index, -pderiv_X, variable_derivative_evaluation, valuation_transfer_of_weights] using h
      · simpa [extended_coordinate_polynomials, hb, auxiliary_variable_index, -pderiv_X, variable_derivative_evaluation, Derivation.leibniz, valuation_transfer_of_weights,
          variable_embedding_ne_aux, augmented_coordinates_original, hxc] using h
    have hshift : ∀ b l, u (.inr (b, l, true)) = 0 := by
      intro b l
      have h := height_bihomogeneous_le (.inr (b, l, true))
      rw [Fintype.sum_sum_type] at h
      simpa [extended_coordinate_polynomials, auxiliary_variable_index, -pderiv_X, variable_derivative_evaluation, valuation_transfer_of_weights, hquot, Finset.sum_sub_distrib,
        sub_mul] using h
    funext j
    rcases j with i | ⟨b, l, _ | _⟩
    · exact valuation_transfer_of_weights i
    · exact hquot b l
    · exact hshift b l
  · intro s j
    rcases j with i | ⟨b, l, _ | _⟩
    · simp only [extended_coordinate_polynomials]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [aeval_pderiv_rename_1, aeval_pderiv_rename, pderiv_rename_aux_eq_zero, map_zero,
        mul_zero, Finset.sum_const_zero, add_zero]
      have h := wed_100 s i i.2
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at h
      rw [← h]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun t _ => ?_
        rw [hv1]
        rfl
      · exact Fintype.sum_equiv (Equiv.refl _) _ _ fun k => rfl
    · by_cases hb : z b = 0
      · simp [extended_coordinate_polynomials, hb, auxiliary_variable_index, -pderiv_X, variable_derivative_evaluation, extended_evaluation_vector]
      · simp only [extended_coordinate_polynomials, hb, ↓reduceIte, auxiliary_variable_index, map_sub, Derivation.leibniz, smul_eq_mul,
          map_add, map_mul, aeval_X, augmented_coordinates_original, hxc, variable_derivative_evaluation, mul_ite, mul_one,
          mul_zero, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, reindexed_coordinates_apply T v definable_exists_of_reindexing z hv1]
        change (v s (definable_exists_of_reindexing l) - z l / z b * v s (definable_exists_of_reindexing b)) / z b * z b + v s (definable_exists_of_reindexing b) * (z l / z b) -
          v s (definable_exists_of_reindexing l) = 0
        field_simp
        ring
    · simp [extended_coordinate_polynomials, auxiliary_variable_index, -pderiv_X, variable_derivative_evaluation, extended_evaluation_vector, mul_sub,
        Finset.sum_sub_distrib]

omit [Fintype ι] in
theorem bounded_auxiliary_coordinates (T : Finset ι) (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ) {m : ℕ}
    (hm : ∀ i ∉ T, Bounded_1 m (coordinate_polynomials_1 i)) {r : ℕ} (definable_exists_of_reindexing : Fin (r + 1) → ι) (z : Fin (r + 1) → F)
    (j : truncated_polynomial_index ι T r) : Bounded_1 (m + 3) (extended_coordinate_polynomials T coordinate_polynomials_1 definable_exists_of_reindexing z j) := by
  rcases j with i | ⟨b, l, _ | _⟩
  · exact ((hm i i.2).rename _).mono (by omega)
  · by_cases hb : z b = 0
    · simp only [extended_coordinate_polynomials, hb, ↓reduceIte]
      exact (degree_coeff_bound_variable _).mono (by omega)
    · simp only [extended_coordinate_polynomials, hb, ↓reduceIte]
      exact (((degree_coeff_bound_variable _).mul (degree_coeff_bound_variable _)).fg_adjoin_and_is_transcendence_basis ((degree_coeff_bound_variable _).mono (by norm_num))).mono
        (by omega)
  · exact (((degree_coeff_bound_variable _).fg_adjoin_and_is_transcendence_basis (bounded_of_variable_or_constant 1)).fg_adjoin_and_is_transcendence_basis ((degree_coeff_bound_variable _).mono (by norm_num))).mono
      (by omega)

theorem card_embeddings_extending_eq_finrank (T : Finset ι) (r : ℕ) :
    Fintype.card (T ⊕ truncated_polynomial_index ι T r) = Fintype.card ι + 2 * (r + 1) ^ 2 := by
  have hT := Finset.card_le_univ T
  have hr : (r + 1) * ((r + 1) * 2) = 2 * (r + 1) ^ 2 := by ring
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_coe, Fintype.card_subtype_compl]
  omega

end Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
