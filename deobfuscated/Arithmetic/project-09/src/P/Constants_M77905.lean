import P.NumberFieldHeightBoundCondition_M45419
import P.HeightOneMulOfValuationLeOne_M16563
import P.DifferentialBasisOfUnitDet_M27724

noncomputable section

open w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1

namespace FieldLinearIndependence

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem independent_evaluation_criterion {m N : ℕ} (B : Fin m → Fin N → K) (hB : LinearIndependent K B) :
    ∃ α : Fin m → Fin N, row_100 B α ≠ 0 := by
  classical
  let A : Matrix (Fin m) (Fin N) K := Matrix.of B
  have hrank : A.rank = m := by
    rw [LinearIndependent.rank_matrix (M := A) hB, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_cols] at hrank
  obtain ⟨κ, a, ha, commuting_matrix_polynomial_relation, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    rw [← finrank_span_eq_card hli, commuting_matrix_polynomial_relation, hrank]
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hS : LinearIndependent K (Matrix.of fun i b => B i ((a ∘ e) b)).col :=
    hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hS)).ne_zero

def constants_1 (E : Derivation k K K) : IntermediateField k K where
  carrier := {z | E z = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Derivation.leibniz, ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  zero_mem' := by simp
  algebraMap_mem' r := E.map_algebraMap r
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp [Derivation.leibniz_inv, ha]

theorem derivation_eq_zero_of_generators_2 {ι : Type} (x : ι → K) (hx : IntermediateField.adjoin k (Set.range x) = ⊤)
    (E : Derivation k K K) (h : ∀ i, E (x i) = 0) (z : K) : E z = 0 := by
  have hle : IntermediateField.adjoin k (Set.range x) ≤ constants_1 E :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  rw [hx] at hle
  exact hle IntermediateField.mem_top

theorem linear_independent_augmented_derivation_rows (Y : ProjectiveImageCriterion k K) {ξ : Fin n → K}
    {D : Fin n → Derivation k K K} (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0) :
    LinearIndependent K (augmented_derivation_rows_1 Y.x D) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h_loc_18213 : ∀ i, g 0 * Y.x i + ∑ j, g j.succ * D j (Y.x i) = 0 := by
    intro i
    have := congrFun hg i
    simpa [Fin.sum_univ_succ, augmented_derivation_rows_1] using this
  have h0 : g 0 = 0 := by simpa [Y.x_zero] using h_loc_18213 0
  let E : Derivation k K K := ∑ j, g j.succ • D j
  have hE : ∀ z, E z = ∑ j, g j.succ * D j z := by
    intro z
    simp [E]
  have h_loc_2030 : ∀ z, E z = 0 :=
    derivation_eq_zero_of_generators_2 Y.x Y.integral_comparison_eq E fun i => by simpa [hE, h0] using h_loc_18213 i
  have hs : ∀ m : Fin n, g m.succ = 0 := by
    intro m
    have := h_loc_2030 (ξ m)
    simpa [hE, hD] using this
  intro i
  cases i using Fin.cases with
  | zero => exact h0
  | succ m => exact hs m

def augment_matrix (T : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun j => Fin.cons 0 (T j))

theorem det_transform_eq (T : Matrix (Fin n) (Fin n) K) : (augment_matrix T).det = T.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [augment_matrix, Matrix.submatrix]
  rfl

theorem derivation_det_change_basis {N : ℕ} (x : Fin N → K) (D D' : Fin n → Derivation k K K)
    (T : Matrix (Fin n) (Fin n) K) (hT : ∀ j z, D' j z = ∑ m, T j m * D m z)
    (α : Fin (n + 1) → Fin N) :
    row_100 (augmented_derivation_rows_1 x D') α = T.det * row_100 (augmented_derivation_rows_1 x D) α := by
  have h_loc_21243 : (Matrix.of fun a b => augmented_derivation_rows_1 x D' a (α b)) =
      augment_matrix T * Matrix.of fun a b => augmented_derivation_rows_1 x D a (α b) := by
    ext a b
    cases a using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, augment_matrix, augmented_derivation_rows_1]
    | succ j => simp [Matrix.mul_apply, Fin.sum_univ_succ, augment_matrix, augmented_derivation_rows_1, hT]
  rw [row_100, row_100, h_loc_21243, Matrix.det_mul, det_transform_eq]

end FieldLinearIndependence

open FieldLinearIndependence

theorem intermediate_field_independence_2 : base_condition_20 := by
  intro h_loc_21568 k K _ _ _ _ n Y hK
  classical
  obtain ⟨h_loc_24935, h_ne_zero_246⟩ := hK
  obtain ⟨padic_field_derivation, hD0⟩ := differential_basis_of_unit_det h_ne_zero_246
  obtain ⟨α0, hα0⟩ := independent_evaluation_criterion _ (linear_independent_augmented_derivation_rows Y hD0)
  let z : Fin (Y.M + 1) × (Fin (n + 1) → Fin (Y.M + 1)) → K := fun p =>
    Y.x p.1 * row_100 (augmented_derivation_rows_1 Y.x padic_field_derivation) p.2
  have h_loc_8439 : z (0, α0) ≠ 0 := by simp [z, Y.x_zero, hα0]
  have hadj : IntermediateField.adjoin k (Set.range fun p => z p / z (0, α0)) = ⊤ := by
    rw [eq_top_iff, ← Y.integral_comparison_eq]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨(b, α0), by simp [z, Y.x_zero, hα0]⟩
  obtain ⟨ζ, hlo_136, prime_measure_eq_1, hbasis, hdom⟩ := h_loc_21568 k K _ n z (0, α0) ⟨h_loc_24935, h_ne_zero_246⟩ h_loc_8439 hadj
  obtain ⟨D, hD⟩ := differential_basis_of_unit_det hbasis
  let T : Matrix (Fin n) (Fin n) K := Matrix.of fun j m => padic_field_derivation j (ζ m.succ / ζ 0)
  have hT : ∀ j w, padic_field_derivation j w = ∑ m, T j m * D m w := fun j w => derivation_eq_sum_log_derivatives hbasis hD (padic_field_derivation j) w
  have dif_105 : T.det ≠ 0 := by
    let S : Matrix (Fin n) (Fin n) K := Matrix.of fun m j => D m (h_loc_24935 j)
    have hTS : T * S = 1 := by
      ext j j'
      have h := hD0 j' j
      rw [hT] at h
      simp only [T, Matrix.of_apply] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [T, S, Matrix.of_apply]
      rw [h]
      by_cases hj : j = j'
      · simp [hj]
      · simp [hj, Ne.symm hj]
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hTS, Matrix.det_one])
  have h_loc_8800 := derivation_det_change_basis Y.x D padic_field_derivation T hT
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (hlo_136 i)
  have com_102 : ∀ i, (Fin.cons 1 (fun j => ζ j.succ / ζ 0) : Fin (n + 1) → K) i * (ζ 0 / T.det) =
      (T.det)⁻¹ * ζ i := by
    intro i
    cases i using Fin.cases with
    | zero => simp; ring
    | succ j => simp; field_simp
  refine ⟨fun j => ζ j.succ / ζ 0, D, fun i a α => c i (a, α), ζ 0 / T.det, hbasis, hD,
    div_ne_zero prime_measure_eq_1 dif_105, ?_, ?_⟩
  · intro i
    rw [com_102, ← hc i]
    simp only [conjugate_dual_list_criterion, z, h_loc_8800, Fintype.sum_prod_type, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
    field_simp
  · intro a α
    have h := (hdom (a, α)).height_one_mul_of_valuation_le_one (T.det)⁻¹
    simp only [z, h_loc_8800] at h
    convert h using 1
    · funext i
      exact com_102 i
    · field_simp

end w_arith.Hyperbolic_1
