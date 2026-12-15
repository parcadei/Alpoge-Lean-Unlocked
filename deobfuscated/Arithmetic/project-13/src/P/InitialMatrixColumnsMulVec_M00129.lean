import P.ModularScaleParameters_M54040

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Matrix

namespace is_archimedean_place

variable {F : Type} [Field F] [NumberField F]

theorem zero_le_one' (w : FinitePlace F) : w (0 : F) ≤ 1 := by
  rw [map_zero]; exact zero_le_one

theorem finite_place_add_le_one {w : FinitePlace F} {x y : F} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w (x + y) ≤ 1 :=
  (FinitePlace.add_le w x y).trans (max_le hx hy)

theorem finite_place_neg_le_one {w : FinitePlace F} {x : F} (hx : w x ≤ 1) : w (-x) ≤ 1 := by
  rwa [map_neg_eq_map]

end is_archimedean_place

open is_archimedean_place in
theorem place_is_archimedean : is_archimedean_place := by
  intro F ι _ _ _ _ n M Φ T
  refine ⟨⟨{ carrier := finite_place_lattice M Φ, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ },
      rfl⟩,
    ⟨{ carrier := finite_place_constraint_set M Φ T, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl⟩⟩
  · intro a b ha hb w l
    rw [mulVec_add, Pi.add_apply]
    exact finite_place_add_le_one (ha w l) (hb w l)
  · intro w l
    rw [mulVec_zero, Pi.zero_apply]
    exact zero_le_one' w
  · intro a ha w l
    rw [mulVec_neg, Pi.neg_apply]
    exact finite_place_neg_le_one (ha w l)
  · rintro a b ⟨h_loc_10277, hao⟩ ⟨h_loc_2699, hbo⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_add, Pi.add_apply]
      exact finite_place_add_le_one (h_loc_10277 w hw l) (h_loc_2699 w hw l)
    · rw [Pi.add_apply]
      exact finite_place_add_le_one (hao w hw k) (hbo w hw k)
  · refine ⟨fun w _ l => ?_, fun w _ k => ?_⟩
    · rw [mulVec_zero, Pi.zero_apply]
      exact zero_le_one' w
    · exact zero_le_one' w
  · rintro a ⟨h_loc_10277, hao⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_neg, Pi.neg_apply]
      exact finite_place_neg_le_one (h_loc_10277 w hw l)
    · rw [Pi.neg_apply]
      exact finite_place_neg_le_one (hao w hw k)

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module Matrix
open scoped Classical

namespace local_absolute_bound

variable {F ι : Type} [Field F] {s : ℕ}

def extend_by_zero (j : Fin (s + 1)) (a : Fin j → F) : Fin s → F :=
  fun i => if h : i.val < j.val then a ⟨i.val, h⟩ else 0

theorem extend_by_zero_cast_le (j : Fin (s + 1)) (a : Fin j → F) (k : Fin j) :
    extend_by_zero j a (Fin.castLE j.is_le k) = a k := by
  simp [extend_by_zero]

theorem extend_by_zero_injective (j : Fin (s + 1)) :
    Function.Injective (extend_by_zero (F := F) j) := by
  intro a b h
  funext k
  rw [← extend_by_zero_cast_le j a k, ← extend_by_zero_cast_le j b k, h]

theorem extend_by_zero_cast (j : Fin (s + 1)) (k : Fin j) :
    extend_by_zero (F := F) j (Pi.single k 1) = Pi.single (Fin.castLE j.is_le k) 1 := by
  funext i
  by_cases h : i.val < j.val
  · simp [extend_by_zero, h, Pi.single_apply, Fin.ext_iff]
  · have eva_108 : i ≠ Fin.castLE j.is_le k := fun e => h (e ▸ k.is_lt)
    simp [extend_by_zero, h, eva_108]

theorem submatrix_mul_vec_extend_by_zero (M : Matrix ι (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    M.submatrix id (Fin.castLE j.is_le) *ᵥ a = M *ᵥ extend_by_zero j a := by
  funext l
  simp only [mulVec, dotProduct, submatrix_apply, id]
  refine Fintype.sum_of_injective (Fin.castLE j.is_le) (Fin.castLE_injective _) _ _ ?_ ?_
  · intro i hi
    have h : ¬ i.val < j.val := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
    simp [extend_by_zero, h]
  · intro k
    rw [extend_by_zero_cast_le]

theorem initial_matrix_columns_mul_vec [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    initial_matrix_columns V C j *ᵥ a = V *ᵥ (C *ᵥ extend_by_zero j a) := by
  rw [initial_matrix_columns, submatrix_mul_vec_extend_by_zero, mulVec_mulVec]

theorem mul_initial_columns_mul_vec [NumberField F] [Fintype ι] [DecidableEq ι]
    (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (P : Matrix ι ι F) (j : Fin (s + 1)) (a : Fin j → F) :
    (P * initial_matrix_columns V C j) *ᵥ a = (P * V) *ᵥ (C *ᵥ extend_by_zero j a) := by
  rw [← mulVec_mulVec, initial_matrix_columns_mul_vec, mulVec_mulVec]

section MarkedSubalgebraFamily
variable [NumberField F] [Fintype ι] [DecidableEq ι]

theorem mem_initial_lattice_iff (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    a ∈ finite_place_lattice (initial_matrix_columns V C j) Φ ↔
      C *ᵥ extend_by_zero j a ∈ finite_place_lattice V Φ := by
  simp only [finite_place_lattice, Set.mem_ofPred_eq, mul_initial_columns_mul_vec]

theorem initial_columns_height_eq (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    matrix_vector_height (initial_matrix_columns V C j) a = matrix_vector_height V (C *ᵥ extend_by_zero j a) := by
  simp only [matrix_vector_height, initial_matrix_columns_mul_vec]

end MarkedSubalgebraFamily

def initial_columns_linear_map (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    (Fin j → F) →ₗ[F] (Fin s → F) where
  toFun a := C *ᵥ extend_by_zero j a
  map_add' a b := by
    rw [← mulVec_add]
    congr 1
    funext i
    simp only [extend_by_zero, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    rw [RingHom.id_apply, ← mulVec_smul]
    congr 1
    funext i
    simp only [extend_by_zero, Pi.smul_apply]
    split_ifs <;> simp

theorem coe_initial_columns_linear_map (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    ⇑(initial_columns_linear_map C j) = fun a => C *ᵥ extend_by_zero j a :=
  rfl

theorem mul_vec_extend_by_zero_single (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    C *ᵥ extend_by_zero j (Pi.single k 1) = fun i => C i (Fin.castLE j.is_le k) := by
  rw [extend_by_zero_cast, mulVec_single_one]
  rfl

theorem initial_columns_subset_image (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    (fun k' i => C i k') '' {k' | k' < Fin.castLE j.is_le k} ⊆
      (fun a => C *ᵥ extend_by_zero j a) ''
        ((fun k' => (Pi.single k' 1 : Fin j → F)) '' {k' | k' < k}) := by
  rintro _ ⟨k', hk', rfl⟩
  have hlt : k'.val < k.val := hk'
  refine ⟨Pi.single ⟨k'.val, hlt.trans k.is_lt⟩ 1, ⟨⟨k'.val, hlt.trans k.is_lt⟩, hlt, rfl⟩, ?_⟩
  change C *ᵥ extend_by_zero j _ = _
  rw [mul_vec_extend_by_zero_single]
  rfl

end local_absolute_bound

open local_absolute_bound in
theorem local_absolute_bound_holds : local_absolute_bound := by
  intro F ι _ _ _ _ s V Φ S hV C hC j
  have hinj : Function.Injective fun a => C *ᵥ extend_by_zero j a :=
    (mulVec_injective_of_det_ne_zero hC.1).comp (extend_by_zero_injective j)
  refine ⟨⟨fun a b h => ?_, hV.2⟩, fun k => ⟨?_, fun a ha hlo_136 => ?_⟩, fun k => ?_⟩
  · rw [initial_matrix_columns_mul_vec, initial_matrix_columns_mul_vec] at h
    exact hinj (hV.1 h)
  · rw [mem_initial_lattice_iff, mul_vec_extend_by_zero_single]
    exact (hC.2 _).1
  · rw [mem_initial_lattice_iff] at ha
    rw [initial_columns_height_eq, initial_columns_height_eq, mul_vec_extend_by_zero_single]
    refine (hC.2 _).2 _ ha fun hmem => hlo_136 ?_
    have h' := Submodule.span_mono (R := F) (initial_columns_subset_image C j k) hmem
    rw [← coe_initial_columns_linear_map (C := C), Submodule.span_image] at h'
    obtain ⟨b, hb, hba⟩ := h'
    rwa [← hinj hba]
  · rw [initial_columns_height_eq, mul_vec_extend_by_zero_single]

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open Matrix

namespace maximal_minor_row_expansion

variable {L ι : Type} {n : ℕ}

theorem submatrix_update_row (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (r : Fin n) (l : ι) :
    (M.submatrix τ id).updateRow r (M l) = M.submatrix (Function.update τ r l) id := by
  ext i k
  by_cases h : i = r
  · subst h; simp
  · simp [updateRow_apply, h]

theorem cramer_transpose_eq_updated_det [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (l : ι)
    (r : Fin n) :
    cramer (M.submatrix τ id)ᵀ (M l) r = (M.submatrix (Function.update τ r l) id).det := by
  rw [cramer_apply, updateCol_transpose, det_transpose, submatrix_update_row]

theorem row_eq_sum_det_ratios [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
    (h : (M.submatrix τ id).det ≠ 0)
    (l : ι) (k : Fin n) :
    M l k = ∑ r, (M.submatrix (Function.update τ r l) id).det / (M.submatrix τ id).det *
      M (τ r) k := by
  have key := congrFun (mulVec_cramer (M.submatrix τ id)ᵀ (M l)) k
  rw [det_transpose] at key
  simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, id, Pi.smul_apply,
    smul_eq_mul, cramer_transpose_eq_updated_det] at key
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff h]
  rw [mul_comm, ← key]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

end maximal_minor_row_expansion

theorem expand_maximal_minor_by_rows : maximal_minor_row_expansion := by
  intro L ι _ _ _ w n M ⟨τ₀, h_loc_6163⟩
  have : Nonempty (Fin n → ι) := ⟨τ₀⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : Fin n → ι => w (M.submatrix τ id).det
  have dif_105 : (M.submatrix τ id).det ≠ 0 := by
    intro h
    have h₀ := hτ τ₀
    rw [h, map_zero] at h₀
    exact h_loc_6163 (w.eq_zero.mp (le_antisymm h₀ (w.nonneg _)))
  refine ⟨τ, dif_105, hτ, fun l => ⟨fun r => (M.submatrix (Function.update τ r l) id).det /
    (M.submatrix τ id).det, fun r => ?_, maximal_minor_row_expansion.row_eq_sum_det_ratios M τ dif_105 l⟩⟩
  rw [map_div₀]
  exact (div_le_one (w.pos dif_105)).mpr (hτ _)

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open w_arith.Roth_1.Subspace_1 (quotient_chart_hom quotient_chart_hom_apply)
open scoped Classical

namespace place_bound_of_coordinate_bounds

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

abbrev arithmetic_matrix_space : Type :=
  ({w : InfinitePlace F // IsReal w} → Fin n → ℝ) ×
  ({w : InfinitePlace F // IsComplex w} → Fin n → ℂ)

def realify_coordinates (x : arithmetic_matrix_space F n) : index F × Fin n → ℝ
  | (Sum.inl w, k) => x.1 w k
  | (Sum.inr (w, i), k) => if i = 0 then (x.2 w k).re else (x.2 w k).im

def real_coordinate_equiv : (index F × Fin n → ℝ) ≃ₗ[ℝ] arithmetic_matrix_space F n where
  toFun y := (fun w k => y (Sum.inl w, k), fun w k =>
      ⟨y (Sum.inr (w, 0), k), y (Sum.inr (w, 1), k)⟩)
  map_add' y y' := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp
  map_smul' c y := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp
  invFun := realify_coordinates F n
  left_inv y := by
    funext p
    rcases p with ⟨w | ⟨w, i⟩, k⟩
    · rfl
    · fin_cases i <;> simp [realify_coordinates]
  right_inv x := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp [realify_coordinates]

variable {F n}

def block_diagonal_linear_map (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    arithmetic_matrix_space F n →ₗ[ℝ] arithmetic_matrix_space F n :=
  LinearMap.prodMap
    (LinearMap.pi fun w =>
      (Matrix.toLin' ((G w.1).map (embedding_of_isReal w.2))).comp (LinearMap.proj w))
    (LinearMap.pi fun w =>
      ((Matrix.toLin' ((G w.1).map w.1.embedding)).restrictScalars ℝ).comp (LinearMap.proj w))

theorem det_mixed_embedding_matrix (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    LinearMap.det (block_diagonal_linear_map G) =
      (∏ w : {w : InfinitePlace F // IsReal w}, embedding_of_isReal w.2 (G w.1).det) *
        ∏ w : {w : InfinitePlace F // IsComplex w}, Complex.normSq (w.1.embedding (G w.1).det) := by
  rw [block_diagonal_linear_map, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_toLin', RingHom.map_det, RingHom.mapMatrix_apply]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply,
      RingHom.map_det, RingHom.mapMatrix_apply]

def archimedean_block_matrix (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    Matrix (index F × Fin n) (index F × Fin n) ℝ :=
  LinearMap.toMatrix' ((real_coordinate_equiv F n).symm.toLinearMap ∘ₗ block_diagonal_linear_map G ∘ₗ
    (real_coordinate_equiv F n).toLinearMap)

theorem abs_det_eq_prod_infinite_places (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    |(archimedean_block_matrix G).det| = ∏ w : InfinitePlace F, w (G w).det ^ w.mult := by
  have h := LinearMap.det_conj (block_diagonal_linear_map G) (real_coordinate_equiv F n).symm
  rw [LinearEquiv.symm_symm] at h
  rw [archimedean_block_matrix, LinearMap.det_toMatrix', h, det_mixed_embedding_matrix, prod_eq_prod_mul_prod, abs_mul,
    Finset.abs_prod, Finset.abs_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isReal, pow_one, ← norm_embedding_of_isReal w.2, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isComplex, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
      norm_embedding_eq]

theorem mixed_embedding_apply_vector (z : Fin n → F) :
    real_coordinate_equiv F n (quotient_chart_hom F n z) =
      (fun w k => embedding_of_isReal w.2 (z k), fun w k => w.1.embedding (z k)) := by
  refine Prod.ext ?_ ?_ <;> funext w k
  · simp [real_coordinate_equiv, quotient_chart_hom_apply, stdBasis_apply_isReal, mixedEmbedding_apply_isReal]
  · apply Complex.ext <;>
      simp [real_coordinate_equiv, quotient_chart_hom_apply, mixedEmbedding_apply_isComplex]

theorem mixed_matrix_mul_vec (G : InfinitePlace F → Matrix (Fin n) (Fin n) F)
    (z : Fin n → F) :
    archimedean_block_matrix G *ᵥ quotient_chart_hom F n z = realify_coordinates F n
      (fun w r => embedding_of_isReal w.2 ((G w.1 *ᵥ z) r),
        fun w r => w.1.embedding ((G w.1 *ᵥ z) r)) := by
  rw [archimedean_block_matrix, LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, mixed_embedding_apply_vector]
  change realify_coordinates F n _ = _
  congr 1
  refine Prod.ext ?_ ?_ <;> funext w r
  · simp [block_diagonal_linear_map, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl
  · simp [block_diagonal_linear_map, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl

end place_bound_of_coordinate_bounds

open place_bound_of_coordinate_bounds in
theorem place_bound_of_coordinates : place_bound_of_coordinate_bounds := by
  intro F _ _ n G
  refine ⟨archimedean_block_matrix G, (abs_det_eq_prod_infinite_places G).le, fun z w r ρ hρ => ?_⟩
  set s := w.embedding ((G w *ᵥ z) r) with hs
  rw [← norm_embedding_eq w, ← hs]
  by_cases hw : w.IsReal
  · have h := hρ (Sum.inl ⟨w, hw⟩, r).1 rfl
    rw [mixed_matrix_mul_vec] at h
    simp only [realify_coordinates] at h
    have hn : ‖s‖ = |embedding_of_isReal hw ((G w *ᵥ z) r)| := by
      rw [hs, ← embedding_of_isReal_apply hw, Complex.norm_real, Real.norm_eq_abs]
    have h0 := abs_nonneg (embedding_of_isReal hw ((G w *ᵥ z) r))
    linarith
  · have hcx := not_isReal_iff_isComplex.1 hw
    have h0 := hρ (Sum.inr (⟨w, hcx⟩, 0)) rfl
    have h1 := hρ (Sum.inr (⟨w, hcx⟩, 1)) rfl
    rw [mixed_matrix_mul_vec] at h0 h1
    simp only [realify_coordinates, ite_true, one_ne_zero, ite_false] at h0 h1
    have hn := Complex.norm_le_abs_re_add_abs_im s
    linarith

end w_arith.FixedDegree_1

end
