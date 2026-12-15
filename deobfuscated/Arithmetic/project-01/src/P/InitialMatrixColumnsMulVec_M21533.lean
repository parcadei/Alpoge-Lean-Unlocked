import P.ArithmeticVectorSubgroup_M13966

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

theorem initial_matrix_columns_mul_vec [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    initial_matrix_columns V C j *ᵥ a = V *ᵥ (C *ᵥ extend_by_zero j a) := by
  rw [initial_matrix_columns, submatrix_mul_vec_extend_by_zero, mulVec_mulVec]

theorem mul_initial_columns_mul_vec [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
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
