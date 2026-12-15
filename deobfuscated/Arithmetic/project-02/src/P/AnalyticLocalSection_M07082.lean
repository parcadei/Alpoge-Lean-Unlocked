module
public import P.ArithmeticAction_M10593

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.cone_polynomial_condition_2
open MvPolynomial

structure AnalyticLocalSection (S : SmoothHomogeneousPresentation) (O : ValuationSubring S.E) : Type where
  o : Fin (S.r + 1)
  e : Fin (S.r + 1) → S.E
  reindex_auxiliary_polynomial : S.ω.projective_chart_condition_1 o e
  zero_base_change : (0 : S.G.FieldValuedPoint S.E).BaseChangeCompatibility e
  integral : ∀ l, e l ∈ O
  add : ∀ (p q : S.G.FieldValuedPoint S.E) x y (γ γ' : O.ValueGroup), p.BaseChangeCompatibility x → q.BaseChangeCompatibility y → x o = 1 → y o = 1 → γ < 1 →
    γ' < 1 → (∀ l, O.valuation (x l - e l) ≤ γ) → (∀ l, O.valuation (y l - e l) ≤ γ') →
    ∃ z, (p + q).BaseChangeCompatibility z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ'

namespace AnalyticLocalSection
variable {S : SmoothHomogeneousPresentation} {O : ValuationSubring S.E} (C : AnalyticLocalSection S O)

def exists_embedding_tensor_retraction (Y : S.G.FieldValuedPoint S.E) : Fin (S.r + 1) → S.E :=
  open Classical in if h : ∃ y, Y.BaseChangeCompatibility y ∧ y C.o = 1 then h.choose else C.e

def size (Y : S.G.FieldValuedPoint S.E) : O.ValueGroup :=
  Finset.univ.sup' Finset.univ_nonempty fun l => O.valuation (C.exists_embedding_tensor_retraction Y l - C.e l)

def projective_point_field_condition (Y : S.G.FieldValuedPoint S.E) : Prop :=
  ∃ y, Y.BaseChangeCompatibility y ∧ y C.o = 1 ∧ ∀ l, O.valuation (y l - C.e l) < 1

theorem retraction_of_witness {Y : S.G.FieldValuedPoint S.E} {y} (hY : Y.BaseChangeCompatibility y) (hy : y C.o = 1) : C.exists_embedding_tensor_retraction Y = y := by
  have h : ∃ y, Y.BaseChangeCompatibility y ∧ y C.o = 1 := ⟨y, hY, hy⟩
  unfold exists_embedding_tensor_retraction
  rw [dif_pos h]
  obtain ⟨hz, h_ne_208⟩ := h.choose_spec
  obtain ⟨u, -, hu⟩ := hz.exists_nonzero_smul_of_common_image hY
  have hu1 : u = 1 := by simpa [hu, h_ne_208] using hy
  rw [hu1, one_smul] at hu
  exact hu.symm

theorem projective_point_field_condition.is_unit_of_invertible_change {Y : S.G.FieldValuedPoint S.E} (h : C.projective_point_field_condition Y) : Y.BaseChangeCompatibility (C.exists_embedding_tensor_retraction Y) ∧ C.exists_embedding_tensor_retraction Y C.o = 1 := by
  obtain ⟨y, hY, hy, -⟩ := h
  rw [C.retraction_of_witness hY hy]
  exact ⟨hY, hy⟩

theorem size_le_iff_forall (Y : S.G.FieldValuedPoint S.E) (γ : O.ValueGroup) :
    C.size Y ≤ γ ↔ ∀ l, O.valuation (C.exists_embedding_tensor_retraction Y l - C.e l) ≤ γ := by
  simp [size, Finset.sup'_le_iff]

theorem exists_coord_valuation_eq_size (Y : S.G.FieldValuedPoint S.E) : ∃ l, C.size Y = O.valuation (C.exists_embedding_tensor_retraction Y l - C.e l) := by
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun l => O.valuation (C.exists_embedding_tensor_retraction Y l - C.e l)
  exact ⟨l, hl⟩

theorem projective_point_field_condition.size_lt_one {Y : S.G.FieldValuedPoint S.E} (h : C.projective_point_field_condition Y) : C.size Y < 1 := by
  obtain ⟨y, hY, hy, hl⟩ := h
  rw [size, Finset.sup'_lt_iff]
  intro l _
  rw [C.retraction_of_witness hY hy]
  exact hl l

theorem point_condition_of_size_lt {Y : S.G.FieldValuedPoint S.E} {y} (hY : Y.BaseChangeCompatibility y) (hy : y C.o = 1) (h : C.size Y < 1) :
    C.projective_point_field_condition Y := by
  refine ⟨y, hY, hy, fun l => lt_of_le_of_lt ?_ h⟩
  rw [← C.retraction_of_witness hY hy]
  exact (C.size_le_iff_forall Y _).1 le_rfl l

theorem retraction_zero : C.exists_embedding_tensor_retraction 0 = C.e := C.retraction_of_witness C.zero_base_change C.reindex_auxiliary_polynomial.2.1

theorem size_zero_1 : C.size 0 = 0 := by
  refine le_antisymm ?_ zero_le'
  rw [size_le_iff_forall, retraction_zero]
  intro l
  simp

theorem projective_point_field_condition.eq_zero_of_size_eq_zero {Y : S.G.FieldValuedPoint S.E} (h : C.projective_point_field_condition Y) (h0 : C.size Y = 0) : Y = 0 := by
  obtain ⟨hY, -⟩ := h.is_unit_of_invertible_change
  have he : C.exists_embedding_tensor_retraction Y = C.e := by
    funext l
    have hl := (C.size_le_iff_forall Y 0).1 h0.le l
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm hl zero_le'))
  rw [he] at hY
  exact hY.ext C.zero_base_change

theorem point_condition_of_congruent_zero {u : S.G.FieldValuedPoint S.E} (h : S.congruent_mod_valuation O u 0) : C.projective_point_field_condition u := by
  obtain ⟨x, y, hx, hy, ⟨h_loc_13692, o', -, h_arg_2222⟩, hxy⟩ := h
  obtain ⟨c, -, rfl⟩ := C.zero_base_change.exists_nonzero_smul_of_common_image hy
  have he : ∀ l, O.valuation (C.e l) ≤ 1 := fun l => (O.valuation_le_one_iff _).2 (C.integral l)
  have hxl : ∀ l, O.valuation (x l) ≤ 1 := fun l => (O.valuation_le_one_iff _).2 (h_loc_13692 l)
  have h_loc_15568 : C.e C.o = 1 := C.reindex_auxiliary_polynomial.2.1
  have hdiff : ∀ l, O.valuation (x l - c * C.e l) < 1 := fun l => by simpa using hxy l
  have hc : 1 ≤ O.valuation c := by
    by_contra hc
    push_neg at hc
    have h1 : O.valuation (c * C.e o') < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (he o')) hc
    have h2 : O.valuation (x o') < 1 :=
      calc O.valuation (x o') = O.valuation ((x o' - c * C.e o') + c * C.e o') := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ < 1 := max_lt (hdiff o') h1
    exact h2.ne h_arg_2222
  have co_mul_vec_eq_map_of_real_mul_vec : O.valuation (x C.o - c) < 1 := by simpa [h_loc_15568] using hdiff C.o
  have hxo : O.valuation (x C.o) = 1 := by
    have hxc : O.valuation (x C.o) = O.valuation c :=
      calc O.valuation (x C.o) = O.valuation ((x C.o - c) + c) := by congr 1; ring
        _ = O.valuation c := Valuation.map_add_eq_of_lt_right _ (lt_of_lt_of_le co_mul_vec_eq_map_of_real_mul_vec hc)
    exact le_antisymm (hxl _) (hxc ▸ hc)
  have hx0 : x C.o ≠ 0 := fun h0 => by simp [h0] at hxo
  refine ⟨(x C.o)⁻¹ • x, hx.smul (inv_ne_zero hx0), by simp [hx0], fun l => ?_⟩
  have local_valuation_transfer_of_variable_family : ((x C.o)⁻¹ • x) l - C.e l = (x C.o)⁻¹ * ((x l - c * C.e l) - (x C.o - c) * C.e l) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [local_valuation_transfer_of_variable_family, map_mul, map_inv₀, hxo, inv_one, one_mul]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hdiff l) ?_)
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (he l)) co_mul_vec_eq_map_of_real_mul_vec

theorem projective_point_field_condition.local_data_add_nsmul {Q : S.G.FieldValuedPoint S.E} (h : C.projective_point_field_condition Q) (m : ℕ) : C.projective_point_field_condition (m • Q) ∧
    ∀ l, O.valuation (C.exists_embedding_tensor_retraction (m • Q) l - C.e l - m * (C.exists_embedding_tensor_retraction Q l - C.e l)) ≤ C.size Q * C.size Q := by
  obtain ⟨hQ, h_loc_1754⟩ := h.is_unit_of_invertible_change
  have hs := h.size_lt_one
  have uniform_points_of_field_descent : ∀ l, O.valuation (C.exists_embedding_tensor_retraction Q l - C.e l) ≤ C.size Q := (C.size_le_iff_forall Q _).1 le_rfl
  have hss : C.size Q * C.size Q ≤ C.size Q := mul_le_of_le_one_left' hs.le
  induction m with
  | zero =>
    rw [zero_nsmul, C.retraction_zero]
    refine ⟨⟨C.e, C.zero_base_change, C.reindex_auxiliary_polynomial.2.1, fun l => by simp⟩, fun l => by simp⟩
  | succ m ih =>
    obtain ⟨hm, hml⟩ := ih
    obtain ⟨hM, h_loc_189⟩ := hm.is_unit_of_invertible_change
    have wed_100 : O.valuation (m : S.E) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O m)
    have hx : ∀ l, O.valuation (C.exists_embedding_tensor_retraction (m • Q) l - C.e l) ≤ C.size Q := fun l =>
      calc O.valuation (C.exists_embedding_tensor_retraction (m • Q) l - C.e l)
          = O.valuation ((C.exists_embedding_tensor_retraction (m • Q) l - C.e l - m * (C.exists_embedding_tensor_retraction Q l - C.e l)) +
              m * (C.exists_embedding_tensor_retraction Q l - C.e l)) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ C.size Q := max_le ((hml l).trans hss)
            (by rw [map_mul]; exact (mul_le_of_le_one_left' wed_100).trans (uniform_points_of_field_descent l))
    obtain ⟨z, hz, h_ne_208, h_le_1280⟩ := C.add (m • Q) Q _ _ (C.size Q) (C.size Q) hM hQ h_loc_189 h_loc_1754 hs hs hx uniform_points_of_field_descent
    rw [succ_nsmul, C.retraction_of_witness hz h_ne_208]
    refine ⟨⟨z, hz, h_ne_208, fun l => ?_⟩, fun l => ?_⟩
    · refine lt_of_le_of_lt ?_ hs
      calc O.valuation (z l - C.e l)
          = O.valuation ((z l - C.exists_embedding_tensor_retraction (m • Q) l - C.exists_embedding_tensor_retraction Q l + C.e l) +
              ((C.exists_embedding_tensor_retraction (m • Q) l - C.e l) + (C.exists_embedding_tensor_retraction Q l - C.e l))) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ C.size Q := max_le ((h_le_1280 l).trans hss)
            ((Valuation.map_add _ _ _).trans (max_le (hx l) (uniform_points_of_field_descent l)))
    · push_cast
      calc O.valuation (z l - C.e l - (m + 1) * (C.exists_embedding_tensor_retraction Q l - C.e l))
          = O.valuation ((z l - C.exists_embedding_tensor_retraction (m • Q) l - C.exists_embedding_tensor_retraction Q l + C.e l) +
              (C.exists_embedding_tensor_retraction (m • Q) l - C.e l - m * (C.exists_embedding_tensor_retraction Q l - C.e l))) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le (h_le_1280 l) (hml l)

theorem projective_point_field_condition.size_nsmul_le_max_mul {Q : S.G.FieldValuedPoint S.E} (h : C.projective_point_field_condition Q) (m : ℕ) :
    C.size (m • Q) ≤ max (O.valuation (m : S.E)) (C.size Q) * C.size Q := by
  obtain ⟨-, hml⟩ := AnalyticLocalSection.projective_point_field_condition.local_data_add_nsmul C h m
  rw [size_le_iff_forall]
  intro l
  have uniform_points_of_field_descent := (C.size_le_iff_forall Q _).1 le_rfl l
  calc O.valuation (C.exists_embedding_tensor_retraction (m • Q) l - C.e l)
      = O.valuation ((C.exists_embedding_tensor_retraction (m • Q) l - C.e l - m * (C.exists_embedding_tensor_retraction Q l - C.e l)) +
          m * (C.exists_embedding_tensor_retraction Q l - C.e l)) := by congr 1; ring
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ ≤ _ := max_le ((hml l).trans (mul_le_mul' (le_max_right _ _) le_rfl))
        (by rw [map_mul]; exact mul_le_mul' (le_max_left _ _) uniform_points_of_field_descent)

end AnalyticLocalSection
end Corollaries_1.LogCotangent_1.cone_polynomial_condition_2
