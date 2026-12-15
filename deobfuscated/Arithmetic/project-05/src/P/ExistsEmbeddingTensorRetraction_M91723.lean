module
public import P.ExistsChartForParameterFiber_M04861

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace PolynomialComposition_4
variable {k : Type} [Field k] {t : ℕ}

def block_index_2 (i : Fin t) : Fin (t + t + 1) := (Fin.castAdd t i).succ

def double_index_embedding (i : Fin t) : Fin (t + t + 1) := (Fin.natAdd t i).succ

theorem double_block_index_cases (l : Fin (t + t + 1)) : l = 0 ∨ (∃ i, l = block_index_2 i) ∨ ∃ i, l = double_index_embedding i := by
  induction l using Fin.cases with
  | zero => exact Or.inl rfl
  | succ j =>
    induction j using Fin.addCases with
    | left i => exact Or.inr (Or.inl ⟨i, rfl⟩)
    | right i => exact Or.inr (Or.inr ⟨i, rfl⟩)

@[simp] theorem block_index_ne_zero (i : Fin t) : block_index_2 i ≠ 0 := Fin.succ_ne_zero _
@[simp] theorem double_index_embedding_ne_zero (i : Fin t) : double_index_embedding i ≠ 0 := Fin.succ_ne_zero _

theorem ext_double_index {α : Type} {f g : Fin (t + t + 1) → α} (h0 : f 0 = g 0) (hu : ∀ i, f (block_index_2 i) = g (block_index_2 i))
    (wed_100 : ∀ i, f (double_index_embedding i) = g (double_index_embedding i)) : f = g := by
  funext l
  rcases double_block_index_cases l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  exacts [h0, hu i, wed_100 i]

def exists_embedding_tensor_retraction {L : Type} [Field L] (w : Fin t → Lˣ) : Fin (t + t + 1) → L :=
  Fin.cons 1 (Fin.append (fun i => (w i : L)) fun i => ((w i)⁻¹ : Lˣ))

section coords
variable {L : Type} [Field L] (w : Fin t → Lˣ)
@[simp] theorem retraction_zero : exists_embedding_tensor_retraction w 0 = 1 := rfl
@[simp] theorem retraction_block_index (i : Fin t) : exists_embedding_tensor_retraction w (block_index_2 i) = w i := by
  simp [exists_embedding_tensor_retraction, block_index_2]
@[simp] theorem retraction_double_index (i : Fin t) : exists_embedding_tensor_retraction w (double_index_embedding i) = ((w i : L))⁻¹ := by
  simp only [exists_embedding_tensor_retraction, double_index_embedding, Fin.cons_succ, Fin.append_right, Units.val_inv_eq_inv_val]
end coords

def swap : Fin (t + t + 1) → Fin (t + t + 1) :=
  Fin.cons (0 : Fin (t + t + 1)) (Fin.append (fun i => double_index_embedding i) fun i => block_index_2 i : Fin (t + t) → Fin (t + t + 1))

@[simp] theorem swap_zero : swap (0 : Fin (t + t + 1)) = 0 := rfl
@[simp] theorem swap_block_index (i : Fin t) : swap (block_index_2 i) = double_index_embedding i := by simp [swap, block_index_2]
@[simp] theorem swap_double_index (i : Fin t) : swap (double_index_embedding i) = block_index_2 i := by
  simp only [swap, double_index_embedding, Fin.cons_succ, Fin.append_right]

variable (k t)

def equations : Fin t → MvPolynomial (Fin (t + t + 1)) k :=
  fun i => X (block_index_2 i) * X (double_index_embedding i) - X 0 ^ 2

theorem homogeneous_equations : Homogeneous_1 (equations k t) := fun _ =>
  ⟨2, ((isHomogeneous_X k _).mul (isHomogeneous_X k _)).sub ((isHomogeneous_X k _).pow 2)⟩

def index_neighborhood (b : Fin (t + t + 1)) : Finset (Fin (t + t + 1)) := if b = 0 then ∅ else Finset.univ

def coeff (a : Fin t) (b l : Fin (t + t + 1)) : MvPolynomial (Fin (t + t + 1)) k :=
  if l = block_index_2 a then (if b = 0 then X (double_index_embedding a) else X b) else if l = 0 then -X b else 0

variable {k t}

theorem index_neighborhood_empty_iff {b : Fin (t + t + 1)} : index_neighborhood t b = ∅ ↔ b = 0 := by
  unfold index_neighborhood
  split_ifs with h
  · simp [h]
  · exact ⟨fun h' => absurd h' Finset.univ_nonempty.ne_empty, fun h' => absurd h' h⟩

theorem interior_iff_first_ne_zero {L : Type} [Field L] {x : Fin (t + t + 1) → L} : Interior_1 (index_neighborhood t) x ↔ x 0 ≠ 0 := by
  refine ⟨fun ⟨o, ho, h⟩ => ?_, fun h => ⟨0, index_neighborhood_empty_iff.2 rfl, h⟩⟩
  rwa [index_neighborhood_empty_iff.1 ho] at h

section values
variable {L : Type} [Field L] [Algebra k L] {x : Fin (t + t + 1) → L}

theorem aeval_equations (i : Fin t) :
    aeval x (equations k t i) = x (block_index_2 i) * x (double_index_embedding i) - x 0 ^ 2 := by
  simp [equations]

theorem coordinate_ne_zero_of_equations (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 ≠ 0) (l : Fin (t + t + 1)) : x l ≠ 0 := by
  rcases double_block_index_cases l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact h0
  · intro h
    have := hx i
    rw [aeval_equations, h, zero_mul, zero_sub, neg_eq_zero] at this
    exact h0 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · intro h
    have := hx i
    rw [aeval_equations, h, mul_zero, zero_sub, neg_eq_zero] at this
    exact h0 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem log_value_eq_sub_ratios (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 ≠ 0) (a : Fin t) (b : Fin (t + t + 1))
    (hb : x b ≠ 0) (y : Fin (t + t + 1) → L) :
    logValue_1 1 (coeff k t a b) (index_neighborhood t b) b x y = y (block_index_2 a) / x (block_index_2 a) - y 0 / x 0 := by
  have hu := coordinate_ne_zero_of_equations hx h0 (block_index_2 a)
  have he := hx a
  rw [aeval_equations] at he
  have hu0 : (0 : Fin (t + t + 1)) ≠ block_index_2 a := (block_index_ne_zero a).symm
  unfold logValue_1
  rw [Fintype.sum_eq_add (block_index_2 a) 0 (block_index_ne_zero a) fun l hl => by simp [coeff, hl.1, hl.2]]
  by_cases analytic_polynomial_condition_of_special_linear : b = 0
  · subst analytic_polynomial_condition_of_special_linear
    simp only [coeff, if_true, index_neighborhood, Finset.notMem_empty, if_false, hu0, aeval_X, map_neg]
    have wed_100 : x (double_index_embedding a) = x 0 ^ 2 / x (block_index_2 a) := by
      rw [eq_div_iff hu]
      linear_combination he
    rw [wed_100]
    field_simp
    ring
  · simp only [coeff, analytic_polynomial_condition_of_special_linear, hu0, if_true, if_false, index_neighborhood, Finset.mem_univ, aeval_X, map_neg]
    field_simp
    ring

end values

variable (k t) in
abbrev filtered_piece_le_homogeneous_image : HomogeneousCoefficientSystem (equations k t) where
  M := 1
  g := t
  c := coeff k t
  Λ := index_neighborhood t
  homogeneous a b l := by
    unfold coeff
    split_ifs
    exacts [isHomogeneous_X k _, isHomogeneous_X k _, (isHomogeneous_X k _).neg, isHomogeneous_zero _ _ _]
  unit _ _ _ x hx hi _ _ l _ := coordinate_ne_zero_of_equations hx (interior_iff_first_ne_zero.1 hi) l
  split_coordinate_poly _ _ _ x hx hi a b hb := by
    have h0 := interior_iff_first_ne_zero.1 hi
    rw [log_value_eq_sub_ratios hx h0 a b hb, div_self (coordinate_ne_zero_of_equations hx h0 _), div_self h0, sub_self]
  glue _ _ _ x y hxy hi a b b' hb hb' := by
    have hx : ∀ i, aeval x (equations k t i) = 0 := fun i => (hxy.2 i).1
    have h0 := interior_iff_first_ne_zero.1 hi
    rw [log_value_eq_sub_ratios hx h0 a b hb, log_value_eq_sub_ratios hx h0 a b' hb']


section points
variable {L : Type} [Field L] [Algebra k L]

theorem aeval_equations_eq_zero (w : Fin t → Lˣ) (i : Fin t) : aeval (exists_embedding_tensor_retraction w) (equations k t i) = 0 := by
  simp [aeval_equations]

theorem exists_unit_coordinates {x : Fin (t + t + 1) → L} (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 = 1) :
    ∃ w : Fin t → Lˣ, x = exists_embedding_tensor_retraction w := by
  have eva_108 := coordinate_ne_zero_of_equations hx (by rw [h0]; exact one_ne_zero)
  refine ⟨fun i => Units.mk0 _ (eva_108 (block_index_2 i)), ext_double_index (by simp [h0]) (fun i => by simp) fun i => ?_⟩
  have := hx i
  rw [aeval_equations, h0, one_pow, sub_eq_zero] at this
  rw [retraction_double_index, Units.val_mk0]
  exact eq_inv_of_mul_eq_one_right this

theorem torus_coordinates_injective : Function.Injective (exists_embedding_tensor_retraction (t := t) (L := L)) := fun w w' h =>
  funext fun i => Units.ext (by simpa using congrFun h (block_index_2 i))

theorem normalized_point_iff_equations {o : Fin (t + t + 1)} {x : Fin (t + t + 1) → L} :
    (filtered_piece_le_homogeneous_image k t).projective_chart_condition_1 o x ↔ o = 0 ∧ x 0 = 1 ∧ ∀ i, aeval x (equations k t i) = 0 := by
  refine ⟨fun ⟨ho, h1, h2⟩ => ?_, ?_⟩
  · obtain rfl := index_neighborhood_empty_iff.1 ho
    exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨index_neighborhood_empty_iff.2 rfl, h1, h2⟩

variable (k) in
theorem exists_compatible_field_point_2 (w : Fin t → Lˣ) : ∃ P : (filtered_piece_le_homogeneous_image k t).FieldValuedPoint L, P.BaseChangeCompatibility (exists_embedding_tensor_retraction w) :=
  HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (homogeneous_equations k t) (aeval_equations_eq_zero w) (interior_iff_first_ne_zero.2 (by simp))

variable (k) in
def toFieldValuedPoint (w : Fin t → Lˣ) : (filtered_piece_le_homogeneous_image k t).FieldValuedPoint L := (exists_compatible_field_point_2 k w).choose

variable (k) in
theorem unit_point_base_change_compatibility (w : Fin t → Lˣ) : (toFieldValuedPoint k w).BaseChangeCompatibility (exists_embedding_tensor_retraction w) := (exists_compatible_field_point_2 k w).choose_spec

theorem eq_canonical_of_first_eq_one {P : (filtered_piece_le_homogeneous_image k t).FieldValuedPoint L} {w : Fin t → Lˣ} {x : Fin (t + t + 1) → L}
    (hw : P.BaseChangeCompatibility (exists_embedding_tensor_retraction w)) (hx : P.BaseChangeCompatibility x) (h0 : x 0 = 1) : x = exists_embedding_tensor_retraction w := by
  obtain ⟨c, -, rfl⟩ := hw.exists_nonzero_smul_of_common_image hx
  have hc : c = 1 := by simpa using h0
  simp [hc]

variable (k) in
theorem bijective_of_empty_smooth_coordinates : Function.Bijective (toFieldValuedPoint k (t := t) (L := L)) := by
  refine ⟨fun w w' h => ?_, fun P => ?_⟩
  · have h' : (toFieldValuedPoint k w).BaseChangeCompatibility (exists_embedding_tensor_retraction w') := by rw [h]; exact unit_point_base_change_compatibility k w'
    exact (torus_coordinates_injective (eq_canonical_of_first_eq_one (unit_point_base_change_compatibility                      k w) h' (by simp))).symm
  · obtain ⟨o, x, hx, hP⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates (homogeneous_equations k t) P
    obtain ⟨rfl, h0, he⟩ := normalized_point_iff_equations.1 hx
    obtain ⟨w, rfl⟩ := exists_unit_coordinates he h0
    exact ⟨w, (unit_point_base_change_compatibility k w).ext hP⟩

variable (k L) in
def field_valued_point_equiv : (filtered_piece_le_homogeneous_image k t).FieldValuedPoint L ≃ Additive (Fin t → Lˣ) :=
  (Equiv.ofBijective _ (bijective_of_empty_smooth_coordinates k)).symm.trans Additive.ofMul

theorem field_point_equiv_symm_apply (w : Fin t → Lˣ) : (field_valued_point_equiv k L).symm (.ofMul w) = toFieldValuedPoint k w := rfl

theorem point_retraction_base_change (P : (filtered_piece_le_homogeneous_image k t).FieldValuedPoint L) : P.BaseChangeCompatibility (exists_embedding_tensor_retraction (Additive.toMul (field_valued_point_equiv k L P))) := by
  have h := unit_point_base_change_compatibility k (Additive.toMul (field_valued_point_equiv k L P))
  rwa [← field_point_equiv_symm_apply, ofMul_toMul, Equiv.symm_apply_apply] at h

theorem point_equiv_eq_iff_compatible {P : (filtered_piece_le_homogeneous_image k t).FieldValuedPoint L} {w : Fin t → Lˣ} :
    field_valued_point_equiv k L P = .ofMul w ↔ P.BaseChangeCompatibility (exists_embedding_tensor_retraction w) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [h] using point_retraction_base_change P
  · rw [Equiv.apply_eq_iff_eq_symm_apply, field_point_equiv_symm_apply]
    exact ((unit_point_base_change_compatibility k w).ext h).symm

variable (k L) in
def field_point_add_comm_group : AddCommGroup ((filtered_piece_le_homogeneous_image k t).FieldValuedPoint L) := (field_valued_point_equiv k L).addCommGroup

theorem torus_coordinates_div (w w' : Fin t → Lˣ) : (fun l => exists_embedding_tensor_retraction w l * exists_embedding_tensor_retraction w' (swap l)) = exists_embedding_tensor_retraction (w / w') :=
  ext_double_index (by simp) (fun i => by simp [div_eq_mul_inv]) fun i => by simp [div_eq_mul_inv, mul_comm]

theorem point_derivation_restrict (w : Fin t → Lˣ) (a : Fin t) (D : Derivation k L L) :
    (filtered_piece_le_homogeneous_image k t).value_1 a 0 (exists_embedding_tensor_retraction w) D = (w a : L)⁻¹ * D (w a) := by
  have hu0 : (0 : Fin (t + t + 1)) ≠ block_index_2 a := (block_index_ne_zero a).symm
  show ∑ l, aeval (exists_embedding_tensor_retraction w) (coeff k t a 0 l) * D (exists_embedding_tensor_retraction w l) = _
  rw [Fintype.sum_eq_add (block_index_2 a) 0 (block_index_ne_zero a) fun l hl => by simp [coeff, hl.1, hl.2]]
  simp [coeff, hu0]

theorem log_derivation_div (D : Derivation k L L) {p q : L} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p / q)⁻¹ * D (p / q) = p⁻¹ * D p - q⁻¹ * D q := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

end points

variable (k t) in
def coordinate_law (_ : Fin 1) (l : Fin (t + t + 1)) : MvPolynomial (Fin (t + t + 1) ⊕ Fin (t + t + 1)) k :=
  X (Sum.inl l) * X (Sum.inr (swap l))

variable (k t) in
def torus_projective_addition_laws : (filtered_piece_le_homogeneous_image k t).CompleteProjectiveAdditionLaws where
  group L _ _ := field_point_add_comm_group k L
  n := 1
  law := coordinate_law k t
  complete L _ _ P Q x y hP hQ := by
    refine ⟨0, 0, ?_⟩
    simp only [coordinate_law, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, swap_zero]
    exact mul_ne_zero (interior_iff_first_ne_zero.1 hP.interior_of_base_change) (interior_iff_first_ne_zero.1 hQ.interior_of_base_change)
  sound L _ _ P Q x y hP hQ j _ _ := by
    obtain ⟨c, hc, rfl⟩ := (point_retraction_base_change P).exists_nonzero_smul_of_common_image hP
    obtain ⟨d, hd, rfl⟩ := (point_retraction_base_change Q).exists_nonzero_smul_of_common_image hQ
    have h : (fun l => aeval (Sum.elim (c • exists_embedding_tensor_retraction (Additive.toMul (field_valued_point_equiv k L P)))
        (d • exists_embedding_tensor_retraction (Additive.toMul (field_valued_point_equiv k L Q)))) (coordinate_law k t j l)) =
        (c * d) • exists_embedding_tensor_retraction (Additive.toMul (field_valued_point_equiv k L P) / Additive.toMul (field_valued_point_equiv k L Q)) := by
      rw [← torus_coordinates_div]
      funext l
      simp only [coordinate_law, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h]
    exact (unit_point_base_change_compatibility k _).smul (mul_ne_zero hc hd)
  invariant L _ _ P Q x y z o o' h_arg_10390 hP hQ hz hx hy bounded_integral_weighted_coeff a D := by
    obtain ⟨rfl, hx0, -⟩ := normalized_point_iff_equations.1 hx
    obtain ⟨rfl, hy0, -⟩ := normalized_point_iff_equations.1 hy
    obtain ⟨rfl, h_loc_8439, -⟩ := normalized_point_iff_equations.1 bounded_integral_weighted_coeff
    have hR : ((field_point_add_comm_group k L).sub P Q).BaseChangeCompatibility
        (exists_embedding_tensor_retraction (Additive.toMul (field_valued_point_equiv k L P) / Additive.toMul (field_valued_point_equiv k L Q))) := unit_point_base_change_compatibility k _
    rw [eq_canonical_of_first_eq_one (point_retraction_base_change P) hP hx0, eq_canonical_of_first_eq_one (point_retraction_base_change Q) hQ hy0,
      eq_canonical_of_first_eq_one hR hz h_loc_8439]
    rw [point_derivation_restrict, point_derivation_restrict, point_derivation_restrict]
    simp only [Pi.div_apply, Units.val_div_eq_div_val]
    exact log_derivation_div D (Units.ne_zero _) (Units.ne_zero _)

theorem torus_integral_subset_monomials : (filtered_piece_le_homogeneous_image k t).IntegralSubsetMonomials := by
  intro L _ _ o x hx D hD l
  obtain ⟨rfl, h0, he⟩ := normalized_point_iff_equations.1 hx
  obtain ⟨w, rfl⟩ := exists_unit_coordinates he h0
  have hu : ∀ i, D (w i : L) = 0 := fun i => by
    have h := hD i
    rw [point_derivation_restrict] at h
    simpa using h
  rcases double_block_index_cases l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp
  · simp [hu]
  · simp [Derivation.leibniz_inv, hu]

theorem torus_image_closed : (filtered_piece_le_homogeneous_image k t).Closed_1 := by
  intro L _ _ o x hx a D D'
  obtain ⟨rfl, h0, he⟩ := normalized_point_iff_equations.1 hx
  obtain ⟨w, rfl⟩ := exists_unit_coordinates he h0
  simp only [point_derivation_restrict, Derivation.leibniz, Derivation.leibniz_inv, Derivation.commutator_apply, smul_eq_mul]
  ring

end PolynomialComposition_4

open PolynomialComposition_4 in
theorem exists_point_equiv_units (k : Type) [Field k] (t : ℕ) :
    ∃ G : (filtered_piece_le_homogeneous_image k t).CompleteProjectiveAdditionLaws, (filtered_piece_le_homogeneous_image k t).IntegralSubsetMonomials ∧ (filtered_piece_le_homogeneous_image k t).Closed_1 ∧
      ∀ (L : Type) [Field L] [Algebra k L], ∃ e : G.FieldValuedPoint L ≃+ Additive (Fin t → Lˣ),
        ∀ P w, e P = .ofMul w ↔ P.BaseChangeCompatibility (exists_embedding_tensor_retraction w) := by
  refine ⟨torus_projective_addition_laws k t, torus_integral_subset_monomials, torus_image_closed, fun L _ _ => ⟨{ field_valued_point_equiv k L with map_add' := ?_ },
    fun P w => point_equiv_eq_iff_compatible⟩⟩
  intro P Q
  exact (field_valued_point_equiv k L).apply_symm_apply _

end Corollaries_1.LogCotangent_1
