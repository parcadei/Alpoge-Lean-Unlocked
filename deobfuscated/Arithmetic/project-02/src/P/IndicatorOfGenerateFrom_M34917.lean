module
public import P.Value_M26443
public import P.AnalyticGroupCoordinatesAtOne_M09964

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField AbcStatement_1 Polynomial
open scoped Polynomial.Bivariate

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]

def eval_section_pair (x y : ∀ o, K o) (o : Ω) : (compatible_sections_subring F H)[X][Y] →+* K o :=
  (aevalAeval (x o) (y o) : (F o)[X][Y] →ₐ[F o] K o).toRingHom.comp
    (mapRingHom (mapRingHom (compatible_sections_subring.value_1 o)))

theorem eval_section_eq_aeval_aeval (x y : ∀ o, K o) (o : Ω) (P : (compatible_sections_subring F H)[X][Y]) :
    eval_section_pair x y o P = aevalAeval (x o) (y o) (P.map (mapRingHom (compatible_sections_subring.value_1 o))) := rfl

variable (F H) in
def pair_generated_subring (x y : ∀ o, K o) : Subring (∀ o, K o) where
  carrier := {w | ∃ P Q : (compatible_sections_subring F H)[X][Y], ∀ o,
    eval_section_pair x y o Q ≠ 0 ∧ w o * eval_section_pair x y o Q = eval_section_pair x y o P}
  zero_mem' := ⟨0, 1, fun o => by simp⟩
  one_mem' := ⟨1, 1, fun o => by simp⟩
  neg_mem' := fun ⟨P, Q, h⟩ => ⟨-P, Q, fun o => ⟨(h o).1, by simp [(h o).2]⟩⟩
  mul_mem' := fun ⟨P, Q, h⟩ ⟨P', Q', h'⟩ => ⟨P * P', Q * Q', fun o =>
    ⟨by rw [map_mul]; exact mul_ne_zero (h o).1 (h' o).1, by
      rw [map_mul, map_mul, ← (h o).2, ← (h' o).2, Pi.mul_apply]; ring⟩⟩
  add_mem' := fun ⟨P, Q, h⟩ ⟨P', Q', h'⟩ => ⟨P * Q' + P' * Q, Q * Q', fun o =>
    ⟨by rw [map_mul]; exact mul_ne_zero (h o).1 (h' o).1, by
      rw [map_add, map_mul, map_mul, map_mul, ← (h o).2, ← (h' o).2, Pi.add_apply]; ring⟩⟩

namespace pair_generated_subring

variable {x y : ∀ o, K o}

theorem valuation_base_change_of_order_one {w : ∀ o, K o} : w ∈ pair_generated_subring F H x y ↔ ∃ P Q : (compatible_sections_subring F H)[X][Y], ∀ o,
    eval_section_pair x y o Q ≠ 0 ∧ w o * eval_section_pair x y o Q = eval_section_pair x y o P := Iff.rfl

@[simp] theorem eval_section_pair_const (o : Ω) (c : compatible_sections_subring F H) :
    eval_section_pair x y o (C (C c)) = algebraMap (F o) (K o) (c.1 o) := by
  simp [eval_section_eq_aeval_aeval]

@[simp] theorem eval_section_pair_first (o : Ω) : eval_section_pair (F := F) (H := H) x y o (C X) = x o := by
  simp [eval_section_eq_aeval_aeval]

@[simp] theorem eval_section_pair_second (o : Ω) : eval_section_pair (F := F) (H := H) x y o X = y o := by
  simp [eval_section_eq_aeval_aeval]

private def ind_100 (p : Ω → Prop) [DecidablePred p] : compatible_sections_subring F H :=
  ⟨fun o => if p o then 1 else 0, compatible_sections_subring.mem_compatible_sections_of_piecewise (fun _ : Unit => 1) fun o => by
    by_cases h : p o <;> simp [h]⟩

private theorem eval_section_pair_indicator (p : Ω → Prop) [DecidablePred p] (o : Ω) :
    eval_section_pair x y o (C (C (ind_100 (F := F) (H := H) p))) = if p o then 1 else 0 := by
  by_cases h : p o <;> simp [ind_100, h]

private theorem polynomial_hom_mem_subring {R A : Type*} [Ring R] [CommRing A] (S : Subring R) (f : A[X] →+* R)
    (hC : ∀ a, f (C a) ∈ S) (hX : f X ∈ S) (p : A[X]) : f p ∈ S := by
  induction p using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul]; exact mul_mem h hX

theorem eval_mem_of_sup_inf_closed (P : (compatible_sections_subring F H)[X][Y]) : (fun o => eval_section_pair x y o P) ∈ pair_generated_subring F H x y :=
  ⟨P, 1, fun o => by simp⟩

theorem algebra_map_mem_of_abs_le_one (c : compatible_sections_subring F H) :
    (fun o => algebraMap (F o) (K o) (c.1 o)) ∈ pair_generated_subring F H x y := by
  simpa using eval_mem_of_sup_inf_closed (x := x) (y := y) (C (C c))

private theorem indicator_mem_pair_generated_subring (p : Ω → Prop) [DecidablePred p] :
    (fun o => if p o then (1 : K o) else 0) ∈ pair_generated_subring F H x y := by
  convert eval_mem_of_sup_inf_closed (x := x) (y := y) (C (C (ind_100 (F := F) (H := H) p))) using 1
  exact funext fun o => (eval_section_pair_indicator p o).symm

theorem smul_mem_of_projector_data (c : compatible_sections_subring F H) {w : ∀ o, K o} (hw : w ∈ pair_generated_subring F H x y) :
    (fun o => c.1 o • w o) ∈ pair_generated_subring F H x y := by
  convert mul_mem (algebra_map_mem_of_abs_le_one c) hw using 1
  exact funext fun o => Algebra.smul_def _ _

theorem left_mem_pair_generated_subring : x ∈ pair_generated_subring F H x y := by
  simpa using eval_mem_of_sup_inf_closed (F := F) (H := H) (x := x) (y := y) (C X)

theorem right_mem_pair_generated_subring : y ∈ pair_generated_subring F H x y := by
  simpa using eval_mem_of_sup_inf_closed (F := F) (H := H) (x := x) (y := y) X

theorem inv_mem_of_residue_ne_zero {w : ∀ o, K o} (hw : w ∈ pair_generated_subring F H x y) :
    (fun o => (w o)⁻¹) ∈ pair_generated_subring F H x y := by
  classical
  obtain ⟨P, Q, h⟩ := hw
  set e := C (C (ind_100 (F := F) (H := H) fun o => w o = 0))
  refine ⟨(1 - e) * Q, P + e, fun o => ?_⟩
  have he : eval_section_pair x y o e = if w o = 0 then 1 else 0 := eval_section_pair_indicator _ o
  have hP := (h o).2
  by_cases hwo : w o = 0
  · have h_loc_10913 : eval_section_pair x y o P = 0 := by rw [← hP, hwo, zero_mul]
    simp [he, hwo, h_loc_10913]
  · have h_loc_10913 : eval_section_pair x y o P ≠ 0 := hP ▸ mul_ne_zero hwo (h o).1
    simp only [map_add, map_mul, map_sub, map_one, he, hwo, ↓reduceIte, sub_zero, add_zero, one_mul]
    exact ⟨h_loc_10913, by rw [← hP, ← mul_assoc, inv_mul_cancel₀ hwo, one_mul]⟩

theorem local_integrality_bound {w w' : ∀ o, K o} (hw : w ∈ pair_generated_subring F H x y) (hw' : w' ∈ pair_generated_subring F H x y) :
    (fun o => w o / w' o) ∈ pair_generated_subring F H x y := by
  convert mul_mem hw (inv_mem_of_residue_ne_zero hw') using 1
  exact funext fun o => div_eq_mul_inv _ _

theorem eval_pair_mem_generated_subring {u v : ∀ o, K o} (hu : u ∈ pair_generated_subring F H x y) (wed_100 : v ∈ pair_generated_subring F H x y)
    (P : (compatible_sections_subring F H)[X][Y]) : (fun o => eval_section_pair u v o P) ∈ pair_generated_subring F H x y := by
  let f : (compatible_sections_subring F H)[X][Y] →+* ∀ o, K o := RingHom.pi fun o => eval_section_pair u v o
  refine polynomial_hom_mem_subring _ f (fun p => polynomial_hom_mem_subring _ (f.comp C) (fun c => ?_) ?_ p) ?_ P
  · show (fun o => eval_section_pair u v o (C (C c))) ∈ _
    simpa using algebra_map_mem_of_abs_le_one (x := x) (y := y) c
  · show (fun o => eval_section_pair u v o (C X)) ∈ _
    simpa using hu
  · show (fun o => eval_section_pair u v o X) ∈ _
    simpa using wed_100

theorem mul_vec_coordinate_norm_le {u v : ∀ o, K o} (hu : u ∈ pair_generated_subring F H x y) (wed_100 : v ∈ pair_generated_subring F H x y) :
    pair_generated_subring F H u v ≤ pair_generated_subring F H x y := by
  rintro w ⟨P, Q, h⟩
  have hw : w = fun o => eval_section_pair u v o P / eval_section_pair u v o Q :=
    funext fun o => eq_div_of_mul_eq (h o).1 (h o).2
  rw [hw]
  exact local_integrality_bound (eval_pair_mem_generated_subring hu wed_100 P) (eval_pair_mem_generated_subring hu wed_100 Q)

theorem diagonal_mem_generated_subring {α : Type*} [Finite α] (w : α → ∀ o, K o) (hw : ∀ a, w a ∈ pair_generated_subring F H x y)
    (c : Ω → α) : (fun o => w (c o) o) ∈ pair_generated_subring F H x y := by
  classical
  obtain ⟨_⟩ := nonempty_fintype α
  have h : (fun o => w (c o) o) = ∑ a, (fun o => if c o = a then (1 : K o) else 0) * w a := by
    funext o
    simp [Finset.sum_apply, ite_mul]
  rw [h]
  exact sum_mem fun a _ => mul_mem (indicator_mem_pair_generated_subring fun o => c o = a) (hw a)

theorem exists_common_denominator_of_log_height {α : Type*} [Finite α] (w : α → ∀ o, K o)
    (hw : ∀ a, w a ∈ pair_generated_subring F H x y) :
    ∃ (P : α → (compatible_sections_subring F H)[X][Y]) (Q : (compatible_sections_subring F H)[X][Y]), ∀ o,
      eval_section_pair x y o Q ≠ 0 ∧ ∀ a, w a o * eval_section_pair x y o Q = eval_section_pair x y o (P a) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype α
  choose P Q h using fun a => valuation_base_change_of_order_one.mp (hw a)
  refine ⟨fun a => P a * ∏ b ∈ Finset.univ.erase a, Q b, ∏ b, Q b, fun o =>
    ⟨by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun b _ => (h b o).1, fun a => ?_⟩⟩
  rw [map_mul, map_prod, map_prod, ← (h a o).2,
    ← Finset.mul_prod_erase Finset.univ (fun b => eval_section_pair x y o (Q b)) (Finset.mem_univ a), mul_assoc]

end pair_generated_subring

end w_arith.scalar_extension_condition_1
