import P.ArithmeticFunctionFamilyOfIntertwining_M43175
import P.NormalizedWeightCoordinates_M67296
import P.ExistsBalancingAutomorphism_M40992

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.bounded_affine_hypersurface_realization
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : coefficient_family_condition_1 r} {s : Finset (coefficient_family_condition_1 r)} {col I : Finset (Fin r)} {i : Fin r}
variable {n : ℕ} {g : Fin n → Fin r} {a b k : Fin (n + 1)} {p q : s}

variable (g) in
def scaled_product_le (k : Fin (n + 1)) : coefficient_family_condition_1 r := ∑ i with i.1 < k.1, Pi.single (g i) 1
variable (A ϖ g) in
def exi_103 (m : coefficient_family_condition_1 r) : Finset (Fin (n + 1)) := {k | ∃ l, scaled_product_le g k ⬝ᵥ wt A ϖ m < scaled_product_le g l ⬝ᵥ wt A ϖ m}
variable (s g) in
def ScaleDominates (a b : Fin (n + 1)) : InvolutionPreservingRepresentation s := of fun p q => if q.1 = p.1 + (scaled_product_le g b - scaled_product_le g a) then 1 else 0
variable (s g) in
def pair_indexed_matrix (m : coefficient_family_condition_1 r) : Matrix s (Fin (n + 1)) ℂ := of fun p k => if p.1 = m + scaled_product_le g k then 1 else 0
variable (A ϖ s g) in
def ZeroFreePolydisc {R : Type} [CommRing R] (x : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix s s R := of fun p q =>
  if ∀ j ∉ univ.image g, p.1 j = q.1 j then exi_136 x (exi_103 A ϖ g p) (exi_103 A ϖ g q) else 0
theorem scaled_product_zero : scaled_product_le g 0 = 0 := by simp [scaled_product_le]
theorem partial_sum_succ_sub (i : Fin n) : scaled_product_le g i.succ - scaled_product_le g i.castSucc = Pi.single (g i) 1 := by
  rw [scaled_product_le, scaled_product_le, show univ.filter (fun j : Fin n => j.1 < i.succ.1) = insert i (univ.filter fun j => j.1 < i.castSucc.1) from
    Finset.ext fun j => by simp [Fin.ext_iff]; omega, sum_insert (by simp), add_sub_cancel_right]
theorem partial_sum_sub_eq_zero_off_image : ∀ j ∉ univ.image g, (scaled_product_le g b - scaled_product_le g a) j = 0 := fun j h => by
  simp [scaled_product_le, Pi.single_eq_of_ne fun e : j = g _ => h (e ▸ mem_image_of_mem g (mem_univ _))]
theorem oscillation_bound_congr {m m' : coefficient_family_condition_1 r} (h : ∀ i, wt A ϖ m (g i) = wt A ϖ m' (g i)) : exi_103 A ϖ g m = exi_103 A ϖ g m' := by
  simp only [exi_103, scaled_product_le, sum_dotProduct, single_dotProduct, h]
theorem transpose_scale_dominates : (ScaleDominates s g a b)ᵀ = ScaleDominates s g b a := Matrix.ext fun p q => if_congr (by grind) rfl rfl
theorem diagonal_intertwining {d d' : s → ℂ} (h : ∀ p q : s, q.1 = p.1 + (scaled_product_le g b - scaled_product_le g a) → d q = d' p) :
    ScaleDominates s g a b * diagonal d = diagonal d' * ScaleDominates s g a b := exists_field_containing_roots fun p q n => h p q (ite_ne_right_iff.1 n).1

variable (w : PositiveCartanMatrix A ϖ s col) (c : A.submatrix g g = CartanMatrix.A n)
include w
theorem vector_action_single (i : Fin n) : complex_vector_action A ϖ s col (Pi.single (g i) 1) = ScaleDominates s g i.castSucc i.succ := Matrix.ext fun p q => by
  rw [w.coordinate_action_single_entry, ScaleDominates, partial_sum_succ_sub]; rfl
theorem scale_operator_mem_and_square_zero (h : SplitLieQuotient a b) : ScaleDominates s g a b ∈ local_number_field_estimate A ϖ s col (univ.image g) ∧ ScaleDominates s g a b * ScaleDominates s g a b = 0 := by
  have e := fun i => w.projector_single_of_mem (mem_image_of_mem g (mem_univ i))
  rcases h with h | h
  · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin n, i.castSucc = a ∧ i.succ = b := ⟨⟨a, by omega⟩, rfl, Fin.ext h⟩
    exact vector_action_single w i ▸ ⟨variable_mem_neg_weight (e i), (w.action_transpose_projectors (e i)).2.2⟩
  · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin n, i.castSucc = b ∧ i.succ = a := ⟨⟨b, by omega⟩, rfl, Fin.ext h⟩
    rw [← transpose_scale_dominates, ← transpose_mul, ← vector_action_single w i, (w.action_transpose_projectors (e i)).2.2]
    exact ⟨w.transpose_action_mem_lattice (e i), rfl⟩
theorem coefficient_conditions_image {C : InvolutionPreservingRepresentation s} (h : ∀ a b, a ≠ b → C * ScaleDominates s g a b = ScaleDominates s g a b * C) : FilteredCoefficientConditions (local_number_field_estimate A ϖ s col (univ.image g)) C := fun _ m =>
  sub_eq_zero.1 (mem_lowerBounds.1 w.exists_local_analytic_factorization.2 (sum_vanishes_iff_on_uniqueness_sets C ⊥) ⟨fun _ u _ v => have := And.intro (sub_eq_zero.1 u) (sub_eq_zero.1 v)
    sub_eq_zero.2 (Commute.sub_right (.mul_right this.1 this.2) (.mul_right this.2 this.1)), forall_mem_image.2 fun i _ => by
      rw [vector_action_single w, transpose_scale_dominates]
      exact ⟨sub_eq_zero.2 (h _ _ i.castSucc_lt_succ.ne), sub_eq_zero.2 (h _ _ i.castSucc_lt_succ.ne')⟩⟩ m)
include c
theorem dot_product_index_vectors (k l : Fin (n + 1)) : scaled_product_le g k ⬝ᵥ A *ᵥ scaled_product_le g l =
    1 - (if k = 0 then 1 else 0) - (if l = 0 then 1 else 0) + if k = l then 1 else 0 := by
  induction k using Fin.induction with
  | zero => simp [scaled_product_zero, eq_comm]
  | succ i ih =>
    rw [eq_add_of_sub_eq (partial_sum_succ_sub i), add_dotProduct, ih, w.bounded_polynomial_projection]
    clear ih
    induction l using Fin.induction with
    | zero => simp [scaled_product_zero]
    | succ j ih =>
      rw [eq_add_of_sub_eq (partial_sum_succ_sub j), add_dotProduct, show Pi.single (g j) 1 ⬝ᵥ A *ᵥ Pi.single (g i) 1 = CartanMatrix.A n j i by
        simp [← c]]
      simp only [CartanMatrix.A, of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_zero] at ih ⊢
      grind
theorem projector_of_vector_sub (h : a ≠ b) : ArithmeticProjectorData A (univ.image g) (scaled_product_le g b - scaled_product_le g a) :=
  ⟨by simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, dot_product_index_vectors w c]; grind, partial_sum_sub_eq_zero_off_image⟩
theorem indicator_difference (h : m ∈ s) (a b : Fin (n + 1)) : scaled_product_le g b ⬝ᵥ wt A ϖ m - scaled_product_le g a ⬝ᵥ wt A ϖ m =
    (if a ∈ exi_103 A ϖ g m then 1 else 0) - if b ∈ exi_103 A ϖ g m then 1 else 0 := by
  have k : ∀ a b, scaled_product_le g b ⬝ᵥ wt A ϖ m - scaled_product_le g a ⬝ᵥ wt A ϖ m ≤ 1 := fun a b => (eq_or_ne a b).elim (by simp [·])
    fun e => (sub_dotProduct _ _ _).symm.trans_le (w.up (projector_of_vector_sub w c e) h).2.2
  simp only [exi_103, mem_filter, mem_univ, true_and]
  split_ifs with u v v
  · obtain ⟨⟨x, u⟩, y, v⟩ := And.intro u v
    linarith [k a y, k b x]
  · obtain ⟨x, u⟩ := u
    linarith [k a b, not_lt.1 (not_exists.1 v x)]
  · obtain ⟨x, v⟩ := v
    linarith [k b a, not_lt.1 (not_exists.1 u x)]
  · linarith [not_lt.1 (not_exists.1 u b), not_lt.1 (not_exists.1 v a)]
theorem adjacent_indicator_difference (h : m ∈ s) (i : Fin n) : wt A ϖ m (g i) =
    (if i.castSucc ∈ exi_103 A ϖ g m then 1 else 0) - if i.succ ∈ exi_103 A ϖ g m then 1 else 0 := by
  rw [← indicator_difference w c h, ← sub_dotProduct, partial_sum_succ_sub, single_dotProduct, one_mul]
theorem differential_valuation_family_mono (h : m ∈ s) (e : a ≠ b) : m + (scaled_product_le g b - scaled_product_le g a) ∈ s ↔ a ∈ exi_103 A ϖ g m ∧ b ∉ exi_103 A ϖ g m := by
  rw [(w.up (projector_of_vector_sub w c e) h).1, sub_dotProduct, indicator_difference w c h]
  grind
theorem index_set_erase_insert (h : m ∈ s) (e : a ≠ b) (h' : m + (scaled_product_le g b - scaled_product_le g a) ∈ s) :
    exi_103 A ϖ g (m + (scaled_product_le g b - scaled_product_le g a)) = insert b ((exi_103 A ϖ g m).erase a) := Finset.ext fun k => by
  have a1 := (differential_valuation_family_mono w c h e).1 h'
  have a2 := (differential_valuation_family_mono w c h' e.symm).1 (by simpa [add_assoc] using h)
  have a3 := indicator_difference w c h' k a
  have le_one_sub_inv_mul := indicator_difference w c h k a
  simp only [w.weight_add, mulVec_sub, dotProduct_sub, dot_product_index_vectors w c] at a3
  grind
theorem oscillation_fiber_eq_singleton (h : m ∈ s) (e : exi_103 A ϖ g m = {a}) (b : Fin (n + 1)) :
    m + (scaled_product_le g b - scaled_product_le g a) ∈ s ∧ exi_103 A ϖ g (m + (scaled_product_le g b - scaled_product_le g a)) = {b} := by
  by_cases q : a = b
  · simpa [← q] using ⟨h, e⟩
  have := (differential_valuation_family_mono w c h q).2 (by simp [e, Ne.symm q])
  exact ⟨this, by simp [index_set_erase_insert w c h q this, e]⟩
theorem polydisc_one : ZeroFreePolydisc A ϖ s g (1 : Matrix _ _ ℂ) = 1 := Matrix.ext fun p q => by
  rw [ZeroFreePolydisc, of_apply, eval_single_add_sum_single, ← ite_and, one_apply]
  refine if_congr ⟨fun h => Subtype.ext (sub_eq_zero.1 (w.eval_eq_zero_iff_of_equiv (fun j u => sub_eq_zero.2 (h.1 j u)) (forall_mem_image.2 fun i _ => ?_))),
    fun h => h ▸ ⟨fun _ _ => rfl, rfl⟩⟩ rfl rfl
  simpa [adjacent_indicator_difference w c p.2, adjacent_indicator_difference w c q.2, h.2] using (w.det_scaled_evaluations_eq_smul (v := Pi.single (g i) 1) q p).symm
theorem transform_mul_transvection (h : SplitLieQuotient a b) (x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (t : ℂ) :
    ZeroFreePolydisc A ϖ s g (x * transvection a b t) = ZeroFreePolydisc A ϖ s g x * (1 + t • ScaleDominates s g a b) := Matrix.ext fun p q => by
  have e : b ≠ a := by rintro rfl; simp [SplitLieQuotient] at h
  rw [mul_add, mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, ← transpose_scale_dominates, mul_apply]
  simp only [ZeroFreePolydisc, of_apply, minor_of_elementary_column_operation h, ← differential_valuation_family_mono w c q.2 e, transpose_apply, ScaleDominates]
  by_cases u : q.1 + (scaled_product_le g a - scaled_product_le g b) ∈ s
  · rw [sum_eq_single ⟨_, u⟩ (fun k _ n => by rw [if_neg (mt Subtype.ext n), mul_zero]) (by simp), index_set_erase_insert w c q.2 e u]
    simp +contextual only [u, Pi.add_apply, partial_sum_sub_eq_zero_off_image, if_true, add_zero, not_false_eq_true]
    split_ifs <;> simp
  · rw [sum_eq_zero fun k _ => by rw [if_neg (ne_of_mem_of_not_mem k.2 u), mul_zero]]
    simp [u]
variable (h : m ∈ s) (e : exi_103 A ϖ g m = {0})
include h e
theorem polynomial_sum_range_bound (k : Fin (n + 1)) : m + scaled_product_le g k ∈ s ∧ exi_103 A ϖ g (m + scaled_product_le g k) = {k} := by simpa [scaled_product_zero] using oscillation_fiber_eq_singleton w c h e k
theorem mul_pair_indexed_matrix_apply {κ : Type} (M : Matrix κ s ℂ) (i : κ) (k : Fin (n + 1)) : (M * pair_indexed_matrix s g m) i k = M i ⟨_, (polynomial_sum_range_bound w c h e k).1⟩ := by
  rw [mul_apply, sum_eq_single ⟨_, (polynomial_sum_range_bound w c h e k).1⟩ (fun k _ n => by simp [pair_indexed_matrix, mt Subtype.ext n]) (by simp)]
  simp [pair_indexed_matrix]
theorem transpose_pair_matrix_mul_self : (pair_indexed_matrix s g m)ᵀ * pair_indexed_matrix s g m = 1 := Matrix.ext fun k l => (mul_pair_indexed_matrix_apply w c h e _ k l).trans (if_congr ⟨fun u => singleton_injective
  ((polynomial_sum_range_bound w c h e k).2.symm.trans ((congrArg _ u.symm).trans (polynomial_sum_range_bound w c h e l).2)), fun u => u ▸ rfl⟩ rfl rfl)
theorem mul_pair_matrix_eq_mul_single (u : a ≠ b) : ScaleDominates s g a b * pair_indexed_matrix s g m = pair_indexed_matrix s g m * single a b (1 : ℂ) := Matrix.ext fun p l => by
  rw [mul_pair_indexed_matrix_apply w c h e, ScaleDominates, of_apply]
  by_cases v : l = b
  · rw [v, mul_single_apply_same, mul_one]
    exact if_congr (by grind) rfl rfl
  · rw [mul_single_apply_of_ne _ _ _ _ _ v]
    refine if_neg fun z => v (mem_singleton.1 ((polynomial_sum_range_bound w c h e l).2 ▸ ((differential_valuation_family_mono w c (polynomial_sum_range_bound w c h e l).1 u.symm).1 ?_).1)).symm
    simp [show m + scaled_product_le g l = _ from z, add_assoc]

end finite_scale_index.bounded_affine_hypersurface_realization
