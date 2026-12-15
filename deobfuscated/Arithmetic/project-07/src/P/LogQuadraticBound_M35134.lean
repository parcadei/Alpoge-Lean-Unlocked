module

public import P.GeneralPosition_M90956
public import P.Core_M38654

@[expose] public section

noncomputable section
namespace Ari_102
namespace FiniteMatrix_5
open int_102 int_102.Sub Matrix
universe u

section Calculus
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ μ ι' κ' : Type}

theorem cast_int_matrix_self (t : Matrix κ ι ℤ) : cast_int_matrix ℤ t = t := by ext; simp
theorem cast_int_matrix_one_1 [DecidableEq ι] : cast_int_matrix R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem cast_int_matrix_zero_1 : cast_int_matrix R (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
theorem cast_int_matrix_neg (t : Matrix κ ι ℤ) : cast_int_matrix R (-t) = -cast_int_matrix R t := by ext; simp
theorem cast_int_selection_matrix (f : κ → ι) : cast_int_matrix R (complexity_select_option ℤ f) = complexity_select_option R f := modular_condition_map (Int.castRingHom R) f
theorem cast_int_matrix_mul [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : cast_int_matrix R (s * t) = cast_int_matrix R s * cast_int_matrix R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem cast_int_matrix_from_rows_1 (s : Matrix κ ι ℤ) (t : Matrix μ ι ℤ) :
    cast_int_matrix R (fromRows s t) = fromRows (cast_int_matrix R s) (cast_int_matrix R t) := fromRows_map ..
theorem cast_int_matrix_from_cols (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    cast_int_matrix R (fromCols s t) = fromCols (cast_int_matrix R s) (cast_int_matrix R t) := fromCols_map ..
theorem cast_int_matrix_block_diagonal (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    cast_int_matrix R (fromBlocks s 0 0 t) = fromBlocks (cast_int_matrix R s) 0 0 (cast_int_matrix R t) := by
  rw [cast_int_matrix, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, Matrix.map_zero _ Int.cast_zero]
theorem exists_unit_smul_integer_matrix [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • cast_int_matrix ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem matrix_image_bot_eq_inf (s : Matrix κ ι R) (t : Matrix μ ι R) :
    exi_108 (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = exi_108 s ⊥ ⊓ exi_108 t ⊥ :=
  ext_apply_of_mem fun x => by simp [arithmetic_action_from_rows, funext_iff]

theorem block_submodule_le_pow (v : Matrix ι κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    is_unit_of_specialized_block_matrix v U ≤ V.pow ι :=
  Finset.sup_le fun i _ => (map_monomial_1 _ ((h i).trans (pow_unit_1 V).ge)).trans (map_pow_le_pow_1 _ V)

theorem block_specialization_sup (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    is_unit_of_specialized_block_matrix (fromCols v v') (Sum.elim U U') = is_unit_of_specialized_block_matrix v U ⊔ is_unit_of_specialized_block_matrix v' U' := by
  refine eq_of_forall_ge_iff fun B => ?_
  simp only [is_unit_of_specialized_block_matrix, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Sum.forall, sup_le_iff]
  rfl

theorem block_submodule_sum (v : Matrix ι κ R) (v' : Matrix ι' κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    is_unit_of_specialized_block_matrix (fromBlocks v 0 0 v') (Sum.elim U U') = (is_unit_of_specialized_block_matrix v U).sum_index_submodule (is_unit_of_specialized_block_matrix v' U') := by
  classical
  have e : (1 : Matrix (ι ⊕ ι') (ι ⊕ ι') R) = fromCols (fromRows 1 0) (fromRows 0 1) := by
    rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one]
  rw [← Sub.map_one_1 (Sub.sum_index_submodule _ _), e, map_sum_index_from_cols, mem_span_algebra_map, mem_span_algebra_map, ← block_specialization_sup, fromRows_mul, fromRows_mul,
    fromCols_fromRows_eq_fromBlocks]
  simp only [Matrix.one_mul, Matrix.zero_mul]

theorem option_block_specialization (U : κ → M.Sub Unit) : Sub.wei_100 U = is_unit_of_specialized_block_matrix (complexity_select_option R Prod.snd) U := by
  classical
  have e : (fun j p : Unit × κ => complexity_select_option R Prod.snd j p.2) = (1 : Matrix (Unit × κ) (Unit × κ) R) := by
    ext j p
    simp [complexity_select_option, Matrix.one_apply, Prod.ext_iff, eq_comm]
  rw [block_subspace_eq_map_product, e, Sub.map_one_1]

theorem intersection_as_kernel_image (X : M.Sub ι) (X' : M.Sub ι') (k : Matrix κ ι R) (k' : Matrix κ' ι' R) (p : Matrix μ ι R)
    (p' : Matrix μ ι' R) :
    (X.sum_index_submodule X' ⊓ exi_108 (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ exi_108 k ⊥).map p ⊓ (X' ⊓ exi_108 k' ⊥).map p' := by
  refine ext_apply_of_mem fun y => ?_
  have elim : ∀ (a : κ → M.W) (b : κ' → M.W), Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := fun a b => by simp [funext_iff]
  simp only [matrix_image_bot_eq_inf, variable_pow_eq_sum_iff_map, mem_inf_iff_1, mem_sum_index_submodule_iff, mem_matrix_preimage_iff, mem_bot_of_empty_variables, matrix_action_from_blocks, arithmetic_action_from_cols, zero_matrix_action,
    arithmetic_action_neg_1, add_zero, zero_add, add_neg_eq_zero, elim]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, e.symm⟩
  · rintro ⟨⟨x, ⟨h, hk⟩, rfl⟩, x', ⟨h', hk'⟩, e⟩
    exact ⟨Sum.elim x x', ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Calculus

structure SubexponentialWeightedAction (A ι : Type) : Type 1 where
  (ρ κ μ : Type)
  [h_loc_13883 : Fintype ρ]
  [h_arg_13017 : Fintype κ]
  [h_arg_2788 : Fintype μ]
  v : Matrix ρ κ ℤ
  a : κ → A
  k : Matrix μ ρ ℤ
  p : Matrix ι ρ ℤ
attribute [instance] SubexponentialWeightedAction.h_loc_13883 SubexponentialWeightedAction.h_arg_13017 SubexponentialWeightedAction.h_arg_2788

namespace SubexponentialWeightedAction
variable {A ι κ : Type} [Fintype ι] [Fintype κ] {R : Type} [CommRing R] {M : int_102.{u} R}

def eval (d : SubexponentialWeightedAction A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  (is_unit_of_specialized_block_matrix (cast_int_matrix R d.v) (fun i => U (d.a i)) ⊓ exi_108 (cast_int_matrix R d.k) ⊥).map (cast_int_matrix R d.p)

def gen (a : A) : SubexponentialWeightedAction A Unit := ⟨Unit, Unit, Unit, 1, fun _ => a, 0, 1⟩
def map (t : Matrix κ ι ℤ) (d : SubexponentialWeightedAction A ι) : SubexponentialWeightedAction A κ := ⟨d.ρ, d.κ, d.μ, d.v, d.a, d.k, t * d.p⟩
def log_quadratic_bound (d d' : SubexponentialWeightedAction A ι) : SubexponentialWeightedAction A ι :=
  ⟨d.ρ ⊕ d'.ρ, d.κ ⊕ d'.κ, (d.μ ⊕ d'.μ) ⊕ ι, fromBlocks d.v 0 0 d'.v, Sum.elim d.a d'.a,
    fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)), fromCols d.p 0⟩

variable (U : A → M.Sub Unit)

theorem eval_gen (a : A) : (gen a).eval U = U a := by
  change (is_unit_of_specialized_block_matrix (cast_int_matrix R (1 : Matrix Unit Unit ℤ)) (fun _ => U a) ⊓ exi_108 (cast_int_matrix R (0 : Matrix Unit Unit ℤ)) ⊥).map
    (cast_int_matrix R (1 : Matrix Unit Unit ℤ)) = U a
  rw [cast_int_matrix_one_1, cast_int_matrix_zero_1, matrix_preimage_zero, inf_top_eq, Sub.map_one_1, is_unit_of_specialized_block_matrix, Finset.univ_unique, Finset.sup_singleton]
  exact Sub.map_one_1 _

theorem ring_expr_eval_map (t : Matrix κ ι ℤ) (d : SubexponentialWeightedAction A ι) : (d.map t).eval U = (d.eval U).map (cast_int_matrix R t) := by
  rw [eval, eval, Sub.ring_map_comp_compatible, ← cast_int_matrix_mul]; rfl

theorem eval_inf (d d' : SubexponentialWeightedAction A ι) : (d.log_quadratic_bound d').eval U = d.eval U ⊓ d'.eval U := by
  have e : (fun i => U (Sum.elim d.a d'.a i)) = Sum.elim (fun i => U (d.a i)) fun i => U (d'.a i) := by
    funext i; cases i <;> rfl
  rw [eval, eval, eval, ← intersection_as_kernel_image, ← block_submodule_sum, ← e, ← cast_int_matrix_block_diagonal, ← cast_int_matrix_block_diagonal, ← cast_int_matrix_neg,
    ← cast_int_matrix_from_cols, ← cast_int_matrix_from_rows_1, ← cast_int_matrix_zero_1, ← cast_int_matrix_from_cols]
  rfl

theorem exists_eval_of_generated_sublattice {M : int_102.{u} ℚ} {U : A → M.Sub Unit} (top : ∃ a, U a = ⊤) {S : M.Sub ι}
    (h : GeneratedSublattice (Set.range U) ι S) : ∃ d : SubexponentialWeightedAction A ι, d.eval U = S := by
  obtain ⟨n, m, W, k, p, hW, rfl⟩ := h.exists_invertible_matrix_of_composition
  choose a ha using fun j => show ∃ a, U a = W j from (hW j).elim id fun e => e ▸ top
  obtain ⟨c, k', hc, rfl⟩ := exists_unit_smul_integer_matrix k
  obtain ⟨c', p', hc', rfl⟩ := exists_unit_smul_integer_matrix p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, complexity_select_option ℤ Prod.snd, a, k', p'⟩, ?_⟩
  rw [map_unit_smul hc', matrix_map_unit_smul hc, option_block_specialization, ← funext ha, ← cast_int_selection_matrix (R := ℚ)]
  rfl

theorem exists_unit_subobject_bound {M : Fin_101.{u} R} (U : A → M.Sub Unit) (d : SubexponentialWeightedAction A ι) : Fin_101.eta_100 (M := M) (d.eval U) =
    Fin_101.eta_100 (M := M) (is_unit_of_specialized_block_matrix (cast_int_matrix R (fromRows d.k d.p * d.v)) fun i => U (d.a i)) -
      Fin_101.eta_100 (M := M) (is_unit_of_specialized_block_matrix (cast_int_matrix R (d.k * d.v)) fun i => U (d.a i)) := by
  set X : M.Sub d.ρ := is_unit_of_specialized_block_matrix (cast_int_matrix R d.v) fun i => U (d.a i)
  have h₁ := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix R d.k) X
  have h₂ := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix R (fromRows d.k d.p)) X
  have h₃ := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix R d.p) (X ⊓ exi_108 (cast_int_matrix R d.k) ⊥)
  rw [inf_assoc, ← matrix_image_bot_eq_inf, ← cast_int_matrix_from_rows_1] at h₃
  rw [cast_int_matrix_mul, cast_int_matrix_mul, ← mem_span_algebra_map, ← mem_span_algebra_map, eval]
  linarith
end SubexponentialWeightedAction

end FiniteMatrix_5
end Ari_102
