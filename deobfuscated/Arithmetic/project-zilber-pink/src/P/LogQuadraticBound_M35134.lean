module
public import P.GeneralPosition_M90956
public import P.Core_M38654

@[expose] public section

noncomputable section
namespace Ari_102
namespace FiniteMatrix_5
open int_102 int_102.Sub Matrix
universe u

private theorem sum_elim_eq_zero_iff {α β W : Type*} [Zero W] {a : α → W} {b : β → W} :
    Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by simp [funext_iff, Sum.forall]

section Calculus
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ μ ι' κ' : Type}

theorem cast_int_matrix_self (t : Matrix κ ι ℤ) : cast_int_matrix ℤ t = t := by ext; simp
theorem cast_int_matrix_one_1 [DecidableEq ι] : cast_int_matrix R (1 : Matrix ι ι ℤ) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
theorem cast_int_matrix_zero_1 : cast_int_matrix R (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
theorem cast_int_matrix_neg (t : Matrix κ ι ℤ) : cast_int_matrix R (-t) = -cast_int_matrix R t := Matrix.map_neg _ Int.cast_neg t
theorem cast_int_selection_matrix (f : κ → ι) : cast_int_matrix R (complexity_select_option ℤ f) = complexity_select_option R f := modular_condition_map (Int.castRingHom R) f
theorem cast_int_matrix_mul [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : cast_int_matrix R (s * t) =
    cast_int_matrix R s * cast_int_matrix R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem cast_int_matrix_from_rows_1 (s : Matrix κ ι ℤ) (t : Matrix μ ι ℤ) :
    cast_int_matrix R (fromRows s t) = fromRows (cast_int_matrix R s) (cast_int_matrix R t) := by ext (i | i) j <;> rfl
theorem cast_int_matrix_from_cols (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    cast_int_matrix R (fromCols s t) = fromCols (cast_int_matrix R s) (cast_int_matrix R t) := by ext i (j | j) <;> rfl
theorem cast_int_matrix_block_diagonal (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    cast_int_matrix R (fromBlocks s 0 0 t) = fromBlocks (cast_int_matrix R s) 0 0 (cast_int_matrix R t) := by
  ext (i | i) (j | j) <;> simp
theorem exists_unit_smul_integer_matrix [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • cast_int_matrix ℚ t' := by
  let D := ∏ k, ∏ i, (t k i).den
  have hD : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 <| Finset.prod_ne_zero_iff.2 fun k _ =>
    Finset.prod_ne_zero_iff.2 fun i _ => (t k i).den_ne_zero
  have key : ∀ q : ℚ, q.den ∣ D → ((q.num * (D / q.den : ℕ) : ℤ) : ℚ) = q * D := by
    rintro q ⟨e, he⟩
    rw [he, Nat.mul_div_cancel_left _ q.den_pos]
    push_cast
    rw [← Rat.mul_den_eq_num]; ring
  refine ⟨(D : ℚ)⁻¹, Matrix.of fun k i => (t k i).num * (D / (t k i).den : ℕ),
      (inv_ne_zero hD).isUnit, ?_⟩
  ext k i
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  rw [key _ ((Finset.dvd_prod_of_mem (fun i => (t k i).den) (Finset.mem_univ i)).trans
    (Finset.dvd_prod_of_mem (fun k => ∏ i, (t k i).den) (Finset.mem_univ k)))]
  field_simp

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem matrix_image_bot_eq_inf (s : Matrix κ ι R) (t : Matrix μ ι R) :
    exi_108 (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = exi_108 s ⊥ ⊓ exi_108 t ⊥ :=
  Sub.ext_apply_of_mem fun x => by simp only [Sub.mem_inf_iff_1, Sub.mem_matrix_preimage_iff, Sub.mem_bot_of_empty_variables, arithmetic_action_from_rows,
      sum_elim_eq_zero_iff]

theorem block_submodule_le_pow (v : Matrix ι κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    is_unit_of_specialized_block_matrix v U ≤ V.pow ι := Finset.sup_le fun i _ => by
  have := Sub.map_pow_le_pow_1 (Matrix.of fun j (_ : Unit) => v j i) (U i)
  rw [Sub.pow_unit_1] at this
  exact this.trans fun _ hx => Sub.aeval_mem_submodule_pow.2 fun j => h i (Sub.aeval_mem_submodule_pow.1 hx j)

theorem block_specialization_sup (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    is_unit_of_specialized_block_matrix (fromCols v v') (Sum.elim U U') = is_unit_of_specialized_block_matrix v U ⊔ is_unit_of_specialized_block_matrix v' U' := by
  simp only [Sub.is_unit_of_specialized_block_matrix]
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem block_submodule_sum (v : Matrix ι κ R) (v' : Matrix ι' κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    is_unit_of_specialized_block_matrix (fromBlocks v 0 0 v') (Sum.elim U U') = (is_unit_of_specialized_block_matrix v U).sum_index_submodule (is_unit_of_specialized_block_matrix v' U') := by
  classical
  have hl : is_unit_of_specialized_block_matrix (fromRows v (0 : Matrix ι' κ R)) U =
      (is_unit_of_specialized_block_matrix v U).map (fromRows (1 : Matrix ι ι R) 0) := by
    rw [Sub.mem_span_algebra_map, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have hr : is_unit_of_specialized_block_matrix (fromRows (0 : Matrix ι κ' R) v') U' =
      (is_unit_of_specialized_block_matrix v' U').map (fromRows (0 : Matrix ι ι' R) 1) := by
    rw [Sub.mem_span_algebra_map, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [← fromCols_fromRows_eq_fromBlocks, block_specialization_sup, hl, hr, ← Sub.map_sum_index_from_cols,
    fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.map_one_1]

theorem option_block_specialization (U : κ → M.Sub Unit) : Sub.wei_100 U = is_unit_of_specialized_block_matrix (complexity_select_option R Prod.snd) U := by
  classical
  have e : (fun j (q : Unit × κ) => complexity_select_option R Prod.snd j q.2) =
      (1 : Matrix (Unit × κ) (Unit × κ) R) := by
    ext ⟨⟨⟩, j⟩ ⟨⟨⟩, j'⟩; simp [complexity_select_option, one_apply, eq_comm]
  rw [Sub.block_subspace_eq_map_product, e, Sub.map_one_1]

theorem intersection_as_kernel_image (X : M.Sub ι) (X' : M.Sub ι') (k : Matrix κ ι R) (k' : Matrix κ' ι' R) (p : Matrix μ ι R)
    (p' : Matrix μ ι' R) :
    (X.sum_index_submodule X' ⊓ exi_108 (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ exi_108 k ⊥).map p ⊓ (X' ⊓ exi_108 k' ⊥).map p' := Sub.ext_apply_of_mem fun y => by
  simp only [Sub.variable_pow_eq_sum_iff_map, Sub.mem_inf_iff_1, Sub.mem_sum_index_submodule_iff, Sub.mem_matrix_preimage_iff, Sub.mem_bot_of_empty_variables, arithmetic_action_from_rows,
      matrix_action_from_blocks,
    arithmetic_action_from_cols, zero_matrix_action, arithmetic_action_neg_1, add_zero, zero_add, sum_elim_eq_zero_iff, add_neg_eq_zero]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, hp⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, hp.symm⟩
  · rintro ⟨⟨a, ⟨ha, hk⟩, rfl⟩, a', ⟨ha', hk'⟩, hp⟩
    exact ⟨Sum.elim a a', ⟨⟨ha, ha'⟩, ⟨hk, hk'⟩, hp.symm⟩, rfl⟩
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
  have h0 : exi_108 (0 : Matrix Unit Unit R) (⊥ : M.Sub Unit) = ⊤ := top_unique fun x _ => by simp
  have h1 : (Matrix.of fun i (_ : Unit) => (1 : Matrix Unit Unit R) i default) = 1 := by ext; simp
  have e : (gen a).eval U = Sub.map (cast_int_matrix R (1 : Matrix Unit Unit ℤ))
      (is_unit_of_specialized_block_matrix (cast_int_matrix R (1 : Matrix Unit Unit ℤ)) (fun _ : Unit => U a) ⊓ exi_108 (cast_int_matrix R (0 : Matrix Unit Unit ℤ)) ⊥) := rfl
  rw [e, cast_int_matrix_one_1, cast_int_matrix_zero_1, h0, inf_top_eq, Sub.map_one_1]
  simp only [Sub.is_unit_of_specialized_block_matrix, Finset.univ_unique, Finset.sup_singleton]
  show Sub.map _ (U a) = U a
  rw [h1, Sub.map_one_1]

theorem ring_expr_eval_map (t : Matrix κ ι ℤ) (d : SubexponentialWeightedAction A ι) :
    (d.map t).eval U = (d.eval U).map (cast_int_matrix R t) := by
  unfold eval
  rw [Sub.ring_map_comp_compatible, ← cast_int_matrix_mul]
  rfl

theorem eval_inf (d d' : SubexponentialWeightedAction A ι) : (d.log_quadratic_bound d').eval U = d.eval U ⊓ d'.eval U := by
  have hU : (fun i => U (Sum.elim d.a d'.a i)) =
      Sum.elim (fun i => U (d.a i)) (fun i => U (d'.a i)) := by
    funext i; cases i <;> rfl
  show Sub.map (cast_int_matrix R (fromCols d.p 0)) (is_unit_of_specialized_block_matrix (cast_int_matrix R (fromBlocks d.v 0 0 d'.v))
    (fun i => U (Sum.elim d.a d'.a i)) ⊓ exi_108 (cast_int_matrix R (fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)))) ⊥) = _
  rw [hU, cast_int_matrix_from_cols, cast_int_matrix_block_diagonal, cast_int_matrix_from_rows_1, cast_int_matrix_block_diagonal, cast_int_matrix_from_cols,
      cast_int_matrix_neg, cast_int_matrix_zero_1,
    block_submodule_sum, intersection_as_kernel_image]
  rfl

theorem exists_eval_of_generated_sublattice {M : int_102.{u} ℚ} {U : A → M.Sub Unit} (top : ∃ a, U a = ⊤) {S : M.Sub ι}
    (h : GeneratedSublattice (Set.range U) ι S) : ∃ d : SubexponentialWeightedAction A ι, d.eval U = S := by
  obtain ⟨a₀, ha₀⟩ := top
  obtain ⟨w, rfl⟩ := (int_102.generated_iff_exists_expr U S).1 h
  obtain ⟨n, m, a, k, p, hw⟩ := w.exists_invertible_matrix_of_composition
  obtain ⟨c, k', hc, rfl⟩ := exists_unit_smul_integer_matrix k
  obtain ⟨c', p', hc', rfl⟩ := exists_unit_smul_integer_matrix p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, complexity_select_option ℤ Prod.snd, fun j => (a j).elim a₀ id, k', p'⟩, ?_⟩
  have e : (fun j => U ((a j).elim a₀ id)) = fun j => (a j).elim ⊤ U :=
      funext fun j => by cases a j <;> simp [ha₀]
  rw [hw M U, Sub.map_unit_smul hc', Sub.matrix_map_unit_smul hc]
  show Sub.map _ (is_unit_of_specialized_block_matrix (cast_int_matrix ℚ (complexity_select_option ℤ Prod.snd)) (fun j => U ((a j).elim a₀ id)) ⊓ _) = _
  rw [cast_int_selection_matrix, ← option_block_specialization, e]

theorem exists_unit_subobject_bound {M : Fin_101.{u} R} (U : A → M.Sub Unit) (d : SubexponentialWeightedAction A ι) : Fin_101.eta_100 (M := M) (d.eval U) =
    Fin_101.eta_100 (M := M) (is_unit_of_specialized_block_matrix (cast_int_matrix R (fromRows d.k d.p * d.v)) fun i => U (d.a i)) -
      Fin_101.eta_100 (M := M) (is_unit_of_specialized_block_matrix (cast_int_matrix R (d.k * d.v)) fun i => U (d.a i)) := by
  rw [eval, cast_int_matrix_mul, cast_int_matrix_mul, cast_int_matrix_from_rows_1, ← Sub.mem_span_algebra_map, ← Sub.mem_span_algebra_map]
  have h1 := Fin_101.weight_eq_map_add_inf_ker (M := M) (cast_int_matrix R d.p) ((is_unit_of_specialized_block_matrix (cast_int_matrix R d.v) fun i => U (d.a i)) ⊓ exi_108 (cast_int_matrix R d.k) ⊥)
  have h2 := Fin_101.weight_eq_map_add_inf_ker (M := M) (cast_int_matrix R d.k) (is_unit_of_specialized_block_matrix (cast_int_matrix R d.v) fun i => U (d.a i))
  have h3 := Fin_101.weight_eq_map_add_inf_ker (M := M) (fromRows (cast_int_matrix R d.k) (cast_int_matrix R d.p)) (is_unit_of_specialized_block_matrix (cast_int_matrix R d.v) fun i => U (d.a i))
  rw [matrix_image_bot_eq_inf, ← inf_assoc] at h3
  linarith
end SubexponentialWeightedAction

end FiniteMatrix_5
end Ari_102
