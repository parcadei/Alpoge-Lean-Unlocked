module

public import P.IdealHeightCondition_M76318

@[expose] public section

namespace Corollaries_1.power_nonresonance

open Finset

variable {α : Type}

private def reverse_iterate (m : ℕ → α → α) (n : ℕ) (x : α) : ℕ → α
  | 0 => x
  | k + 1 => m (n - 1 - k) (reverse_iterate m n x k)

private def descending_recursion (g : α → ℕ) (m : ℕ → α → α) (step : ℕ → α → ℕ → ℕ) (n : ℕ) (x : α) :
    ℕ → ℕ
  | 0 => g (reverse_iterate m n x n)
  | j + 1 => step j (reverse_iterate m n x (n - 1 - j)) (descending_recursion g m step n x j)

private theorem descending_iterate_step (m : ℕ → α → α) {n j : ℕ} (x : α) (hj : j + 1 ≤ n) :
    reverse_iterate m n x (n - j) = m j (reverse_iterate m n x (n - 1 - j)) := by
  obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - 1 - j, by omega⟩
  rw [hk, reverse_iterate, show n - 1 - k = j by omega, show n - 1 - j = k by omega]

private theorem recursion_table_eq {f : ℕ → α → ℕ} {g : α → ℕ} {m : ℕ → α → α}
    {step : ℕ → α → ℕ → ℕ} (h0 : ∀ y, f 0 y = g y)
    (hs : ∀ l y, f (l + 1) y = step l y (f l (m l y))) (n : ℕ) (x : α) :
    ∀ j, j ≤ n → descending_recursion g m step n x j = f j (reverse_iterate m n x (n - j))
  | 0, _ => by rw [descending_recursion, h0, Nat.sub_zero]
  | j + 1, hj => by
    rw [descending_recursion, recursion_table_eq h0 hs n x j (by omega), descending_iterate_step m x hj, hs,
      show n - (j + 1) = n - 1 - j by omega]

variable [Primcodable α]

private theorem primrec_nat_pow : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem computable_nat_add_3 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem com_126 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_polynomial_part_pow {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec_nat_pow.to_comp.comp hf hg

private theorem com_103 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_succ {f : α → ℕ} (hf : Computable f) : Computable fun a => f a + 1 :=
  computable_nat_add_3 hf (Computable.const 1)

private theorem computable_sum_range_3 {t : α → ℕ → ℕ} (ht : Computable fun p : α × ℕ => t p.1 p.2)
    {r : α → ℕ} (hr : Computable r) : Computable fun a => ∑ i ∈ range (r a), t a i := by
  refine (Computable.nat_rec (f := r) (g := fun _ => 0) (h := fun a q => q.2 + t a q.1) hr
    (Computable.const 0) (computable_nat_add_3 (Computable.snd.comp Computable.snd)
      (ht.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂).of_eq ?_
  intro a
  dsimp only
  induction r a with
  | zero => rfl
  | succ k ih => rw [sum_range_succ, ← ih]

private theorem computable_descending_iterate {m : ℕ → α → α}
    (hm : Computable fun p : ℕ × α => m p.1 p.2) :
    Computable fun q : (ℕ × α) × ℕ => reverse_iterate m q.1.1 q.1.2 q.2 := by
  have bracket_quadratic_form_le : Computable fun q : (ℕ × α) × ℕ => q.1 := Computable.fst
  have definable_formula_exists_arrays : Computable fun q : (ℕ × α) × ℕ => q.2 := Computable.snd
  have r1 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × α => r.1 := Computable.fst
  have r2 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × α => r.2 := Computable.snd
  have hd := com_103 (com_103 (Computable.fst.comp (Computable.fst.comp r1))
    (Computable.const 1)) (Computable.fst.comp r2)
  have hnext := hm.comp (hd.pair (Computable.snd.comp r2))
  refine (Computable.nat_rec (f := fun q : (ℕ × α) × ℕ => q.2) (g := fun q => q.1.2)
    (h := fun q p => m (q.1.1 - 1 - p.1) p.2) definable_formula_exists_arrays (Computable.snd.comp bracket_quadratic_form_le) hnext.to₂).of_eq ?_
  rintro ⟨⟨n, x⟩, k⟩
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (m (n - 1 - k)) ih

private theorem computable_recursive_iteration {g : α → ℕ} {m : ℕ → α → α} {step : ℕ → α → ℕ → ℕ}
    (hg : Computable g) (hm : Computable fun p : ℕ × α => m p.1 p.2)
    (exists_square_parameter_configuration : Computable fun p : ℕ × α × ℕ => step p.1 p.2.1 p.2.2) :
    Computable fun q : (ℕ × α) × ℕ => descending_recursion g m step q.1.1 q.1.2 q.2 := by
  have hA := computable_descending_iterate hm
  have bracket_quadratic_form_le : Computable fun q : (ℕ × α) × ℕ => q.1 := Computable.fst
  have definable_formula_exists_arrays : Computable fun q : (ℕ × α) × ℕ => q.2 := Computable.snd
  have r1 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × ℕ => r.1 := Computable.fst
  have r2 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × ℕ => r.2 := Computable.snd
  have h_loc_20027 := Computable.fst.comp r1
  have h_loc_18365 := Computable.fst.comp r2
  have hbase := hg.comp (hA.comp (bracket_quadratic_form_le.pair (Computable.fst.comp bracket_quadratic_form_le)))
  have hd := com_103 (com_103 (Computable.fst.comp h_loc_20027) (Computable.const 1)) h_loc_18365
  have hnext := exists_square_parameter_configuration.comp (h_loc_18365.pair ((hA.comp (h_loc_20027.pair hd)).pair (Computable.snd.comp r2)))
  refine (Computable.nat_rec (f := fun q : (ℕ × α) × ℕ => q.2)
    (g := fun q => g (reverse_iterate m q.1.1 q.1.2 q.1.1))
    (h := fun q p => step p.1 (reverse_iterate m q.1.1 q.1.2 (q.1.1 - 1 - p.1)) p.2) definable_formula_exists_arrays
    hbase hnext.to₂).of_eq ?_
  rintro ⟨⟨n, x⟩, k⟩
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (step k (reverse_iterate m n x (n - 1 - k))) ih

private theorem computable_param_rec {f : ℕ → α → ℕ} {g : α → ℕ} {m : ℕ → α → α}
    {step : ℕ → α → ℕ → ℕ} (hg : Computable g) (hm : Computable fun p : ℕ × α => m p.1 p.2)
    (exists_square_parameter_configuration : Computable fun p : ℕ × α × ℕ => step p.1 p.2.1 p.2.2) (h0 : ∀ y, f 0 y = g y)
    (hs : ∀ l y, f (l + 1) y = step l y (f l (m l y))) :
    Computable fun p : ℕ × α => f p.1 p.2 := by
  have local_valuation_transfer_of_variable_family : Computable fun p : ℕ × α => p := Computable.id
  have hfst : Computable fun p : ℕ × α => p.1 := Computable.fst
  refine ((computable_recursive_iteration hg hm exists_square_parameter_configuration).comp (local_valuation_transfer_of_variable_family.pair hfst)).of_eq fun p => ?_
  change descending_recursion g m step p.1 p.2 p.1 = f p.1 p.2
  rw [recursion_table_eq h0 hs p.1 p.2 p.1 le_rfl, Nat.sub_self, reverse_iterate]

private theorem computable_polynomial_height_bound {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => uniform_basis_polynomial_height_bound (n x) (e x) (H x) :=
  com_126 (computable_polynomial_part_pow (Computable.const 2) (computable_polynomial_part_pow (computable_succ he) hn))
    (com_126 (computable_polynomial_part_pow (computable_succ he) hn) hH)

private theorem computable_polynomial_parameter {e : α → ℕ} (he : Computable e) :
    Computable fun x => exponent_bound (e x) :=
  computable_nat_add_3 (com_126 (com_126 (Computable.const 2) he) he) he

private theorem computable_polynomial_height_bound_2 {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => polynomial_height_cutoff_2 (n x) (e x) (H x) :=
  computable_polynomial_part_pow
    (com_126
     (com_126
      (com_126 (computable_succ (com_126 (Computable.const 2) he))
       (computable_polynomial_part_pow
        (computable_succ (com_126 (com_126 (Computable.const 2) he) he)) hn))
      (computable_succ he)) hH) (computable_succ (com_126 (Computable.const 2) he))

private theorem computable_degree_bound_4 {e : α → ℕ} (he : Computable e) :
    Computable fun x => exponent_degree_bound (e x) :=
  computable_nat_add_3 (computable_polynomial_parameter he) he

private theorem computable_number_field_bound {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => coefficient_height_bound_2 (n x) (e x) (H x) :=
  com_126 (com_126 (computable_polynomial_part_pow (computable_succ he) hn) hH)
    (computable_polynomial_height_bound_2 hn he hH)

private theorem computable_variable_degree_bound {s e : α → ℕ} (hs : Computable s) (he : Computable e) :
    Computable fun x => elimination_bound_2 (s x) (e x) :=
  com_126 hs (computable_polynomial_parameter he)

private theorem computable_multivariate_height_bound {s n e H : α → ℕ} (hs : Computable s) (hn : Computable n)
    (he : Computable e) (hH : Computable H) :
    Computable fun x => recursive_height_bound_2 (s x) (n x) (e x) (H x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      recursive_height_bound_2 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    have symmetric_shear_conjugation : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := symmetric_shear_conjugation.comp mt
    have dot_product_singleton_words := g1.comp mt
    have ad_cube_apply_eq_ad_apply := g2.comp mt
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ) × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have s1 := symmetric_shear_conjugation.comp st
    have s2 := g1.comp st
    have mul_vec_eq_zero_of_det_ne_zero := g2.comp st
    have determinant_product_equations_of_pos : Computable fun p : ℕ × (ℕ × ℕ × ℕ) × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    refine computable_param_rec
      (f := fun s (x : ℕ × ℕ × ℕ) => recursive_height_bound_2 s x.1 x.2.1 x.2.2)
      (g := fun x => x.2.2)
      (m := fun _ x => (x.1, x.2.1, uniform_basis_polynomial_height_bound (x.1 + 1) x.2.1 x.2.2))
      (step := fun _ x v => (exponent_bound x.2.1 + 1) ^ x.1 *
        polynomial_height_cutoff_2 x.1 x.2.1 (uniform_basis_polynomial_height_bound (x.1 + 1) x.2.1 x.2.2) * v + x.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g2
    · exact Computable.pair m1
              (Computable.pair dot_product_singleton_words (computable_polynomial_height_bound (computable_succ m1) dot_product_singleton_words ad_cube_apply_eq_ad_apply))
    · exact computable_nat_add_3
              (com_126
               (com_126 (computable_polynomial_part_pow (computable_succ (computable_polynomial_parameter s2)) s1)
                (computable_polynomial_height_bound_2 s1 s2
                 (computable_polynomial_height_bound (computable_succ s1) s2 mul_vec_eq_zero_of_det_ne_zero))) determinant_product_equations_of_pos) mul_vec_eq_zero_of_det_ne_zero
  exact base.comp (hs.pair (hn.pair (he.pair hH)))

private theorem computable_polynomial_degree_bound {n e : α → ℕ} (hn : Computable n) (he : Computable e) :
    Computable fun x => multidegree_bound (n x) (e x) :=
  com_126 (computable_polynomial_part_pow (Computable.const 2) hn) (computable_succ he)

private theorem computable_polynomial_exponent_bound {n E finite_permutation_bound e a : α → ℕ} (hn : Computable n)
    (hE : Computable E) (h_mem_2352 : Computable finite_permutation_bound) (he : Computable e) (ha : Computable a) :
    Computable fun x => elimination_bound_1 (n x) (E x) (finite_permutation_bound x) (e x) (a x) :=
  computable_nat_add_3
    (computable_nat_add_3
     (computable_nat_add_3 h_mem_2352
      (com_126 (com_126 (Computable.const 2) he) (computable_polynomial_degree_bound hn hE)))
     (computable_polynomial_degree_bound hn hE))
    (com_126 (com_126 (Computable.const 2) he)
     (computable_succ (com_126 (computable_succ ha) (computable_succ hE))))

private theorem computable_polynomial_size_bound_3 {n E finite_permutation_bound a z : α → ℕ} (hn : Computable n)
    (hE : Computable E) (h_mem_2352 : Computable finite_permutation_bound) (ha : Computable a) (hz : Computable z) :
    Computable fun x => permutation_polynomial_bound (n x) (E x) (finite_permutation_bound x) (a x) (z x) :=
  computable_succ
    (computable_nat_add_3 (computable_polynomial_part_pow hz (computable_succ ha))
     (com_126 (com_126 (computable_polynomial_part_pow (computable_succ hE) hn) h_mem_2352)
      (computable_polynomial_part_pow (Computable.const 2) hE)))

private theorem computable_auxiliary_polynomial_bound {n s e H a : α → ℕ} (hn : Computable n) (hs : Computable s)
    (he : Computable e) (hH : Computable H) (ha : Computable a) :
    Computable fun x => exponent_growth_step (n x) (s x) (e x) (H x) (a x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      exponent_growth_step p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have symmetric_shear_conjugation : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have lift_compatibility_of_intertwining : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := symmetric_shear_conjugation.comp mt
    have dot_product_singleton_words := g1.comp mt
    have ad_cube_apply_eq_ad_apply := g2.comp mt
    have number_field_polynomial_data_2 := lift_compatibility_of_intertwining.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := symmetric_shear_conjugation.comp st
    have s2 := g1.comp st
    have mul_vec_eq_zero_of_det_ne_zero := g2.comp st
    have determinant_product_equations_of_pos := lift_compatibility_of_intertwining.comp st
    have det_102 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computable_param_rec
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => exponent_growth_step n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun x => x.2.2.1)
      (m := fun _ x => (x.1 * (x.2.1 + 1), x.2.1, x.2.2.1, x.2.2.2))
      (step := fun n x v => v +
        x.1 * elimination_bound_1 n (elimination_bound_2 x.1 x.2.1) (recursive_height_bound_2 x.1 n x.2.1 x.2.2.1) x.2.1
          x.2.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g2
    · exact Computable.pair (com_126 m1 (computable_succ dot_product_singleton_words))
              (Computable.pair dot_product_singleton_words (Computable.pair ad_cube_apply_eq_ad_apply number_field_polynomial_data_2))
    · exact computable_nat_add_3 det_102
              (com_126 s1
               (computable_polynomial_exponent_bound s0 (computable_variable_degree_bound s1 s2)
                (computable_multivariate_height_bound s1 s0 s2 mul_vec_eq_zero_of_det_ne_zero) s2 determinant_product_equations_of_pos))
  exact base.comp (hn.pair (hs.pair (he.pair (hH.pair ha))))

private theorem computable_specialized_polynomial_bound_1 {n s e H a z : α → ℕ} (hn : Computable n)
    (hs : Computable s) (he : Computable e) (hH : Computable H) (ha : Computable a)
    (hz : Computable z) :
    Computable fun x => elimination_step_bound (n x) (s x) (e x) (H x) (a x) (z x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      elimination_step_bound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    have symmetric_shear_conjugation : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have lift_compatibility_of_intertwining : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have level_subgroup_of_matrix_and_polynomial : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := symmetric_shear_conjugation.comp mt
    have dot_product_singleton_words := g1.comp mt
    have ad_cube_apply_eq_ad_apply := g2.comp mt
    have number_field_polynomial_data_2 := lift_compatibility_of_intertwining.comp mt
    have core_condition_22 := level_subgroup_of_matrix_and_polynomial.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := symmetric_shear_conjugation.comp st
    have s2 := g1.comp st
    have mul_vec_eq_zero_of_det_ne_zero := g2.comp st
    have determinant_product_equations_of_pos := lift_compatibility_of_intertwining.comp st
    have det_102 := level_subgroup_of_matrix_and_polynomial.comp st
    have dominates_ackermann_of_graded_generators : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computable_param_rec
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ × ℕ) =>
        elimination_step_bound n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (g := fun _ => 0)
      (m := fun _ x => (x.1 * (x.2.1 + 1), x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2))
      (step := fun n x v => v +
        permutation_polynomial_bound n (elimination_bound_2 x.1 x.2.1) (recursive_height_bound_2 x.1 n x.2.1 x.2.2.1)
          x.2.2.2.1 x.2.2.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact Computable.const 0
    · exact Computable.pair (com_126 m1 (computable_succ dot_product_singleton_words))
              (Computable.pair dot_product_singleton_words (Computable.pair ad_cube_apply_eq_ad_apply (Computable.pair number_field_polynomial_data_2 core_condition_22)))
    · exact computable_nat_add_3 dominates_ackermann_of_graded_generators
              (computable_polynomial_size_bound_3 s0 (computable_variable_degree_bound s1 s2)
               (computable_multivariate_height_bound s1 s0 s2 mul_vec_eq_zero_of_det_ne_zero) determinant_product_equations_of_pos det_102)
  exact base.comp (hn.pair (hs.pair (he.pair (hH.pair (ha.pair hz)))))

private theorem computable_rank_bound {r A a : α → ℕ} (hr : Computable r) (hA : Computable A)
    (ha : Computable a) : Computable fun x => scaled_auxiliary_rank_bound (r x) (A x) (a x) :=
  com_126 hr
    (com_126 (com_126 (com_126 (Computable.const 2) hr) (computable_succ ha))
     (computable_succ
      (computable_nat_add_3
       (com_126 (Computable.const 3)
        (computable_nat_add_3 (computable_nat_add_3 (computable_succ hr) hA)
         (computable_nat_add_3 (computable_succ (Computable.const 1)) (Computable.const 2))))
       (com_126
        (com_126 (Computable.const 2) (computable_polynomial_part_pow hr (Computable.const 2)))
        (computable_nat_add_3 (Computable.const 2) hA)))))

private theorem computable_rank_bound_1 {r b : α → ℕ} (hr : Computable r) (hb : Computable b) :
    Computable fun x => rank_degree_bound (r x) (b x) :=
  com_126 (com_126 (Computable.const 18) (computable_succ hr)) (computable_succ hb)

private theorem computable_polynomial_system_bound {r A a b : α → ℕ} (hr : Computable r)
    (hA : Computable A) (ha : Computable a) (hb : Computable b) :
    Computable fun x => framed_exponent_bound_2 (r x) (A x) (a x) (b x) :=
  computable_succ
    (com_126 (com_126 (Computable.const 6) (computable_rank_bound hr hA ha))
     (computable_succ hb))

private theorem computable_index_bound {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {s J : α → ℕ}
    (hs : Computable s) (blo_104 : Computable J) : Computable fun x => uniform_iteration_bound C (s x) (J x) :=
  computable_nat_add_3 (hC.comp (blo_104.pair ((computable_polynomial_part_pow blo_104 blo_104).pair (hs.pair (Computable.const 0)))))
    (com_126 blo_104 blo_104)

private theorem computable_auxiliary_degree_bound_2 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {r a J : α → ℕ}
    (hr : Computable r) (ha : Computable a) (blo_104 : Computable J) :
    Computable fun x => framed_iteration_bound C (r x) (a x) (J x) := by
  have hi : Computable fun p : α × ℕ => p.2 := Computable.snd
  have hJ' : Computable fun p : α × ℕ => J p.1 := blo_104.comp Computable.fst
  have hsum : Computable fun x => ∑ i ∈ range (r x + 1), uniform_iteration_bound C i (J x) :=
    computable_sum_range_3 (t := fun x i => uniform_iteration_bound C i (J x))
      (computable_index_bound hC hi hJ') (computable_succ hr)
  exact computable_nat_add_3
          (computable_polynomial_part_pow (Computable.const 3)
           (computable_nat_add_3
            (computable_nat_add_3 (Computable.const 4)
             (com_126 (com_126 (Computable.const 2) blo_104) blo_104)) hsum))
          (computable_polynomial_part_pow (computable_succ blo_104)
           (com_126 (Computable.const 2) (computable_succ ha)))

private theorem computable_auxiliary_height_bound {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {r A a b z : α → ℕ}
    (hr : Computable r) (hA : Computable A) (ha : Computable a) (hb : Computable b)
    (hz : Computable z) :
    Computable fun x => multivariate_growth_bound C (r x) (A x) (a x) (b x) (z x) :=
  computable_nat_add_3
    (computable_nat_add_3
     (computable_nat_add_3
      (computable_auxiliary_degree_bound_2 hC hr ha (computable_polynomial_system_bound hr hA ha hb))
      (computable_polynomial_part_pow hz (com_126 (Computable.const 2) (computable_succ ha))))
     (computable_polynomial_part_pow
      (com_126 (com_126 (Computable.const 6) (computable_succ hb))
       (computable_nat_add_3 (computable_rank_bound hr hA ha)
        (com_126 hr (computable_polynomial_system_bound hr hA ha hb)))) (computable_succ ha)))
    (computable_polynomial_system_bound hr hA ha hb)

private theorem computable_recursive_elimination_bound {n e H a b : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) (ha : Computable a) (hb : Computable b) :
    Computable fun x => recursive_elimination_bound (n x) (e x) (H x) (a x) (b x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      recursive_elimination_bound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have symmetric_shear_conjugation : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have lift_compatibility_of_intertwining : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have m0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := symmetric_shear_conjugation.comp mt
    have dot_product_singleton_words := g1.comp mt
    have ad_cube_apply_eq_ad_apply := g2.comp mt
    have number_field_polynomial_data_2 := lift_compatibility_of_intertwining.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := symmetric_shear_conjugation.comp st
    have s2 := g1.comp st
    have mul_vec_eq_zero_of_det_ne_zero := g2.comp st
    have determinant_product_equations_of_pos := lift_compatibility_of_intertwining.comp st
    have det_102 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computable_param_rec
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => recursive_elimination_bound n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun x => x.2.1)
      (m := fun n x => (x.1, uniform_basis_polynomial_height_bound (n + 1) x.1 x.2.1, x.2.2.1, 4 * x.2.2.2 + 3))
      (step := fun n x v => v +
        4 * (x.2.2.2 + 1) * exponent_growth_step (n + 1) 2 x.1 (uniform_basis_polynomial_height_bound (n + 1) x.1 x.2.1) x.2.2.1 +
        4 * (x.2.2.2 + 1) * exponent_growth_step (n + 1) 2 (exponent_degree_bound x.1)
          (coefficient_height_bound_2 n x.1 (uniform_basis_polynomial_height_bound (n + 1) x.1 x.2.1)) x.2.2.1 +
        rank_degree_bound x.1 (4 * x.2.2.2 + 3))
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g1
    · exact Computable.pair m1
              (Computable.pair (computable_polynomial_height_bound (computable_succ m0) m1 dot_product_singleton_words)
               (Computable.pair ad_cube_apply_eq_ad_apply
                (computable_nat_add_3 (com_126 (Computable.const 4) number_field_polynomial_data_2) (Computable.const 3))))
    · exact computable_nat_add_3
              (computable_nat_add_3
               (computable_nat_add_3 det_102
                (com_126 (com_126 (Computable.const 4) (computable_succ determinant_product_equations_of_pos))
                 (computable_auxiliary_polynomial_bound (computable_succ s0) (Computable.const 2) s1
                  (computable_polynomial_height_bound (computable_succ s0) s1 s2) mul_vec_eq_zero_of_det_ne_zero)))
               (com_126 (com_126 (Computable.const 4) (computable_succ determinant_product_equations_of_pos))
                (computable_auxiliary_polynomial_bound (computable_succ s0) (Computable.const 2)
                 (computable_degree_bound_4 s1)
                 (computable_number_field_bound s0 s1 (computable_polynomial_height_bound (computable_succ s0) s1 s2))
                 mul_vec_eq_zero_of_det_ne_zero)))
              (computable_rank_bound_1 s1
               (computable_nat_add_3 (com_126 (Computable.const 4) determinant_product_equations_of_pos) (Computable.const 3)))
  exact base.comp (hn.pair (he.pair (hH.pair (ha.pair hb))))

private theorem computable_combined_polynomial_bound_2 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {n e H a b : α → ℕ}
    (hn : Computable n) (he : Computable e) (hH : Computable H) (ha : Computable a)
    (hb : Computable b) : Computable fun x => iterated_elimination_bound C (n x) (e x) (H x) (a x) (b x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      iterated_elimination_bound C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have symmetric_shear_conjugation : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have lift_compatibility_of_intertwining : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have m0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := symmetric_shear_conjugation.comp mt
    have dot_product_singleton_words := g1.comp mt
    have ad_cube_apply_eq_ad_apply := g2.comp mt
    have number_field_polynomial_data_2 := lift_compatibility_of_intertwining.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := symmetric_shear_conjugation.comp st
    have s2 := g1.comp st
    have mul_vec_eq_zero_of_det_ne_zero := g2.comp st
    have determinant_product_equations_of_pos := lift_compatibility_of_intertwining.comp st
    have det_102 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computable_param_rec
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => iterated_elimination_bound C n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun _ => 0)
      (m := fun n x => (x.1, uniform_basis_polynomial_height_bound (n + 1) x.1 x.2.1, x.2.2.1, 4 * x.2.2.2 + 3))
      (step := fun n x v => v +
        elimination_step_bound (n + 1) 2 x.1 (uniform_basis_polynomial_height_bound (n + 1) x.1 x.2.1) x.2.2.1
          (recursive_elimination_bound (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        elimination_step_bound (n + 1) 2 (exponent_degree_bound x.1)
          (coefficient_height_bound_2 n x.1 (uniform_basis_polynomial_height_bound (n + 1) x.1 x.2.1)) x.2.2.1
          (recursive_elimination_bound (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        multivariate_growth_bound C x.1 (x.1 + 1) x.2.2.1 (4 * x.2.2.2 + 3)
          (recursive_elimination_bound (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        (x.1 + 1) ^ (n + 1) * uniform_basis_polynomial_height_bound (n + 1) x.1 x.2.1 + 2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact Computable.const 0
    · exact Computable.pair m1
              (Computable.pair (computable_polynomial_height_bound (computable_succ m0) m1 dot_product_singleton_words)
               (Computable.pair ad_cube_apply_eq_ad_apply
                (computable_nat_add_3 (com_126 (Computable.const 4) number_field_polynomial_data_2) (Computable.const 3))))
    · exact computable_nat_add_3
              (computable_nat_add_3
               (computable_nat_add_3
                (computable_nat_add_3
                 (computable_nat_add_3 det_102
                  (computable_specialized_polynomial_bound_1 (computable_succ s0) (Computable.const 2) s1
                   (computable_polynomial_height_bound (computable_succ s0) s1 s2) mul_vec_eq_zero_of_det_ne_zero
                   (computable_recursive_elimination_bound (computable_succ s0) s1 s2 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos)))
                 (computable_specialized_polynomial_bound_1 (computable_succ s0) (Computable.const 2)
                  (computable_degree_bound_4 s1)
                  (computable_number_field_bound s0 s1 (computable_polynomial_height_bound (computable_succ s0) s1 s2))
                  mul_vec_eq_zero_of_det_ne_zero (computable_recursive_elimination_bound (computable_succ s0) s1 s2 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos)))
                (computable_auxiliary_height_bound hC s1 (computable_succ s1) mul_vec_eq_zero_of_det_ne_zero
                 (computable_nat_add_3 (com_126 (Computable.const 4) determinant_product_equations_of_pos) (Computable.const 3))
                 (computable_recursive_elimination_bound (computable_succ s0) s1 s2 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos)))
               (com_126 (computable_polynomial_part_pow (computable_succ s1) (computable_succ s0))
                (computable_polynomial_height_bound (computable_succ s0) s1 s2))) (Computable.const 2)
  exact base.comp (hn.pair (he.pair (hH.pair (ha.pair hb))))

theorem finite_parameter_bound_computable : ideal_growth_condition := by
  intro C hC
  have q0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have bracket_quadratic_form_le : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have definable_formula_exists_arrays : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have eva_104 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have definable_exists_finite_coefficient_data : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.1 :=
    Computable.fst.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have normal_level_polynomial_bound : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2 :=
    Computable.snd.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  exact computable_nat_add_3
          (computable_combined_polynomial_bound_2 hC q0 bracket_quadratic_form_le definable_formula_exists_arrays definable_exists_finite_coefficient_data
           (computable_nat_add_3 (com_126 (Computable.const 3) normal_level_polynomial_bound) (Computable.const 2)))
          (computable_polynomial_part_pow
           (computable_succ
            (com_126
             (com_126 (com_126 (Computable.const 6) q0) (computable_succ normal_level_polynomial_bound))
             (computable_polynomial_part_pow (Computable.const 4)
              (com_126 eva_104
               (computable_recursive_elimination_bound q0 bracket_quadratic_form_le definable_formula_exists_arrays definable_exists_finite_coefficient_data
                (computable_nat_add_3 (com_126 (Computable.const 3) normal_level_polynomial_bound) (Computable.const 2)))))))
           (computable_succ definable_exists_finite_coefficient_data))

end Corollaries_1.power_nonresonance
