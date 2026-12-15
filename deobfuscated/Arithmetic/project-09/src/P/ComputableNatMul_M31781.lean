import P.FinsumOverFiberEqBaseAddIte_M06603

namespace w_arith.witt_homogeneous_certificate

namespace polynomial_coefficient_condition_15

theorem computable_nat_add_3 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

theorem com_126 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

theorem computable_polynomial_part_pow {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

theorem computable_pointwise_max {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

theorem iterate_eq_nat_rec (f : ℕ → ℕ) (n j : ℕ) :
    f^[j] n = Nat.rec (motive := fun _ => ℕ) n (fun _ value => f value) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih]

theorem sup_range_eq_rec (g : ℕ → ℕ) (n : ℕ) :
    (Finset.range (n + 1)).sup g = Nat.rec (motive := fun _ => ℕ) (g 0) (fun k value => max (g (k + 1)) value) n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.range_add_one, Finset.sup_insert, ih]

theorem computable_sup_range {α : Type} [Primcodable α] {g : α → ℕ → ℕ} {n : α → ℕ} (hg : Computable₂ g)
    (hn : Computable n) : Computable fun a => (Finset.range (n a + 1)).sup (g a) := by
  have step : Computable₂ fun (a : α) (q : ℕ × ℕ) => max (g a (q.1 + 1)) q.2 :=
    computable_pointwise_max (hg.comp Computable.fst (computable_nat_add_3 (Computable.fst.comp Computable.snd) (Computable.const 1)))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec hn (hg.comp Computable.id (Computable.const 0)) step).of_eq fun a =>
    (sup_range_eq_rec (g a) (n a)).symm

theorem computable_scaled_span_power {e : ℕ → ℕ} (he : Computable e) : Computable (scaled_span_pow_mul_mem e) := by
  have next : Computable fun n => e n + 1 := computable_nat_add_3 he (Computable.const 1)
  exact (computable_nat_add_3 Computable.id (computable_polynomial_part_pow next next)).of_eq fun n => rfl

theorem computable_local_coordinate_height {e : ℕ → ℕ} (he : Computable e) : Computable₂ (local_coordinate_height e) := by
  have step : Computable₂ fun (_ : ℕ × ℕ) (q : ℕ × ℕ) => scaled_span_pow_mul_mem e q.2 :=
    (computable_scaled_span_power he).comp (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.snd Computable.fst step).of_eq fun p =>
    (iterate_eq_nat_rec (scaled_span_pow_mul_mem e) p.1 p.2).symm

theorem polynomial_degree_bound_computable : Computable unary_polynomial_degree_bound_1 := by
  have three : Computable fun n : ℕ => n + 3 := computable_nat_add_3 Computable.id (Computable.const 3)
  have four : Computable fun n : ℕ => n + 4 := computable_nat_add_3 Computable.id (Computable.const 4)
  exact (computable_nat_add_3 (computable_nat_add_3 (com_126 three (computable_polynomial_part_pow four three)) Computable.id)
    (Computable.const 4)).of_eq fun n => rfl

theorem computable_number_field_polynomial_bound : Computable fiber_polynomial_size_bound := by
  have two : Computable fun n : ℕ => n + 2 := computable_nat_add_3 Computable.id (Computable.const 2)
  exact (computable_polynomial_part_pow two (com_126 (Computable.const 2) (computable_polynomial_part_pow two (Computable.const 2)))).of_eq
    fun n => rfl

theorem computable_shifted_cubic_degree_bound : Computable fun n => polynomial_degree_bound_13 3 (n + 2) := by
  have two : Computable fun n : ℕ => n + 2 := computable_nat_add_3 Computable.id (Computable.const 2)
  have null : Computable fun n : ℕ => number_field_degree_bound 3 (n + 2) :=
    (computable_nat_add_3 (com_126 (Computable.const 3) (computable_polynomial_part_pow two (Computable.const (2 ^ 3))))
      (Computable.const 1)).of_eq fun n => rfl
  exact (computable_polynomial_part_pow (computable_nat_add_3 null (Computable.const 1)) (Computable.const (2 * 3))).of_eq fun n => rfl

theorem computable_fiber_sum {e : ℕ → ℕ} (he : Computable e) : Computable (finsum_over_fiber_eq_base_add_ite e) := by
  have one : Computable fun n : ℕ => n + 1 := computable_nat_add_3 Computable.id (Computable.const 1)
  have size : Computable fun n => local_coordinate_height e (unary_polynomial_degree_bound_1 n) (unary_polynomial_degree_bound_1 n) :=
    (computable_local_coordinate_height he).comp polynomial_degree_bound_computable polynomial_degree_bound_computable
  exact (computable_nat_add_3 (computable_nat_add_3 (computable_nat_add_3 (computable_nat_add_3
    (com_126 one (computable_number_field_polynomial_bound.comp size)) polynomial_degree_bound_computable) (Computable.const 1))
    (com_126 (Computable.const 8) (computable_polynomial_part_pow one (Computable.const 3))))
    (com_126 computable_shifted_cubic_degree_bound one)).of_eq fun n => rfl

theorem computable_lift {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (lift e C) := by
  have family : Computable₂ fun (p : ℕ × ℕ) (j : ℕ) => C (local_coordinate_height e (unary_polynomial_degree_bound_1 p.1) j) p.2 :=
    hC.comp ((computable_local_coordinate_height he).comp (polynomial_degree_bound_computable.comp (Computable.fst.comp Computable.fst))
      Computable.snd) (Computable.snd.comp Computable.fst)
  exact (computable_sup_range family (polynomial_degree_bound_computable.comp Computable.fst)).of_eq fun p => rfl

end polynomial_coefficient_condition_15

open polynomial_coefficient_condition_15 in
theorem coefficient_condition_of_polynomial_system : polynomial_coefficient_condition_15 := fun _ _ he hC => ⟨computable_fiber_sum he, computable_lift he hC⟩

end w_arith.witt_homogeneous_certificate
