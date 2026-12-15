module
public import P.LinearIndependenceBound_M54080
public import P.ComputableNatMul_M52345
public import P.ComputableNatMul_M50662

@[expose] public section

namespace Corollaries_1

variable {α : Type} [Primcodable α]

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

private theorem computable_pointwise_max {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem com_103 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_nat_div_1 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a / g a :=
  Primrec.nat_div.to_comp.comp hf hg

private theorem computable_mul_add {f : α → ℕ} (hf : Computable f) (a b : ℕ) :
    Computable fun x => a * f x + b :=
  computable_nat_add_3 (com_126 (Computable.const a) hf) (Computable.const b)

private theorem computable_pow_choose_two {f : α → ℕ} (hf : Computable f) :
    Computable fun x => 2 ^ (f x * (f x - 1) / 2) :=
  computable_polynomial_part_pow (Computable.const 2)
    (computable_nat_div_1 (com_126 hf (com_103 hf (Computable.const 1)))
      (Computable.const 2))

private theorem computable_curve_bound {K : ℕ → ℕ} (hK : Computable K) :
    Computable (iterated_parameter_bound K) :=
  show Computable fun m : ℕ => 3888 * max (K (3 * m + 7)) 1 ^ 2 from
    com_126 (Computable.const 3888)
      (computable_polynomial_part_pow (computable_pointwise_max (hK.comp (computable_mul_add Computable.id 3 7))
        (Computable.const 1)) (Computable.const 2))

private theorem computable_fixed_dimension_bound (d s : ℕ) : Computable (degree_size_bound d s) :=
  show Computable fun k : ℕ => 2 ^ (k * (k - 1) / 2) * (d * s) ^ k from
    com_126 (computable_pow_choose_two Computable.id)
      (computable_polynomial_part_pow (Computable.const _) Computable.id)

private theorem computable_curve_triple_bound {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) (hR : Computable R) (t : ℕ) :
    Computable fun p : ℕ × ℕ × ℕ => quadratic_scale_independence_bound C P R t p.1 p.2.1 p.2.2 := by
  have hm : Computable fun p : ℕ × ℕ × ℕ => 2 * p.2.2 + 1 :=
    computable_mul_add (Computable.snd.comp Computable.snd) 2 1
  exact com_126 (com_126 (com_126 (hC.comp Computable.fst hm)
    (Computable.const _)) (hP.comp hm)) (hR.comp (Computable.fst.comp Computable.snd))

private theorem computable_weierstrass_independence_bound (m l : ℕ) {C : ℕ → ℕ → ℕ} {P : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) : Computable (linear_independence_bound m l C P) := by
  have hm : Computable fun n : ℕ => 4 * n + 3 := computable_mul_add Computable.id 4 3
  exact com_126 (com_126 (com_126 (Computable.const _)
    (computable_polynomial_part_pow (computable_nat_add_3 Computable.id (Computable.const 1)) (Computable.const 2)))
    (hC.comp (Computable.const 0) hm)) (hP.comp hm)

private theorem computable_binary_independence_bound {S : ℕ → ℕ → ℕ → ℕ}
    (hS : Computable fun p : ℕ × ℕ × ℕ => S p.1 p.2.1 p.2.2) (d : ℕ) :
    Computable₂ (triangular_pow_mul_specialized_degree_factor S d) := by
  have hS' : Computable fun p : ℕ × ℕ => S p.1 0 p.2 :=
    hS.comp (Computable.pair Computable.fst (Computable.pair (Computable.const 0) Computable.snd))
  exact com_126 (com_126 (computable_pow_choose_two Computable.fst) hS')
    (computable_polynomial_part_pow (Computable.const _) (com_103 Computable.fst (Computable.const 1)))

private theorem computable_degree_bound_5 (d : ℕ) :
    Computable (degree_weight_bound d) :=
  com_126 (computable_pow_choose_two Computable.id)
    (computable_polynomial_part_pow (Computable.const _) (com_103 Computable.id (Computable.const 1)))

private theorem computable_auxiliary_triple (m l : ℕ) {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) (hR : Computable R) (t : ℕ) :
    Computable fun p : ℕ × ℕ × ℕ => linear_independence_bound_4 m l C P R t p.1 p.2.1 p.2.2 :=
  computable_nat_add_3 (computable_nat_add_3 (Computable.const 1) (computable_curve_triple_bound hC hP hR t))
    ((computable_weierstrass_independence_bound m l hC hP).comp (Computable.snd.comp Computable.snd))

private theorem computable_independence_transform {D : ℕ → ℕ} (hD : Computable D) :
    Computable (derived_independence_bound D) :=
  com_126 hD (Computable.const _)

private theorem computable_triple_bound_1 {S : ℕ → ℕ → ℕ → ℕ}
    (hS : Computable fun p : ℕ × ℕ × ℕ => S p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ => independence_rank_bound S p.1 p.2.1 p.2.2 :=
  com_126 hS (Computable.const _)

theorem primitive_recursive_construction_2 : curve_basis_condition := by
  intro K hK
  have hC : Computable₂ derivative_index := effective_curve_condition.2.1
  have hP := computable_curve_bound hK
  have hR : Computable (independence_bound_transform K) := computable_fixed_dimension_bound _ _
  have hS : Computable fun p : ℕ × ℕ × ℕ => independence_bound_1 K p.1 p.2.1 p.2.2 :=
    computable_curve_triple_bound hC hP hR _
  exact ⟨hS, computable_weierstrass_independence_bound _ _ hC hP, computable_binary_independence_bound hS _, hR,
    computable_degree_bound_5 _, computable_auxiliary_triple _ _ hC hP hR _,
    computable_independence_transform (computable_nat_bound.2.2.2 K hK),
    computable_triple_bound_1 hS⟩

end Corollaries_1
