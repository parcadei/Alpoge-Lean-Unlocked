module

public import P.PrimeFactorCondition_M77324

@[expose] public section

namespace Corollaries_1.power_nonresonance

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

private theorem computable_mul_add {f : α → ℕ} (hf : Computable f) (c e : ℕ) :
    Computable fun a => c * f a + e :=
  computable_nat_add_3 (com_126 (Computable.const c) hf) (Computable.const e)

private theorem computable_bounded_polynomials {d H : α → ℕ} (hd : Computable d) (hH : Computable H) :
    Computable fun a => coefficient_height_power_bound (d a) (H a) :=
  show Computable fun a => ((2 * d a + 1) * ((d a + 1) * H a)) ^ (2 * d a + 1) from
    computable_polynomial_part_pow
      (com_126 (computable_mul_add hd 2 1) (com_126 (computable_mul_add hd 1 1) hH
        |>.of_eq fun a => by rw [one_mul]))
      (computable_mul_add hd 2 1)

private theorem computable_degree_interval_bound {d H b : α → ℕ} (hd : Computable d) (hH : Computable H)
    (hb : Computable b) : Computable fun a => polynomial_size_bound_7 (d a) (H a) (b a) :=
  show Computable fun a => coefficient_height_power_bound (d a) (H a) + 18 * (d a + 1) * (b a + 1) from
    computable_nat_add_3 (computable_bounded_polynomials hd hH)
      (com_126 (com_126 (Computable.const 18)
        ((computable_mul_add hd 1 1).of_eq fun a => by rw [one_mul]))
        ((computable_mul_add hb 1 1).of_eq fun a => by rw [one_mul]))

private theorem computable_interval_parameter {H : α → ℕ} (hH : Computable H) :
    Computable fun a => polynomial_size_bound_6 (H a) :=
  show Computable fun a => 2 * H a + 3 from computable_mul_add hH 2 3

private theorem computable_polynomial_finset {e : α → ℕ} (he : Computable e) :
    Computable fun a => polynomial_size_cutoff_2 (e a) :=
  show Computable fun a => 4 * (e a + 1) from
    com_126 (Computable.const 4) ((computable_mul_add he 1 1).of_eq fun a => by
      rw [one_mul])

private theorem computable_exponent_bound {e b : α → ℕ} (he : Computable e) (hb : Computable b) :
    Computable fun a => scaled_polynomial_size_cutoff (e a) (b a) :=
  show Computable fun a => 12 * (polynomial_size_cutoff_2 (e a) + 1) * (b a + 1) from
    com_126 (com_126 (Computable.const 12)
        ((computable_mul_add (computable_polynomial_finset he) 1 1).of_eq fun a => by rw [one_mul]))
      ((computable_mul_add hb 1 1).of_eq fun a => by rw [one_mul])

private theorem computable_block_bound_1 {d H J l : α → ℕ} (hd : Computable d)
    (hH : Computable H) (blo_104 : Computable J) (hl : Computable l) :
    Computable fun a => polynomial_family_bound (d a) (H a) (J a) (l a) :=
  show Computable fun a => ((d a + 1) * H a * (J a * l a + 1) ^ d a) ^ J a from
    computable_polynomial_part_pow
      (com_126
        (com_126 ((computable_mul_add hd 1 1).of_eq fun a => by rw [one_mul]) hH)
        (computable_polynomial_part_pow ((computable_mul_add (com_126 blo_104 hl) 1 1).of_eq fun a => by
          rw [one_mul]) hd))
      blo_104

private theorem computable_parametric_polynomial_bound {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H J : α → ℕ}
    (hd : Computable d) (hH : Computable H) (blo_104 : Computable J) :
    Computable fun a => polynomial_family_iteration_bound K (d a) (H a) (J a) := by
  have hS := computable_block_bound_1 hd hH blo_104 (computable_interval_parameter hH)
  have h_loc_20812 : Computable fun a =>
      K (J a * d a) (polynomial_family_bound (d a) (H a) (J a) (polynomial_size_bound_6 (H a))) 0 :=
    hK.comp (Computable.pair (com_126 blo_104 hd) (Computable.pair hS (Computable.const 0)))
  exact computable_nat_add_3
    (com_126 (com_126 hS (computable_polynomial_part_pow (Computable.const 2)
      (com_126 blo_104 hd))) h_loc_20812) hS

private theorem computable_coefficient_bound {d H e b : α → ℕ} (hd : Computable d)
    (hH : Computable H) (he : Computable e) (hb : Computable b) :
    Computable fun a => polynomial_size_increment_budget (d a) (H a) (e a) (b a) :=
  show Computable fun a => 12 * (b a + 1) *
      (polynomial_size_cutoff_2 (e a) * polynomial_size_bound_6 (H a) + d a * scaled_polynomial_size_cutoff (e a) (b a)) +
        polynomial_size_bound_7 (d a) (H a) (b a) from
    computable_nat_add_3
      (com_126
        (com_126 (Computable.const 12)
          ((computable_mul_add hb 1 1).of_eq fun a => by rw [one_mul]))
        (computable_nat_add_3 (com_126 (computable_polynomial_finset he) (computable_interval_parameter hH))
          (com_126 hd (computable_exponent_bound he hb))))
      (computable_degree_interval_bound hd hH hb)

private theorem computable_parametric_coefficient_bound {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H e b : α → ℕ}
    (hd : Computable d) (hH : Computable H) (he : Computable e) (hb : Computable b) :
    Computable fun a => iterated_polynomial_family_bound K (d a) (H a) (e a) (b a) :=
  show Computable fun a => polynomial_size_increment_budget (d a) (H a) (e a) (b a) ^ (e a + 1) +
      scaled_polynomial_size_cutoff (e a) (b a) * polynomial_size_bound_6 (H a) +
      9 * polynomial_family_iteration_bound K (d a) (H a) (scaled_polynomial_size_cutoff (e a) (b a)) *
        polynomial_size_bound_7 (d a) (H a) (b a) ^ (4 * e a + 5) + 1 from
    computable_nat_add_3
      (computable_nat_add_3
        (computable_nat_add_3
          (computable_polynomial_part_pow (computable_coefficient_bound hd hH he hb)
            ((computable_mul_add he 1 1).of_eq fun a => by rw [one_mul]))
          (com_126 (computable_exponent_bound he hb) (computable_interval_parameter hH)))
        (com_126
          (com_126 (Computable.const 9)
            (computable_parametric_polynomial_bound hK hd hH (computable_exponent_bound he hb)))
          (computable_polynomial_part_pow (computable_degree_interval_bound hd hH hb) (computable_mul_add he 4 5))))
      (Computable.const 1)

private theorem computable_composite_search_bound {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H k e b : α → ℕ}
    (hd : Computable d) (hH : Computable H) (hk : Computable k) (he : Computable e)
    (hb : Computable b) :
    Computable fun a => polynomial_count_bound K (d a) (H a) (k a) (e a) (b a) :=
  show Computable fun a => iterated_polynomial_family_bound K (d a) (H a) (e a) (b a) +
      (3 * (b a + 1) * 4 ^ (k a * polynomial_size_bound_7 (d a) (H a) (b a))) ^ (e a + 1) from
    computable_nat_add_3 (computable_parametric_coefficient_bound hK hd hH he hb)
      (computable_polynomial_part_pow
        (com_126
          (com_126 (Computable.const 3)
            ((computable_mul_add hb 1 1).of_eq fun a => by rw [one_mul]))
          (computable_polynomial_part_pow (Computable.const 4)
            (com_126 hk (computable_degree_interval_bound hd hH hb))))
        ((computable_mul_add he 1 1).of_eq fun a => by rw [one_mul]))

private theorem computable_degree_height_bound_2 {d H : α → ℕ} (hd : Computable d)
    (hH : Computable H) : Computable fun a => polynomial_degree_height_bound (d a) (H a) :=
  show Computable fun a => coefficient_height_power_bound (d a) (H a) + 2 * d a + 2 from
    computable_nat_add_3 (computable_nat_add_3 (computable_bounded_polynomials hd hH)
      (com_126 (Computable.const 2) hd)) (Computable.const 2)

theorem polynomial_bounds_computable_1 : prime_polynomial_local_condition := by
  intro K hK
  refine ⟨?_, ?_, ?_⟩
  · exact computable_composite_search_bound hK Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  · have hd : Computable fun x : ℕ × ℕ × ℕ => x.1 := Computable.fst
    have hH : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
    have hk : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    exact computable_composite_search_bound hK hd hH hk (Computable.const 0)
      (com_126 (Computable.const 4) (computable_polynomial_part_pow (Computable.const 4)
        (com_126 hk (computable_degree_height_bound_2 hd hH))))
  · exact computable_composite_search_bound hK (Computable.const 1) (Computable.const 1)
      (Computable.const 2) Computable.fst Computable.snd

end Corollaries_1.power_nonresonance
