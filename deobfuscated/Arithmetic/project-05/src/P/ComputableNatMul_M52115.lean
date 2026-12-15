module
public import P.PrimeDegreeCutoff_M24121
public import P.PrimrecPow_M72202

@[expose] public section

namespace Corollaries_1

variable {α : Type} [Primcodable α]

private theorem computable_nat_add_3 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem com_126 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_weierstrass_bound_fst : Computable fun p : ℕ × ℕ => weierstrass_search_bound p.1 :=
  primitive_recursive_bound_condition.1.comp Computable.fst

private theorem computable_prime_polynomial_bound : Computable₂ prime_degree_cutoff_1 :=
  show Computable fun p : ℕ × ℕ => (p.2 + weierstrass_bound) * weierstrass_search_bound p.1 from
    com_126 (computable_nat_add_3 Computable.snd (Computable.const _)) computable_weierstrass_bound_fst

private theorem computable_prime_polynomial_fifteen : Computable₂ prime_coefficient_cutoff :=
  show Computable fun p : ℕ × ℕ => (7 * p.2 + weierstrass_bound) * weierstrass_search_bound p.1 from
    com_126
      (computable_nat_add_3 (com_126 (Computable.const 7) Computable.snd) (Computable.const _))
      computable_weierstrass_bound_fst

private theorem computable_prime_polynomial_eighteen : Computable₂ prime_exponent_bound_1 :=
  show Computable fun p : ℕ × ℕ => 2 * (8 * weierstrass_search_bound p.1 * (2 * p.2 + 20) + 1) + 1 from
    computable_nat_add_3 (com_126 (Computable.const 2)
      (computable_nat_add_3 (com_126 (com_126 (Computable.const 8)
        computable_weierstrass_bound_fst)
        (computable_nat_add_3 (com_126 (Computable.const 2) Computable.snd)
          (Computable.const 20))) (Computable.const 1))) (Computable.const 1)

theorem primitive_recursive_condition_3 : polynomial_prime_hypothesis_2 :=
  ⟨computable_prime_polynomial_bound, computable_prime_polynomial_fifteen,
    computable_prime_polynomial_eighteen⟩

end Corollaries_1
