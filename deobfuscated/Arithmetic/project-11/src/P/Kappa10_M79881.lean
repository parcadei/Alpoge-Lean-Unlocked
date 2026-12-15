import P.BlockMemLieAlgebraIff_M17137
import P.ColumnMinorPolynomial_M86354
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
def kappa4_1 (N t : ℕ) : ℕ := 24 * N * (N + 1) * (t + 1)
def kappa5_1 (N t : ℕ) : ℕ := kappa4_1 N t ^ 2
def kappa6_1 (N q : ℕ) : ℕ := Nat.log 2 (8 * (q + 1) * N) + 1
def kappa7_1 (N q : ℕ) : ℕ := N + (kappa6_1 N q + 1) * N + kappa6_1 N q
def kappa8_1 (N q : ℕ) : ℕ := kappa6_1 N q + 2 * kappa7_1 N q + 4
def kappa9_1 (N q t : ℕ) : ℕ := 16 * N * kappa8_1 N q * (t + 1)
def kappa10_1 (N q t : ℕ) : ℕ := 4 ^ ((kappa9_1 N q t + 3 + kappa6_1 N q + 1) / 2) - 1
def kappa11_1 (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (kappa9_1 N q t + kappa8_1 N q) + 1
def kappa12_1 (N q d t : ℕ) : ℕ := (4 * kappa10_1 N q t + 4) * (kappa10_1 N q t + 1) * (kappa5_1 N t +
    1) + 8 * kappa11_1 N q d t + 5
def kappa13_1 (N q d t : ℕ) : ℕ := d * ((kappa10_1 N q t + 1) * N * (kappa9_1 N q t + kappa8_1 N q) + 1)
def kappa14_1 (N q d t : ℕ) : ℕ := N * (kappa9_1 N q t + kappa8_1 N q) * kappa12_1 N q d t
def packing_index_count (N q t : ℕ) (g : fin_prod_bounded_multiindex N q (kappa5_1 N t)) : ℕ :=
  kappa9_1 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - kappa8_1 N q
def kappa15_1 (N q t : ℕ) : ℕ := kappa9_1 N q t * N * kappa5_1 N t
def kappa16_1 (N q d t : ℕ) : ℕ := polynomial_dimension_bound_2 (kappa10_1 N q t) (kappa14_1 N q d t)
def kappa17_1 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * kappa12_1 N q d t * (2 * kappa11_1 N q d t * kappa13_1 N q d t + 2 * kappa11_1 N q d t) + kappa12_1 N q
      d t +
    2 * kappa16_1 N q d t * N)
def recursive_packing_bound (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * kappa16_1 N q d t
  | j + 2 => recursive_packing_bound N q d t u (j + 1) + kappa16_1 N q d t +
      (d - 1) * (4 * (recursive_packing_bound N q d t u (j + 1) + kappa16_1 N q d t) + 2 + kappa17_1 N q d t u)
def kappa19_1 (N q d t u j : ℕ) : ℕ := 4 * (recursive_packing_bound N q d t u (j - 1) + kappa16_1 N q d t) + 2 + kappa17_1 N q d t u
def recursive_kappa_bound (N q d t u : ℕ) : ℕ → ℕ
  | 0 => kappa12_1 N q d t
  | j + 1 => kappa19_1 N q d t u (j + 2)
def kappa20_1 (N q t : ℕ) : ℕ := q * (kappa5_1 N t + 1) ^ N
def kappa21_1 (N q d t : ℕ) : ℕ :=
  4 * kappa11_1 N q d t * kappa13_1 N q d t + 4 * kappa11_1 N q d t + kappa15_1 N q t * kappa20_1 N q t * (8 * d * N +
      8) + 4 * N + 4
def kappa22_1 (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + kappa10_1 N q t + kappa5_1 N t + kappa11_1 N q d t + kappa12_1 N q d t + kappa13_1 N q d t + kappa15_1 N q t +
    kappa14_1 N q d t + kappa16_1 N q d t + kappa17_1 N q d t u + recursive_packing_bound N q d t u (d + 1) + kappa19_1 N q d t u (d +
        1) +
    kappa21_1 N q d t + kappa20_1 N q t + 10) ^ 8

def polynomial_index_weight (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : polynomial_index_family_1 N q d (kappa5_1 N t) → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * kappa11_1 N q d t + 1 / (2 * kappa13_1 N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * kappa11_1 N q d t + c ρ i + 1 / (2 * kappa13_1 N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * kappa11_1 N q d t - (kappa9_1 N q t * ∑ i, c ρ i + N * kappa8_1 N q) + 1 / (2 * kappa13_1 N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * kappa11_1 N q d t : ℝ), (2 * kappa11_1 N q d t + 1 / (2 * kappa13_1 N q d t)) * kappa13_1 N q d t + 2 * kappa11_1 N
        q d t,
      kappa21_1 N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, kappa21_1 N q d t, kappa21_1 N q d t]
          : Fin 8 → ℝ) k
  | _ => kappa21_1 N q d t

def recursive_height_bound_1 (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * kappa11_1 N q d t * kappa13_1 N q d t + kappa11_1 N q d t + 1) * kappa12_1 N q d t
  | j + 1 => d * (kappa12_1 N q d t * ((2 * kappa11_1 N q d t + 1 / (2 * kappa13_1 N q d t)) * kappa13_1 N q d t + 2 * kappa11_1
      N q d t) +
      kappa16_1 N q d t * N) + (1 + 1 / (4 * d)) * h' * recursive_packing_bound N q d t u (j + 2)

end ExplicitBounds_1.EffectiveSubspace_1
