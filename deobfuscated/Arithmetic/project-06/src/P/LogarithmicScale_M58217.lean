import P.LiftMonoBounds_M40786
import P.MemSupMultiplesIff_M70776

namespace w_arith.E.PrimePowerResidues

def logarithmic_scale (n : ℕ) : ℕ := (108 * n + 72) * (n + 1) + mem_sup_multiples_iff 2000 n + 10
def log_growth_index (n : ℕ) : ℕ := 530 + 224 * n
def logarithmic_growth_index_1 (n : ℕ) : ℕ := 2 * (logarithmic_scale n * log_growth_index n) + 10 * (logarithmic_scale n + 30)

open Ari_102 in
def logarithmic_bound_condition_2 : Prop := ∀ {A : DenseRationalPlaceSystem} (d : SubspaceDegree A), d.UniformBoxBounds 2000 → ∀ (n : ℕ) (J t : ℝ), 0 < n →
  10 ^ 6 * ((mem_sup_multiples_iff 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (logarithmic_scale n * log_growth_index n) ≤ J → Real.log J ≤ t →
  Pri_100.moment_bound_condition d (fun p _ _ _ 𝒥 => Pri_101.moment_admissibility (p := p) 𝒥) n 10 2 (logarithmic_scale n) (logarithmic_scale n * log_growth_index n) J t

end w_arith.E.PrimePowerResidues
