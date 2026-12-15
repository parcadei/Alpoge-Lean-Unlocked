import P.HasAnalyticBound_M12227
import P.OnePointFactorNeZero_M86677
import P.PrimeIdealExtensionStep_M57646

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace is_split_prime

variable {F : Type} [Field F] [NumberField F]

theorem shear_mul_neg {R : Type} [CommRing R] (s : R) : two_by_two_matrix s * two_by_two_matrix (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two_by_two_matrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem symmetric_power_shear_injective {R : Type} [CommRing R] (s : R) (e : ℕ) :
    Function.Injective (symmetric_power_matrix (two_by_two_matrix s) e).mulVec := by
  have h : symmetric_power_matrix (two_by_two_matrix (-s)) e * symmetric_power_matrix (two_by_two_matrix s) e = 1 := by
    rw [← symmetric_power_matrix_mul, shear_mul_neg, symmetric_power_matrix_one]
  intro v w hvw
  have := congrArg (symmetric_power_matrix (two_by_two_matrix (-s)) e).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this

theorem house_pow_mul_nat_le (s : 𝓞 F) (p n q : ℕ) :
    house (((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F)) : F) ≤ n * house (s : F) ^ p := by
  have : ((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F) : F) = (n : F) * (s : F) ^ p := by
    push_cast
    ring
  rw [this, house_nat_mul]
  gcongr
  exact (house_pow _ _).le

theorem symmetric_power_entry_bound (s : 𝓞 F) (e : ℕ) (k i : Fin e) :
    lie_hom_of_commutator (symmetric_power_matrix (two_by_two_matrix s) e k i) ≤ e * (Real.log 2 + lie_hom_of_commutator s) := by
  set m : ℝ := max 1 (house (s : F)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have h_loc_576 : symmetric_power_matrix (two_by_two_matrix s) e k i = s ^ ((i : ℕ) - k) * ((i : ℕ).choose k : 𝓞 F) * 1 ^ (e - 1 - i) :=
    IntegralMatrices.triangular_action_entry s 1 k i
  have hch : ((i : ℕ).choose k : ℝ) ≤ 2 ^ e := by
    have h1 := Nat.choose_le_two_pow (i : ℕ) k
    have h2 : 2 ^ (i : ℕ) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) i.2.le
    exact_mod_cast h1.trans h2
  have ten_101 : house (s : F) ^ ((i : ℕ) - k) ≤ m ^ e :=
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hm1 (by omega))
  have hB : 1 ≤ 2 ^ e * m ^ e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hm1)
  have hle : max 1 (house ((symmetric_power_matrix (two_by_two_matrix s) e k i : 𝓞 F) : F)) ≤ 2 ^ e * m ^ e := by
    refine max_le hB ?_
    rw [h_loc_576]
    refine (house_pow_mul_nat_le s _ _ _).trans ?_
    exact mul_le_mul hch ten_101 (pow_nonneg (house_nonneg _) _) (by positivity)
  have exh_100 := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at exh_100
  unfold lie_hom_of_commutator
  rw [← hm]
  linarith

end is_split_prime

theorem split_prime_property : is_split_prime := by
  intro A s e S hS
  have h := A.dg.generated_sublattice_map_bound (symmetric_power_matrix (two_by_two_matrix s) e) S (e * (Real.log 2 + lie_hom_of_commutator s)) hS
    (is_split_prime.symmetric_power_shear_injective s e) (is_split_prime.symmetric_power_entry_bound s e)
  rwa [Fintype.card_fin] at h

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
