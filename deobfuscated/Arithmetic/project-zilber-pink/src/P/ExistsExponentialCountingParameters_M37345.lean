module
public import P.FermionicVacuumRelations_M55193
import P.ExistsNonzeroGeneratorsWithOne_M76981

@[expose] public section

namespace Ari_102.PolynomialEliminationData.ModularCombinatorics
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section

def log_deriv_sum_eq_zero_of_prod_eq_one (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (integral_field_realization_norm_of_coords v : ℤ) - 2 ^ d)

abbrev Equ_100 (i d : ℕ) := Fin (i + 1) × Fin (d + 1)

def witt_linear_map {i d : ℕ} (φ : Equ_100 i d → F) : DifferentialHeightData := ∏ j : Fin (i + 1), mono j (log_deriv_sum_eq_zero_of_prod_eq_one d fun t => φ (j, t))

variable {i d c m D : ℕ}

lemma witt_linear_map_degree_bound (hD : 2 ^ d ≤ D) (φ : Equ_100 i d → F) : isi_100 D (witt_linear_map φ) ≤ 2 ^ (i + 1) := by
  have hD' : (2 : ℤ) ^ d ≤ D := by exact_mod_cast hD
  simpa [witt_linear_map] using is_polynomial_degree_bound.product_bound_le_pow_card_mul (D := D) (b := 1)
    (f := fun j : Fin (i + 1) => mono j (log_deriv_sum_eq_zero_of_prod_eq_one d fun t => φ (j, t))) fun j => by
      have h1 : ((integral_field_realization_norm_of_coords fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ d * 2 := by
        exact_mod_cast (pow_succ 2 d) ▸ binary_encoding_lt_two_pow fun t => φ (j, t)
      refine (determinant_semi_invariant_mono (abs_le.2 ⟨?_, ?_⟩)).trans_eq (pow_one 2).symm <;>
        simp only [log_deriv_sum_eq_zero_of_prod_eq_one] <;> linarith [Nat.cast_nonneg (α := ℤ) (integral_field_realization_norm_of_coords fun t => φ (j, t))]

lemma witt_linear_map_support (φ : Equ_100 i d → F) : LieSupportProjector 0 (i + 1) (witt_linear_map φ) :=
  LieSupportProjector.witt_filtration_finset_prod fun j _ => mono_mem_lie_window _ (Nat.zero_le _) j.isLt

lemma product_zero_or_monomial {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = tripotent_period_estimate (∑ r, Finsupp.single (v r) (a r)) := by
  simp [mono, tripotent_period_estimate, AddMonoidAlgebra.prod_single]

lemma mono_eq_mul_scalar (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : DifferentialHeightData) := by
  cases s <;> simp [mono]

def exists_exponential_counting_parameters (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def encard_le_of_finset_card_le (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : Equ_100 i d) : F := valuation_nat_cast_eq_one_of_ne_zero (d + 1) (exists_exponential_counting_parameters d c p a.1) a.2

lemma counting_parameter_projection (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    integral_field_realization_norm_of_coords (fun t => encard_le_of_finset_card_le d c p (j, t)) = exists_exponential_counting_parameters d c p j := by
  show integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero (d + 1) (exists_exponential_counting_parameters d c p j)) = _
  refine decode_encode_of_lt_two_pow ?_
  rw [pow_succ]
  have := p.2.isLt
  induction j using Fin.lastCases with
  | last => simp only [exists_exponential_counting_parameters, Fin.snoc_last]; omega
  | cast j => have := (p.1 j).isLt; simp only [exists_exponential_counting_parameters, Fin.snoc_castSucc]; omega

lemma encard_le_of_unique_relation (h : c + m < 2 ^ d) : (encard_le_of_finset_card_le (i := i) (m := m) d c).Injective := by
  intro p q hpq
  have key (j : Fin (i + 1)) : exists_exponential_counting_parameters d c p j = exists_exponential_counting_parameters d c q j := by
    rw [← counting_parameter_projection h p j, ← counting_parameter_projection h q j, hpq]
  have h1 (j : Fin i) := key j.castSucc
  have h2 := key (Fin.last i)
  simp only [exists_exponential_counting_parameters, Fin.snoc_castSucc, Fin.snoc_last] at h1 h2
  have := p.2.isLt
  have := q.2.isLt
  exact Prod.ext (funext fun j => Fin.ext (by have := h1 j; omega)) (Fin.ext (by omega))

lemma witt_linear_map_eq_period_estimate (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    witt_linear_map (encard_le_of_finset_card_le d c p) = tripotent_period_estimate (weighted_determinant_equations Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  have hc : c ≤ 2 ^ d := by omega
  have hm : p.2.1 ≤ 2 ^ d := by have := p.2.isLt; omega
  simp only [witt_linear_map, log_deriv_sum_eq_zero_of_prod_eq_one, counting_parameter_projection h, Fin.prod_univ_castSucc, exists_exponential_counting_parameters, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last]
  rw [product_zero_or_monomial, weighted_determinant_equations]
  congr 3
  · funext r
    congr 1
    push_cast [Nat.cast_sub hc]
    ring
  · push_cast [Nat.cast_sub hm]
    ring

theorem witt_sum_height_comparison {w : DifferentialHeightData} (hD : 0 < D) (hn : isi_100 D w ≤ 2 ^ m) (he : LieSupportProjector 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (Equ_100 i d → F) → SignType, height_data_comparison i (∑ φ, witt_linear_map φ * (β φ : DifferentialHeightData)) w := by
  obtain ⟨b, hb⟩ := inp_100 (i := i) (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e lie_bracket_eq_zero_of_ne j hj => ⟨⟨j, (he e lie_bracket_eq_zero_of_ne j hj).2⟩, rfl⟩
  have hi := encard_le_of_unique_relation (i := i) (m := m) h
  let β := Function.extend (encard_le_of_finset_card_le (i := i) (m := m) d (D * m)) (fun p => b p.1 p.2) fun _ => 0
  refine ⟨β, ?_⟩
  rw [← Fintype.sum_of_injective _ hi (fun p => witt_linear_map (encard_le_of_finset_card_le d (D * m) p) * ((b p.1 p.2 : SignType) : DifferentialHeightData))
    (fun φ => witt_linear_map φ * (β φ : DifferentialHeightData)) (fun φ hφ => by simp [β, Function.extend_apply' _ _ _ hφ])
    fun p => by simp [β, hi.extend_apply]]
  simpa only [Fintype.sum_prod_type, witt_linear_map_eq_period_estimate h, mul_assoc, ← mono_eq_mul_scalar] using hb

end
end Ari_102.PolynomialEliminationData.ModularCombinatorics
