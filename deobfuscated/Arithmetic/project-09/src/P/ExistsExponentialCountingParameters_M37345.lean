module

public import P.FermionicVacuumRelations_M55193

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
  refine (size_prod_le _ _).trans ?_
  have h : ∀ j : Fin (i + 1), isi_100 D (mono j (log_deriv_sum_eq_zero_of_prod_eq_one d fun t => φ (j, t))) ≤ 2 := fun j => by
    refine determinant_semi_invariant_mono ?_
    have h1 : ((integral_field_realization_norm_of_coords fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ (d + 1) := by exact_mod_cast binary_encoding_lt_two_pow _
    have h2 : (2 : ℤ) ^ d ≤ D := by exact_mod_cast hD
    have h3 : (0 : ℤ) ≤ (integral_field_realization_norm_of_coords fun t => φ (j, t) : ℕ) := Int.natCast_nonneg _
    rw [pow_succ] at h1
    simp only [log_deriv_sum_eq_zero_of_prod_eq_one]
    rw [abs_le]
    constructor <;> linarith
  calc _ ≤ ∏ _j : Fin (i + 1), (2 : ℝ) := prod_le_prod₀ (fun j _ => matrix_norm_nonneg _ _) fun j _ => h j
    _ = 2 ^ (i + 1) := by simp

lemma witt_linear_map_support (φ : Equ_100 i d → F) : LieSupportProjector 0 (i + 1) (witt_linear_map φ) :=
  LieSupportProjector.witt_filtration_finset_prod fun j _ => mono_mem_lie_window _ (Nat.zero_le _) j.2

lemma product_zero_or_monomial {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = tripotent_period_estimate (∑ r, Finsupp.single (v r) (a r)) := by
  have key : ∀ s : Finset R, ∏ r ∈ s, mono (v r) (1, a r) = tripotent_period_estimate (∑ r ∈ s, Finsupp.single (v r) (a r)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [tripotent_period_estimate, AddMonoidAlgebra.one_def]
    | insert r s hr ih =>
      rw [prod_insert hr, sum_insert hr, ih]
      simp [mono, tripotent_period_estimate, AddMonoidAlgebra.single_mul_single]
  exact key univ

lemma mono_eq_mul_scalar (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : DifferentialHeightData) := by
  cases s <;> simp [mono]

def exists_exponential_counting_parameters (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def encard_le_of_finset_card_le (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : Equ_100 i d) : F := valuation_nat_cast_eq_one_of_ne_zero (d + 1) (exists_exponential_counting_parameters d c p a.1) a.2

lemma counting_parameter_projection (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    integral_field_realization_norm_of_coords (fun t => encard_le_of_finset_card_le d c p (j, t)) = exists_exponential_counting_parameters d c p j := by
  refine decode_encode_of_lt_two_pow (n := d + 1) (k := exists_exponential_counting_parameters d c p j) ?_
  rw [pow_succ]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [exists_exponential_counting_parameters, Fin.snoc_last]; omega
  · have := (p.1 j).2
    simp only [exists_exponential_counting_parameters, Fin.snoc_castSucc]; omega

lemma encard_le_of_unique_relation (h : c + m < 2 ^ d) : (encard_le_of_finset_card_le (i := i) (m := m) d c).Injective := by
  intro p q e
  have k : ∀ j, exists_exponential_counting_parameters d c p j = exists_exponential_counting_parameters d c q j := fun j => by rw [← counting_parameter_projection h, ← counting_parameter_projection h, e]
  refine Prod.ext (funext fun j => Fin.ext ?_) (Fin.ext ?_)
  · simpa [exists_exponential_counting_parameters] using k j.castSucc
  · have h1 := k (Fin.last i)
    have := p.2.2
    have := q.2.2
    simp only [exists_exponential_counting_parameters, Fin.snoc_last] at h1
    omega

lemma witt_linear_map_eq_period_estimate (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    witt_linear_map (encard_le_of_finset_card_le d c p) = tripotent_period_estimate (weighted_determinant_equations Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  have h2 := p.2.2
  simp only [witt_linear_map, log_deriv_sum_eq_zero_of_prod_eq_one, counting_parameter_projection h, Fin.prod_univ_castSucc, exists_exponential_counting_parameters, Fin.snoc_last, Fin.snoc_castSucc, weighted_determinant_equations, ← product_zero_or_monomial]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    rw [Nat.cast_add, Nat.cast_sub (by omega), Fin.val_castSucc]
    congr 2
    push_cast; ring
  · rw [Nat.cast_sub (by omega)]
    congr 2
    push_cast; ring

theorem witt_sum_height_comparison {w : DifferentialHeightData} (hD : 0 < D) (hn : isi_100 D w ≤ 2 ^ m) (he : LieSupportProjector 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (Equ_100 i d → F) → SignType, height_data_comparison i (∑ φ, witt_linear_map φ * (β φ : DifferentialHeightData)) w := by
  obtain ⟨b, hb⟩ := inp_100 (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e h1 j h2 => ⟨⟨j, (he e h1 j h2).2⟩, rfl⟩
  refine ⟨Function.extend (encard_le_of_finset_card_le d (D * m)) (fun p => b p.1 p.2) fun _ => 0, ?_⟩
  convert hb using 1
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (encard_le_of_finset_card_le d (D * m)) (encard_le_of_unique_relation h) _ _ (fun φ hφ => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hφ]; simp
  · rw [(encard_le_of_unique_relation h).extend_apply, witt_linear_map_eq_period_estimate h, mono_eq_mul_scalar i (b p.1 p.2), mul_assoc]

end
end Ari_102.PolynomialEliminationData.ModularCombinatorics
