module

public import P.SubspaceDivisorData_M61141
public import P.ExistsSignLabeling_M17604
import P.OperatorRelationsOfAnticommutation_M09361
import P.ParametrizationOfCodimOne_M61806

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def valuation_support_condition [Val] (D j : ℕ) (p : MonomialParameters) (l s : ℕ) : Prop := ∃ A : finite_family_type (BoundedLatticePairs l), finite_monomial_condition D j p A ∧
  ∀ row st side, auxiliary_coefficient_polynomial s (A row st side) ∧ ∀ a, LieSupportProjector j (j + 1) (A row st side a) ∧ isi_100 D (A row st side a) ≤ 2 ^ (2 * s)
def permutation_bound_condition [Val] (D j : ℕ) (p : MonomialParameters) (l s : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop := ∀ q : H, ∃ A : finite_family_index_3 (BoundedLatticePairs l) H G β ld, monomial_family_condition D j p fl (· + q) A ∧
  ∀ st v, auxiliary_coefficient_polynomial s (A st v) ∧ ∀ a, LieSupportProjector j (j + 1) (A st v a) ∧ isi_100 D (A st v a) ≤ 2 ^ (2 * s)

theorem valuation_support_of_admissible_index [Val] {D j l s : ℕ} {p : MonomialParameters} (h : admissible_support_index D j p 4 (2 ^ l) s) :
    valuation_support_condition D j p l (1000 * (s + 2 ^ l)) := exists_matrix_height_bound h

def bounded_sign_weight_condition {k d : ℕ} (g : Fin d → modular_matrix_space k) (β ld K C C' b n : ℕ) (φ : (Fin (K * n) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧ ∀ (V : Val) (D j l : ℕ), V.BaseChangeCompatibility j φ → (C + C' + b) * n ≤ D →
    n ∣ 2 ^ l → K * n ≤ 2 ^ l → permutation_bound_condition D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * eta_100 (2 ^ l)⟩ l
      (K * 2 ^ l * eta_100 (2 ^ l)) (fun i => Equiv.addRight (g i)) β ld

theorem exists_comparison_parameters (h : residue_submodule_condition) : ∃ K₀ : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (d : ℕ) (g : Fin d → modular_matrix_space k) (β ld : ℕ),
    0 < d ∧ d ^ ν ≤ 2 ^ k ∧ 0 < β ∧ (ld + 1) * d ≤ K₀ * β ∧ ∃ n₀ b K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C →
      K * (C + b) ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∃ φ, bounded_sign_weight_condition g β ld K C C' b n φ := by
  obtain ⟨K₀, h⟩ := h
  refine ⟨K₀ + 1, fun ν k₀ => ?_⟩
  obtain ⟨k, hk, d, g, β, ld, hd, hν, hβ, hg, h_diff_61, n₀, b, h⟩ := h ν k₀
  obtain ⟨n₁, h₁⟩ := FiniteConfigurations_1.power_growth_estimate_2 b
  have hK : 0 < FiniteConfigurations_1.submodule_size_bound (2 ^ k) d β ld := by unfold FiniteConfigurations_1.submodule_size_bound; omega
  refine ⟨k, hk, d, g, β, ld, hd, hν, by omega, by rw [add_mul, add_mul]; omega,
    n₀ + n₁ + 2 * FiniteConfigurations_1.submodule_size_bound (2 ^ k) d β ld, b, _, hK, fun C C' n hC hC' hn => ?_⟩
  have h1 : 1 ≤ C' := (Nat.mul_pos hK (by omega)).trans_le hC'
  have h2 : ∀ a ≤ n₀ + n₁ + 2 * FiniteConfigurations_1.submodule_size_bound (2 ^ k) d β ld, a * (C + C') ^ 3 ≤ n := fun a ha =>
    (Nat.mul_le_mul_right _ ha).trans hn
  obtain ⟨φ, h3, h4⟩ := FiniteConfigurations_1.modular_matrix_permutation_bound hd (by omega) hg (h C C' n hC h1 (h2 _ (by omega))) le_rfl hC hC'
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (h2 _ (by omega))) (h₁ _ n (by omega) (h2 _ (by omega)))
  exact ⟨φ, h3, h4⟩

lemma valuation_support_condition.mono [Val] {D j l s s' : ℕ} {p p' : MonomialParameters} (h : valuation_support_condition D j p l s) (h0 : s ≤ s') (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : valuation_support_condition D j p' l s' := by
  obtain ⟨A, ⟨ψ, exi_200, hψ⟩, hA⟩ := h
  exact ⟨A, ⟨ψ, fun x => (exi_200 x).mono h1 h2 h3 h4, hψ⟩, fun row st side => ⟨growth_le_of_power_bound (hA row st side).1 h0, fun a =>
    ⟨((hA row st side).2 a).1, ((hA row st side).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩
lemma permutation_bound_condition.mono [Val] {D j l s s' β ld : ℕ} {p p' : MonomialParameters} {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {fl : G → Equiv.Perm H} (h : permutation_bound_condition D j p l s fl β ld) (h0 : s ≤ s') (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : permutation_bound_condition D j p' l s' fl β ld := fun q => by
  obtain ⟨A, exi_200, hA⟩ := h q
  exact ⟨A, fun x => (exi_200 x).mono h1 h2 h3 h4, fun st v => ⟨growth_le_of_power_bound (hA st v).1 h0, fun a =>
    ⟨((hA st v).2 a).1, ((hA st v).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
