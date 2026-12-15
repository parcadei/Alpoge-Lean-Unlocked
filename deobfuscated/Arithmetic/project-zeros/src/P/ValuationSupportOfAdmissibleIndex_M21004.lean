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
    valuation_support_condition D j p l (1000 * (s + 2 ^ l)) := by
  obtain ⟨A, hA, hW⟩ := exists_matrix_height_bound h
  exact ⟨A, hA, hW⟩

def bounded_sign_weight_condition {k d : ℕ} (g : Fin d → modular_matrix_space k) (β ld K C C' b n : ℕ) (φ : (Fin (K * n) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧ ∀ (V : Val) (D j l : ℕ), V.BaseChangeCompatibility j φ → (C + C' + b) * n ≤ D →
    n ∣ 2 ^ l → K * n ≤ 2 ^ l → permutation_bound_condition D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * eta_100 (2 ^ l)⟩ l
      (K * 2 ^ l * eta_100 (2 ^ l)) (fun i => Equiv.addRight (g i)) β ld

theorem exists_comparison_parameters (h : residue_submodule_condition) : ∃ K₀ : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (d : ℕ) (g : Fin d → modular_matrix_space k) (β ld : ℕ),
    0 < d ∧ d ^ ν ≤ 2 ^ k ∧ 0 < β ∧ (ld + 1) * d ≤ K₀ * β ∧ ∃ n₀ b K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C →
      K * (C + b) ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∃ φ, bounded_sign_weight_condition g β ld K C C' b n φ := by
  obtain ⟨bounded_linear_family, hR⟩ := h
  refine ⟨bounded_linear_family + 1, fun ν k₀ => ?_⟩
  obtain ⟨k, hk, d, g, β, ld, hd, h_loc_17394, h_loc_19914, hg, h_diff_61, n₀, b, hN⟩ := hR ν k₀
  obtain ⟨n₁, hn₁⟩ := FiniteConfigurations_1.power_growth_estimate_2 b
  have hβ : 0 < β := lt_of_lt_of_le hd h_loc_19914
  set K := FiniteConfigurations_1.submodule_size_bound (2 ^ k) d β ld with h_loc_10744
  have hK0 : 0 < K := by simp only [h_loc_10744, FiniteConfigurations_1.submodule_size_bound]; omega
  refine ⟨k, hk, d, g, β, ld, hd, h_loc_17394, hβ, by nlinarith, n₀ + n₁ + 2 * K, b, K, hK0, fun C C' n hC hC' hn => ?_⟩
  have hS : 1 ≤ (C + C') ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h_le_2822 : 1 ≤ C' := le_trans (by nlinarith) hC'
  have e := Nat.mul_le_mul_left (n₀ + n₁ + 2 * K) hS
  obtain ⟨φ, hφ, hA⟩ := FiniteConfigurations_1.modular_matrix_permutation_bound (J := (C + C' + b) * n) hd hβ hg
    (hN C C' n hC h_le_2822 (by nlinarith) ) le_rfl hC hC' (by nlinarith) (hn₁ (C + C') n (by omega) (by nlinarith))
  exact ⟨φ, hφ, fun V D j l hV hD hm hl q => hA V D j l hV hD hm hl q⟩

lemma valuation_support_condition.mono [Val] {D j l s s' : ℕ} {p p' : MonomialParameters} (h : valuation_support_condition D j p l s) (h0 : s ≤ s') (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : valuation_support_condition D j p' l s' := by
  obtain ⟨A, ⟨ψ, hψ, hA⟩, hW⟩ := h
  refine ⟨A, ⟨ψ, fun x => (hψ x).mono h1 h2 h3 h4, hA⟩, fun row st side => ⟨growth_le_of_power_bound (hW row st side).1 h0, fun a => ?_⟩⟩
  obtain ⟨he, hn⟩ := (hW row st side).2 a
  exact ⟨he, hn.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
lemma permutation_bound_condition.mono [Val] {D j l s s' β ld : ℕ} {p p' : MonomialParameters} {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {fl : G → Equiv.Perm H} (h : permutation_bound_condition D j p l s fl β ld) (h0 : s ≤ s') (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : permutation_bound_condition D j p' l s' fl β ld := by
  intro q
  obtain ⟨A, hA, hW⟩ := h q
  refine ⟨A, fun x => (hA x).mono h1 h2 h3 h4, fun st v => ⟨growth_le_of_power_bound (hW st v).1 h0, fun a => ?_⟩⟩
  obtain ⟨he, hn⟩ := (hW st v).2 a
  exact ⟨he, hn.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
