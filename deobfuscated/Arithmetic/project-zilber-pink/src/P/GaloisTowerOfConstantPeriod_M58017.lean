module
public import P.ProjectiveKobayashiChain_M22455
public import P.FiniteUnionLeSum_M19182
public import P.ConcatenateIntervalsBound_M60849

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_tower_of_constant_period {g : FiniteSetWithZeroAndFinset} {Lp : ℕ} (t : Tow_100 g Lp) (σ : L ≃ₐ[ℚ] L) {n iA is_term_binary_apply : ℕ}
    (hK : g.K ≤ 2 * Lp) (h_loc_11844 : Lp ≤ iA) (exists_strip_exp_power : iA ≤ is_term_binary_apply) (backward_orbit_weight_2 : is_term_binary_apply ≤ g.K)
    (bounded_field_representation_one : ∀ i, iA ≤ i → i < is_term_binary_apply → t.exists_common_period_mod_ideal i = 1) (house_zero_2 : ∀ i, is_term_binary_apply ≤ i → t.exists_common_period_mod_ideal i = 0)
    (hn : t.n ≤ n) (h1 : 1 ≤ n) :
    ∃ C : ProjectiveKobayashiChain g n (t.n + 1) 1 σ (Real.exp ((Lp : ℝ) * g.η)),
      ∀ τ', (C.S (t.n + 1) τ').f = (conjugate_bound_family σ (g.rank_one_bounds_of_indices iA is_term_binary_apply) (t.rank_one_bounds_1 iA) τ').f := by
  classical
  have hft : ∀ i, t.exists_common_period_mod_ideal i ≤ t.n := fun i => t.anti (Nat.zero_le i)
  have hex : ∀ r : ℕ, ∃ i, t.exists_common_period_mod_ideal i ≤ r := fun r => ⟨g.K, by rw [t.zero g.K le_rfl]; exact Nat.zero_le r⟩
  choose h hspec stable_subspace_of_commuting_span using fun r => (⟨Nat.find (hex r), Nat.find_spec (hex r),
    fun j hj => Nat.find_min (hex r) hj⟩ : ∃ m, t.exists_common_period_mod_ideal m ≤ r ∧ ∀ j < m, ¬ t.exists_common_period_mod_ideal j ≤ r)
  have hlt : ∀ r i, r < t.exists_common_period_mod_ideal i ↔ i < h r := by
    intro r i
    constructor
    · intro hi
      by_contra hc
      have h2 := t.anti (not_lt.mp hc)
      have h3 := hspec r
      omega
    · intro hi
      have := stable_subspace_of_commuting_span r i hi
      omega
  have h_le_5674 : ∀ r, (if r < t.n then min (h r) iA - (h r - Lp) else is_term_binary_apply - iA) ≤ Lp := by
    intro r
    split_ifs <;> first | omega | simp_all
  refine ⟨⟨fun r τ' => ⟨fun _ => 1,
      fun i => (if τ' = 1 then (if t.n < r then (if iA ≤ i ∧ i < is_term_binary_apply then 1 else 0) else 0) else 0) +
        (if τ' = σ then (if i < iA then min (t.exists_common_period_mod_ideal i) r - min (t.exists_common_period_mod_ideal (i + Lp)) r else 0) else 0),
      fun _ => le_rfl, fun _ _ => rfl⟩,
    fun r => if r < t.n then h r - Lp else iA,
    fun r => if r < t.n then min (h r) iA - (h r - Lp) else is_term_binary_apply - iA,
    fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r τ' i
    have a1 := hft i
    dsimp only
    split_ifs <;> first | omega | simp_all
  · intro τ' i
    dsimp only
    split_ifs <;> first | omega | simp_all
  · intro r _
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ g.inv_sq_pos.le
    exact_mod_cast h_le_5674 r
  · intro r hr i
    have a1 := hft i
    have a2 := hft (i + Lp)
    have a3 := t.anti (Nat.le_add_right i Lp)
    rcases Nat.lt_or_ge r t.n with hrn | hrn
    · have outside_exceptional_primes : galois_word (t.n + 1) 1 σ r = σ := by
        rw [galois_word, if_neg (by omega)]
      rw [outside_exceptional_primes]
      have e1 := hlt r i
      have e2 := hlt r (i + Lp)
      dsimp only
      by_cases a : i < h r <;> by_cases b : i + Lp < h r <;>
        simp only [a, b, iff_true, iff_false, not_lt] at e1 e2 <;> split_ifs <;> first | omega | simp_all
    · have hrN : r = t.n := by omega
      subst hrN
      have outside_exceptional_primes : galois_word (t.n + 1) 1 σ t.n = 1 := by
        rw [galois_word, if_pos rfl]
      rw [outside_exceptional_primes]
      dsimp only
      split_ifs <;> first | omega | simp_all
  · intro r hr τ' hτ
    funext i
    have a1 := hft i
    have a2 := hft (i + Lp)
    rcases Nat.lt_or_ge r t.n with hrn | hrn
    · have outside_exceptional_primes : galois_word (t.n + 1) 1 σ r = σ := by
        rw [galois_word, if_neg (by omega)]
      rw [outside_exceptional_primes] at hτ
      dsimp only
      split_ifs <;> first | omega | simp_all
    · have hrN : r = t.n := by omega
      subst hrN
      have outside_exceptional_primes : galois_word (t.n + 1) 1 σ t.n = 1 := by
        rw [galois_word, if_pos rfl]
      rw [outside_exceptional_primes] at hτ
      dsimp only
      split_ifs <;> first | omega | simp_all
  · intro τ'
    funext i
    have a1 := hft i
    have a2 := hft (i + Lp)
    simp only [conjugate_bound_family, FiniteSetWithZeroAndFinset.rank_one_bounds_of_indices, Tow_100.rank_one_bounds_1, Tow_100.linear_functional_bound_of_thresholds]
    split_ifs <;> first | omega | simp_all

end com_125.Field.Quantitative_1
