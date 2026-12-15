import P.AnalyticLocalSection_M21610

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix

def relation_witnesses_complete {g M : ℕ} (T : Finset (FiniteRelationWitnesses g M)) : Prop :=
  (∀ c ∈ T, ∀ i, M ∣ 4 * (c i : ℕ)) ∧
    Set.BijOn (fun (c : FiniteRelationWitnesses g M) i => 4 * (c i : ℕ) / M % 2) (T : Set (FiniteRelationWitnesses g M)) {e | ∀ i, e i < 2}

open Classical in
def relation_witness_subsets (g M : ℕ) : Finset (Finset (FiniteRelationWitnesses g M)) := Finset.univ.filter relation_witnesses_complete

theorem mem_relation_witness_subsets_iff {g M : ℕ} {T : Finset (FiniteRelationWitnesses g M)} : T ∈ relation_witness_subsets g M ↔ relation_witnesses_complete T := by simp [relation_witness_subsets]

def base_condition_at_levels_divisible_by_four : Prop := ∀ g (c : ℝ), 0 < c → ThresholdIndexedPath fun M => 4 ∣ M ∧ Base g M c (relation_witness_subsets g M)

def signed_level_relation_witness_backward_orbit : Prop := ∀ g, ThresholdIndexedPath fun M => Sig_100 g M (relation_witness_subsets g M)

def cyclotomic_action_on_cone_values : Prop := ∀ g, ThresholdIndexedPath fun L => ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ exi_130 g, ∃ τ' ∈ exi_130 g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : power_series_order_ideal g → ℤ, σ (exists_rational_intertwiner_of_weight_vanishing τ fun i => (y i : ℚ) / L) =
      κ * exists_rational_intertwiner_of_weight_vanishing τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : upper_half_plane_relation g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

theorem absolute_value_hypothesis_of_matrix_condition (h : base_condition_at_levels_divisible_by_four) : absolute_value_hypothesis := fun g c hc =>
  let ⟨M₀, h0, hM⟩ := h g c hc
  ⟨M₀, h0, fun M m d => ⟨(hM M m d).1, _, (hM M m d).2⟩⟩

theorem matrix_bound_of_uniform_lie_comparison (hB : base_condition_at_levels_divisible_by_four) (hR : valuation_reduction_principle) (hA : uniform_lie_comparison) : signed_level_relation_witness_backward_orbit := by
  intro g
  obtain ⟨c, hc, h_loc_10644⟩ := hR g
  obtain ⟨c', η, h1, h2, h3, h_mem_2089⟩ := hA g c hc
  obtain ⟨M₀, h0, hM⟩ := hB g c' h1
  exact ⟨M₀, h0, fun M m d => ⟨m, (hM M m d).1, c, c', η, h1, h2, h3, h_loc_10644, h_mem_2089, (hM M m d).2⟩⟩

end SiegelGeometry
