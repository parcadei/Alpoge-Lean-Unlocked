import P.DirectionalValuationData_M17190

noncomputable section

open MeasureTheory Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
open Hyperbolic_1 (Space_1)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def filtered_submodule_condition (U : BoundaryClosedFlags X (n + 1)) (Λ : X → ℝ) (μ : ℕ) {r : ℕ} (ξ : Fin r → Space_1 (n + 1)) : Prop :=
  ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧ ∃ σ ∈ U.derivation_coordinate_valuation ((k : ℝ) • Λ),
    (∀ x ∈ U.exists_nearby_value_with_bounded_finset (ξ i), σ x ≠ 0) ∧ ∀ j < i, U.flag_vanishing_condition σ (ξ j) (k * μ)

omit [TopologicalSpace X] in
private lemma vanishes_on_zero_locus {U : BoundaryClosedFlags X (n + 1)} {σ : X → ℂ} {ξ : Space_1 (n + 1)} {m : ℕ}
    (h : U.flag_vanishing_condition σ ξ m) (hm : 0 < m) : ∀ x ∈ U.exists_nearby_value_with_bounded_finset ξ, σ x = 0 := by
  obtain ⟨C, hC⟩ := h
  intro x hx
  have := hC.self_of_nhds x hx
  rw [sub_self, norm_zero, zero_pow hm.ne', mul_zero] at this
  exact norm_le_zero_iff.mp this

private lemma section_vanishing_of_filtration {U : BoundaryClosedFlags X (n + 1)} {Λ : X → ℝ} {μ r : ℕ} {ξ : Fin r → Space_1 (n + 1)}
    (hξ : filtered_submodule_condition U Λ μ ξ) {η : Space_1 (n + 1)} (hη : MvPolynomial.eval η U.Δ ≠ 0) {k : ℕ} (hk : 0 < k)
    {σ : X → ℂ} (hσ : σ ∈ U.derivation_coordinate_valuation ((k : ℝ) • Λ)) (eva_108 : ∀ x ∈ U.exists_nearby_value_with_bounded_finset η, σ x ≠ 0)
    (h_mem_816 : ∀ j, U.flag_vanishing_condition σ (ξ j) (k * μ)) :
    filtered_submodule_condition U Λ μ (Fin.snoc ξ η : Fin (r + 1) → Space_1 (n + 1)) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    refine ⟨hη, k, hk, σ, hσ, eva_108, fun j hj => ?_⟩
    induction j using Fin.lastCases with
    | last => exact absurd hj (lt_irrefl _)
    | cast j => simpa only [Fin.snoc_castSucc] using h_mem_816 j
  | cast i =>
    obtain ⟨hi, k', hk', σ', hσ', hne', h_loc_22756⟩ := hξ i
    simp only [Fin.snoc_castSucc]
    refine ⟨hi, k', hk', σ', hσ', hne', fun j hj => ?_⟩
    induction j using Fin.lastCases with
    | last => exact absurd hj (not_lt.mpr (Fin.castSucc_lt_last i).le)
    | cast j => simpa only [Fin.snoc_castSucc] using h_loc_22756 j (Fin.castSucc_lt_castSucc_iff.mp hj)

theorem derivative_map_condition_holds : derivative_map_condition := by
  intro l _ h_loc_24806 n μ X _ U Λ hU hΛ hμ
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have h_exists_69 := l.analytic_family_specialization_1 (n + 1) X U hU.1
  have h_ne_zero_688 : MvPolynomial.eval (U.p x₀) U.Δ ≠ 0 := hU.1.2.1 x₀ hx₀
  have exists_weighted_homogeneous_monic_relation : 0 < U.finrank_adjoin_le_card_of_galois_labels := by
    rw [← h_exists_69.2.1 _ h_ne_zero_688]
    exact (Set.ncard_pos (hU.1.2.2.2 _)).mpr ⟨x₀, hx₀, rfl⟩
  have hlo_133 : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.exists_nearby_value_with_bounded_finset ξ).Nonempty := fun ξ hξ =>
    Set.nonempty_of_ncard_ne_zero (by rw [h_exists_69.2.1 ξ hξ]; exact exists_weighted_homogeneous_monic_relation.ne')
  have h_loc_24452 : ∀ r (ξ : Fin r → Space_1 (n + 1)), filtered_submodule_condition U Λ μ ξ →
      r ≤ ⌈U.compact_chart_density_gluing (Λ + (μ : ℝ) • U.α)⌉₊ := by
    intro r ξ h
    have h1 := h_loc_24806 n μ r X U Λ ξ hU hΛ h
    have hpos : (1 : ℝ) ≤ U.finrank_adjoin_le_card_of_galois_labels * μ ^ (n + 1) := by
      have : 1 ≤ U.finrank_adjoin_le_card_of_galois_labels * μ ^ (n + 1) :=
        Nat.one_le_iff_ne_zero.mpr (mul_ne_zero exists_weighted_homogeneous_monic_relation.ne' (pow_ne_zero _ hμ.ne'))
      exact_mod_cast this
    have : (r : ℝ) ≤ ⌈U.compact_chart_density_gluing (Λ + (μ : ℝ) • U.α)⌉₊ :=
      calc (r : ℝ) = r * 1 := (mul_one _).symm
        _ ≤ r * (U.finrank_adjoin_le_card_of_galois_labels * μ ^ (n + 1)) := by gcongr
        _ = r * U.finrank_adjoin_le_card_of_galois_labels * μ ^ (n + 1) := by ring
        _ ≤ U.compact_chart_density_gluing (Λ + (μ : ℝ) • U.α) := h1
        _ ≤ ⌈U.compact_chart_density_gluing (Λ + (μ : ℝ) • U.α)⌉₊ := Nat.le_ceil _
    exact_mod_cast this
  let S := {r : ℕ | ∃ ξ : Fin r → Space_1 (n + 1), filtered_submodule_condition U Λ μ ξ}
  have hS0 : 0 ∈ S := ⟨Fin.elim0, fun i => i.elim0⟩
  have h_le_6888 : BddAbove S := ⟨_, fun r ⟨ξ, h⟩ => h_loc_24452 r ξ h⟩
  obtain ⟨ξ, hξ⟩ := Nat.sSup_mem ⟨0, hS0⟩ h_le_6888
  refine ⟨sSup S, ξ, ?_, fun i => (hξ i).1, h_loc_24806 n μ _ X U Λ ξ hU hΛ hξ, ?_⟩
  · have key : ∀ i j, i < j → ξ i ≠ ξ j := by
      intro i j h hij
      obtain ⟨hΔ, k, hk, σ, -, hσ, wed_100⟩ := hξ j
      obtain ⟨x, hx⟩ := hlo_133 _ hΔ
      exact hσ x hx (vanishes_on_zero_locus (wed_100 i h) (Nat.mul_pos hk hμ) x (hij ▸ hx))
    intro i j hij
    by_contra eva_108
    rcases lt_or_gt_of_ne eva_108 with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · intro k hk σ hσ h_mem_816
    by_contra h_le_6533
    have hsupp : ∃ x ∈ U.Ω, σ x ≠ 0 := by
      by_contra szp_100
      push Not at szp_100
      apply h_le_6533
      funext x
      by_cases hx : x ∈ U.Ω
      · exact szp_100 x hx
      · exact hσ.2.1 x hx
    have h_loc_13536 := (h_exists_69.2.2.2.2.2.2.1 hU.2.isPreconnected σ hσ.1 hsupp).2
    have hO : IsOpen {η : Space_1 (n + 1) | MvPolynomial.eval η U.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
    have h_loc_17001 := (hO.measure_pos volume ⟨U.p x₀, h_ne_zero_688⟩).ne'
    obtain ⟨η, h_mem_780, h_mem_30⟩ : ({η : Space_1 (n + 1) | MvPolynomial.eval η U.Δ ≠ 0} \
        U.p '' {x ∈ U.Ω | σ x = 0}).Nonempty :=
      nonempty_of_measure_ne_zero (by rwa [measure_sdiff_null h_loc_13536])
    have ring_hom_ext_of_surjective_mod := section_vanishing_of_filtration hξ h_mem_780 hk hσ (fun x hx h0 => h_mem_30 ⟨x, ⟨hx.1, h0⟩, hx.2⟩) h_mem_816
    have := le_csSup h_le_6888 ⟨_, ring_hom_ext_of_surjective_mod⟩
    omega

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
