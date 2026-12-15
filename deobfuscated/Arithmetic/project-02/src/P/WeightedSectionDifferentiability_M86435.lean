import P.DirectionalValuationData_M17190

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma germ_and_support_of_mem_span_1 {W : BoundaryClosedFlags X n} {A : Set (X → ℂ)} (hA : ∀ f ∈ A, W.DifferentiablePointGerm f ∧ ∀ x ∉ W.Ω, f x = 0)
    {f : X → ℂ} (hf : f ∈ Submodule.span ℂ A) : W.DifferentiablePointGerm f ∧ ∀ x ∉ W.Ω, f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hA g hg
  | zero => exact ⟨fun O σ _ => differentiableOn_const (0 : ℂ), fun _ _ => rfl⟩
  | add g g' _ _ hg hg' =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx, hg'.2 x hx]⟩
    exact (hg.1 O σ hσ).add (hg'.1 O σ hσ)
  | smul c g _ hg =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx]⟩
    exact (hg.1 O σ hσ).const_smul c

private lemma pow_mul_mem_weighted_space {W : BoundaryClosedFlags X n} {φ β ψ : X → ℝ} {h f : X → ℂ} (k : ℕ)
    (hψ : ∀ x, ψ x = φ x + k * β x) (hh : h ∈ W.derivation_coordinate_valuation β) (hf : f ∈ W.exists_spanning_families_of_power_bound φ) :
    (fun x => h x ^ k) * f ∈ W.exists_spanning_families_of_power_bound ψ := by
  obtain ⟨h_loc_23680, house_zero_2, C, hC⟩ := hh
  obtain ⟨h_arg_814, h_loc_9817, h_loc_890⟩ := hf
  refine ⟨fun O σ hσ => ?_, fun x hx => by simp [h_loc_9817 x hx], ?_⟩
  · exact ((h_loc_23680 O σ hσ).pow k).mul (h_arg_814 O σ hσ)
  set C₀ := max C 0
  have key : ∀ x ∈ W.Ω, ‖((fun x => h x ^ k) * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)) ≤
      ENNReal.ofReal (C₀ ^ k) * (‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
    intro x hx
    have hb : ‖h x‖ ^ 2 ≤ C₀ * Real.exp (β x) :=
      (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hC₀ : 0 ≤ C₀ := le_max_right _ _
    simp only [Pi.mul_apply, hψ, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg hC₀ _)]
    apply ENNReal.ofReal_le_ofReal
    have e1 : Real.exp (-(φ x + k * β x)) * Real.exp (β x) ^ k = Real.exp (-φ x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    have ten_101 : (‖h x‖ ^ 2) ^ k ≤ (C₀ * Real.exp (β x)) ^ k := pow_le_pow_left₀ (sq_nonneg _) hb k
    calc ‖h x ^ k * f x‖ ^ 2 * Real.exp (-(φ x + k * β x))
        = (‖h x‖ ^ 2) ^ k * (‖f x‖ ^ 2 * Real.exp (-(φ x + k * β x))) := by
          rw [norm_mul, norm_pow]; ring
      _ ≤ (C₀ * Real.exp (β x)) ^ k * (‖f x‖ ^ 2 * Real.exp (-(φ x + k * β x))) :=
          mul_le_mul_of_nonneg_right ten_101 (by positivity)
      _ = C₀ ^ k * (‖f x‖ ^ 2 * (Real.exp (-(φ x + k * β x)) * Real.exp (β x) ^ k)) := by ring
      _ = C₀ ^ k * (‖f x‖ ^ 2 * Real.exp (-φ x)) := by rw [e1]
  calc W.paired_integrals_eq_diagonal (fun x => ‖((fun x => h x ^ k) * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)))
      ≤ W.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (C₀ ^ k) * (‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))) := by
        refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => key x x.2.1
    _ = ENNReal.ofReal (C₀ ^ k) * W.paired_integrals_eq_diagonal (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
        simp only [BoundaryClosedFlags.paired_integrals_eq_diagonal, ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_loc_890

private lemma finite_dimensional_section_support (analytic_family_specialization_1 : extend_family_off_zero_locus) {W : BoundaryClosedFlags X n} (hW : W.radial_contraction_condition) {φ β ψ : X → ℝ}
    {h : X → ℂ} (k : ℕ) (hψ : ∀ x, ψ x = φ x + k * β x) (hh : h ∈ W.derivation_coordinate_valuation β)
    (h_loc_17519 : W.Ω ⊆ closure {x ∈ W.Ω | h x ≠ 0}) (hfin : Module.Finite ℂ (Submodule.span ℂ (W.exists_spanning_families_of_power_bound ψ))) :
    dim (W.exists_spanning_families_of_power_bound φ) ≤ dim (W.exists_spanning_families_of_power_bound ψ) := by
  have exists_bihomogeneous_coordinates := analytic_family_specialization_1 n X W hW
  set M : (X → ℂ) →ₗ[ℂ] (X → ℂ) := LinearMap.mulLeft ℂ (fun x => h x ^ k)
  have is_unit_of_matrix_base_change : (Submodule.span ℂ (W.exists_spanning_families_of_power_bound φ)).map M ≤ Submodule.span ℂ (W.exists_spanning_families_of_power_bound ψ) := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨f, hf, rfl⟩
    exact pow_mul_mem_weighted_space k hψ hh hf
  let L : Submodule.span ℂ (W.exists_spanning_families_of_power_bound φ) →ₗ[ℂ] Submodule.span ℂ (W.exists_spanning_families_of_power_bound ψ) :=
    (M.comp (Submodule.span ℂ (W.exists_spanning_families_of_power_bound φ)).subtype).codRestrict _ fun f => is_unit_of_matrix_base_change (Submodule.mem_map_of_mem f.2)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ h_finite_79
    have hMf : ∀ x, h x ^ k * f x = 0 := fun x => congrFun (congrArg Subtype.val h_finite_79) x
    obtain ⟨h_arg_814, h_loc_9817⟩ := germ_and_support_of_mem_span_1 (fun g hg => ⟨hg.1, hg.2.1⟩) hf
    have hcont := exists_bihomogeneous_coordinates.2.2.2.2.2.1 f h_arg_814
    have heq : EqOn f 0 W.Ω := by
      refine EqOn.of_subset_closure (s := {x ∈ W.Ω | h x ≠ 0}) ?_ hcont continuousOn_const
        (fun x hx => hx.1) h_loc_17519
      intro x hx
      simpa [hx.2] using hMf x
    ext x
    by_cases hx : x ∈ W.Ω
    · exact heq hx
    · exact h_loc_9817 x hx
  exact LinearMap.finrank_le_finrank_of_injective hinj

private lemma preimage_subset_closure_of_covering {X' : Type} [TopologicalSpace X'] {π : X' → X} {s D : Set X}
    (hπ : IsCoveringMapOn π s) (hD : s ⊆ closure D) : π ⁻¹' s ⊆ closure (π ⁻¹' D) := by
  intro z hz
  obtain ⟨e, h_le_5623, rfl⟩ := hπ.isLocalHomeomorphOn z hz
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨_, ⟨z', h_arg_12865, rfl⟩, h_arg_4656⟩ := mem_closure_iff_nhds.mp (hD hz) _ (e.image_mem_nhds h_le_5623 ht)
  exact ⟨z', h_arg_12865, h_arg_4656⟩

theorem weighted_section_differentiability : directional_local_continuity_condition := by
  intro l n X X' _ _ U π d φ β h k hU hcov hφ hβ hh h0
  have commuting_matrix_polynomial_relation : U.radial_contraction_condition := hU.1
  have cover := l.cover n X X' U π d commuting_matrix_polynomial_relation hcov
  have h_loc_3113 : U.IsMeromorphicUnitAtCusp (φ + (k : ℝ) • β) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)
  obtain ⟨x₀, hx₀⟩ : ∃ x, h x ≠ 0 := Function.ne_iff.mp h0
  have h_mem_323 : x₀ ∈ U.Ω := by
    by_contra hx
    exact hx₀ (hh.2.1 x₀ hx)
  have h_loc_17519 : U.Ω ⊆ closure {x ∈ U.Ω | h x ≠ 0} :=
    ((l.analytic_family_specialization_1 n X U commuting_matrix_polynomial_relation).2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨x₀, h_mem_323, hx₀⟩).1
  refine ⟨finite_dimensional_section_support l.analytic_family_specialization_1 commuting_matrix_polynomial_relation k (fun _ => rfl) hh h_loc_17519
    (l.module_condition n X U commuting_matrix_polynomial_relation |>.2 _ h_loc_3113).1, ?_⟩
  have h_mem_2193 : h ∘ π ∈ (U.pull π).derivation_coordinate_valuation (β ∘ π) := by
    obtain ⟨h_loc_23680, house_zero_2, C, hC⟩ := hh
    exact ⟨cover.2.2.1 h h_loc_23680, fun z hz => house_zero_2 (π z) hz, C, fun z hz => hC (π z) hz⟩
  have h_ne_zero_877 : (U.pull π).Ω ⊆ closure {z ∈ (U.pull π).Ω | (h ∘ π) z ≠ 0} := by
    exact preimage_subset_closure_of_covering hcov.1 h_loc_17519
  exact finite_dimensional_section_support l.analytic_family_specialization_1 cover.1 k (fun _ => rfl) h_mem_2193 h_ne_zero_877
    (l.module_condition n X' (U.pull π) cover.1 |>.2 _ (cover.2.2.2.2.2.1 _ h_loc_3113)).1

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
