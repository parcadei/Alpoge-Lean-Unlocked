module

public import P.DedekindFieldCondition_M52719
public import P.WeightedThetaSumStable_M29580
public import P.WeightedThetaSumAction_M50705
public import P.TraceEqTraceRestrict_M81087
public import P.InvariantSubmoduleRepresentationCompar_M15249
public import P.SubgroupEqFixingSubgroup_M86696
public import P.IdealGaloisPairsAtPrime_M29016
public import P.RankPreservingEvaluationBound_M62316
public import P.HasProdPrimeFactors_M81545
public import P.TwoLeAbsNormMaximalIdeal_M24581
public import P.ExistsCommonGaloisExtension_M19830
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ExtendedRiemannHypothesis_1.RelativeTrace

open NumberField

theorem exists_induced_trivial_representation {G : Type} [Group G] [Fintype G] {H H' : Subgroup G} (h : H ≤ H') :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : Representation ℂ G W),
      (∀ g, ρ.character g = induced_function_condition H (fun _ => 1) g - induced_function_condition H' (fun _ => 1) g) ∧
        Module.finrank ℂ ρ.invariants = 0 := by
  obtain ⟨W, ist_101, ite_101, ite_102, ρ, hχ, h0⟩ := invariant_submodule_representation_comparison (regular_representation (G := G)) (weighted_theta_sum H')
    (weighted_theta_sum H) (weighted_theta_sum_antitone h) (fun g => weighted_theta_sum_stable H' g) (fun g => weighted_theta_sum_stable H g)
    (fun y _ hy => mem_theta_sum_of_invariant H' hy)
  refine ⟨W, ist_101, ite_101, ite_102, ρ, fun g => ?_, h0⟩
  rw [hχ g, weighted_theta_sum_action, weighted_theta_sum_action]

theorem exists_character_of_subgroup_pair {G : Type} [Group G] [Fintype G] (H₁ H₂ : Subgroup G) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : Representation ℂ G W),
      (∀ g, ρ.character g = (induced_function_condition (H₁ ⊓ H₂) (fun _ => 1) g + induced_function_condition (H₁ ⊔ H₂) (fun _ => 1) g) -
        (induced_function_condition H₁ (fun _ => 1) g + induced_function_condition H₂ (fun _ => 1) g)) ∧
        Module.finrank ℂ ρ.invariants = 0 := by
  have hU : weighted_theta_sum H₁ ⊔ weighted_theta_sum H₂ ≤ weighted_theta_sum (H₁ ⊓ H₂) :=
    sup_le (weighted_theta_sum_antitone inf_le_left) (weighted_theta_sum_antitone inf_le_right)
  have hm : ∀ g, ∀ x ∈ weighted_theta_sum H₁ ⊔ weighted_theta_sum H₂, regular_representation g x ∈ weighted_theta_sum H₁ ⊔ weighted_theta_sum H₂ := by
    intro g x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (weighted_theta_sum_stable H₁ g a ha) (weighted_theta_sum_stable H₂ g b hb)
  obtain ⟨W, ist_101, ite_101, ite_102, ρ, hχ, h0⟩ := invariant_submodule_representation_comparison (regular_representation (G := G))
    (weighted_theta_sum H₁ ⊔ weighted_theta_sum H₂) (weighted_theta_sum (H₁ ⊓ H₂)) hU hm (fun g => weighted_theta_sum_stable _ g)
    (fun y _ hy => Submodule.mem_sup_left (mem_theta_sum_of_invariant H₁ hy))
  refine ⟨W, ist_101, ite_101, ite_102, ρ, fun g => ?_, h0⟩
  have hs := submodule_valuation_sup_inf (regular_representation g) (weighted_theta_sum H₁) (weighted_theta_sum H₂) (weighted_theta_sum_stable H₁ g)
    (weighted_theta_sum_stable H₂ g)
  rw [theta_sum_inf_eq_join, weighted_theta_sum_action, weighted_theta_sum_action, weighted_theta_sum_action] at hs
  rw [hχ g, weighted_theta_sum_action]
  linear_combination (-1 : ℂ) * hs

section Log

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem galois_series_sub (φ ψ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    galois_series (fun g => φ g - ψ g) s = galois_series φ s - galois_series ψ s := by
  have e : (fun g => φ g - ψ g) =
      fun g => ∑ b ∈ (Finset.univ : Finset Bool), (if b then (1 : ℂ) else -1) *
        (if b then φ else ψ) g := by
    funext g
    simp [Fintype.sum_bool, sub_eq_add_neg]
  rw [e, FiniteModularConfigurations.galois_series_sum Finset.univ (fun b : Bool => if b then (1 : ℂ) else -1)
    (fun b => if b then φ else ψ) hs]
  simp [Fintype.sum_bool, sub_eq_add_neg]

theorem galois_series_add (φ ψ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    galois_series (fun g => φ g + ψ g) s = galois_series φ s + galois_series ψ s := by
  have e : (fun g => φ g + ψ g) =
      fun g => ∑ b ∈ (Finset.univ : Finset Bool), (1 : ℂ) * (if b then φ else ψ) g := by
    funext g
    simp [Fintype.sum_bool]
  rw [e, FiniteModularConfigurations.galois_series_sum Finset.univ (fun _ : Bool => (1 : ℂ)) (fun b => if b then φ else ψ) hs]
  simp [Fintype.sum_bool]

end Log

theorem dedekind_zeta_eq_exp_galois_series {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [IsGalois ℚ M] [Algebra K M] [IsGalois K M] {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      Complex.exp (galois_series (K := ℚ) (L := M) (induced_function_condition (distinguished_galois_subgroup K M) (fun _ => 1)) s) := by
  rw [← FiniteModularConfigurations.exp_galois_series_one_eq_dedekind_zeta (L := M) hs]
  congr 1
  exact (FiniteModularConfigurations.galois_series_of_one_lt_re (M := M) (fun _ : Gal(M/K) => (1 : ℂ)) hs).symm

theorem dedekind_zeta_eq_exp_galois_series_1 {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] [IsGalois ℚ M] (K : IntermediateField ℚ M₀) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      Complex.exp (galois_series (K := ℚ) (L := M) (induced_function_condition (relative_galois_subgroup K M) (fun _ => 1)) s) := by
  haveI : IsGalois K M := IsGalois.tower_top_of_isGalois ℚ K M
  rw [dedekind_zeta_eq_exp_galois_series (K := K) (M := M) hs, distinguished_subgroup_eq_fixing_group K]

theorem exists_continuation_of_no_invariants (h : artin_holomorphy) {M : Type} [Field M] [NumberField M]
    [IsGalois ℚ M] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ Gal(M/ℚ) W) (h0 : Module.finrank ℂ ρ.invariants = 0) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 1 < s.re → Complex.exp (galois_series (cyclotomic_galois_character ρ) s) = f s := by
  obtain ⟨hex, hP⟩ := h ℚ M W ρ
  choose P h_mem_1051 using hex
  obtain ⟨f, hf, height_bound_prod⟩ := hP P h_mem_1051
  refine ⟨f, hf, fun s hs => ?_⟩
  have h1 := height_bound_prod s hs
  rw [h0, pow_zero, div_one] at h1
  exact (FiniteModularConfigurations.has_prod_prime_factors ρ P h_mem_1051 hs).unique h1

theorem dedekind_field_condition_of_artin_holomorphy (h : artin_holomorphy) : dedekind_field_condition_4 := by
  intro K L _ _ _ _ _
  obtain ⟨M, _, _, _, _, _, _, _⟩ := LocalPlaceEstimates.exists_common_galois_extension K L
  haveI : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  obtain ⟨W, _, _, _, ρ, hχ, h0⟩ := exists_induced_trivial_representation (distinguished_subgroup_antitone (K := K) (L := L) (M := M))
  obtain ⟨f, hf, hfe⟩ := exists_continuation_of_no_invariants h ρ h0
  refine ⟨f, hf, fun s hs => ?_⟩
  rw [dedekind_zeta_eq_exp_galois_series (K := L) (M := M) hs, dedekind_zeta_eq_exp_galois_series (K := K) (M := M) hs, ← hfe s hs,
    ← Complex.exp_add]
  congr 1
  have hc : cyclotomic_galois_character ρ = fun g => induced_function_condition (distinguished_galois_subgroup L M) (fun _ => 1) g -
      induced_function_condition (distinguished_galois_subgroup K M) (fun _ => 1) g := funext fun g => hχ g
  rw [hc, galois_series_sub _ _ hs]
  ring

theorem dedekind_extension_of_artin_holomorphy (h : artin_holomorphy) : dedekind_extension_condition_3 := by
  intro M₀ _ _ K₁ K₂
  obtain ⟨M, _, _, h_arg_7059, _, h_loc_19458, _, h_arg_9488⟩ := LocalPlaceEstimates.exists_common_galois_extension ℚ M₀
  clear h_arg_9488 h_loc_19458 h_arg_7059
  obtain ⟨W, _, _, _, ρ, hχ, h0⟩ := exists_character_of_subgroup_pair (relative_galois_subgroup K₁ M) (relative_galois_subgroup K₂ M)
  obtain ⟨f, hf, hfe⟩ := exists_continuation_of_no_invariants h ρ h0
  refine ⟨f, hf, fun s hs => ?_⟩
  rw [dedekind_zeta_eq_exp_galois_series_1 (M := M) (K₁ ⊔ K₂) hs, dedekind_zeta_eq_exp_galois_series_1 (M := M) (K₁ ⊓ K₂) hs,
    dedekind_zeta_eq_exp_galois_series_1 (M := M) K₁ hs, dedekind_zeta_eq_exp_galois_series_1 (M := M) K₂ hs, fixing_group_sup, fixing_group_inf,
    ← hfe s hs, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hc : cyclotomic_galois_character ρ = fun g =>
      (induced_function_condition (relative_galois_subgroup K₁ M ⊓ relative_galois_subgroup K₂ M) (fun _ => 1) g +
        induced_function_condition (relative_galois_subgroup K₁ M ⊔ relative_galois_subgroup K₂ M) (fun _ => 1) g) -
      (induced_function_condition (relative_galois_subgroup K₁ M) (fun _ => 1) g + induced_function_condition (relative_galois_subgroup K₂ M) (fun _ => 1) g) :=
    funext fun g => hχ g
  rw [hc, galois_series_sub _ _ hs, galois_series_add _ _ hs, galois_series_add _ _ hs]
  ring

end ExtendedRiemannHypothesis_1.RelativeTrace
