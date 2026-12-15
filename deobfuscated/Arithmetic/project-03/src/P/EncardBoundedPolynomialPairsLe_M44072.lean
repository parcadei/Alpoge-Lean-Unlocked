module
public import P.ExistsQuarticDuplicationMatrix_M46938

@[expose] public section

noncomputable section

namespace Corollaries_1.SumProduct_1
open Finset Real NumberField IsDedekindDomain
open scoped Classical

namespace AdicLiftingConditions
variable {Ω α β γ : Type}

private theorem fiber_entropy_formula (μ : AdicLiftingConditions Ω) (X : Ω → α) :
    μ.exists_uniform_residue_bound X = ∑ ω ∈ μ.supp, -(μ.w ω * Real.log (μ.analytic_component_size fun ω' => X ω' = X ω)) := by
  unfold exists_uniform_residue_bound
  refine Finset.sum_image' _ fun ω _ => ?_
  have h : ∀ j ∈ μ.supp.filter (fun j => X j = X ω),
      -(μ.w j * Real.log (μ.analytic_component_size fun ω' => X ω' = X j)) =
        -(μ.w j * Real.log (μ.analytic_component_size fun ω' => X ω' = X ω)) := by
    intro j hj; rw [(Finset.mem_filter.1 hj).2]
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib, ← Finset.sum_mul]
  simp only [Real.negMulLog, analytic_component_size, neg_mul]

private theorem residue_bound_congr (μ : AdicLiftingConditions Ω) {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, X ω' = X ω ↔ Y ω' = Y ω) : μ.exists_uniform_residue_bound X = μ.exists_uniform_residue_bound Y := by
  rw [fiber_entropy_formula, fiber_entropy_formula]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have : (μ.analytic_component_size fun ω' => X ω' = X ω) = μ.analytic_component_size fun ω' => Y ω' = Y ω := by
    unfold analytic_component_size; rw [Finset.filter_congr fun ω' h_loc_10146 => h ω hω ω' h_loc_10146]
  rw [this]

private theorem component_size_eq_filter_ratio (s : Finset Ω) (E : Ω → Prop) :
    (exists_uniform_eventual_bound s).analytic_component_size E = (#(s.filter E) : ℝ) / #s := by
  simp [analytic_component_size, exists_uniform_eventual_bound, div_eq_mul_inv]

private theorem adic_bound_condition_of_nonempty {s : Finset Ω} (hs : s.Nonempty) : (exists_uniform_eventual_bound s).adic_lifting_property := by
  refine ⟨fun _ => by simp [exists_uniform_eventual_bound], ?_⟩
  have : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  simp [exists_uniform_eventual_bound]; field_simp

private theorem fibre_entropy_identity (s u : Finset Ω) (Z : Ω → α) (hu : u ⊆ s) (hu0 : u.Nonempty)
    (int_109 : ∀ ω ∈ s, ∀ ω' ∈ s, Z ω' = Z ω → (ω' ∈ u ↔ ω ∈ u)) :
    ∑ ω ∈ u, -((exists_uniform_eventual_bound s).w ω * Real.log ((exists_uniform_eventual_bound s).analytic_component_size fun ω' => Z ω' = Z ω)) =
      negMulLog (#u / #s) + (#u / #s : ℝ) * (exists_uniform_eventual_bound u).exists_uniform_residue_bound Z := by
  have hs : (0:ℝ) < #s := by exact_mod_cast (hu0.mono hu).card_pos
  have hu' : (0:ℝ) < #u := by exact_mod_cast hu0.card_pos
  rw [fiber_entropy_formula, Finset.mul_sum]
  have key : ∀ ω ∈ u, -((exists_uniform_eventual_bound s).w ω * Real.log ((exists_uniform_eventual_bound s).analytic_component_size fun ω' => Z ω' = Z ω)) =
      negMulLog (#u / #s) / #u +
        (#u / #s : ℝ) * -((exists_uniform_eventual_bound u).w ω * Real.log ((exists_uniform_eventual_bound u).analytic_component_size fun ω' => Z ω' = Z ω)) := by
    intro ω hω
    have hf : s.filter (fun ω' => Z ω' = Z ω) = u.filter (fun ω' => Z ω' = Z ω) := by
      ext ω'; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(int_109 ω (hu hω) ω' h1 h2).2 hω, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨hu h1, h2⟩
    have hc : (0:ℝ) < #(u.filter fun ω' => Z ω' = Z ω) := by
      exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [hω]⟩
    rw [component_size_eq_filter_ratio, component_size_eq_filter_ratio, hf]
    have : (#(u.filter fun ω' => Z ω' = Z ω) / #s : ℝ) =
        (#u / #s) * (#(u.filter fun ω' => Z ω' = Z ω) / #u) := by field_simp
    rw [this, Real.log_mul (by positivity) (by positivity)]
    simp only [exists_uniform_eventual_bound, Real.negMulLog]
    field_simp
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp
  rfl

private theorem binary_partition_entropy [DecidableEq Ω] (s t : Finset Ω) (Z : Ω → α) (ht : t ⊆ s) (exc_101 : t.Nonempty)
    (hu0 : (s \ t).Nonempty) (int_109 : ∀ ω ∈ s, ∀ ω' ∈ s, Z ω' = Z ω → (ω' ∈ t ↔ ω ∈ t)) :
    (exists_uniform_eventual_bound s).exists_uniform_residue_bound Z = negMulLog (#t / #s) + negMulLog (#(s \ t) / #s) +
      (#t / #s : ℝ) * (exists_uniform_eventual_bound t).exists_uniform_residue_bound Z + (#(s \ t) / #s : ℝ) * (exists_uniform_eventual_bound (s \ t)).exists_uniform_residue_bound Z := by
  have h1 := fibre_entropy_identity s t Z ht exc_101 int_109
  have h2 := fibre_entropy_identity s (s \ t) Z Finset.sdiff_subset hu0 (fun ω hω ω' h_loc_10146 he => by
    simp only [Finset.mem_sdiff, hω, h_loc_10146, true_and]; exact not_congr (int_109 ω hω ω' h_loc_10146 he))
  rw [fiber_entropy_formula]
  change ∑ ω ∈ s, _ = _
  rw [← Finset.sum_sdiff ht, h1, h2]
  ring

private theorem joint_information_partition_le [DecidableEq Ω] (s t : Finset Ω) (X : Ω → α) (Y : Ω → β) (ht : t ⊆ s)
    (exc_101 : t.Nonempty) (hu0 : (s \ t).Nonempty) :
    (exists_uniform_eventual_bound s).joint_information X (fun ω => (Y ω, ω ∈ t)) =
      (#t / #s : ℝ) * (exists_uniform_eventual_bound t).joint_information X Y + (#(s \ t) / #s : ℝ) * (exists_uniform_eventual_bound (s \ t)).joint_information X Y := by
  have d1 : ∀ ω ∈ s, ∀ ω' ∈ s, (X ω', (Y ω', ω' ∈ t)) = (X ω, (Y ω, ω ∈ t)) → (ω' ∈ t ↔ ω ∈ t) :=
    fun _ _ _ _ h => Iff.of_eq (congrArg (fun p => p.2.2) h)
  have d2 : ∀ ω ∈ s, ∀ ω' ∈ s, (Y ω', ω' ∈ t) = (Y ω, ω ∈ t) → (ω' ∈ t ↔ ω ∈ t) :=
    fun _ _ _ _ h => Iff.of_eq (congrArg (fun p => p.2) h)
  unfold joint_information
  rw [binary_partition_entropy s t _ ht exc_101 hu0 d1, binary_partition_entropy s t _ ht exc_101 hu0 d2]
  have e1 : (exists_uniform_eventual_bound t).exists_uniform_residue_bound (fun ω => (X ω, (Y ω, ω ∈ t))) = (exists_uniform_eventual_bound t).exists_uniform_residue_bound (fun ω => (X ω, Y ω)) :=
    residue_bound_congr _ fun ω hω ω' h_loc_10146 => by
      have h1 : ω ∈ t := hω; have h2 : ω' ∈ t := h_loc_10146
      simp [Prod.ext_iff, h1, h2]
  have e2 : (exists_uniform_eventual_bound t).exists_uniform_residue_bound (fun ω => (Y ω, ω ∈ t)) = (exists_uniform_eventual_bound t).exists_uniform_residue_bound Y :=
    residue_bound_congr _ fun ω hω ω' h_loc_10146 => by
      have h1 : ω ∈ t := hω; have h2 : ω' ∈ t := h_loc_10146
      simp [Prod.ext_iff, h1, h2]
  have spe_100 : (exists_uniform_eventual_bound (s \ t)).exists_uniform_residue_bound (fun ω => (X ω, (Y ω, ω ∈ t))) =
      (exists_uniform_eventual_bound (s \ t)).exists_uniform_residue_bound (fun ω => (X ω, Y ω)) :=
    residue_bound_congr _ fun ω hω ω' h_loc_10146 => by
      have h1 : ω ∉ t := (Finset.mem_sdiff.1 hω).2; have h2 : ω' ∉ t := (Finset.mem_sdiff.1 h_loc_10146).2
      simp [Prod.ext_iff, h1, h2]
  have finite_prime_condition_of_max_valuation_diff : (exists_uniform_eventual_bound (s \ t)).exists_uniform_residue_bound (fun ω => (Y ω, ω ∈ t)) = (exists_uniform_eventual_bound (s \ t)).exists_uniform_residue_bound Y :=
    residue_bound_congr _ fun ω hω ω' h_loc_10146 => by
      have h1 : ω ∉ t := (Finset.mem_sdiff.1 hω).2; have h2 : ω' ∉ t := (Finset.mem_sdiff.1 h_loc_10146).2
      simp [Prod.ext_iff, h1, h2]
  rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff]; ring

private theorem joint_information_le_log_two_add (hE : number_field_arithmetic_condition_2) (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property)
    (eva_108 : μ.supp.Nonempty) (X : Ω → α) (Y : Ω → β) (b : Ω → Prop) :
    μ.joint_information X Y ≤ Real.log 2 + μ.joint_information X (fun ω => (Y ω, b ω)) := by
  have hA := (hE μ X Y b hμ).2.2.2.2.2
  have hB := (hE μ b Y X hμ).2.2.2.2.2
  have h0 := (hE μ b (fun ω => (Y ω, X ω)) X hμ).1
  have h1 := (hE μ b Y X hμ).2.1
  have h2 := (hE μ b Y X hμ).2.2.1
  have hlo_119 : μ.joint_information (fun ω => (X ω, b ω)) Y = μ.joint_information (fun ω => (b ω, X ω)) Y := by
    unfold joint_information
    rw [residue_bound_congr μ (X := fun ω => ((X ω, b ω), Y ω)) (Y := fun ω => ((b ω, X ω), Y ω))
      fun _ _ _ _ => by simp only [Prod.ext_iff]; tauto]
  have h3 : μ.exists_uniform_residue_bound b ≤ Real.log 2 := h2.trans (by
    have hp := (eva_108.image b).card_pos
    have hl := Finset.card_le_univ (μ.supp.image b)
    rw [Fintype.card_prop] at hl
    apply Real.log_le_log
    · norm_cast; convert hp
    · norm_cast; convert hl)
  rw [hlo_119, hB] at hA
  linarith

private theorem card_filter_product (s : Finset α) (t : Finset β) (p : α × β → Prop) [DecidablePred p] :
    #((s ×ˢ t).filter p) = ∑ a ∈ s, #(t.filter fun y => p (a, y)) := by
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.card_filter]

end AdicLiftingConditions

namespace RationalShadowApproximation
variable {K : Type} [Field K] [NumberField K]

private def MatrixImplicationChain (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ : RationalShadowApproximation K) (L : Finset (RationalShadowApproximation K)) : Prop :=
  (∀ τ ∈ L, τ.theta_value_entry_nonvanishing P A C ∧ σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F ∧
      (τ.approximation_threshold P A B C ε κ R₀ ∨ τ.rational_shadow_condition_1 P ∨ τ.shadow_radius_condition B C R₀)) ∧
    (L : Set (RationalShadowApproximation K)).PairwiseDisjoint RationalShadowApproximation.A' ∧ L.biUnion RationalShadowApproximation.A' = σ.A'

private def shadow_family_bound (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ : RationalShadowApproximation K)
    (L : Finset (RationalShadowApproximation K)) : ℝ :=
  ∑ τ ∈ L, (#τ.A' / #σ.A' : ℝ) * τ.local_log_height P B C

private def bound (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) : ℤ :=
  ((P ×ˢ A ×ˢ A).sup fun t => (valuation_pow_degree_le_of_total_degree_le t.1 (t.2.2 - t.2.1)).toNat : ℕ)

private def encard_bounded_polynomial_pairs_le (C : Finset K) (σ : RationalShadowApproximation K) : ℕ :=
  #((σ.A' ×ˢ σ.A').filter fun p => σ.lam.r p.1 p.2) + #((C ×ˢ C).filter fun p => σ.mu.r p.1 p.2) +
    #(((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter fun p => σ.F.r p.1 p.2)

private def rational_shadow_cutoff (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) (σ : RationalShadowApproximation K) : ℕ :=
  ∑ q ∈ P, (bound P A + 1 - σ.n q).toNat

private theorem wedge_derivative_nonneg (hE : number_field_arithmetic_condition_2) (P : Finset (HeightOneSpectrum (𝓞 K))) {B C : Finset K}
    (σ : RationalShadowApproximation K) (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) : 0 ≤ σ.wedge_derivative_formula P B C := by
  have hμ : (σ.exists_computable_theta_level B C).adic_lifting_property := AdicLiftingConditions.adic_bound_condition_of_nonempty (hA.product (hB.product hC))
  unfold wedge_derivative_formula
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_ <;>
    exact (hE _ _ _ (fun _ => ()) hμ).1

private theorem matrix_implication_chain_singleton (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ : RationalShadowApproximation K) (wed_100 : σ.theta_value_entry_nonvanishing P A C) (hk : σ.approximation_threshold P A B C ε κ R₀ ∨ σ.rational_shadow_condition_1 P ∨ σ.shadow_radius_condition B C R₀) :
    MatrixImplicationChain P A B C ε κ R₀ σ {σ} ∧ shadow_family_bound P B C σ {σ} = σ.local_log_height P B C := by
  refine ⟨⟨fun τ hτ => ?_, by simp, by simp⟩, ?_⟩
  · rw [Finset.mem_singleton] at hτ
    subst hτ
    exact ⟨wed_100, le_rfl, le_rfl, le_rfl, le_rfl, hk⟩
  · have : (0 : ℝ) < #σ.A' := by exact_mod_cast wed_100.2.1.card_pos
    simp [shadow_family_bound, this.ne']

private theorem shadow_approximation_mono (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ τ : RationalShadowApproximation K) (L : Finset (RationalShadowApproximation K)) (hL : MatrixImplicationChain P A B C ε κ R₀ τ L) (hA : τ.A' = σ.A')
    (hr : σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F) :
    MatrixImplicationChain P A B C ε κ R₀ σ L ∧ shadow_family_bound P B C σ L = shadow_family_bound P B C τ L := by
  obtain ⟨h1, h2, h3⟩ := hL
  obtain ⟨weighted_product_pos_and_bound, partial_derivative_relations, matrix_map_mul_1, eval_extra_variable_mul⟩ := hr
  refine ⟨⟨fun τ' hτ' => ?_, h2, h3.trans hA⟩, by simp only [shadow_family_bound, hA]⟩
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := h1 τ' hτ'
  exact ⟨a1, weighted_product_pos_and_bound.trans a2, a3.trans partial_derivative_relations, le_one_sub_inv_mul.trans matrix_map_mul_1, iterate_two_pow_le_ack.trans eval_extra_variable_mul, iterate_ack_le_higher_ack⟩

private theorem matrix_implication_chain_merge (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ τ₁ τ₂ : RationalShadowApproximation K) (L₁ L₂ : Finset (RationalShadowApproximation K)) (h1 : MatrixImplicationChain P A B C ε κ R₀ τ₁ L₁)
    (h2 : MatrixImplicationChain P A B C ε κ R₀ τ₂ L₂) (hr1 : σ.n ≤ τ₁.n ∧ τ₁.lam ≤ σ.lam ∧ τ₁.mu ≤ σ.mu ∧ τ₁.F ≤ σ.F)
    (rea_104 : σ.n ≤ τ₂.n ∧ τ₂.lam ≤ σ.lam ∧ τ₂.mu ≤ σ.mu ∧ τ₂.F ≤ σ.F) (hd : Disjoint τ₁.A' τ₂.A')
    (hu : τ₁.A' ∪ τ₂.A' = σ.A') (hn1 : τ₁.A'.Nonempty) (hn2 : τ₂.A'.Nonempty) :
    MatrixImplicationChain P A B C ε κ R₀ σ (L₁ ∪ L₂) ∧ shadow_family_bound P B C σ (L₁ ∪ L₂) =
      (#τ₁.A' / #σ.A' : ℝ) * shadow_family_bound P B C τ₁ L₁ + (#τ₂.A' / #σ.A' : ℝ) * shadow_family_bound P B C τ₂ L₂ := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨evr_100, blm_100, def_100⟩ := h2
  have h_subset_40 : ∀ τ ∈ L₁, τ.A' ⊆ τ₁.A' := fun τ hτ => by
    rw [← a3]; exact Finset.subset_biUnion_of_mem RationalShadowApproximation.A' hτ
  have h_loc_20309 : ∀ τ ∈ L₂, τ.A' ⊆ τ₂.A' := fun τ hτ => by
    rw [← def_100]; exact Finset.subset_biUnion_of_mem RationalShadowApproximation.A' hτ
  have hdisj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]
    intro τ h₁ h₂
    obtain ⟨x, hx⟩ := (a1 τ h₁).1.2.1
    exact Finset.disjoint_left.1 hd (h_subset_40 τ h₁ hx) (h_loc_20309 τ h₂ hx)
  refine ⟨⟨fun τ hτ => ?_, ?_, ?_⟩, ?_⟩
  · rcases Finset.mem_union.1 hτ with hτ | hτ
    · obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation⟩ := a1 τ hτ
      exact ⟨c1, hr1.1.trans c2, curve_point_vanishing_of_fiber_hypotheses.trans hr1.2.1, integer_ring_criterion_of_saturation.trans hr1.2.2.1, curve_point_bound_of_auxiliary_bounds.trans hr1.2.2.2, valuation_extension_of_approximation⟩
    · obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation⟩ := evr_100 τ hτ
      exact ⟨c1, rea_104.1.trans c2, curve_point_vanishing_of_fiber_hypotheses.trans rea_104.2.1, integer_ring_criterion_of_saturation.trans rea_104.2.2.1, curve_point_bound_of_auxiliary_bounds.trans rea_104.2.2.2, valuation_extension_of_approximation⟩
  · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
    exact ⟨a2, blm_100, fun τ hτ τ' hτ' _ => hd.mono (h_subset_40 τ hτ) (h_loc_20309 τ' hτ')⟩
  · rw [Finset.union_biUnion, a3, def_100, hu]
  · have h_loc_21736 : (0 : ℝ) < #τ₁.A' := by exact_mod_cast hn1.card_pos
    have h2' : (0 : ℝ) < #τ₂.A' := by exact_mod_cast hn2.card_pos
    have hσ : (0 : ℝ) < #σ.A' := by
      rw [← hu]; exact_mod_cast (hn1.mono  Finset.subset_union_left).card_pos
    unfold shadow_family_bound
    rw [Finset.sum_union hdisj, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr    rfl fun τ _ => ?_ <;> field_simp

private theorem scale_parameters_le (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) (σ : RationalShadowApproximation K)
    (hA : σ.A' ⊆ A) (h : ¬ σ.rational_shadow_condition_1 P) : ∀ q ∈ P, σ.n q ≤ bound P A := by
  intro q hq
  by_contra hlt
  push Not at hlt
  apply h
  intro a ha a' ha' he
  have h1 := congrFun he q
  simp only [exists_surjective_residue_map_1, hq, ite_true] at h1
  have h2 : a' ∈ {y : K | y = a ∨ σ.n q ≤ valuation_pow_degree_le_of_total_degree_le q (y - a)} := by rw [h1]; exact Or.inl rfl
  rcases h2 with h2 | h2
  · exact h2.symm
  · exfalso
    have hm : (q, a, a') ∈ P ×ˢ A ×ˢ A := by simp [hq, hA ha, hA ha']
    have := Finset.le_sup (f := fun t : HeightOneSpectrum (𝓞 K) × K × K => (valuation_pow_degree_le_of_total_degree_le t.1 (t.2.2 - t.2.1)).toNat) hm
    have h3 : valuation_pow_degree_le_of_total_degree_le q (a' - a) ≤ bound P A :=
      calc valuation_pow_degree_le_of_total_degree_le q (a' - a) ≤ ((valuation_pow_degree_le_of_total_degree_le q (a' - a)).toNat : ℤ) := Int.self_le_toNat _
        _ ≤ _ := by unfold bound; exact_mod_cast this
    omega

private theorem joint_information_congr_fibers {Ω α β β' : Type} (μ : AdicLiftingConditions Ω) (X : Ω → α) {Y : Ω → β} {Y' : Ω → β'}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω' = Y ω ↔ Y' ω' = Y' ω) : μ.joint_information X Y = μ.joint_information X Y' := by
  unfold AdicLiftingConditions.joint_information
  rw [AdicLiftingConditions.residue_bound_congr μ (X := fun ω => (X ω, Y ω)) (Y := fun ω => (X ω, Y' ω)) fun ω hω ω' h_loc_10146 => by
      simp only [Prod.mk.injEq, h ω hω ω' h_loc_10146], AdicLiftingConditions.residue_bound_congr μ h]

private theorem relation_extension_of_agreement (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ τ : RationalShadowApproximation K)
    (hA : τ.A' = σ.A') (hres : exists_surjective_residue_map_1 P τ.n = exists_surjective_residue_map_1 P σ.n)
    (hl : ∀ a ∈ σ.A', ∀ a' ∈ σ.A', τ.lam.r a a' ↔ σ.lam.r a a')
    (hm : ∀ c ∈ C, ∀ c' ∈ C, τ.mu.r c c' ↔ σ.mu.r c c')
    (hF : ∀ x ∈ σ.A' ×ˢ C, ∀ y ∈ σ.A' ×ˢ C, τ.F.r x y ↔ σ.F.r x y) : τ.wedge_derivative_formula P B C = σ.wedge_derivative_formula P B C := by
  have h_loc_11455 : τ.exists_computable_theta_level B C = σ.exists_computable_theta_level B C := by unfold RationalShadowApproximation.exists_computable_theta_level; rw [hA]
  have hs : ∀ ω ∈ (σ.exists_computable_theta_level B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [RationalShadowApproximation.exists_computable_theta_level, AdicLiftingConditions.exists_uniform_eventual_bound] using hω
  have matrix_submodule_bound_combined : (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1) (fun ω => Quotient.mk τ.lam ω.1) =
      (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) :=
    joint_information_congr_fibers _ _ fun ω hω ω' h_loc_10146 => by
      rw [Quotient.eq, Quotient.eq]; exact hl _ (hs ω' h_loc_10146).1 _ (hs ω hω).1
  have integral_base_of_positive_level : (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.2.2) (fun ω => Quotient.mk τ.mu ω.2.2) =
      (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) :=
    joint_information_congr_fibers _ _ fun ω hω ω' h_loc_10146 => by
      rw [Quotient.eq, Quotient.eq]; exact hm _ (hs ω' h_loc_10146).2.2 _ (hs ω hω).2.2
  have valuation_of_lie_reduction_1 : (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk τ.F (ω.1, ω.2.2)) =
      (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) :=
    joint_information_congr_fibers _ _ fun ω hω ω' h_loc_10146 => by
      rw [Quotient.eq, Quotient.eq]
      exact hF (ω'.1, ω'.2.2) (Finset.mem_product.2 ⟨(hs ω' h_loc_10146).1, (hs ω' h_loc_10146).2.2⟩) (ω.1, ω.2.2)
        (Finset.mem_product.2 ⟨(hs ω hω).1, (hs ω hω).2.2⟩)
  unfold wedge_derivative_formula
  rw [h_loc_11455, hres, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1]

private theorem wedge_derivative_comparison (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ τ : RationalShadowApproximation K)
    (hA : τ.A' = σ.A') (hr : σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F)
    (hle : ∀ q ∈ P, σ.n q ≤ bound P A)
    (h : τ.wedge_derivative_formula P B C < σ.wedge_derivative_formula P B C ∨ ∃ q ∈ P, τ.n = Function.update σ.n q (σ.n q + 1)) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (#τ.A', encard_bounded_polynomial_pairs_le C τ, rational_shadow_cutoff P A τ)
      (#σ.A', encard_bounded_polynomial_pairs_le C σ, rational_shadow_cutoff P A σ) := by
  obtain ⟨hn, hl, hm, hF⟩ := hr
  have s1 : (τ.A' ×ˢ τ.A').filter (fun p => τ.lam.r p.1 p.2) ⊆
      (σ.A' ×ˢ σ.A').filter (fun p => σ.lam.r p.1 p.2) := by
    rw [hA]; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hl hx.2⟩
  have s2 : (C ×ˢ C).filter (fun p => τ.mu.r p.1 p.2) ⊆ (C ×ˢ C).filter (fun p => σ.mu.r p.1 p.2) := by
    intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hm hx.2⟩
  have mul_vec_eq_zero_of_det_ne_zero : ((τ.A' ×ˢ C) ×ˢ (τ.A' ×ˢ C)).filter (fun p => τ.F.r p.1 p.2) ⊆
      ((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter (fun p => σ.F.r p.1 p.2) := by
    rw [hA]; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hF hx.2⟩
  have c1 := Finset.card_le_card s1
  have c2 := Finset.card_le_card s2
  have curve_point_vanishing_of_fiber_hypotheses := Finset.card_le_card mul_vec_eq_zero_of_det_ne_zero
  have mat_106 : encard_bounded_polynomial_pairs_le C τ ≤ encard_bounded_polynomial_pairs_le C σ := by unfold encard_bounded_polynomial_pairs_le; omega
  have hnl : ∀ q ∈ P, (bound P A + 1 - τ.n q).toNat ≤ (bound P A + 1 - σ.n q).toNat :=
    fun q _ => by have : σ.n q ≤ τ.n q := hn q; omega
  have hstrict : (∃ q ∈ P, σ.n q < τ.n q) → rational_shadow_cutoff P A τ < rational_shadow_cutoff P A σ := by
    rintro ⟨q, hq, hlt⟩
    exact Finset.sum_lt_sum hnl ⟨q, hq, by have := hle q hq; omega⟩
  rw [hA]
  rcases lt_or_eq_of_le mat_106 with hlt | heq
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ hlt)
  rw [heq]
  refine Prod.Lex.right _ (Prod.Lex.right _ (hstrict ?_))
  rcases h with h_loc_21441 | ⟨q, hq, height_linear_forms_le⟩
  · by_contra hno
    push Not at hno
    have hneq : ∀ q ∈ P, τ.n q = σ.n q := fun q hq => le_antisymm (hno q hq) (hn q)
    have hres : exists_surjective_residue_map_1 P τ.n = exists_surjective_residue_map_1 P σ.n := by
      funext x q
      unfold exists_surjective_residue_map_1
      split_ifs with hq
      · rw [hneq q hq]
      · rfl
    unfold encard_bounded_polynomial_pairs_le at heq
    have decode_assignment := Finset.eq_of_subset_of_card_le s1 (by omega)
    have E2 := Finset.eq_of_subset_of_card_le s2 (by omega)
    have indexed_polynomial_row := Finset.eq_of_subset_of_card_le mul_vec_eq_zero_of_det_ne_zero (by omega)
    refine absurd (relation_extension_of_agreement P B C σ τ hA hres ?_ ?_ ?_) h_loc_21441.ne
    · intro a ha a' ha'
      refine ⟨fun h => hl h, fun h => ?_⟩
      have hx : (a, a') ∈ (σ.A' ×ˢ σ.A').filter (fun p => σ.lam.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, ha'⟩, h⟩
      rw [← decode_assignment] at hx
      exact (Finset.mem_filter.1 hx).2
    · intro c hc c' hc'
      refine ⟨fun h => hm h, fun h => ?_⟩
      have hx : (c, c') ∈ (C ×ˢ C).filter (fun p => σ.mu.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hc, hc'⟩, h⟩
      rw [← E2] at hx
      exact (Finset.mem_filter.1 hx).2
    · intro x hx y hy
      refine ⟨fun h => hF h, fun h => ?_⟩
      have hz : (x, y) ∈ ((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter (fun p => σ.F.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, h⟩
      rw [← indexed_polynomial_row] at hz
      exact (Finset.mem_filter.1 hz).2
  · exact ⟨q, hq, by rw [height_linear_forms_le, Function.update_self]; omega⟩

private theorem gap_basis_restrict (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K) (σ : RationalShadowApproximation K)
    (wed_100 : σ.theta_value_entry_nonvanishing P A C) (D : Finset K) (hD : D ⊆ σ.A') (hD0 : D.Nonempty) :
    ({ σ with A' := D } : RationalShadowApproximation K).theta_value_entry_nonvanishing P A C := by
  obtain ⟨h1, -, h3, h4, h5⟩ := wed_100
  exact ⟨hD.trans h1, hD0, fun a ha a' ha' c hc c' hc' h => h3 a (hD ha) a' (hD ha') c hc c' hc' h,
    fun a ha a' ha' c hc c' hc' h h' => h4 a (hD ha) a' (hD ha') c hc c' hc' h h',
    fun a ha a' ha' c hc h => h5 a (hD ha) a' (hD ha') c hc h⟩

private theorem gap_condition_of_strict_bound (B C : Finset K) (R₀ : ℕ) (σ : RationalShadowApproximation K)
    (h : ∀ a ∈ σ.A', #B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.reindex_sum_matrix C a p.2 < R₀)) : σ.shadow_radius_condition B C R₀ := by
  unfold shadow_radius_condition
  rw [AdicLiftingConditions.card_filter_product, Finset.mul_sum, mul_assoc, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum h

private theorem shadow_update_set (B C : Finset K) (R₀ : ℕ) (σ : RationalShadowApproximation K) :
    ({ σ with A' := σ.reduction_of_canonical_height_hypotheses B C R₀ } : RationalShadowApproximation K).shadow_radius_condition B C R₀ := by
  refine gap_condition_of_strict_bound B C R₀ _ fun _ ha => ?_
  have hb := (Finset.mem_filter.1 ha).2
  refine hb.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun p hp => ?_))
  simp only [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, lt_of_le_of_lt (Finset.card_le_card fun x hx => ?_) hp.2⟩
  simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
  exact ⟨⟨Finset.filter_subset _ _ hx.1.1, hx.1.2⟩, hx.2⟩

private theorem shadow_condition_of_geometry_reduction (B C : Finset K) (R₀ : ℕ) (σ : RationalShadowApproximation K) (h : σ.A' ⊆ σ.reduction_of_canonical_height_hypotheses B C R₀) :
    σ.shadow_radius_condition B C R₀ :=
  gap_condition_of_strict_bound B C R₀ σ fun _ ha => (Finset.mem_filter.1 (h ha)).2

private theorem finite_triple_distribution_property (hE : number_field_arithmetic_condition_2) {α β : Type} (B C : Finset K) (σ : RationalShadowApproximation K) (D : Finset K)
    (hD : D ⊆ σ.A') (hD0 : D.Nonempty) (hlo_118 : (σ.A' \ D).Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (X : K × K × K → α) (Y : K × K × K → β) :
    (σ.exists_computable_theta_level B C).joint_information X Y ≤ Real.log 2 + (#D / #σ.A' : ℝ) * (AdicLiftingConditions.exists_uniform_eventual_bound (D ×ˢ B ×ˢ C)).joint_information X Y +
        (#(σ.A' \ D) / #σ.A' : ℝ) * (AdicLiftingConditions.exists_uniform_eventual_bound ((σ.A' \ D) ×ˢ B ×ˢ C)).joint_information X Y ∧
      (#(σ.A' \ D) / #σ.A' : ℝ) * (AdicLiftingConditions.exists_uniform_eventual_bound ((σ.A' \ D) ×ˢ B ×ˢ C)).joint_information X Y ≤
        (σ.exists_computable_theta_level B C).joint_information X Y := by
  have hs : σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C = (σ.A' \ D) ×ˢ B ×ˢ C := by
    ext ⟨a, b, c⟩; simp only [Finset.mem_sdiff, Finset.mem_product]; tauto
  have ht : D ×ˢ B ×ˢ C ⊆ σ.A' ×ˢ B ×ˢ C := Finset.product_subset_product_left hD
  have exc_101 : (D ×ˢ B ×ˢ C).Nonempty := hD0.product (hB.product hC)
  have hu0 : (σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C).Nonempty := by rw [hs]; exact hlo_118.product (hB.product hC)
  have h_ne_zero_861 : (0 : ℝ) < #σ.A' := by exact_mod_cast (hD0.mono hD).card_pos
  have hB0 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have analytic_geometry : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have p1 : (#(D ×ˢ B ×ˢ C) / #(σ.A' ×ˢ B ×ˢ C) : ℝ) = #D / #σ.A' := by
    simp only [Finset.card_product, Nat.cast_mul]; field_simp
  have p2 : (#(σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C) / #(σ.A' ×ˢ B ×ˢ C) : ℝ) = #(σ.A' \ D) / #σ.A' := by
    rw [hs]; simp only [Finset.card_product, Nat.cast_mul]; field_simp
  have commuting_matrix_polynomial_relation := AdicLiftingConditions.adic_bound_condition_of_nonempty (exc_101.mono ht)
  have split := AdicLiftingConditions.joint_information_partition_le _ _ X Y ht exc_101 hu0
  rw [p1, p2, hs] at split
  have h1 := AdicLiftingConditions.joint_information_le_log_two_add hE _ commuting_matrix_polynomial_relation (exc_101.mono ht) X Y (· ∈ D ×ˢ B ×ˢ C)
  have h2 := (hE (AdicLiftingConditions.exists_uniform_eventual_bound (σ.A' ×ˢ B ×ˢ C)) X Y (fun ω => (Y ω, ω ∈ D ×ˢ B ×ˢ C)) commuting_matrix_polynomial_relation).2.2.2.1
    fun _ _ _ _ h => congrArg Prod.fst h
  have h3 := (hE (AdicLiftingConditions.exists_uniform_eventual_bound (D ×ˢ B ×ˢ C)) X Y X (AdicLiftingConditions.adic_bound_condition_of_nonempty exc_101)).1
  have h4 : (0 : ℝ) ≤ #D / #σ.A' := by positivity
  show (AdicLiftingConditions.exists_uniform_eventual_bound (σ.A' ×ˢ B ×ˢ C)).joint_information X Y ≤ _ ∧ _ ≤ (AdicLiftingConditions.exists_uniform_eventual_bound (σ.A' ×ˢ B ×ˢ C)).joint_information X Y
  rw [split] at h1 h2
  exact ⟨by linarith, by nlinarith [mul_nonneg h4 h3]⟩

private theorem local_height_comparison_1 (hE : number_field_arithmetic_condition_2) (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K)
    (σ : RationalShadowApproximation K) (D : Finset K) (hD : D ⊆ σ.A') (hD0 : D.Nonempty) (hlo_118 : (σ.A' \ D).Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) :
    σ.local_log_height P B C ≤ (#D / #σ.A' : ℝ) * ({ σ with A' := D } : RationalShadowApproximation K).local_log_height P B C +
        (#(σ.A' \ D) / #σ.A' : ℝ) * ({ σ with A' := σ.A' \ D } : RationalShadowApproximation K).local_log_height P B C + 2 * Real.log 2 ∧
      (#(σ.A' \ D) / #σ.A' : ℝ) * ({ σ with A' := σ.A' \ D } : RationalShadowApproximation K).wedge_derivative_formula P B C ≤ σ.wedge_derivative_formula P B C := by
  obtain ⟨a1, -⟩ := finite_triple_distribution_property hE B C σ D hD hD0 hlo_118 hB hC (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1))
  obtain ⟨a2, -⟩ := finite_triple_distribution_property hE B C σ D hD hD0 hlo_118 hB hC (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))
  obtain ⟨-, evr_100⟩ := finite_triple_distribution_property hE B C σ D hD hD0 hlo_118 hB hC (fun ω => ω.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.1)
  obtain ⟨-, blm_100⟩ := finite_triple_distribution_property hE B C σ D hD hD0 hlo_118 hB hC (fun ω => ω.2.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.2.1)
  obtain ⟨-, def_100⟩ := finite_triple_distribution_property hE B C σ D hD hD0 hlo_118 hB hC (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1)
  obtain ⟨-, par_102⟩ := finite_triple_distribution_property hE B C σ D hD hD0 hlo_118 hB hC (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
  obtain ⟨-, auxiliary_height_bound⟩ := finite_triple_distribution_property hE B C σ D hD hD0 hlo_118 hB hC (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
  constructor
  · simp only [local_log_height, exists_computable_theta_level] at *; linarith
  · simp only [wedge_derivative_formula, exists_computable_theta_level, mul_add] at *; linarith

end RationalShadowApproximation

open RationalShadowApproximation in
private theorem shadow_nonempty_reduction (hE : number_field_arithmetic_condition_2) (ε κ : ℝ) (R₀ : ℕ) {K : Type} [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (hε : 0 < ε) (hκ : 0 < κ)
    (hB : B.Nonempty) (hC : C.Nonempty) (σ : RationalShadowApproximation K) (wed_100 : σ.theta_value_entry_nonvanishing P A C) :
    ∃ L, MatrixImplicationChain P A B C ε κ R₀ σ L ∧
      σ.local_log_height P B C - ε * σ.wedge_derivative_formula P B C - 4 * Real.log 2 / κ ≤ shadow_family_bound P B C σ L := by
  induction σ using (InvImage.wf (fun σ : RationalShadowApproximation K => (#σ.A', encard_bounded_polynomial_pairs_le C σ, rational_shadow_cutoff P A σ))
    (WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt wellFounded_lt))).induction
    with
  | _ σ ih =>
  have hc0 : 0 ≤ 4 * Real.log 2 / κ := by positivity
  by_cases hk : σ.approximation_threshold P A B C ε κ R₀ ∨ σ.rational_shadow_condition_1 P ∨ σ.shadow_radius_condition B C R₀
  · obtain ⟨h1, h2⟩ := matrix_implication_chain_singleton P A B C ε κ R₀ σ wed_100 hk
    refine ⟨{σ}, h1, ?_⟩
    have := wedge_derivative_nonneg hE P σ wed_100.2.1 hB hC
    rw [h2]; nlinarith
  obtain ⟨hS, h_loc_22298, hXD⟩ : ¬ σ.approximation_threshold P A B C ε κ R₀ ∧ ¬ σ.rational_shadow_condition_1 P ∧ ¬ σ.shadow_radius_condition B C R₀ := by tauto
  have hle := scale_parameters_le P A σ wed_100.1 h_loc_22298
  have h_loc_7251 : ∃ a ∈ σ.A', ∃ a' ∈ σ.A', a ≠ a' ∧ exists_surjective_residue_map_1 P σ.n a = exists_surjective_residue_map_1 P σ.n a' := by
    by_contra h
    push Not at h
    exact h_loc_22298 fun a ha a' ha' he => by_contra fun eva_108 => h a ha a' ha' eva_108 he
  by_cases h_loc_19563 : ∃ τ₁ τ₂, finite_place_condition_at_indices P A B C σ τ₁ τ₂ ε
  · obtain ⟨τ₁, τ₂, ⟨hv1, polynomial_span_condition_holds, hd, hu, hr⟩, hl, hp⟩ := h_loc_19563
    have hr1 := hr τ₁ (by simp)
    have rea_104 := hr τ₂ (by simp)
    have h_le_6533 : (0 : ℝ) < #σ.A' := by exact_mod_cast wed_100.2.1.card_pos
    rcases polynomial_span_condition_holds with h_loc_809 | polynomial_span_condition_holds
    · have hA1 : τ₁.A' = σ.A' := by rw [← hu, h_loc_809, Finset.union_empty]
      have hlt := wedge_derivative_comparison P A B C σ τ₁ hA1 hr1 hle (by
        rcases hp with hp | ⟨-, -, -, -, -, hq⟩
        · left; simpa [mul_volume_ball_le_lintegral_of_circle_average, hA1, h_loc_809, h_le_6533.ne'] using hp
        · exact Or.inr hq)
      obtain ⟨L, hL, hm⟩ := ih τ₁ hlt hv1
      obtain ⟨hL', he⟩ := shadow_approximation_mono    P A B C ε κ R₀ σ τ₁ L hL hA1 hr1
      refine ⟨L, hL', ?_⟩
      rw [he]
      simp only [mul_volume_ball_le_lintegral_of_circle_average, hA1, h_loc_809, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul, add_zero,
        div_self h_le_6533.ne', one_mul] at hl
      linarith
    · have hn1 := hv1.2.1
      have hn2 := polynomial_span_condition_holds.2.1
      have hs1 : τ₁.A' ⊂ σ.A' := by
        rw [← hu]; exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, fun h => by
          obtain ⟨x, hx⟩ := hn2
          exact Finset.disjoint_left.1 hd (h ▸ Finset.mem_union_right _ hx) hx⟩
      have det_eq_weight_two_minor : τ₂.A' ⊂ σ.A' := by
        rw [← hu]; exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_right, fun h => by
          obtain ⟨x, hx⟩ := hn1
          exact Finset.disjoint_right.1 hd (h ▸ Finset.mem_union_left _ hx) hx⟩
      obtain ⟨L₁, hL₁, hm₁⟩ := ih τ₁ (Prod.Lex.left _ _ (Finset.card_lt_card hs1)) hv1
      obtain ⟨L₂, hL₂, hm₂⟩ := ih τ₂ (Prod.Lex.left _ _ (Finset.card_lt_card det_eq_weight_two_minor)) polynomial_span_condition_holds
      obtain ⟨h, hsum⟩ := matrix_implication_chain_merge P A B C ε κ R₀ σ τ₁ τ₂ L₁ L₂ hL₁ hL₂ hr1 rea_104 hd hu hn1 hn2
      refine ⟨L₁ ∪ L₂, h, ?_⟩
      rw [hsum]
      have hp1 : (0 : ℝ) ≤ #τ₁.A' / #σ.A' := by positivity
      have hp2 : (0 : ℝ) ≤ #τ₂.A' / #σ.A' := by positivity
      have h_loc_17797 : (#τ₁.A' / #σ.A' : ℝ) + #τ₂.A' / #σ.A' = 1 := by
        rw [← add_div, div_eq_one_iff_eq h_le_6533.ne', ← hu, Finset.card_union_of_disjoint hd, Nat.cast_add]
      unfold mul_volume_ball_le_lintegral_of_circle_average at hl
      nlinarith [mul_le_mul_of_nonneg_left hm₁ hp1, mul_le_mul_of_nonneg_left hm₂ hp2]
  · have h_loc_9509 : κ / 2 * #σ.A' ≤ #(σ.reduction_of_canonical_height_hypotheses B C R₀) := by
      by_contra h
      push Not at h
      exact hS ⟨wed_100, h_loc_7251, h, fun τ₁ τ₂ hc => h_loc_19563 ⟨τ₁, τ₂, hc⟩⟩
    have h_le_6533 : (0 : ℝ) < #σ.A' := by exact_mod_cast wed_100.2.1.card_pos
    have h_subset_66 : σ.reduction_of_canonical_height_hypotheses B C R₀ ⊆ σ.A' := Finset.filter_subset _ _
    have hD0 : (σ.reduction_of_canonical_height_hypotheses B C R₀).Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < #(σ.reduction_of_canonical_height_hypotheses B C R₀) := lt_of_lt_of_le (by positivity) h_loc_9509
      exact_mod_cast this
    have hlo_118 : (σ.A' \ σ.reduction_of_canonical_height_hypotheses B C R₀).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hXD (shadow_condition_of_geometry_reduction B C R₀ σ h)
    have h_loc_22464 := gap_basis_restrict P A C σ wed_100 _ h_subset_66 hD0
    have h_mem_2323 := gap_basis_restrict P A C σ wed_100 _ Finset.sdiff_subset hlo_118
    obtain ⟨derivation_mul_period_eq_sub, h_loc_16342, h_loc_23855⟩ := ih { σ with A' := σ.A' \ σ.reduction_of_canonical_height_hypotheses B C R₀ }
      (Prod.Lex.left _ _ (Finset.card_lt_card (Finset.sdiff_ssubset h_subset_66 hD0))) h_mem_2323
    obtain ⟨hs1, det_eq_weight_two_minor⟩ := matrix_implication_chain_singleton P A B C ε κ R₀ _ h_loc_22464 (Or.inr (Or.inr (shadow_update_set B C R₀ σ)))
    obtain ⟨h, hsum⟩ := matrix_implication_chain_merge P A B C ε κ R₀ σ _ _ _ derivation_mul_period_eq_sub hs1 h_loc_16342
      ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset h_subset_66) hD0 hlo_118
    refine ⟨_, h, ?_⟩
    rw [hsum, det_eq_weight_two_minor]
    obtain ⟨hc1, nor_101⟩ := local_height_comparison_1 hE P B C σ _ h_subset_66 hD0 hlo_118 hB hC
    have h_loc_18163 : (0 : ℝ) ≤ #(σ.A' \ σ.reduction_of_canonical_height_hypotheses B C R₀) / #σ.A' := by positivity
    have h_loc_17797 : (#(σ.reduction_of_canonical_height_hypotheses B C R₀) / #σ.A' : ℝ) + #(σ.A' \ σ.reduction_of_canonical_height_hypotheses B C R₀) / #σ.A' = 1 := by
      rw [← add_div, div_eq_one_iff_eq h_le_6533.ne', ← Nat.cast_add, add_comm, Finset.card_sdiff_add_card_eq_card h_subset_66]
    have h_loc_2611 : κ / 2 ≤ (#(σ.reduction_of_canonical_height_hypotheses B C R₀) / #σ.A' : ℝ) := by rw [le_div_iff₀ h_le_6533]; exact h_loc_9509
    have h_loc_21325 : 2 * Real.log 2 ≤ 4 * Real.log 2 / κ * (#(σ.reduction_of_canonical_height_hypotheses B C R₀) / #σ.A' : ℝ) := by
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      calc 2 * Real.log 2 = 4 * Real.log 2 / κ * (κ / 2) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h_loc_2611 (by positivity)
    have h_loc_11396 := wedge_derivative_nonneg hE P ({ σ with A' := σ.A' \ σ.reduction_of_canonical_height_hypotheses B C R₀ } : RationalShadowApproximation K) hlo_118 hB hC
    nlinarith [mul_le_mul_of_nonneg_left h_loc_23855 h_loc_18163, mul_le_mul_of_nonneg_left nor_101 hε.le]

theorem number_field_height_one_property : dedekind_uniformity_condition := by
  intro hE ε κ R₀ K _ _ P A B C σ₀ hε hκ _ hB hC _ wed_100
  obtain ⟨L, ⟨h1, h2, h3⟩, h4⟩ := shadow_nonempty_reduction hE ε κ R₀ P A B C hε hκ hB hC σ₀ wed_100
  exact ⟨L, h1, h2, h3, h4⟩

end Corollaries_1.SumProduct_1
