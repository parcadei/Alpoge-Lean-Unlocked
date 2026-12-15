module
public import P.ExistsQuarticDuplicationMatrix_M46938
public import P.ValuationExponentMul_M24412
public import P.ComponentSizeEqFilterRatio_M90108
public import P.SumSupportProdReindex_M48111
public import P.ReindexedWeightNonneg_M43052

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.NumberFieldPrimeIdeal
open Finset NumberField IsDedekindDomain power_series_derivative_condition
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem event_mass_le_inter_add_compl {Ω : Type} (μ : AdicLiftingConditions Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) (E F : Ω → Prop) :
    μ.analytic_component_size E ≤ μ.analytic_component_size (fun ω => E ω ∧ F ω) + μ.analytic_component_size (fun ω => ¬ F ω) := by
  unfold AdicLiftingConditions.analytic_component_size
  rw [← sum_filter_add_sum_filter_not (μ.supp.filter E) F, filter_filter, filter_filter]
  refine add_le_add (le_of_eq (sum_congr (by ext; simp) fun _ _ => rfl)) (sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hμ ω)
  intro ω hω
  simp only [mem_filter] at hω ⊢
  exact ⟨hω.1, hω.2.2⟩

theorem uniform_product_fst_mass {Ω : Type} (A' B C s : Finset Ω) (hs : s ⊆ A') (hB : B.Nonempty) (hC : C.Nonempty) :
    (AdicLiftingConditions.exists_uniform_eventual_bound (A' ×ˢ B ×ˢ C)).analytic_component_size (fun ω => ω.1 ∈ s) = #s / #A' := by
  have hf : ((A' ×ˢ B ×ˢ C).filter fun ω => ω.1 ∈ s) = s ×ˢ (B ×ˢ C) := by
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨_, hb, hc⟩, ha⟩; exact ⟨ha, hb, hc⟩
    · rintro ⟨ha, hb, hc⟩; exact ⟨⟨hs ha, hb, hc⟩, ha⟩
  have h0 : (#(B ×ˢ C) : ℝ) ≠ 0 := by exact_mod_cast (hB.product hC).card_pos.ne'
  have h2 : ((#((A' ×ˢ B ×ˢ C).filter fun ω => ω.1 ∈ s) : ℕ) : ℝ) = #s * #(B ×ˢ C) := by
    rw [hf, card_product]; push_cast; ring
  rw [FiniteRealSums.component_size_eq_filter_ratio]
  calc _ = (#s * #(B ×ˢ C) : ℝ) / #(A' ×ˢ B ×ˢ C) := by congr 1; convert h2 using 3; ext; simp
    _ = _ := by rw [card_product (s := A')]; push_cast; rw [mul_div_mul_right _ _ h0]

theorem card_le_twice_card_filter {B C : Finset K} {σ : RationalShadowApproximation K} (R₀ : ℕ) (hB : B.Nonempty) {a : K}
    (ha : a ∉ σ.reduction_of_canonical_height_hypotheses B C R₀) (h_le_6884 : a ∈ σ.A') :
    (#C : ℝ) ≤ 2 * #(C.filter fun c => R₀ ≤ σ.reindex_sum_matrix C a c) := by
  have hb : ¬ (#B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.reindex_sum_matrix C a p.2 < R₀)) := by
    intro h; exact ha (mem_filter.2 ⟨h_le_6884, h⟩)
  have hf : ((B ×ˢ C).filter fun p => σ.reindex_sum_matrix C a p.2 < R₀) = B ×ˢ C.filter fun c => σ.reindex_sum_matrix C a c < R₀ := by
    ext ⟨b, c⟩
    simp only [mem_filter, mem_product]
    tauto
  rw [hf, card_product] at hb
  have hsplit := card_filter_add_card_filter_not (s := C) (fun c => σ.reindex_sum_matrix C a c < R₀)
  have hpos := hB.card_pos
  have : #(C.filter fun c => σ.reindex_sum_matrix C a c < R₀) * 2 < #C := by
    by_contra hc; push Not at hc
    exact hb (by nlinarith)
  have heq : (C.filter fun c => ¬ σ.reindex_sum_matrix C a c < R₀) = C.filter fun c => R₀ ≤ σ.reindex_sum_matrix C a c := by
    ext c; simp
  rw [heq] at hsplit
  have : #C ≤ 2 * #(C.filter fun c => R₀ ≤ σ.reindex_sum_matrix C a c) := by omega
  exact_mod_cast this

theorem shadow_prime_threshold {ε κ : ℝ} {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))}
    {A B C : Finset K} {σ : RationalShadowApproximation K} (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.approximation_threshold P A B C ε κ R₀)
    (q : HeightOneSpectrum (𝓞 K)) (k : ℤ)
    (h1 : κ < ((σ.exists_computable_theta_level B C).nonempty_limit_model_reindex fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)).analytic_component_size
      fun p => p.1.1 - p.2.1 ∉ valuation_subgroup q k) :
    κ / 4 ≤ ((σ.exists_computable_theta_level B C).nonempty_limit_model_reindex fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)).analytic_component_size
      fun x => x.1.1 - x.2.1 ∉ valuation_subgroup q k ∧ R₀ ≤ σ.reindex_sum_matrix C x.1.1 x.1.2.2 := by
  have hμ := DedekindNumberRing_2.adic_lifting_of_nonempty hst.1.2.1 hB hC
  set ν := (σ.exists_computable_theta_level B C).nonempty_limit_model_reindex fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1) with hν
  have h_loc_11341 := DedekindNumberRing_2.reindexed_weight_nonneg (σ.exists_computable_theta_level B C) hμ fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)
  let good : K → Prop := fun a => a ∈ σ.A' ∧ a ∉ σ.reduction_of_canonical_height_hypotheses B C R₀
  have hg0 := FinsetFamily.good_fiber_mass_bound σ.A' B C (fun p : K × K => (p.1 + p.2, exists_surjective_residue_map_1 P σ.n p.1))
    (fun a (_ : K) a' (_ : K) => a - a' ∉ valuation_subgroup q k) (fun a c => R₀ ≤ σ.reindex_sum_matrix C a c) good
    (fun a ha => by
      have h := card_le_twice_card_filter R₀ hB ha.2 ha.1
      convert h using 4
      ext; simp)
  have hg : ν.analytic_component_size (fun x => x.1.1 - x.2.1 ∉ valuation_subgroup q k ∧ good x.1.1) ≤
      2 * ν.analytic_component_size (fun x => x.1.1 - x.2.1 ∉ valuation_subgroup q k ∧ R₀ ≤ σ.reindex_sum_matrix C x.1.1 x.1.2.2) := hg0
  have hsplit := event_mass_le_inter_add_compl ν h_loc_11341 (fun x => x.1.1 - x.2.1 ∉ valuation_subgroup q k) (fun x => good x.1.1)
  have h_loc_9509 : ν.analytic_component_size (fun x => ¬ good x.1.1) ≤ #(σ.reduction_of_canonical_height_hypotheses B C R₀) / #σ.A' := by
    rw [hν, FiniteRealSums.component_size_reindex (σ.exists_computable_theta_level B C) _ hμ (fun ω => ¬ good ω.1)]
    rw [← uniform_product_fst_mass σ.A' B C (σ.reduction_of_canonical_height_hypotheses B C R₀) (filter_subset _ _) hB hC]
    refine DedekindNumberRing_2.component_size_mono _ hμ.1 fun ω hω h => ?_
    have h_loc_10146 : ω.1 ∈ σ.A' := by simpa [RationalShadowApproximation.exists_computable_theta_level, AdicLiftingConditions.exists_uniform_eventual_bound, mem_product] using (mem_product.1 hω).1
    by_contra hb
    exact h ⟨h_loc_10146, hb⟩
  have hA : (0 : ℝ) < #σ.A' := by exact_mod_cast hst.1.2.1.card_pos
  have hlt : (#(σ.reduction_of_canonical_height_hypotheses B C R₀) : ℝ) / #σ.A' < κ / 2 := by
    rw [div_lt_iff₀ hA]; exact hst.2.2.1
  linarith

end Corollaries_1.SumProduct_1.NumberFieldPrimeIdeal
