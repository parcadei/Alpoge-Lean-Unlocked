module
public import P.ExistsQuarticDuplicationMatrix_M46938

@[expose] public section

namespace Corollaries_1.SumProduct_1
open Finset Real NumberField IsDedekindDomain Module
open scoped Pointwise Classical

variable {K : Type} [Field K] [NumberField K]

namespace RationalShadowApproximation
variable (σ : RationalShadowApproximation K) (C : Finset K)

private noncomputable def exists_multiple_of_eigenvalue_mem (y : K × K) : Finset (K × K) :=
  (σ.A' ×ˢ C).filter fun p => p.1 * p.2 = y.1 * y.2 ∧ σ.lam.r y.1 p.1 ∧ σ.mu.r y.2 p.2

private noncomputable def derivation_bound_of_polynomial_system (y : K × K) : Finset K := (σ.exists_multiple_of_eigenvalue_mem C y).image Prod.snd


private lemma mem_product_fiber_iff {y p : K × K} :
    p ∈ σ.exists_multiple_of_eigenvalue_mem C y ↔ p ∈ σ.A' ×ˢ C ∧ p.1 * p.2 = y.1 * y.2 ∧ σ.lam.r y.1 p.1 ∧ σ.mu.r y.2 p.2 :=
  mem_filter

private lemma mem_own_fiber_1 {y : K × K} (hy : y ∈ σ.A' ×ˢ C) : y ∈ σ.exists_multiple_of_eigenvalue_mem C y :=
  (σ.mem_product_fiber_iff C).2 ⟨hy, rfl, σ.lam.iseqv.refl _, σ.mu.iseqv.refl _⟩

private lemma transport_mem_compact_chart {y p : K × K} (hp : p ∈ σ.exists_multiple_of_eigenvalue_mem C y) : σ.exists_multiple_of_eigenvalue_mem C p = σ.exists_multiple_of_eigenvalue_mem C y := by
  obtain ⟨-, h1, h2, h3⟩ := (σ.mem_product_fiber_iff C).1 hp
  ext z
  rw [σ.mem_product_fiber_iff C, σ.mem_product_fiber_iff C]
  constructor
  · rintro ⟨hz, e, l, m⟩
    exact ⟨hz, e.trans h1, σ.lam.iseqv.trans h2 l, σ.mu.iseqv.trans h3 m⟩
  · rintro ⟨hz, e, l, m⟩
    exact ⟨hz, e.trans h1.symm, σ.lam.iseqv.trans (σ.lam.iseqv.symm h2) l,
      σ.mu.iseqv.trans (σ.mu.iseqv.symm h3) m⟩

private lemma fiber_mem_symm {y p : K × K} (hy : y ∈ σ.A' ×ˢ C) (hp : p ∈ σ.exists_multiple_of_eigenvalue_mem C y) : y ∈ σ.exists_multiple_of_eigenvalue_mem C p := by
  rw [σ.transport_mem_compact_chart C hp]; exact σ.mem_own_fiber_1 C hy

private lemma fiber_subset_product (y : K × K) : σ.exists_multiple_of_eigenvalue_mem C y ⊆ σ.A' ×ˢ C := filter_subset _ _

private lemma inj_on_snd_fiber (h0 : (0 : K) ∉ C) (y : K × K) : Set.InjOn Prod.snd (σ.exists_multiple_of_eigenvalue_mem C y : Set (K × K)) := by
  intro p hp p' hp' e
  obtain ⟨h_lt_457, h1, -⟩ := (σ.mem_product_fiber_iff C).1 hp
  obtain ⟨-, h_loc_21736, -⟩ := (σ.mem_product_fiber_iff C).1 hp'
  have hc : p.2 ≠ 0 := fun h => h0 (h ▸ (mem_product.1 h_lt_457).2)
  have : p.1 = p'.1 := by
    rw [← e] at h_loc_21736
    exact mul_right_cancel₀ hc (h1.trans h_loc_21736.symm)
  exact Prod.ext this e

private lemma card_projection_eq_card_fiber (h0 : (0 : K) ∉ C) (y : K × K) : #(σ.derivation_bound_of_polynomial_system C y) = #(σ.exists_multiple_of_eigenvalue_mem C y) :=
  card_image_of_injOn (σ.inj_on_snd_fiber C h0 y)

private lemma sum_fiber_second (h0 : (0 : K) ∉ C) (y : K × K) (g : K → ℝ) :
    ∑ c ∈ σ.derivation_bound_of_polynomial_system C y, g c = ∑ p ∈ σ.exists_multiple_of_eigenvalue_mem C y, g p.2 :=
  sum_image (σ.inj_on_snd_fiber C h0 y)

private lemma fiber_eq_of_mem {y p : K × K} (hp : p ∈ σ.exists_multiple_of_eigenvalue_mem C y) : σ.derivation_bound_of_polynomial_system C p = σ.derivation_bound_of_polynomial_system C y := by
  rw [derivation_bound_of_polynomial_system, derivation_bound_of_polynomial_system, σ.transport_mem_compact_chart C hp]

private lemma mem_projection_imp_relation {y : K × K} {c : K} (hc : c ∈ σ.derivation_bound_of_polynomial_system C y) : c ∈ C ∧ σ.mu.r y.2 c := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
  obtain ⟨h_lt_457, -, -, h⟩ := (σ.mem_product_fiber_iff C).1 hp
  exact ⟨(mem_product.1 h_lt_457).2, h⟩

private lemma sum_fiber_average (h : K × K → ℝ) :
    ∑ y ∈ σ.A' ×ˢ C, (∑ p ∈ σ.exists_multiple_of_eigenvalue_mem C y, h p) / #(σ.exists_multiple_of_eigenvalue_mem C y) = ∑ y ∈ σ.A' ×ˢ C, h y := by
  calc ∑ y ∈ σ.A' ×ˢ C, (∑ p ∈ σ.exists_multiple_of_eigenvalue_mem C y, h p) / #(σ.exists_multiple_of_eigenvalue_mem C y)
      = ∑ y ∈ σ.A' ×ˢ C, ∑ p ∈ σ.A' ×ˢ C, if p ∈ σ.exists_multiple_of_eigenvalue_mem C y then h p / #(σ.exists_multiple_of_eigenvalue_mem C p) else 0 := by
        refine sum_congr rfl fun y _ => ?_
        rw [sum_div, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (σ.fiber_subset_product C y)]
        exact sum_congr rfl fun p hp => by rw [σ.transport_mem_compact_chart C hp]
    _ = ∑ p ∈ σ.A' ×ˢ C, ∑ y ∈ σ.A' ×ˢ C, if y ∈ σ.exists_multiple_of_eigenvalue_mem C p then h p / #(σ.exists_multiple_of_eigenvalue_mem C p) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun p hp => sum_congr rfl fun y hy => ?_
        by_cases hpy : p ∈ σ.exists_multiple_of_eigenvalue_mem C y
        · simp only [hpy, σ.fiber_mem_symm C hy hpy, ↓reduceIte]
        · have hyp : y ∉ σ.exists_multiple_of_eigenvalue_mem C p := fun h => hpy (σ.fiber_mem_symm C hp h)
          simp only [hpy, hyp, ↓reduceIte]
    _ = ∑ p ∈ σ.A' ×ˢ C, h p := by
        refine sum_congr rfl fun p hp => ?_
        rw [← sum_filter, sum_const, filter_mem_eq_inter, inter_eq_right.2 (σ.fiber_subset_product C p), nsmul_eq_mul]
        have : (0 : ℝ) < #(σ.exists_multiple_of_eigenvalue_mem C p) := by exact_mod_cast card_pos.2 ⟨p, σ.mem_own_fiber_1 C hp⟩
        field_simp

private lemma sum_over_fibers_eq_product_sum (h0 : (0 : K) ∉ C) (G : Finset K → K → ℝ) :
    ∑ y ∈ σ.A' ×ˢ C, (∑ c ∈ σ.derivation_bound_of_polynomial_system C y, G (σ.derivation_bound_of_polynomial_system C y) c) / #(σ.derivation_bound_of_polynomial_system C y) =
      ∑ y ∈ σ.A' ×ˢ C, G (σ.derivation_bound_of_polynomial_system C y) y.2 := by
  rw [← σ.sum_fiber_average C (fun p => G (σ.derivation_bound_of_polynomial_system C p) p.2)]
  refine sum_congr rfl fun y _ => ?_
  rw [σ.sum_fiber_second C h0, σ.card_projection_eq_card_fiber C h0]
  congr 1
  exact sum_congr rfl fun p hp => by rw [σ.fiber_eq_of_mem C hp]

private lemma sum_by_antidiagonals (B : Finset K) (F : K → K → ℝ) :
    ∑ ω ∈ σ.A' ×ˢ B ×ˢ C, F ω.1 ω.2.2 = #B * ∑ y ∈ σ.A' ×ˢ C, F y.1 y.2 := by
  rw [sum_product, sum_product, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product]
  simp only [sum_const, nsmul_eq_mul]

private lemma pair_mem_common_fiber {B : Finset K} {ω h_loc_16306 : K × K × K} (hω : ω ∈ σ.A' ×ˢ B ×ˢ C) :
    σ.differential_lie_comparison_sigma ω = σ.differential_lie_comparison_sigma h_loc_16306 ↔ (ω.1, ω.2.2) ∈ σ.exists_multiple_of_eigenvalue_mem C (h_loc_16306.1, h_loc_16306.2.2) := by
  rw [σ.mem_product_fiber_iff C]
  obtain ⟨ha, hbc⟩ := mem_product.1 hω
  have hc := (mem_product.1 hbc).2
  simp only [RationalShadowApproximation.differential_lie_comparison_sigma, Prod.mk.injEq, Quotient.eq]
  constructor
  · rintro ⟨e, l, m⟩
    exact ⟨mem_product.2 ⟨ha, hc⟩, e, σ.lam.iseqv.symm l, σ.mu.iseqv.symm m⟩
  · rintro ⟨-, e, l, m⟩
    exact ⟨e, σ.lam.iseqv.symm l, σ.mu.iseqv.symm m⟩

private lemma integral_outer_eq_average {B : Finset K} (hB : B.Nonempty) (f : K → K → ℝ) :
    (σ.exists_computable_theta_level B C).adic_integral (fun ω => f ω.1 ω.2.2) = (∑ y ∈ σ.A' ×ˢ C, f y.1 y.2) / #(σ.A' ×ˢ C) := by
  have hb : (#B : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  show ∑ ω ∈ σ.A' ×ˢ B ×ˢ C, 1 / (#(σ.A' ×ˢ B ×ˢ C) : ℝ) * f ω.1 ω.2.2 = _
  rw [← mul_sum, σ.sum_by_antidiagonals C B f, card_product, card_product, card_product]
  push_cast
  calc 1 / ((#σ.A' : ℝ) * (#B * #C)) * (#B * ∑ y ∈ σ.A' ×ˢ C, f y.1 y.2)
      = #B * (((#B : ℕ) : ℝ)⁻¹ * ((∑ y ∈ σ.A' ×ˢ C, f y.1 y.2) / (#σ.A' * #C))) := by ring
    _ = _ := by rw [mul_inv_cancel_left₀ hb]

private lemma sum_fiber_density {B : Finset K} (hB : B.Nonempty) (h0 : (0 : K) ∉ C) (E : K → K → K → Prop) :
    ((σ.exists_computable_theta_level B C).nonempty_limit_model_reindex σ.differential_lie_comparison_sigma).analytic_component_size (fun p => E p.1.1 p.1.2.2 p.2.2.2) =
      (∑ y ∈ σ.A' ×ˢ C, (#((σ.derivation_bound_of_polynomial_system C y).filter (E y.1 y.2)) : ℝ) / #(σ.derivation_bound_of_polynomial_system C y)) / #(σ.A' ×ˢ C) := by
  set X := σ.A' ×ˢ B ×ˢ C with hX
  set Y := σ.A' ×ˢ C with hY
  have hb : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hXY : (#X : ℝ) = #B * #Y := by simp only [hX, hY, card_product]; push_cast; ring
  have hpr : ∀ h_loc_16306 ∈ X, (σ.exists_computable_theta_level B C).analytic_component_size (fun ω => σ.differential_lie_comparison_sigma ω = σ.differential_lie_comparison_sigma h_loc_16306) =
      #B * #(σ.exists_multiple_of_eigenvalue_mem C (h_loc_16306.1, h_loc_16306.2.2)) / #X := by
    intro h_loc_16306 _
    rw [AdicLiftingConditions.analytic_component_size, sum_filter]
    refine Eq.trans (b := ∑ ω ∈ X, if (ω.1, ω.2.2) ∈ σ.exists_multiple_of_eigenvalue_mem C (h_loc_16306.1, h_loc_16306.2.2) then 1 / (#X : ℝ) else 0)
      (sum_congr rfl fun ω hω => ?_) ?_
    · by_cases h : (ω.1, ω.2.2) ∈ σ.exists_multiple_of_eigenvalue_mem C (h_loc_16306.1, h_loc_16306.2.2) <;> simp [h, σ.pair_mem_common_fiber C hω, RationalShadowApproximation.exists_computable_theta_level, AdicLiftingConditions.exists_uniform_eventual_bound, hX]
    rw [σ.sum_by_antidiagonals C B (fun a c => if (a, c) ∈ σ.exists_multiple_of_eigenvalue_mem C (h_loc_16306.1, h_loc_16306.2.2) then 1 / (#X : ℝ) else 0)]
    rw [sum_ite_mem, inter_eq_right.2 (σ.fiber_subset_product C _), sum_const, nsmul_eq_mul]
    ring
  rw [AdicLiftingConditions.analytic_component_size, sum_filter]
  have hsupp : ((σ.exists_computable_theta_level B C).nonempty_limit_model_reindex σ.differential_lie_comparison_sigma).supp = (X ×ˢ X).filter (fun p => σ.differential_lie_comparison_sigma p.1 = σ.differential_lie_comparison_sigma p.2) := by
    ext p; simp [AdicLiftingConditions.nonempty_limit_model_reindex, RationalShadowApproximation.exists_computable_theta_level, AdicLiftingConditions.exists_uniform_eventual_bound, hX]
  rw [hsupp, sum_filter, sum_product]
  refine Eq.trans (b := ∑ ω ∈ X, (#((σ.derivation_bound_of_polynomial_system C (ω.1, ω.2.2)).filter (E ω.1 ω.2.2)) : ℝ) /
    #(σ.derivation_bound_of_polynomial_system C (ω.1, ω.2.2)) / #Y / #B) (sum_congr rfl fun ω hω => ?_) ?_
  · set v : ℝ := 1 / (#X : ℝ) * (1 / #X) / (#B * #(σ.exists_multiple_of_eigenvalue_mem C (ω.1, ω.2.2)) / #X) with wed_100
    have hy : (ω.1, ω.2.2) ∈ Y :=
      mem_product.2 ⟨(mem_product.1 hω).1, (mem_product.1 (mem_product.1 hω).2).2⟩
    have hcpos : (0 : ℝ) < #(σ.exists_multiple_of_eigenvalue_mem C (ω.1, ω.2.2)) := by
      exact_mod_cast (card_pos.2 ⟨_, σ.mem_own_fiber_1 C hy⟩)
    refine Eq.trans (b := ∑ ω' ∈ X, if (ω'.1, ω'.2.2) ∈ σ.exists_multiple_of_eigenvalue_mem C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 ω'.2.2 then v else 0)
      (sum_congr rfl fun ω' h_loc_10146 => ?_) ?_
    · have hw : ((σ.exists_computable_theta_level B C).nonempty_limit_model_reindex σ.differential_lie_comparison_sigma).w (ω, ω') = v := by
        show (σ.exists_computable_theta_level B C).w ω * (σ.exists_computable_theta_level B C).w ω' / (σ.exists_computable_theta_level B C).analytic_component_size (fun x => σ.differential_lie_comparison_sigma x = σ.differential_lie_comparison_sigma ω) = v
        rw [hpr ω hω]; rfl
      have e1 : σ.differential_lie_comparison_sigma ω = σ.differential_lie_comparison_sigma ω' ↔ (ω'.1, ω'.2.2) ∈ σ.exists_multiple_of_eigenvalue_mem C (ω.1, ω.2.2) := eq_comm.trans (σ.pair_mem_common_fiber C h_loc_10146)
      by_cases h1 : (ω'.1, ω'.2.2) ∈ σ.exists_multiple_of_eigenvalue_mem C (ω.1, ω.2.2) <;> by_cases h2 : E ω.1 ω.2.2 ω'.2.2 <;>
        simp [h1, h2, hw, e1]
    rw [σ.sum_by_antidiagonals C B (fun a c => if (a, c) ∈ σ.exists_multiple_of_eigenvalue_mem C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 c then v else 0)]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hf : Y.filter (fun y => y ∈ σ.exists_multiple_of_eigenvalue_mem C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 y.2) =
        (σ.exists_multiple_of_eigenvalue_mem C (ω.1, ω.2.2)).filter (fun p => E ω.1 ω.2.2 p.2) := by
      ext p
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨σ.fiber_subset_product C _ h.1, h.1, h.2⟩⟩
    have hvf : #((σ.derivation_bound_of_polynomial_system C (ω.1, ω.2.2)).filter (E ω.1 ω.2.2)) =
        #((σ.exists_multiple_of_eigenvalue_mem C (ω.1, ω.2.2)).filter (fun p => E ω.1 ω.2.2 p.2)) := by
      rw [RationalShadowApproximation.derivation_bound_of_polynomial_system, filter_image]
      exact card_image_of_injOn ((σ.inj_on_snd_fiber C h0 _).mono (by intro p hp; exact (mem_filter.1 hp).1))
    rw [hf, hvf, σ.card_projection_eq_card_fiber C h0, wed_100, hXY]
    field_simp
  rw [σ.sum_by_antidiagonals C B (fun a c => (#((σ.derivation_bound_of_polynomial_system C (a, c)).filter (E a c)) : ℝ) / #(σ.derivation_bound_of_polynomial_system C (a, c)) / #Y / #B)]
  rw [sum_div, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  field_simp

private lemma large_fiber_count_bound {B : Finset K} (hB : B.Nonempty) {κ : ℝ} (hκ : κ ≤ 1 / 2) {R₀ : ℕ}
    (h_loc_9509 : (#(σ.reduction_of_canonical_height_hypotheses B C R₀) : ℝ) < κ / 2 * #σ.A') :
    (#(σ.A' ×ˢ C) : ℝ) ≤ 4 * #((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.exists_multiple_of_eigenvalue_mem C y)) := by
  have h_lt_849 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have key : ∀ a ∈ σ.A', (#(C.filter fun c => #(σ.exists_multiple_of_eigenvalue_mem C (a, c)) < R₀) : ℝ) ≤
      #C / 2 + (if a ∈ σ.reduction_of_canonical_height_hypotheses B C R₀ then (#C : ℝ) / 2 else 0) := by
    intro a ha
    by_cases hb : a ∈ σ.reduction_of_canonical_height_hypotheses B C R₀
    · simp only [hb, ↓reduceIte]
      have : (#(C.filter fun c => #(σ.exists_multiple_of_eigenvalue_mem C (a, c)) < R₀) : ℝ) ≤ #C := by
        exact_mod_cast card_filter_le _ _
      linarith
    · simp only [hb, ↓reduceIte]
      have hnb : ¬ (#B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.reindex_sum_matrix C a p.2 < R₀)) :=
        fun h => hb (mem_filter.2 ⟨ha, h⟩)
      have e2 : #((B ×ˢ C).filter fun p => σ.reindex_sum_matrix C a p.2 < R₀) =
          #B * #(C.filter fun c => σ.reindex_sum_matrix C a c < R₀) := by
        rw [card_filter, sum_product, card_filter]; simp
      rw [e2] at hnb
      have h2 : (2 * (#B * #(C.filter fun c => σ.reindex_sum_matrix C a c < R₀)) : ℝ) < #B * #C := by
        exact_mod_cast not_le.1 hnb
      have e : #(C.filter fun c => #(σ.exists_multiple_of_eigenvalue_mem C (a, c)) < R₀) = #(C.filter fun c => σ.reindex_sum_matrix C a c < R₀) := rfl
      rw [e]
      nlinarith
  have hle_103 : #((σ.A' ×ˢ C).filter fun y => #(σ.exists_multiple_of_eigenvalue_mem C y) < R₀) =
      ∑ a ∈ σ.A', #(C.filter fun c => #(σ.exists_multiple_of_eigenvalue_mem C (a, c)) < R₀) := by
    simp only [card_filter]
    rw [sum_product]
  have hsum : (#((σ.A' ×ˢ C).filter fun y => #(σ.exists_multiple_of_eigenvalue_mem C y) < R₀) : ℝ) ≤
      #σ.A' * #C / 2 + #(σ.reduction_of_canonical_height_hypotheses B C R₀) * #C / 2 := by
    rw [hle_103, Nat.cast_sum]
    refine (sum_le_sum key).trans (le_of_eq ?_)
    have hsub : σ.reduction_of_canonical_height_hypotheses B C R₀ ⊆ σ.A' := filter_subset _ _
    rw [sum_add_distrib, sum_ite_mem, inter_eq_right.2 hsub]
    simp only [sum_const, nsmul_eq_mul]
    ring
  have h_le_3987 := card_filter_add_card_filter_not (s := σ.A' ×ˢ C) (fun y => R₀ ≤ #(σ.exists_multiple_of_eigenvalue_mem C y))
  simp_rw [not_le] at h_le_3987
  have h_le_4256 : (#((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.exists_multiple_of_eigenvalue_mem C y)) : ℝ) +
      #((σ.A' ×ˢ C).filter fun y => #(σ.exists_multiple_of_eigenvalue_mem C y) < R₀) = #σ.A' * #C := by
    rw [← Nat.cast_mul, ← card_product]; exact_mod_cast h_le_3987
  rw [card_product, Nat.cast_mul]
  have hC : (0 : ℝ) ≤ #C := Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ #σ.A' := Nat.cast_nonneg _
  nlinarith

end RationalShadowApproximation

private noncomputable def exists_independent_subfamily_span_eq (Γ : Finset K) : K := if h : Γ.Nonempty then h.choose else 0

omit [NumberField K] in
private lemma span_witness_mem_valuation_gap {Γ : Finset K} (h : Γ.Nonempty) : exists_independent_subfamily_span_eq Γ ∈ Γ := by
  simp only [exists_independent_subfamily_span_eq, h, ↓reduceDIte]
  exact h.choose_spec

omit [Field K] [NumberField K] in
private lemma card_filter_product (Γ : Finset K) (r : K → K → Prop) :
    (#((Γ ×ˢ Γ).filter fun p => r p.1 p.2) : ℝ) = ∑ c ∈ Γ, (#(Γ.filter (r c)) : ℝ) := by
  rw [card_filter, sum_product]
  push_cast
  simp only [card_filter]
  push_cast
  rfl

omit [NumberField K] in
private lemma related_place_lt_twice {c c' : K} (hc : c ≠ 0) (hc' : c' ≠ 0) (h : (embedding_norm_bound_of_galois_bounds K).r c c')
    (w : InfinitePlace K) : w c < 2 * w c' := by
  have e : ⌊Real.logb 2 (w c)⌋ = ⌊Real.logb 2 (w c')⌋ := congrFun h w
  have p : 0 < w c := w.pos_iff.2 hc
  have p' : 0 < w c' := w.pos_iff.2 hc'
  have h1 : Real.logb 2 (w c) < (⌊Real.logb 2 (w c')⌋ : ℝ) + 1 := e ▸ Int.lt_floor_add_one _
  have h2 : (⌊Real.logb 2 (w c')⌋ : ℝ) ≤ Real.logb 2 (w c') := Int.floor_le _
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) p] at h1
  rw [Real.le_logb_iff_rpow_le (by norm_num) p'] at h2
  rw [Real.rpow_add (by norm_num), Real.rpow_one] at h1
  linarith

theorem height_one_prime_relation : uniform_ideal_estimate_of_prime_approximation := by
  intro ε κ κ₁ K₁ κ₃ R₀ K _ _ P A B C σ hκ h_loc_17468 hR₀ hB hC h_lt_478 h_loc_13934 hP h_loc_24055 hst aev_102
  obtain ⟨com_102, -, h_loc_9509, -⟩ := hst
  choose! Δ m aev_102 using aev_102
  have h_ne_zero_726 : (σ.A' ×ˢ C).Nonempty := com_102.2.1.product hC
  have h_lt_1171 : (0 : ℝ) < #(σ.A' ×ˢ C) := by exact_mod_cast h_ne_zero_726.card_pos
  have key : ∀ F : Finset K → ℝ, ∑ Γ ∈ (σ.A' ×ˢ C).image (σ.derivation_bound_of_polynomial_system C),
      (#((σ.A' ×ˢ C).filter fun y => σ.derivation_bound_of_polynomial_system C y = Γ) : ℝ) / #(σ.A' ×ˢ C) * F Γ =
      (∑ y ∈ σ.A' ×ˢ C, F (σ.derivation_bound_of_polynomial_system C y)) / #(σ.A' ×ˢ C) := by
    intro F
    rw [sum_comp F (σ.derivation_bound_of_polynomial_system C), sum_div]
    refine sum_congr rfl fun Γ _ => ?_
    rw [nsmul_eq_mul]
    ring
  have eva_108 : ∀ y ∈ σ.A' ×ˢ C, (σ.derivation_bound_of_polynomial_system C y).Nonempty := fun y hy =>
    ⟨y.2, mem_image_of_mem _ (σ.mem_own_fiber_1 C hy)⟩
  refine ⟨(σ.A' ×ˢ C).image (σ.derivation_bound_of_polynomial_system C), fun Γ => #((σ.A' ×ˢ C).filter fun y => σ.derivation_bound_of_polynomial_system C y = Γ) / #(σ.A' ×ˢ C),
    σ.exceptional_prime_set P C, Δ, fun q Γ => m q (exists_independent_subfamily_span_eq Γ), ?_, fun Γ => by positivity, ?_, ?_, ?_, ?_⟩
  · intro Γ hΓ
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hΓ
    exact ⟨eva_108 y hy, fun h => h_loc_13934 (σ.mem_projection_imp_relation C h).1⟩
  · have e := key fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at e
    rw [e]
    field_simp
  · intro Γ hΓ c hc c' hc'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hΓ
    obtain ⟨h_loc_19548, h1⟩ := σ.mem_projection_imp_relation C hc
    obtain ⟨h_le_3253, h2⟩ := σ.mem_projection_imp_relation C hc'
    have hr : σ.mu.r c c' := σ.mu.iseqv.trans (σ.mu.iseqv.symm h1) h2
    refine ⟨fun q hq => ?_, related_place_lt_twice (ne_of_mem_of_not_mem h_loc_19548 h_loc_13934) (ne_of_mem_of_not_mem h_le_3253 h_loc_13934)
      (h_loc_24055 hr)⟩
    by_cases h_loc_17231 : q ∈ P
    · simp only [RationalShadowApproximation.exceptional_prime_set, mem_filter, not_and, not_or, not_not] at hq
      exact (hq h_loc_17231).2 c h_loc_19548 c' h_le_3253 hr
    · rw [hP q h_loc_17231 c (mem_union_right _ h_loc_19548), hP q h_loc_17231 c' (mem_union_right _ h_le_3253)]
  · rw [sum_filter]
    have e := key fun Γ => if R₀ ≤ #Γ then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at e
    rw [e, sum_boole, le_div_iff₀ h_lt_1171]
    have h4 := σ.large_fiber_count_bound C hB h_loc_17468 h_loc_9509
    have : ((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.derivation_bound_of_polynomial_system C y)) =
        (σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.exists_multiple_of_eigenvalue_mem C y) :=
      filter_congr fun y _ => by rw [σ.card_projection_eq_card_fiber C h_loc_13934]
    rw [this]
    linarith
  · intro q hq
    obtain ⟨⟨hΔ, hm, parabolic_lie_automorphism_exp_of_nilpotent_ad, -⟩, h_loc_4019⟩ := aev_102 q hq
    refine ⟨hΔ, ?_, ?_⟩
    · have e := key fun Γ => (∑ c ∈ Γ, |(valuation_pow_degree_le_of_total_degree_le q c : ℝ) - m q (exists_independent_subfamily_span_eq Γ)|) / #Γ
      simp only [mul_div_assoc]
      rw [e, σ.sum_over_fibers_eq_product_sum C h_loc_13934 fun Γ c => |(valuation_pow_degree_le_of_total_degree_le q c : ℝ) - m q (exists_independent_subfamily_span_eq Γ)|]
      rw [σ.integral_outer_eq_average C hB fun _ c => |(valuation_pow_degree_le_of_total_degree_le q c : ℝ) - m q c|] at parabolic_lie_automorphism_exp_of_nilpotent_ad
      refine le_trans (le_of_eq ?_) parabolic_lie_automorphism_exp_of_nilpotent_ad
      congr 1
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨h_lt_457, h1⟩ := σ.mem_projection_imp_relation C (span_witness_mem_valuation_gap (eva_108 y hy))
      rw [← hm _ (mem_product.1 hy).2 _ h_lt_457 h1]
    · rw [sum_filter]
      have e := key fun Γ => if R₀ ≤ #Γ then
        (#((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuation_pow_degree_le_of_total_degree_le q (p.2 / p.1 - 1)) : ℝ) / (#Γ : ℝ) ^ 2 else 0
      simp only [mul_ite, mul_zero, ← mul_div_assoc] at e
      rw [e]
      refine h_loc_4019.trans (le_of_eq ?_)
      rw [RationalShadowApproximation.prime_weight_error, σ.sum_fiber_density C hB h_loc_13934 fun a c c' =>
        R₀ ≤ σ.reindex_sum_matrix C a c ∧ (c = c' ∨ (Δ q : ℤ) ≤ 3 * valuation_pow_degree_le_of_total_degree_le q (c' / c - 1))]
      congr 1
      let G : Finset K → K → ℝ := fun Γ c =>
        if R₀ ≤ #Γ then (#(Γ.filter fun c' => c = c' ∨ (Δ q : ℤ) ≤ 3 * valuation_pow_degree_le_of_total_degree_le q (c' / c - 1)) : ℝ) / #Γ else 0
      refine Eq.trans (b := ∑ y ∈ σ.A' ×ˢ C, G (σ.derivation_bound_of_polynomial_system C y) y.2) (sum_congr rfl fun y _ => ?_)
        (Eq.trans (σ.sum_over_fibers_eq_product_sum C h_loc_13934 G).symm (sum_congr rfl fun y _ => ?_))
      · have hrx : σ.reindex_sum_matrix C y.1 y.2 = #(σ.derivation_bound_of_polynomial_system C y) := (σ.card_projection_eq_card_fiber C h_loc_13934 y).symm
        simp only [G, hrx]
        split_ifs with h
        · simp only [h, true_and]
        · simp [h]
      · simp only [G]
        split_ifs with h
        · have hc := card_filter_product (σ.derivation_bound_of_polynomial_system C y) fun c c' => c = c' ∨ (Δ q : ℤ) ≤ 3 * valuation_pow_degree_le_of_total_degree_le q (c' / c - 1)
          beta_reduce at hc
          rw [← sum_div, div_div, ← sq]
          congr 1
          convert hc.symm
        · simp

end Corollaries_1.SumProduct_1
