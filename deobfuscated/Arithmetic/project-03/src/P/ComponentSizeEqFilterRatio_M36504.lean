module
public import P.ExistsQuarticDuplicationMatrix_M46938

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.FiniteEnumeration_4
open Finset Real
open scoped Classical

theorem sum_neg_mul_log_le {ι : Type} (s : Finset ι) (q : ι → ℝ) (k : ℕ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hk : #s ≤ k) :
    ∑ i ∈ s, negMulLog (q i) ≤ negMulLog (∑ i ∈ s, q i) + (∑ i ∈ s, q i) * Real.log k := by
  set Q := ∑ i ∈ s, q i with hQ
  have h_ne_zero_368 : 0 ≤ Q := Finset.sum_nonneg hq
  rcases h_ne_zero_368.eq_or_lt with h0 | hpos
  · have hz : ∀ i ∈ s, q i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hq).1 h0.symm
    rw [Finset.sum_congr rfl fun i hi => by rw [hz i hi], ← h0]
    simp
  have eva_108 : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [hQ, h] at hpos
  have hcard : (0 : ℝ) < #s := by exact_mod_cast eva_108.card_pos
  have blo_104 : ∑ i ∈ s, (1 / (#s : ℝ)) • negMulLog (q i / Q) ≤
      negMulLog (∑ i ∈ s, (1 / (#s : ℝ)) • (q i / Q)) :=
    Real.concaveOn_negMulLog.le_map_sum (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
      (fun i hi => Set.mem_Ici.2 (div_nonneg (hq i hi) hpos.le))
  have h_loc_17797 : ∑ i ∈ s, (1 / (#s : ℝ)) • (q i / Q) = 1 / #s := by
    simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div, ← hQ, div_self hpos.ne', mul_one]
  rw [h_loc_17797] at blo_104
  simp only [smul_eq_mul, ← Finset.mul_sum] at blo_104
  have exh_100 : ∑ i ∈ s, negMulLog (q i / Q) ≤ Real.log #s := by
    have h1 : negMulLog (1 / (#s : ℝ)) = 1 / #s * Real.log #s := by
      simp [negMulLog, Real.log_inv]
    rw [h1] at blo_104
    exact le_of_mul_le_mul_left blo_104 (by positivity)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ i ∈ s, negMulLog (q i) = q i / Q * negMulLog Q + Q * negMulLog (q i / Q) := by
    intro i _
    rw [← negMulLog_mul]
    congr 1
    field_simp
  rw [Finset.sum_congr rfl parabolic_lie_automorphism_exp_of_nilpotent_ad, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div,
    ← hQ, div_self hpos.ne', one_mul]
  have hk' : Real.log #s ≤ Real.log k :=
    Real.log_le_log hcard (by exact_mod_cast hk)
  nlinarith

theorem neg_mul_log_add_le {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) :
    negMulLog (g + h) ≤ negMulLog g + negMulLog h := by
  simp only [negMulLog]
  have h1 : g * Real.log g ≤ g * Real.log (g + h) := by
    rcases hg.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (by linarith)) hg
  have h2 : h * Real.log h ≤ h * Real.log (g + h) := by
    rcases hh.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (by linarith)) hh
  nlinarith

namespace AdicLiftingConditions
variable {Ω α β : Type}

theorem component_size_split (μ : Corollaries_1.SumProduct_1.AdicLiftingConditions Ω) (P E : Ω → Prop) :
    μ.analytic_component_size P = μ.analytic_component_size (fun ω => P ω ∧ E ω) + μ.analytic_component_size (fun ω => P ω ∧ ¬ E ω) := by
  simp only [Corollaries_1.SumProduct_1.AdicLiftingConditions.analytic_component_size]
  rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter P) E, Finset.filter_filter, Finset.filter_filter]

theorem sum_fiber_sizes (μ : Corollaries_1.SumProduct_1.AdicLiftingConditions Ω) (E : Ω → Prop) (Y : Ω → β) :
    ∑ y ∈ μ.supp.image Y, μ.analytic_component_size (fun ω => E ω ∧ Y ω = y) = μ.analytic_component_size E := by
  simp only [Corollaries_1.SumProduct_1.AdicLiftingConditions.analytic_component_size]
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.1 hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter]

theorem mass_univ_eq_one (μ : Corollaries_1.SumProduct_1.AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) : μ.analytic_component_size (fun _ => True) = 1 := by
  simp only [Corollaries_1.SumProduct_1.AdicLiftingConditions.analytic_component_size]
  rw [Finset.filter_true_of_mem fun _ _ => trivial]
  exact hμ.2

theorem entropy_reindex {γ : Type} (μ : Corollaries_1.SumProduct_1.AdicLiftingConditions Ω) (X : Ω → α) (e : α → γ)
    (he : Function.Injective e) : μ.exists_uniform_residue_bound (fun ω => e (X ω)) = μ.exists_uniform_residue_bound X := by
  simp only [Corollaries_1.SumProduct_1.AdicLiftingConditions.exists_uniform_residue_bound]
  have h_loc_2541 : μ.supp.image (fun ω => e (X ω)) = (μ.supp.image X).image e := by
    rw [Finset.image_image]; rfl
  rw [h_loc_2541, Finset.sum_image fun x _ y _ h => he h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [he.eq_iff]

theorem joint_mass_bound_of_fiber_card_le (μ : Corollaries_1.SumProduct_1.AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (X : Ω → α) (Y : Ω → β)
    (E : Ω → Prop) (y : β) (k : ℕ) (hk : #((μ.supp.filter fun ω => E ω ∧ Y ω = y).image X) ≤ k) :
    ∑ v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y),
        negMulLog (μ.analytic_component_size fun ω => (X ω, Y ω) = v ∧ E ω) ≤
      negMulLog (μ.analytic_component_size fun ω => E ω ∧ Y ω = y) + μ.analytic_component_size (fun ω => E ω ∧ Y ω = y) * Real.log k := by
  set F := (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y) with hF
  set V := (μ.supp.filter fun ω => E ω ∧ Y ω = y).image X with hV
  set s := F.filter fun v => v.1 ∈ V with hs
  have house_zero_2 : ∀ v ∈ F, v ∉ s → (μ.analytic_component_size fun ω => (X ω, Y ω) = v ∧ E ω) = 0 := by
    intro v h_loc_12629 hvs
    simp only [Corollaries_1.SumProduct_1.AdicLiftingConditions.analytic_component_size]
    refine Finset.sum_eq_zero fun ω hω => ?_
    exfalso
    obtain ⟨hω, wed_100, hE⟩ := by simpa using hω
    apply hvs
    rw [hs, Finset.mem_filter]
    refine ⟨h_loc_12629, ?_⟩
    have hy : v.2 = y := (Finset.mem_filter.1 h_loc_12629).2
    rw [hV, Finset.mem_image]
    refine ⟨ω, Finset.mem_filter.2 ⟨hω, hE, ?_⟩, ?_⟩
    · rw [← hy, ← wed_100]
    · rw [← wed_100]
  have hsub : s ⊆ F := Finset.filter_subset _ _
  have h1 : ∑ v ∈ F, negMulLog (μ.analytic_component_size fun ω => (X ω, Y ω) = v ∧ E ω) =
      ∑ v ∈ s, negMulLog (μ.analytic_component_size fun ω => (X ω, Y ω) = v ∧ E ω) :=
    (Finset.sum_subset hsub fun v h_loc_12629 hvs => by rw [house_zero_2 v h_loc_12629 hvs, negMulLog_zero]).symm
  have h2 : ∑ v ∈ F, (μ.analytic_component_size fun ω => (X ω, Y ω) = v ∧ E ω) =
      ∑ v ∈ s, (μ.analytic_component_size fun ω => (X ω, Y ω) = v ∧ E ω) :=
    (Finset.sum_subset hsub fun v h_loc_12629 hvs => house_zero_2 v h_loc_12629 hvs).symm
  have h3 : ∑ v ∈ F, (μ.analytic_component_size fun ω => (X ω, Y ω) = v ∧ E ω) = μ.analytic_component_size fun ω => E ω ∧ Y ω = y := by
    simp only [Corollaries_1.SumProduct_1.AdicLiftingConditions.analytic_component_size]
    rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter fun ω => E ω ∧ Y ω = y) (t := F)
      (g := fun ω => (X ω, Y ω)) ?_]
    · refine Finset.sum_congr rfl fun v wed_100 => ?_
      rw [Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω
      have hy : v.2 = y := (Finset.mem_filter.1 wed_100).2
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, hv', hE⟩
        exact ⟨h, ⟨hE, by rw [← hy, ← hv']⟩, hv'⟩
      · rintro ⟨h, ⟨hE, _⟩, hv'⟩
        exact ⟨h, hv', hE⟩
    · intro ω hω
      obtain ⟨hω, _, hy⟩ := Finset.mem_filter.1 hω
      exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hω, hy⟩
  have hcard : #s ≤ k := by
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst (fun v wed_100 => ?_) ?_) hk
    · exact (Finset.mem_filter.1 wed_100).2
    · intro v wed_100 v' hv' h
      have hy : v.2 = y := (Finset.mem_filter.1 (hsub wed_100)).2
      have hy' : v'.2 = y := (Finset.mem_filter.1 (hsub hv')).2
      exact Prod.ext h (hy.trans hy'.symm)
  have hnn : ∀ v ∈ s, 0 ≤ μ.analytic_component_size fun ω => (X ω, Y ω) = v ∧ E ω :=
    fun v _ => Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [h1, ← h3, h2]
  exact sum_neg_mul_log_le s _ k hnn hcard

end AdicLiftingConditions

variable {Ω α β : Type}

theorem joint_information_le_of_support_bound (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (X : Ω → α) (Y : Ω → β) (G : Ω → Prop)
    (M n : ℕ) (hM : 1 ≤ M) (hlo_168 : ∀ y, #((μ.supp.filter fun ω => G ω ∧ Y ω = y).image X) ≤ M)
    (szp_100 : #(μ.supp.image X) ≤ n) :
    μ.joint_information X Y ≤ Real.log 2 + Real.log M + μ.analytic_component_size (fun ω => ¬ G ω) * Real.log n := by
  have h_loc_9509 : ∀ y, #((μ.supp.filter fun ω => ¬ G ω ∧ Y ω = y).image X) ≤ n := fun y =>
    le_trans (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))) szp_100
  have hnn : ∀ P : Ω → Prop, 0 ≤ μ.analytic_component_size P := fun P => Finset.sum_nonneg fun ω _ => hμ.1 ω
  set g : β → ℝ := fun y => μ.analytic_component_size fun ω => G ω ∧ Y ω = y with hg
  set h : β → ℝ := fun y => μ.analytic_component_size fun ω => ¬ G ω ∧ Y ω = y with hh
  have hlo_133 : ∀ y ∈ μ.supp.image Y,
      ∑ v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y),
          negMulLog (μ.analytic_component_size fun ω => (X ω, Y ω) = v) - negMulLog (μ.analytic_component_size fun ω => Y ω = y) ≤
        (g y + h y) * Real.log 2 + g y * Real.log M + h y * Real.log n := by
    intro y _
    have hsplit : ∀ v, negMulLog (μ.analytic_component_size fun ω => (X ω, Y ω) = v) ≤
        negMulLog (μ.analytic_component_size fun ω => (X ω, Y ω) = v ∧ G ω) +
          negMulLog (μ.analytic_component_size fun ω => (X ω, Y ω) = v ∧ ¬ G ω) := by
      intro v
      rw [AdicLiftingConditions.component_size_split μ _ G]
      exact neg_mul_log_add_le (hnn _) (hnn _)
    have hY : μ.analytic_component_size (fun ω => Y ω = y) = g y + h y := by
      rw [AdicLiftingConditions.component_size_split μ _ G]
      simp only [hg, hh, Corollaries_1.SumProduct_1.AdicLiftingConditions.analytic_component_size]
      congr 1 <;> exact Finset.sum_congr (Finset.filter_congr fun ω _ => and_comm) fun _ _ => rfl
    have h2 := sum_neg_mul_log_le (Finset.univ : Finset Bool) (fun b => if b then g y else h y) 2
      (fun b _ => by cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> exact hnn _)
      (by simp)
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Nat.cast_ofNat] at h2
    have hG := AdicLiftingConditions.joint_mass_bound_of_fiber_card_le μ hμ X Y G y M (hlo_168 y)
    have hB := AdicLiftingConditions.joint_mass_bound_of_fiber_card_le μ hμ X Y (fun ω => ¬ G ω) y n (by convert h_loc_9509 y)
    have hS := Finset.sum_le_sum fun v (_ : v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y)) =>
      hsplit v
    rw [Finset.sum_add_distrib] at hS
    rw [hY]
    simp only [hg, hh] at hG hB h2 ⊢
    linarith
  have hfw := Finset.sum_fiberwise_of_maps_to (s := μ.supp.image fun ω => (X ω, Y ω)) (t := μ.supp.image Y)
    (g := Prod.snd) (f := fun v => negMulLog (μ.analytic_component_size fun ω => (X ω, Y ω) = v)) (by
      intro v wed_100
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 wed_100
      exact Finset.mem_image_of_mem Y hω)
  have key := Finset.sum_le_sum hlo_133
  rw [Finset.sum_sub_distrib] at key
  simp only [Corollaries_1.SumProduct_1.AdicLiftingConditions.joint_information, Corollaries_1.SumProduct_1.AdicLiftingConditions.exists_uniform_residue_bound]
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · congr 1
    convert hfw.symm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_add_distrib]
  have hsG : ∑ y ∈ μ.supp.image Y, g y = μ.analytic_component_size G := AdicLiftingConditions.sum_fiber_sizes μ G Y
  have hsB : ∑ y ∈ μ.supp.image Y, h y = μ.analytic_component_size fun ω => ¬ G ω := AdicLiftingConditions.sum_fiber_sizes μ _ Y
  have h_le_3987 := AdicLiftingConditions.component_size_split μ (fun _ => True) G
  simp only [true_and] at h_le_3987
  rw [AdicLiftingConditions.mass_univ_eq_one μ hμ] at h_le_3987
  have h_le_2254 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have h_loc_5194 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [hsG, hsB]
  have := hnn (fun ω => ¬ G ω)
  have hlo_167 : μ.analytic_component_size G ≤ 1 := by linarith
  nlinarith

theorem mul_neg_mul_log_div {p n : ℝ} (hn : 0 < n) : n * negMulLog (p / n) = negMulLog p + p * Real.log n := by
  rw [div_eq_mul_inv, negMulLog_mul]
  have h : negMulLog n⁻¹ = n⁻¹ * Real.log n := by simp only [negMulLog, Real.log_inv]; ring
  rw [h]
  have hn' : n * n⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
  linear_combination (negMulLog p + p * Real.log n) * hn'

section Uniform
variable {γ δ ζ : Type}

attribute [local instance 2000] Classical.propDecidable

theorem component_size_eq_filter_ratio (s : Finset Ω) (E : Ω → Prop) :
    (AdicLiftingConditions.exists_uniform_eventual_bound s).analytic_component_size E = #(s.filter E) / #s := by
  simp only [Corollaries_1.SumProduct_1.AdicLiftingConditions.analytic_component_size, Corollaries_1.SumProduct_1.AdicLiftingConditions.exists_uniform_eventual_bound, Finset.sum_const, nsmul_eq_mul]
  ring

theorem adic_bound_condition_of_nonempty (s : Finset Ω) (hs : s.Nonempty) : (AdicLiftingConditions.exists_uniform_eventual_bound s).adic_lifting_property := by
  refine ⟨fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _), ?_⟩
  simp only [Corollaries_1.SumProduct_1.AdicLiftingConditions.exists_uniform_eventual_bound, Finset.sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  exact mul_one_div_cancel this.ne'

theorem card_filter_outer_prod (A : Finset α) (B : Finset β) (C : Finset γ) (P : α × γ → Prop) :
    #((A ×ˢ B ×ˢ C).filter fun ω => P (ω.1, ω.2.2)) = #((A ×ˢ C).filter P) * #B := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun ω => ((ω.1, ω.2.2), ω.2.1)) (fun x => (x.1.1, x.2, x.1.2)) ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod,
      Finset.mem_coe] at hω ⊢
    tauto
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod,
      Finset.mem_coe] at hx ⊢
    tauto
  · intro ω _
    rfl
  · intro x _
    rfl

theorem card_filter_outer_prod_fixed (A : Finset α) (B : Finset β) (C : Finset γ) (P : α × γ → Prop) {b : β}
    (hb : b ∈ B) :
    #((A ×ˢ B ×ˢ C).filter fun ω => P (ω.1, ω.2.2) ∧ ω.2.1 = b) = #((A ×ˢ C).filter P) := by
  refine Finset.card_nbij' (fun ω => (ω.1, ω.2.2)) (fun x => (x.1, b, x.2)) ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hω ⊢
    tauto
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx ⊢
    tauto
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hω
    ext <;> simp [hω.2.2]
  · intro x _
    rfl

theorem product_distribution_pair_map (A : Finset α) (B : Finset β) (C : Finset γ) (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (F : α × γ → δ) :
    (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).exists_uniform_residue_bound (fun ω => (F (ω.1, ω.2.2), ω.2.1)) =
      (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).exists_uniform_residue_bound (fun ω => F (ω.1, ω.2.2)) + Real.log #B := by
  set S := A ×ˢ B ×ˢ C with hS
  have h_loc_22759 : S.Nonempty := hA.product (hB.product hC)
  have h_lt_849 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have h_loc_2541 : S.image (fun ω => (F (ω.1, ω.2.2), ω.2.1)) = S.image (fun ω => F (ω.1, ω.2.2)) ×ˢ B := by
    ext ⟨v, b⟩
    simp only [Finset.mem_image, Finset.mem_product, hS, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨a, b', c, ⟨ha, hb', hc⟩, wed_100, rfl⟩
      exact ⟨⟨a, b', c, ⟨ha, hb', hc⟩, wed_100⟩, hb'⟩
    · rintro ⟨⟨a, b', c, ⟨ha, _, hc⟩, wed_100⟩, hb⟩
      exact ⟨a, b, c, ⟨ha, hb, hc⟩, wed_100, rfl⟩
  have h_loc_7596 : ∀ v, ∀ b ∈ B, (AdicLiftingConditions.exists_uniform_eventual_bound S).analytic_component_size (fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) =
      (AdicLiftingConditions.exists_uniform_eventual_bound S).analytic_component_size (fun ω => F (ω.1, ω.2.2) = v) / #B := by
    intro v b hb
    rw [component_size_eq_filter_ratio, component_size_eq_filter_ratio]
    have e1 := card_filter_outer_prod_fixed A B C (fun p => F p = v) hb
    have e2 := card_filter_outer_prod A B C (fun p => F p = v)
    rw [← hS] at e1 e2
    have c1 : #(S.filter fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) = #((A ×ˢ C).filter fun p => F p = v) := by
      rw [← e1]
      apply congrArg
      ext ω
      simp only [Finset.mem_filter, Prod.mk.injEq]
    have c2 : #(S.filter fun ω => F (ω.1, ω.2.2) = v) = #((A ×ˢ C).filter fun p => F p = v) * #B := by
      rw [← e2]
    rw [c1, c2]
    push_cast
    rw [mul_div_right_comm, mul_div_assoc, div_self h_lt_849.ne', mul_one]
  simp only [Corollaries_1.SumProduct_1.AdicLiftingConditions.exists_uniform_residue_bound]
  have hsupp : (AdicLiftingConditions.exists_uniform_eventual_bound S).supp = S := rfl
  rw [hsupp, h_loc_2541, Finset.sum_product]
  have h_loc_5629 : ∀ v, ∑ b ∈ B, negMulLog ((AdicLiftingConditions.exists_uniform_eventual_bound S).analytic_component_size fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) =
      negMulLog ((AdicLiftingConditions.exists_uniform_eventual_bound S).analytic_component_size fun ω => F (ω.1, ω.2.2) = v) +
        (AdicLiftingConditions.exists_uniform_eventual_bound S).analytic_component_size (fun ω => F (ω.1, ω.2.2) = v) * Real.log #B := by
    intro v
    rw [Finset.sum_congr rfl fun b hb => by rw [h_loc_7596 v b hb], Finset.sum_const, nsmul_eq_mul,
      mul_neg_mul_log_div h_lt_849]
  rw [Finset.sum_congr rfl fun v _ => h_loc_5629 v, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum := AdicLiftingConditions.sum_fiber_sizes (AdicLiftingConditions.exists_uniform_eventual_bound S) (fun _ => True) (fun ω => F (ω.1, ω.2.2))
  simp only [true_and] at hsum
  rw [hsupp] at hsum
  rw [hsum, AdicLiftingConditions.mass_univ_eq_one _ (adic_bound_condition_of_nonempty S h_loc_22759), one_mul]

end Uniform

theorem joint_information_product_triples {α β γ δ ζ : Type} (A : Finset α) (B : Finset β) (C : Finset γ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (X : α × γ → δ) (Y : α × γ → ζ) :
    (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).joint_information (fun ω => X (ω.1, ω.2.2)) (fun ω => (Y (ω.1, ω.2.2), ω.2.1)) =
      (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).joint_information (fun ω => X (ω.1, ω.2.2)) (fun ω => Y (ω.1, ω.2.2)) := by
  simp only [Corollaries_1.SumProduct_1.AdicLiftingConditions.joint_information]
  have hrel := AdicLiftingConditions.entropy_reindex (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C))
    (fun ω => ((X (ω.1, ω.2.2), Y (ω.1, ω.2.2)), ω.2.1)) (Equiv.prodAssoc δ ζ β) (Equiv.injective _)
  have h1 : (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).exists_uniform_residue_bound (fun ω => (X (ω.1, ω.2.2), (Y (ω.1, ω.2.2), ω.2.1))) =
      (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).exists_uniform_residue_bound (fun ω => ((X (ω.1, ω.2.2), Y (ω.1, ω.2.2)), ω.2.1)) := hrel
  rw [h1, product_distribution_pair_map A B C hA hB hC (fun p => (X p, Y p)),
    product_distribution_pair_map A B C hA hB hC Y]
  ring

end Corollaries_1.SumProduct_1.FiniteEnumeration_4
