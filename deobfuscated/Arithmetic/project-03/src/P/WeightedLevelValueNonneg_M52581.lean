module
public import P.EventComplFiberMass_M50486
public import P.AnalyticComponentSizeNonneg_M77182
public import P.LogInvSubLeTwice_M37893

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.FiniteEnumeration_7
open Finset Real LogarithmicSums FiniteEnumeration_11 LogarithmicSum_1 FiniteRealProduct
open scoped Classical

variable {Ω α β γ : Type}

def weighted_level_value (μ : AdicLiftingConditions Ω) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) : ℝ :=
  ∑ l ∈ μ.supp.image lam, μ.analytic_component_size (fun ω => lam ω = l) *
    log_weight (μ.analytic_component_size (fun ω => lam ω = l ∧ t < (Z ω : ℝ)) / μ.analytic_component_size (fun ω => lam ω = l))

private theorem analytic_component_size_nonneg (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (E : Ω → Prop) : 0 ≤ μ.analytic_component_size E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem component_size_mono_3 (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.analytic_component_size E ≤ μ.analytic_component_size F := by
  unfold AdicLiftingConditions.analytic_component_size
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private theorem component_size_congr (μ : AdicLiftingConditions Ω) {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) : μ.analytic_component_size E = μ.analytic_component_size F := by
  have : E = F := funext fun ω => propext (h ω)
  subst this; rfl

private theorem component_size_ratio_le_one (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    0 ≤ μ.analytic_component_size E / μ.analytic_component_size F ∧ μ.analytic_component_size E / μ.analytic_component_size F ≤ 1 :=
  ⟨div_nonneg (analytic_component_size_nonneg μ hμ E) (analytic_component_size_nonneg μ hμ F), div_le_one_of_le₀ (component_size_mono_3 μ hμ h) (analytic_component_size_nonneg μ hμ F)⟩

theorem weighted_level_value_nonneg (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    0 ≤ weighted_level_value μ Z lam t := by
  refine Finset.sum_nonneg fun l _ => mul_nonneg (analytic_component_size_nonneg μ hμ _) ?_
  obtain ⟨h0, h1⟩ := component_size_ratio_le_one μ hμ (E := fun ω => lam ω = l ∧ t < (Z ω : ℝ)) (F := fun ω => lam ω = l)
    (fun ω h => h.1)
  exact h0.trans (le_log_weight h0 h1)

theorem conditional_weight_eq_sum (μ : AdicLiftingConditions Ω) (B : Ω → Prop) (Y : Ω → β) :
    μ.joint_information B Y = ∑ y ∈ μ.supp.image Y,
      log_pair_weight (μ.analytic_component_size fun ω => B ω ∧ Y ω = y) (μ.analytic_component_size fun ω => ¬ B ω ∧ Y ω = y) := by
  unfold AdicLiftingConditions.joint_information
  rw [binary_joint_entropy]
  unfold AdicLiftingConditions.exists_uniform_residue_bound
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := event_measure_partition μ B (fun ω => Y ω = y)
  unfold log_pair_weight
  rw [h]

theorem conditional_weight_split (μ : AdicLiftingConditions Ω) (B g : Ω → Prop) (Y : Ω → β) :
    μ.joint_information B (fun ω => (g ω, Y ω)) = ∑ y ∈ μ.supp.image Y,
      (log_pair_weight (μ.analytic_component_size fun ω => B ω ∧ g ω ∧ Y ω = y) (μ.analytic_component_size fun ω => ¬ B ω ∧ g ω ∧ Y ω = y) +
        log_pair_weight (μ.analytic_component_size fun ω => B ω ∧ ¬ g ω ∧ Y ω = y) (μ.analytic_component_size fun ω => ¬ B ω ∧ ¬ g ω ∧ Y ω = y)) := by
  rw [conditional_weight_eq_sum]
  rw [Finset.sum_subset (s₂ := (Finset.univ : Finset Prop) ×ˢ μ.supp.image Y)]
  · rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_Prop]
    congr 1 <;> congr 1 <;> (apply component_size_congr; intro ω; simp [Prod.ext_iff])
  · intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨ω, hω, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨ω, hω, rfl⟩⟩
  · intro p _ hp
    have hz : ∀ E : Ω → Prop, (∀ ω, E ω → (g ω, Y ω) = p) → μ.analytic_component_size E = 0 := by
      intro E hE
      unfold AdicLiftingConditions.analytic_component_size
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter] at hω
      refine absurd ?_ hp
      rw [← hE ω hω.2]
      convert Finset.mem_image_of_mem (fun ω => (g ω, Y ω)) hω.1
    rw [hz _ (fun ω h => h.2), hz _ (fun ω h => h.2)]
    simp [log_pair_weight]

theorem observable_sum_estimate_of_independence (hL : number_field_arithmetic_condition_2) {ε θ : ℝ} (hε : 0 < ε) (congruent_one_pow : ε ≤ 1)
    (hθ : entropy_parameter_condition ε θ) (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (Z V : Ω → ℤ) (lam : Ω → α) (W : Ω → γ)
    (hW : μ.observable_dependence W (fun ω => (lam ω, Z ω + V ω)))
    (hind : ∀ (P : α → ℤ → Prop) (Q : ℤ → Prop), μ.analytic_component_size (fun ω => P (lam ω) (Z ω) ∧ Q (V ω)) =
      μ.analytic_component_size (fun ω => P (lam ω) (Z ω)) * μ.analytic_component_size (fun ω => Q (V ω)))
    (h_arg_9385 : ∀ l, 2 * μ.analytic_component_size (fun ω => lam ω = l ∧ 0 < Z ω) ≤ μ.analytic_component_size fun ω => lam ω = l)
    (h_loc_10562 : ∀ k : ℤ, 0 ≤ k → μ.joint_information (fun ω => k < Z ω) lam = 0 ∨
      ε * μ.joint_information (fun ω => k < Z ω) lam < μ.joint_information (fun ω => k < Z ω) W)
    (R a n r : ℕ) (h_loc_13567 : R ≤ a) (hn : 1 ≤ n) (hr : (r : ℝ) ≤ θ * n)
    (hV₁ : μ.analytic_component_size (fun ω => V ω < -(r : ℤ)) ≤ θ) (hV₂ : μ.analytic_component_size (fun ω => (r : ℤ) < V ω) ≤ θ)
    (hV₃ : μ.analytic_component_size (fun ω => (a : ℤ) - R < V ω) ≤ θ) :
    weighted_level_value μ Z lam ((a + n - 1 : ℕ) : ℝ) ≤
      (weighted_level_value μ Z lam R + μ.analytic_component_size (fun ω => (a : ℤ) - R < V ω)) / 64 := by
  set w := μ.analytic_component_size (fun ω => (a : ℤ) - R < V ω) with h_arg_482
  set finite_family_element := weighted_level_value μ Z lam ((a + n - 1 : ℕ) : ℝ) with h_arg_3841
  set submodule_valuation_approximation_condition := weighted_level_value μ Z lam R with h_arg_12222
  have hw0 : 0 ≤ w := analytic_component_size_nonneg μ hμ _
  have hne_107 : 0 ≤ submodule_valuation_approximation_condition := weighted_level_value_nonneg μ hμ Z lam _
  have h_ne_zero_1249 : 0 < θ := hθ.1
  set s := Finset.Ico (a : ℤ) (a + n) with h_arg_4937
  have hs : s.card = n := by simp [h_arg_4937]
  have hmem : ∀ k ∈ s, (a : ℤ) ≤ k ∧ k < a + n := fun k hk => Finset.mem_Ico.mp hk
  have rea_104 : (n : ℝ) * θ + r ≤ 2 * n * θ := by linarith
  have h_loc_17797 : ∑ l ∈ μ.supp.image lam, μ.analytic_component_size (fun ω => lam ω = l) = 1 := by
    have h := sum_fiber_mass μ (fun _ => True) lam
    simp only [true_and] at h
    rw [h]
    unfold AdicLiftingConditions.analytic_component_size
    simpa using hμ.2
  have height_linear_forms_le : ∑ k ∈ s, μ.joint_information (fun ω => k < Z ω) W ≤ ε / 128 * n * (submodule_valuation_approximation_condition + w) := by
    calc ∑ k ∈ s, μ.joint_information (fun ω => k < Z ω) W
        ≤ ∑ k ∈ s, ∑ l ∈ μ.supp.image lam,
            (log_pair_weight (μ.analytic_component_size fun ω => k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                (μ.analytic_component_size fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l) +
              log_pair_weight (μ.analytic_component_size fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                (μ.analytic_component_size fun ω => ¬ k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have dif_105 : μ.observable_dependence W (fun ω => (k < Z ω + V ω, lam ω)) := by
            intro ω hω ω' h_loc_10146 h
            have h' := hW ω hω ω' h_loc_10146 h
            simp only [Prod.mk.injEq] at h' ⊢
            exact ⟨by rw [h'.2], h'.1⟩
          have h1 := (hL μ (fun ω => k < Z ω) (fun ω => (k < Z ω + V ω, lam ω)) W hμ).2.2.2.1 dif_105
          rw [conditional_weight_split] at h1
          exact h1
      _ = ∑ l ∈ μ.supp.image lam, ∑ k ∈ s,
            (log_pair_weight (μ.analytic_component_size fun ω => k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                (μ.analytic_component_size fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l) +
              log_pair_weight (μ.analytic_component_size fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                (μ.analytic_component_size fun ω => ¬ k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)) := Finset.sum_comm
      _ ≤ ∑ l ∈ μ.supp.image lam, ε / 128 * n * (μ.analytic_component_size (fun ω => lam ω = l) *
            log_weight (μ.analytic_component_size (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) / μ.analytic_component_size (fun ω => lam ω = l)) +
            μ.analytic_component_size (fun ω => lam ω = l) * w) := by
          refine Finset.sum_le_sum fun l _ => ?_
          have h_loc_3218 := independent_event_prod μ hμ Z V lam hind l R a n r h_loc_13567 θ hV₁
          have h_loc_20445 := independent_coordinate_event_prod μ hμ Z V lam hind l R a n r θ hV₂
          have hp0 := analytic_component_size_nonneg μ hμ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))
          refine four_weight_sum_bound hε congruent_one_pow hθ s n hs _ _ _ _ _ _ w
            (fun k _ => analytic_component_size_nonneg μ hμ _) (fun k _ => analytic_component_size_nonneg μ hμ _)
            (fun k _ => analytic_component_size_nonneg μ hμ _) (fun k _ => analytic_component_size_nonneg μ hμ _) ?_ ?_ hp0
            (component_size_mono_3 μ hμ fun ω h => h.1) hw0 hV₃ ?_ ?_
          · intro k hk
            refine component_size_mono_3 μ hμ fun ω h => ⟨h.2.2, ?_⟩
            have : (R : ℤ) < Z ω := by have := (hmem k hk).1; omega
            exact_mod_cast this
          · intro k _
            exact component_size_mono_3 μ hμ fun ω h => h.2.2
          · calc ∑ k ∈ s, μ.analytic_component_size (fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                = ∑ k ∈ s, μ.analytic_component_size (fun ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l) :=
                  Finset.sum_congr rfl fun k _ => component_size_congr μ fun ω => and_assoc.symm
              _ ≤ _ := h_loc_3218
              _ ≤ _ := mul_le_mul_of_nonneg_right rea_104 hp0
          · calc ∑ k ∈ s, μ.analytic_component_size (fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                = ∑ k ∈ s, μ.analytic_component_size (fun ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l) :=
                  Finset.sum_congr rfl fun k _ => component_size_congr μ fun ω => and_assoc.symm
              _ ≤ _ := h_loc_20445
              _ ≤ _ := by
                have := mul_le_mul_of_nonneg_right rea_104 hp0
                nlinarith
      _ = ε / 128 * n * (submodule_valuation_approximation_condition + w) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, h_loc_17797, one_mul]
          rfl
  have hei_109 : ∀ k ∈ s, finite_family_element / 2 ≤ μ.joint_information (fun ω => k < Z ω) lam := by
    intro k hk
    have matrix_comparison_of_local_data : 0 ≤ k := le_trans (Int.natCast_nonneg a) (hmem k hk).1
    have h_mem_1543 : k ≤ ((a + n - 1 : ℕ) : ℤ) := by have := (hmem k hk).2; omega
    refine le_trans ?_ (entropy_eq_sum_image μ hμ (fun ω => k < Z ω) lam ?_)
    · apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
      refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (analytic_component_size_nonneg μ hμ _)
      have himp : ∀ ω, (lam ω = l ∧ ((a + n - 1 : ℕ) : ℝ) < (Z ω : ℝ)) → (k < Z ω ∧ lam ω = l) := by
        intro ω h
        have : ((a + n - 1 : ℕ) : ℤ) < Z ω := by exact_mod_cast h.2
        exact ⟨by omega, h.1⟩
      obtain ⟨h0, -⟩ := component_size_ratio_le_one μ hμ (E := fun ω => lam ω = l ∧ ((a + n - 1 : ℕ) : ℝ) < (Z ω : ℝ))
        (F := fun ω => lam ω = l) (fun ω h => h.1)
      obtain ⟨-, h1⟩ := component_size_ratio_le_one μ hμ (E := fun ω => k < Z ω ∧ lam ω = l)
        (F := fun ω => lam ω = l) (fun ω h => h.2)
      exact log_weight_mono h0
        (div_le_div_of_nonneg_right (component_size_mono_3 μ hμ himp) (analytic_component_size_nonneg μ hμ _)) h1
    · intro l
      refine le_trans ?_ (h_arg_9385 l)
      have := component_size_mono_3 μ hμ (E := fun ω => k < Z ω ∧ lam ω = l) (F := fun ω => lam ω = l ∧ 0 < Z ω)
        (fun ω h => ⟨h.2, by omega⟩)
      linarith
  by_contra h_le_4739
  have hcon := not_le.mp h_le_4739
  have h_le_5388 : 0 < finite_family_element := lt_of_le_of_lt (by positivity) hcon
  have eva_108 : s.Nonempty := by
    rw [← Finset.card_pos, hs]; omega
  have hstrict : ∀ k ∈ s, ε * (finite_family_element / 2) < μ.joint_information (fun ω => k < Z ω) W := by
    intro k hk
    have hl := hei_109 k hk
    have matrix_comparison_of_local_data : 0 ≤ k := le_trans (Int.natCast_nonneg a) (hmem k hk).1
    rcases h_loc_10562 k matrix_comparison_of_local_data with h0 | h1
    · linarith
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl hε.le) h1
  have hsum := Finset.sum_lt_sum_of_nonempty eva_108 hstrict
  rw [Finset.sum_const, hs, nsmul_eq_mul] at hsum
  have h2 := lt_of_lt_of_le hsum height_linear_forms_le
  have e1 : (n : ℝ) * (ε * (finite_family_element / 2)) = (n * ε / 2) * finite_family_element := by ring
  have e2 : ε / 128 * n * (submodule_valuation_approximation_condition + w) = (n * ε / 2) * ((submodule_valuation_approximation_condition + w) / 64) := by ring
  rw [e1, e2] at h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := lt_of_mul_lt_mul_left h2 (by positivity)
  linarith

end Corollaries_1.SumProduct_1.FiniteEnumeration_7
