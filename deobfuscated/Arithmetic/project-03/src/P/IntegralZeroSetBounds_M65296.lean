module
public import P.PrimeFamilyCompatibility_M64160
public import P.ComponentSizeLeAdd_M42734
public import P.ComponentSizeMono_M49278
public import P.EvalWeightedHomogeneousScale_M46626
public import P.FiberEntropyFormula_M90936

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
open Finset Real LogarithmicSums FiniteEnumeration_11 DisjointLiftingSets FiniteLogSum
open scoped Classical

theorem product_information_estimate (ε θ : ℝ) (hε : 0 < ε) (congruent_one_pow : ε ≤ 1) (hθ : 0 < θ) (h_loc_6551 : θ ≤ 1 / 2) :
    0 < (ε * θ / 24) ^ 2 / 2 ∧ (ε * θ / 24) ^ 2 / 2 ≤ 1 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ), joint_lifting_condition ε μ₁ μ₂ X lam Y mu W → ∀ r : ℕ, 1 ≤ r → θ < truncated_pair_statistic μ₁ μ₂ X Y (r - 1 : ℕ) →
      (ε * θ / 24) ^ 2 / 2 ≤ ((μ₁.witt_filtration_finset_prod μ₂).nonempty_limit_model_reindex W).analytic_component_size (fun p =>
          (⌈(ε * θ / 24) ^ 2 / 2 * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
  set t := ε * θ / 24 with ht
  have exc_101 : 0 < t := by positivity
  have mem_base_of_mem_dvr_localizations : t ≤ 1 := by rw [ht]; nlinarith
  refine ⟨by positivity, by nlinarith, ?_⟩
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H r hr h_le_2273
  obtain ⟨h₁, h₂, hm₁, hm₂, hW, hn₁, hn₂⟩ := H
  set ν := μ₁.witt_filtration_finset_prod μ₂ with h_arg_7345
  have hν : ν.adic_lifting_property := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    show ∑ ω ∈ μ₁.supp ×ˢ μ₂.supp, μ₁.w ω.1 * μ₂.w ω.2 = 1
    rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]
  set c := ε * θ / 8 with h_arg_3144
  have h_le_1469 : 2 * (t ^ 2 / 2) ≤ 1 := by nlinarith
  have h_mem_738 : log_weight (2 * (t ^ 2 / 2)) ≤ c := by
    rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring]
    have := log_weight_sq_le_three_mul exc_101.le mem_base_of_mem_dvr_localizations
    rw [h_arg_3144]; rw [ht] at this; linarith
  have h_loc_5812 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; simp
  have hsupp : ∀ p ∈ (ν.nonempty_limit_model_reindex W).supp, X p.1.1 + Y p.1.2 = X p.2.1 + Y p.2.2 := by
    intro p hp
    simp only [AdicLiftingConditions.nonempty_limit_model_reindex, Finset.mem_filter, Finset.mem_product] at hp
    have := hW p.1 hp.1.1 p.2 hp.1.2 hp.2
    simp only [Prod.mk.injEq] at this
    exact this.2.2
  have h_loc_8932 := reindexed_weight_nonneg ν hν W
  have h_loc_150 : μ₁.analytic_component_size (fun ω => ((r - 1 : ℕ) : ℝ) < |(X ω : ℝ)|) ≤
      μ₁.analytic_component_size (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) +
        μ₁.analytic_component_size (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) := by
    refine component_size_le_add μ₁ h₁.1 fun ω _ h => ?_
    rw [h_loc_5812] at h
    have hr' : (r : ℤ) - 1 < |X ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (X ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ X ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -X ω)
      linarith
  have h_loc_23364 : μ₂.analytic_component_size (fun ω => ((r - 1 : ℕ) : ℝ) < |(Y ω : ℝ)|) ≤
      μ₂.analytic_component_size (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) +
        μ₂.analytic_component_size (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    refine component_size_le_add μ₂ h₂.1 fun ω _ h => ?_
    rw [h_loc_5812] at h
    have hr' : (r : ℤ) - 1 < |Y ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (Y ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ Y ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -Y ω)
      linarith
  have side : ∀ {Ω' δ : Type} (μ : AdicLiftingConditions Ω') (hμ : μ.adic_lifting_property) (Z : Ω' → ℤ) (cl : Ω' → δ) (D : Ω₁ × Ω₂ → ℤ),
      (∀ l, 2 * μ.analytic_component_size (fun ω => cl ω = l ∧ 0 < Z ω) ≤ μ.analytic_component_size fun ω => cl ω = l) →
      (∀ ρ : ℝ, 0 < ρ → μ.joint_information (fun ω => ρ < (Z ω : ℝ)) cl = 0 ∨
        ε * μ.joint_information (fun ω => ρ < (Z ω : ℝ)) cl < ν.joint_information (fun ω => ρ < (D ω : ℝ)) W) →
      θ / 4 < μ.analytic_component_size (fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ)) →
      t ^ 2 / 2 ≤ (ν.nonempty_limit_model_reindex W).analytic_component_size (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
    intro Ω' δ μ hμ Z cl D h_arg_9385 hnc h_loc_15676
    refine joint_information_threshold_bound ν hν W D r hr (t ^ 2 / 2) c (by positivity) h_le_1469 h_mem_738 fun j hj => ?_
    have hρ : (0 : ℝ) < j + 1 / 2 := by positivity
    have h_loc_17545 : (j : ℝ) + 1 / 2 ≤ r - 1 / 2 := by
      have : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
      linarith
    have hP := positive_tail_probability_bound μ hμ Z cl h_arg_9385 _ hρ
    have hmono := component_size_mono_2 μ hμ.1 (E := fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ))
      (F := fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) (fun ω _ h => lt_of_le_of_lt h_loc_17545 h)
    have hH : θ / 8 < μ.joint_information (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by linarith
    rcases hnc _ hρ with h0 | hlt
    · linarith
    · have : c < ε * μ.joint_information (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by
        rw [h_arg_3144]; nlinarith
      linarith
  have h_loc_10286 : ∀ (D : Ω₁ × Ω₂ → ℤ),
      (∀ p ∈ (ν.nonempty_limit_model_reindex W).supp, |D p.1 - D p.2| = |Y p.1.2 - Y p.2.2|) →
      t ^ 2 / 2 ≤ (ν.nonempty_limit_model_reindex W).analytic_component_size (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) →
      t ^ 2 / 2 ≤ (ν.nonempty_limit_model_reindex W).analytic_component_size (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
    intro D hD h
    exact h.trans (component_size_mono_2 _ h_loc_8932 fun p hp hle => (hD p hp) ▸ hle)
  have h_loc_22484 : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.nonempty_limit_model_reindex W).supp,
      |s * X p.1.1 - s * X p.2.1| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p hp
    have := hsupp p hp
    rw [← mul_sub, abs_mul, show X p.1.1 - X p.2.1 = Y p.2.2 - Y p.1.2 by linarith, abs_sub_comm]
    rcases hs with rfl | rfl <;> simp
  have h_loc_13859 : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.nonempty_limit_model_reindex W).supp,
      |s * Y p.1.2 - s * Y p.2.2| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p _
    rw [← mul_sub, abs_mul]
    rcases hs with rfl | rfl <;> simp
  have h_loc_2487 : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₁.analytic_component_size (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.analytic_component_size fun ω => lam ω = l :=
    fun s hs l => hm₁ l s hs
  have h_loc_11855 : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₂.analytic_component_size (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.analytic_component_size fun ω => mu ω = l :=
    fun s hs l => hm₂ l s hs
  have h_loc_2432 : θ / 4 < μ₁.analytic_component_size (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₁.analytic_component_size (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.analytic_component_size (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.analytic_component_size (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    unfold truncated_pair_statistic at h_le_2273
    by_contra hno
    push Not at hno
    linarith [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2]
  rcases h_loc_2432 with h | h | h | h
  · exact h_loc_10286 (fun ω => 1 * X ω.1) (h_loc_22484 1 (Or.inl rfl))
      (side μ₁ h₁ (fun ω => 1 * X ω) lam (fun ω => 1 * X ω.1) (h_loc_2487 1 (Or.inl rfl))
        (fun ρ hρ => hn₁ 1 ρ (Or.inl rfl) hρ) h)
  · exact h_loc_10286 (fun ω => -1 * X ω.1) (h_loc_22484 (-1) (Or.inr rfl))
      (side μ₁ h₁ (fun ω => -1 * X ω) lam (fun ω => -1 * X ω.1) (h_loc_2487 (-1) (Or.inr rfl))
        (fun ρ hρ => hn₁ (-1) ρ (Or.inr rfl) hρ) h)
  · exact h_loc_10286 (fun ω => 1 * Y ω.2) (h_loc_13859 1 (Or.inl rfl))
      (side μ₂ h₂ (fun ω => 1 * Y ω) mu (fun ω => 1 * Y ω.2) (h_loc_11855 1 (Or.inl rfl))
        (fun ρ hρ => hn₂ 1 ρ (Or.inl rfl) hρ) h)
  · exact h_loc_10286 (fun ω => -1 * Y ω.2) (h_loc_13859 (-1) (Or.inr rfl))
      (side μ₂ h₂ (fun ω => -1 * Y ω) mu (fun ω => -1 * Y ω.2) (h_loc_11855 (-1) (Or.inr rfl))
        (fun ρ hρ => hn₂ (-1) ρ (Or.inr rfl) hρ) h)


theorem explicit_density_parameters (exists_bihomogeneous_coordinates : number_field_arithmetic_condition_2) (ε : ℝ) (hε : 0 < ε) (congruent_one_pow : ε ≤ 1) (θ : ℝ) (hθ : 0 < θ)
    (h_le_327 : θ ≤ 1 / 4) (hW : log_weight_smallness_condition ε θ) :
    approximation_constant_condition ε ((ε * θ / 24) ^ 2 / 2) (52 / (θ * ((ε * θ / 24) ^ 2 / 2))) := by
  have decay := @adic_product_estimate exists_bihomogeneous_coordinates ε hε θ hθ h_le_327 hW
  obtain ⟨hκ, h_le_1469, sc⟩ := product_information_estimate ε θ hε congruent_one_pow hθ (by linarith)
  set κ₁ := (ε * θ / 24) ^ 2 / 2 with hκ₁
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W h₁ h₂ hm₁ hm₂ hW hn₁ hn₂
  have H : joint_lifting_condition ε μ₁ μ₂ X lam Y mu W := ⟨h₁, h₂, hm₁, hm₂, hW, hn₁, hn₂⟩
  obtain ⟨d0, hypersurface_presentation_inr⟩ := decay μ₁ μ₂ X lam Y mu W H
  have ex : ∃ r : ℕ, truncated_pair_statistic μ₁ μ₂ X Y r ≤ θ := by
    obtain ⟨T, hT⟩ := LiftingLogEstimate.exists_truncation_eq_zero μ₁ μ₂ X Y
    exact ⟨T, hT ▸ hθ.le⟩
  by_cases hr : Nat.find ex = 0
  · left
    apply d0
    have := Nat.find_spec ex
    rwa [hr, Nat.cast_zero] at this
  · right
    set r := Nat.find ex with h_arg_1849
    have r1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast r1
    have hlt : θ < truncated_pair_statistic μ₁ μ₂ X Y ((r - 1 : ℕ) : ℝ) :=
      lt_of_not_ge (Nat.find_min ex (by omega))
    have hs := sc μ₁ μ₂ X lam Y mu W H r r1 hlt
    set R₁ := ⌈(r : ℝ) / θ⌉₊ with hR₁
    have h_le_6925 : 1 ≤ R₁ := Nat.one_le_iff_ne_zero.mpr (by
      rw [hR₁]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
    have hE := LiftingLogEstimate.exists_large_scale_bound μ₁ μ₂ X lam Y mu h₁ h₂ R₁ h_le_6925 (fun R hR => by
      apply hypersurface_presentation_inr r R r1 (Nat.find_spec ex)
      have h1 : (r : ℝ) / θ ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast hR)
      rw [div_le_iff₀ hθ] at h1
      linarith)
    refine ⟨⌈κ₁ * r⌉₊, Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne', hs, ?_⟩
    have hc1 : (R₁ : ℝ) ≤ r / θ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h_loc_23719 : 1 ≤ (r : ℝ) / θ := by rw [le_div_iff₀ hθ]; linarith
    have hΔ : κ₁ * r ≤ (⌈κ₁ * r⌉₊ : ℝ) := Nat.le_ceil _
    have key : 26 * (R₁ : ℝ) ≤ 52 / (θ * κ₁) * ⌈κ₁ * r⌉₊ := by
      have : 52 / (θ * κ₁) * (κ₁ * r) = 52 * (r / θ) := by field_simp
      have h3 : 52 / (θ * κ₁) * (κ₁ * r) ≤ 52 / (θ * κ₁) * ⌈κ₁ * r⌉₊ :=
        mul_le_mul_of_nonneg_left hΔ (by positivity)
      linarith
    linarith


theorem approximation_constant_condition.mono {ε κ₁ K₁ h_arg_11191 K₁' : ℝ} (h : approximation_constant_condition ε κ₁ K₁) (hκ : h_arg_11191 ≤ κ₁) (hK : K₁ ≤ K₁') :
    approximation_constant_condition ε h_arg_11191 K₁' := by
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W h₁ h₂ hm₁ hm₂ hW hn₁ hn₂
  rcases h μ₁ μ₂ X lam Y mu W h₁ h₂ hm₁ hm₂ hW hn₁ hn₂ with h0 | ⟨Δ, hΔ, hp, hE⟩
  · exact Or.inl h0
  · refine Or.inr ⟨Δ, hΔ, hκ.trans hp, hE.trans ?_⟩
    have : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
    nlinarith

theorem integral_zero_set_bounds : IntegralZeroSetBounds := by
  intro s ε congruent_one_pow h_loc_8476
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hε0 : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  have h_le_8697 : 1 ≤ s := by exact_mod_cast hs1
  have hinv : 1 / (s : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 ^ (5000 * s ^ 2) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 ^ (1000 * s ^ 2) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_pow₀ (by norm_num)
  have h_loc_1323 : 2 ^ 16 * s ^ 2 ≤ 2 ^ (1000 * s ^ 2) := by
    have det_eq_weight_two_minor : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ h_le_8697
    calc 2 ^ 16 * s ^ 2 ≤ 2 ^ 16 * 2 ^ (s ^ 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2 ^ (16 + s ^ 2) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (1000 * s ^ 2) := Nat.pow_le_pow_right (by norm_num) (by linarith)
  have h_loc_24199 : (2 : ℝ) ^ 16 * (s : ℝ) ^ 2 ≤ E := by rw [hE]; exact_mod_cast h_loc_1323
  have h_loc_15676 : (2 : ℝ) ^ (16000 * s ^ 2) = M ^ 3 * E := by
    rw [hM, hE, ← pow_mul, ← pow_add]; congr 1; ring
  have h_le_327 : 1 / M ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ M := by
      rw [hM]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (5000 * s ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
    exact one_div_le_one_div_of_le (by norm_num) h4
  have h_ne_zero_1249 : 0 < 1 / M := by positivity
  have hW : log_weight_smallness_condition ε (1 / M) := by
    have h := (epsilon_weight_small ε hε0 congruent_one_pow).2.2
    refine h.mono ?_
    rw [hM]
    exact epsilon_weight_square_bound s ε congruent_one_pow h_loc_8476
  have hB : approximation_constant_condition ε ((ε * (1 / M) / 24) ^ 2 / 2) (52 / (1 / M * ((ε * (1 / M) / 24) ^ 2 / 2))) :=
    explicit_density_parameters dedekind_field_condition_holds_3 ε hε0 congruent_one_pow (1 / M) h_ne_zero_1249 h_le_327 hW
  have hκ : 1 / (1152 * (s : ℝ) ^ 2 * M ^ 2) ≤ (ε * (1 / M) / 24) ^ 2 / 2 := by
    have e1 : ε * (1 / M) / 24 = ε / (24 * M) := by field_simp
    have e2 : (1 : ℝ) / (1152 * (s : ℝ) ^ 2 * M ^ 2) = (1 / (s : ℝ) / (24 * M)) ^ 2 / 2 := by
      field_simp; ring
    rw [e1, e2]
    gcongr
  have h_le_5382 : 1152 * (s : ℝ) ^ 2 * M ^ 2 ≤ M ^ 3 * E := by
    have h1 : 1152 * (s : ℝ) ^ 2 ≤ M * E := by nlinarith
    calc 1152 * (s : ℝ) ^ 2 * M ^ 2 = (1152 * (s : ℝ) ^ 2) * M ^ 2 := by ring
      _ ≤ (M * E) * M ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = M ^ 3 * E := by ring
  have h1 : 1 / (2 : ℝ) ^ (16000 * s ^ 2) ≤ (ε * (1 / M) / 24) ^ 2 / 2 := by
    rw [h_loc_15676]
    exact (one_div_le_one_div_of_le (by positivity) h_le_5382).trans hκ
  have h2 : 52 / (1 / M * ((ε * (1 / M) / 24) ^ 2 / 2)) ≤ (2 : ℝ) ^ (16000 * s ^ 2) := by
    rw [h_loc_15676]
    have hpos : 0 < 1 / M * (1 / (1152 * (s : ℝ) ^ 2 * M ^ 2)) := by positivity
    calc 52 / (1 / M * ((ε * (1 / M) / 24) ^ 2 / 2)) ≤ 52 / (1 / M * (1 / (1152 * (s : ℝ) ^ 2 * M ^ 2))) :=
          div_le_div_of_nonneg_left (by norm_num) hpos (mul_le_mul_of_nonneg_left hκ (by positivity))
      _ = 59904 * (s : ℝ) ^ 2 * M ^ 3 := by field_simp; ring
      _ ≤ M ^ 3 * E := by nlinarith [pow_pos (lt_of_lt_of_le one_pos hM1) 3]
  exact @approximation_constant_condition.mono ε _ _ _ _ hB h1 h2

end Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
