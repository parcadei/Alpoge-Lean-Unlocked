module
public import P.EventComplFiberMass_M50486

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.FiniteLogSum
open Finset Real LogarithmicSums FiniteEnumeration_11 DisjointLiftingSets
open scoped Classical

variable {Ω γ : Type}

theorem add_half_lt_int_iff (j a : ℤ) : ((j : ℝ) + 1 / 2 < a) ↔ j < a := by
  constructor
  · intro h
    have : (j : ℝ) < a := by linarith
    exact_mod_cast this
  · intro h
    have : (j : ℝ) + 1 ≤ a := by exact_mod_cast Int.add_one_le_iff.mpr h
    linarith

theorem card_separating_half_integers_le (a b : ℤ) (r : ℕ) :
    (((Finset.range r).filter fun j : ℕ => ¬ (((j : ℝ) + 1 / 2 < a) ↔ ((j : ℝ) + 1 / 2 < b))).card : ℤ) ≤
      |a - b| := by
  have hsub := Finset.card_le_card_of_injOn (s := (Finset.range r).filter fun j : ℕ =>
      ¬ (((j : ℝ) + 1 / 2 < a) ↔ ((j : ℝ) + 1 / 2 < b)))
    (t := Finset.Ico (min a b) (max a b)) (fun j : ℕ => (j : ℤ)) (by
      intro j hj
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
      have h := hj.2
      have e1 := add_half_lt_int_iff j a
      have e2 := add_half_lt_int_iff j b
      push_cast at e1 e2
      rw [e1, e2] at h
      simp only [Finset.coe_Ico, Set.mem_Ico, min_le_iff, lt_max_iff]
      omega)
    (fun x _ y _ hxy => by simpa using hxy)
  rw [Int.card_Ico] at hsub
  have h0 : 0 ≤ max a b - min a b := by omega
  have : ((max a b - min a b).toNat : ℤ) = |a - b| := by
    rw [Int.toNat_of_nonneg h0, max_sub_min_eq_abs, abs_sub_comm]
  omega

theorem reindexed_weight_nonneg (ν : AdicLiftingConditions Ω) (hν : ν.adic_lifting_property) (W : Ω → γ) (p : Ω × Ω) : 0 ≤ (ν.nonempty_limit_model_reindex W).w p :=
  div_nonneg (mul_nonneg (hν.1 _) (hν.1 _)) (Finset.sum_nonneg fun ω _ => hν.1 ω)

theorem joint_information_threshold_bound (ν : AdicLiftingConditions Ω) (hν : ν.adic_lifting_property) (W : Ω → γ) (D : Ω → ℤ) (r : ℕ) (hr : 1 ≤ r)
    (κ c : ℝ) (hκ : 0 < κ) (h_le_1469 : 2 * κ ≤ 1) (hc : log_weight (2 * κ) ≤ c)
    (h_loc_2163 : ∀ j < r, c < ν.joint_information (fun ω => (j : ℝ) + 1 / 2 < D ω) W) :
    κ ≤ (ν.nonempty_limit_model_reindex W).analytic_component_size (fun p => (⌈κ * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
  set eventually_distance_bound_of_rationality := ν.nonempty_limit_model_reindex W with hcop
  set Δ : ℕ := ⌈κ * r⌉₊ with hΔ
  set E : ℕ → Ω × Ω → Prop := fun j p => ¬ (((j : ℝ) + 1 / 2 < D p.1) ↔ ((j : ℝ) + 1 / 2 < D p.2)) with hE
  set q : ℕ → ℝ := fun j => eventually_distance_bound_of_rationality.analytic_component_size (E j) with h_arg_8980
  have hw : ∀ p, 0 ≤ eventually_distance_bound_of_rationality.w p := reindexed_weight_nonneg ν hν W
  have hq : ∀ j ∈ Finset.range r, c < log_weight (q j) := fun j hj =>
    (h_loc_2163 j (Finset.mem_range.mp hj)).trans_le (pair_disagreement_mass ν hν _ W)
  have tan_101 : ∀ j, 0 ≤ q j := fun j => Finset.sum_nonneg fun p _ => hw p
  by_contra hlt
  push Not at hlt
  have h_loc_24420 : (0 : ℝ) < r := by exact_mod_cast hr
  have hsum : ∑ j ∈ Finset.range r, q j ≤ r * eventually_distance_bound_of_rationality.analytic_component_size (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r := by
    have h1 : ∑ j ∈ Finset.range r, q j =
        ∑ p ∈ eventually_distance_bound_of_rationality.supp, eventually_distance_bound_of_rationality.w p * ((Finset.range r).filter fun j => E j p).card := by
      simp only [h_arg_8980, AdicLiftingConditions.analytic_component_size, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [Finset.sum_ite, mul_comm]
      left
      congr
    have h_le_3987 : ∑ p ∈ eventually_distance_bound_of_rationality.supp, eventually_distance_bound_of_rationality.w p = 1 := by
      have := pair_mass_univ ν hν W
      simpa [AdicLiftingConditions.analytic_component_size] using this
    have h2 : ∀ p ∈ eventually_distance_bound_of_rationality.supp, eventually_distance_bound_of_rationality.w p * (((Finset.range r).filter fun j => E j p).card : ℝ) ≤
        r * (if (Δ : ℤ) ≤ |D p.1 - D p.2| then eventually_distance_bound_of_rationality.w p else 0) + κ * r * eventually_distance_bound_of_rationality.w p := by
      intro p _
      have hN := card_separating_half_integers_le (D p.1) (D p.2) r
      have log_size_le : (((Finset.range r).filter fun j => E j p).card : ℝ) ≤ r := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range r).le
      have h_le_5601 := mul_le_mul_of_nonneg_left log_size_le (hw p)
      have h_loc_22227 : 0 ≤ κ * r * eventually_distance_bound_of_rationality.w p := by have := hw p; positivity
      split_ifs with h
      · nlinarith [hw p]
      · push Not at h
        have hN' : (((Finset.range r).filter fun j => E j p).card : ℝ) ≤ Δ - 1 := by
          have : (((Finset.range r).filter fun j => E j p).card : ℤ) ≤ Δ - 1 := by
            simp only [hE] at hN ⊢; omega
          exact_mod_cast this
        have h_loc_6011 : (Δ : ℝ) < κ * r + 1 := Nat.ceil_lt_add_one (by positivity)
        have := mul_le_mul_of_nonneg_left hN' (hw p)
        nlinarith [hw p]
    rw [h1]
    calc ∑ p ∈ eventually_distance_bound_of_rationality.supp, eventually_distance_bound_of_rationality.w p * (((Finset.range r).filter fun j => E j p).card : ℝ)
        ≤ ∑ p ∈ eventually_distance_bound_of_rationality.supp, (r * (if (Δ : ℤ) ≤ |D p.1 - D p.2| then eventually_distance_bound_of_rationality.w p else 0) + κ * r * eventually_distance_bound_of_rationality.w p) :=
          Finset.sum_le_sum h2
      _ = r * eventually_distance_bound_of_rationality.analytic_component_size (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h_le_3987, ← Finset.sum_filter]
          simp [AdicLiftingConditions.analytic_component_size]
  have h_mem_2488 : ∑ _j ∈ Finset.range r, (1 / (r : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have blo_104 := concave_log_weight.le_map_sum (t := Finset.range r) (w := fun _ => 1 / (r : ℝ)) (p := q)
    (fun _ _ => by positivity) h_mem_2488 (fun j _ => Set.mem_Ici.mpr (tan_101 j))
  simp only [smul_eq_mul] at blo_104
  have hei_109 : c < ∑ j ∈ Finset.range r, 1 / (r : ℝ) * log_weight (q j) := by
    have := Finset.sum_lt_sum_of_nonempty (s := Finset.range r) (f := fun _ => 1 / (r : ℝ) * c)
      (g := fun j => 1 / (r : ℝ) * log_weight (q j)) (Finset.nonempty_range_iff.mpr (by omega))
      (fun j hj => mul_lt_mul_of_pos_left (hq j hj) (by positivity))
    rwa [← Finset.sum_mul, h_mem_2488, one_mul] at this
  have h_loc_21451 : ∑ j ∈ Finset.range r, 1 / (r : ℝ) * q j ≤ 2 * κ := by
    rw [← Finset.mul_sum]
    have : 1 / (r : ℝ) * ∑ j ∈ Finset.range r, q j ≤ 1 / (r : ℝ) * (r * eventually_distance_bound_of_rationality.analytic_component_size (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have e : 1 / (r : ℝ) * (r * eventually_distance_bound_of_rationality.analytic_component_size (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r) =
        eventually_distance_bound_of_rationality.analytic_component_size (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ := by field_simp
    linarith
  have hm0 : 0 ≤ ∑ j ∈ Finset.range r, 1 / (r : ℝ) * q j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (tan_101 j)
  have := log_weight_mono hm0 h_loc_21451 h_le_1469
  linarith

section RationalUltrascale
variable {Ω₁ Ω₂ α β : Type}

theorem component_size_mono_2 {Ω' : Type} (ν : AdicLiftingConditions Ω') (hw : ∀ ω, 0 ≤ ν.w ω) {E F : Ω' → Prop}
    (h : ∀ ω ∈ ν.supp, E ω → F ω) : ν.analytic_component_size E ≤ ν.analytic_component_size F := by
  unfold AdicLiftingConditions.analytic_component_size
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
  intro ω hω
  simp only [Finset.mem_filter] at hω ⊢
  exact ⟨hω.1, h ω hω.1 hω.2⟩

theorem component_size_le_add {Ω' : Type} (ν : AdicLiftingConditions Ω') (hw : ∀ ω, 0 ≤ ν.w ω) {E F G : Ω' → Prop}
    (h : ∀ ω ∈ ν.supp, G ω → E ω ∨ F ω) : ν.analytic_component_size G ≤ ν.analytic_component_size E + ν.analytic_component_size F := by
  unfold AdicLiftingConditions.analytic_component_size
  calc ∑ ω ∈ ν.supp.filter G, ν.w ω ≤ ∑ ω ∈ ν.supp.filter E ∪ ν.supp.filter F, ν.w ω := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
        intro ω hω
        simp only [Finset.mem_filter, Finset.mem_union] at hω ⊢
        rcases h ω hω.1 hω.2 with h' | h'
        · exact Or.inl ⟨hω.1, h'⟩
        · exact Or.inr ⟨hω.1, h'⟩
    _ ≤ _ := by
        rw [← Finset.sum_union_inter]
        linarith [Finset.sum_nonneg fun ω (_ : ω ∈ ν.supp.filter E ∩ ν.supp.filter F) => hw ω]

theorem log_weight_sq_le_three_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : log_weight (t ^ 2) ≤ 3 * t := by
  rcases eq_or_lt_of_le h0 with rfl | ht
  · simp [log_weight]
  have hl : 1 - t⁻¹ ≤ Real.log t := Real.one_sub_inv_le_log_of_pos ht
  have exc_100 : Real.log (t ^ 2) = 2 * Real.log t := by rw [Real.log_pow]; norm_num
  have : t ^ 2 * (1 - t⁻¹) ≤ t ^ 2 * Real.log t := mul_le_mul_of_nonneg_left hl (by positivity)
  have e : t ^ 2 * (1 - t⁻¹) = t ^ 2 - t := by field_simp
  simp only [log_weight, exc_100]
  nlinarith

theorem positive_tail_probability_bound (μ : AdicLiftingConditions Ω₁) (hμ : μ.adic_lifting_property) (Z : Ω₁ → ℤ) (lam : Ω₁ → α)
    (h_arg_9385 : ∀ l, 2 * μ.analytic_component_size (fun ω => lam ω = l ∧ 0 < Z ω) ≤ μ.analytic_component_size fun ω => lam ω = l) (ρ : ℝ) (hρ : 0 < ρ) :
    μ.analytic_component_size (fun ω => ρ < (Z ω : ℝ)) ≤ 2 * μ.joint_information (fun ω => ρ < (Z ω : ℝ)) lam := by
  refine event_mass_le_twice_information μ hμ _ lam fun l => le_trans ?_ (h_arg_9385 l)
  have := component_size_mono_2 μ hμ.1 (E := fun ω => ρ < (Z ω : ℝ) ∧ lam ω = l) (F := fun ω => lam ω = l ∧ 0 < Z ω)
    (fun ω _ h => ⟨h.2, by have : (0 : ℝ) < Z ω := hρ.trans h.1; exact_mod_cast this⟩)
  linarith

theorem eval_weighted_homogeneous_scale (ε θ : ℝ) (hε : 0 < ε) (congruent_one_pow : ε ≤ 1) (hθ : 0 < θ) (h_loc_6551 : θ ≤ 1 / 2) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ κ₁ ≤ 1 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ), joint_lifting_condition ε μ₁ μ₂ X lam Y mu W → ∀ r : ℕ, 1 ≤ r → θ < truncated_pair_statistic μ₁ μ₂ X Y (r - 1 : ℕ) →
      κ₁ ≤ ((μ₁.witt_filtration_finset_prod μ₂).nonempty_limit_model_reindex W).analytic_component_size (fun p => (⌈κ₁ * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
  set t := ε * θ / 24 with ht
  have exc_101 : 0 < t := by positivity
  have mem_base_of_mem_dvr_localizations : t ≤ 1 := by rw [ht]; nlinarith
  refine ⟨t ^ 2 / 2, by positivity, by nlinarith, ?_⟩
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

end RationalUltrascale

end Corollaries_1.SumProduct_1.FiniteLogSum
