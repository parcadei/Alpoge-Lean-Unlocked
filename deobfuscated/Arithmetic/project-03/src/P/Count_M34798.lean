module
public import P.ExistsQuarticDuplicationMatrix_M46938

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1
open Finset Real NumberField IsDedekindDomain
open scoped Pointwise Classical

private lemma uniform_entropy_eq_average_log_ratio {Ω α : Type} (s : Finset Ω) (V : Ω → α) :
    (AdicLiftingConditions.exists_uniform_eventual_bound s).exists_uniform_residue_bound V = ∑ ω ∈ s, (Real.log #s - Real.log #{ω' ∈ s | V ω' = V ω}) / #s := by
  unfold AdicLiftingConditions.exists_uniform_residue_bound
  rw [Finset.sum_comp (fun x => (Real.log #s - Real.log #{ω' ∈ s | V ω' = x}) / #s) V]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
  have hpos : 0 < #{ω' ∈ s | V ω' = V ω} := Finset.card_pos.mpr ⟨ω, by simp [hω]⟩
  have hs : 0 < #s := Finset.card_pos.mpr ⟨ω, hω⟩
  have h_loc_7596 : (AdicLiftingConditions.exists_uniform_eventual_bound s).analytic_component_size (fun ω' => V ω' = V ω) = #{ω' ∈ s | V ω' = V ω} / #s := by
    simp [AdicLiftingConditions.analytic_component_size, AdicLiftingConditions.exists_uniform_eventual_bound, div_eq_mul_inv]
  rw [h_loc_7596, nsmul_eq_mul, Real.negMulLog, Real.log_div (by positivity) (by positivity)]
  field_simp
  ring

private def fiber_card {Ω β : Type} (s : Finset Ω) (Y : Ω → β) (ω : Ω) : ℕ := #{ω' ∈ s | Y ω' = Y ω}

private lemma joint_information_eq_log_sum {Ω α β : Type} (s : Finset Ω) (X : Ω → α) (Y : Ω → β) :
    (AdicLiftingConditions.exists_uniform_eventual_bound s).joint_information X Y = (∑ ω ∈ s, (Real.log (fiber_card s Y ω) -
      Real.log (fiber_card s (fun ω => (X ω, Y ω)) ω))) / #s := by
  rw [AdicLiftingConditions.joint_information, uniform_entropy_eq_average_log_ratio, uniform_entropy_eq_average_log_ratio, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [fiber_card]
  rw [div_sub_div_same, sub_sub_sub_cancel_left]
  convert rfl using 4
  congr 2
  ext
  simp only [Finset.mem_filter]

private lemma adic_bound_condition_of_nonempty {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (AdicLiftingConditions.exists_uniform_eventual_bound s).adic_lifting_property := by
  have h : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  refine ⟨fun _ => by simp only [AdicLiftingConditions.exists_uniform_eventual_bound]; positivity, ?_⟩
  simp only [AdicLiftingConditions.exists_uniform_eventual_bound, Finset.sum_const, nsmul_eq_mul]
  field_simp

private lemma card_small_fibers_le {Ω β : Type} (s : Finset Ω) (t : Finset β) (f : Ω → β)
    (hf : ∀ ω ∈ s, f ω ∈ t) {M : ℝ} (hM : 0 ≤ M) :
    (#{ω ∈ s | (fiber_card s f ω : ℝ) ≤ M} : ℝ) ≤ #t * M := by
  set S := {ω ∈ s | (fiber_card s f ω : ℝ) ≤ M} with h_loc_17124
  have hS : ∀ ω ∈ S, f ω ∈ t := fun ω hω => hf ω (Finset.mem_filter.mp hω).1
  rw [Finset.card_eq_sum_card_fiberwise hS, show (#t : ℝ) * M = ∑ _y ∈ t, M by simp]
  push_cast
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : ∃ ω ∈ S, f ω = y
  · obtain ⟨ω, hω, rfl⟩ := h
    have hsub : {ω' ∈ S | f ω' = f ω} ⊆ {ω' ∈ s | f ω' = f ω} :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (Finset.mem_filter.mp hω).2
  · push Not at h
    rw [Finset.filter_false_of_mem h]
    simpa using hM

private lemma local_log_height_eq_sum {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K)))
    (B C : Finset K) (σ : RationalShadowApproximation K) (hC : (0 : K) ∉ C) :
    σ.local_log_height P B C = (∑ ω ∈ σ.A' ×ˢ B ×ˢ C,
      (Real.log (fiber_card (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)) ω) +
        Real.log (fiber_card (σ.A' ×ˢ B ×ˢ C)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) ω) -
        Real.log #C - Real.log #B)) / #(σ.A' ×ˢ B ×ˢ C) := by
  rw [RationalShadowApproximation.local_log_height, RationalShadowApproximation.exists_computable_theta_level, joint_information_eq_log_sum, joint_information_eq_log_sum, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω hω => ?_
  obtain ⟨a₀, b₀, c₀⟩ := ω
  obtain ⟨ha, hb, hc⟩ : a₀ ∈ σ.A' ∧ b₀ ∈ B ∧ c₀ ∈ C := by simpa using hω
  have hc₀ : c₀ ≠ 0 := fun h => hC (h ▸ hc)
  have h1 : fiber_card (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1, ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)) (a₀, b₀, c₀) = #C := by
    unfold fiber_card
    refine (congrArg Finset.card (?_ : _ = {a₀} ×ˢ {b₀} ×ˢ C)).trans (by simp)
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, -, hc'⟩, h₁, h₂, -⟩
      subst h₁
      exact ⟨rfl, add_left_cancel h₂, hc'⟩
    · rintro ⟨rfl, rfl, hc'⟩
      exact ⟨⟨ha, hb, hc'⟩, rfl, rfl, rfl⟩
  have h2 : fiber_card (σ.A' ×ˢ B ×ˢ C)
      (fun ω => (ω.2.2, ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) (a₀, b₀, c₀) = #B := by
    unfold fiber_card
    refine (congrArg Finset.card (?_ : _ = {a₀} ×ˢ B ×ˢ {c₀})).trans (by simp)
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, hb', -⟩, h₁, h₂, -, -⟩
      subst h₁
      exact ⟨mul_right_cancel₀ hc₀ h₂, hb', rfl⟩
    · rintro ⟨rfl, hb', rfl⟩
      exact ⟨⟨ha, hb', hc⟩, rfl, rfl, rfl, rfl⟩
  rw [h1, h2]
  ring

private lemma sum_quotient_fiber_eq_card_mul {K : Type} [Field K] [NumberField K] (B C : Finset K) (σ : RationalShadowApproximation K)
    (ω : K × K × K) :
    fiber_card (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) ω =
      #B * σ.reindex_sum_matrix C ω.1 ω.2.2 := by
  have hq : ∀ (s : Setoid K) (x y : K), Quotient.mk s x = Quotient.mk s y ↔ s.r y x :=
    fun s x y => ⟨fun h => Setoid.symm (Quotient.exact h), fun h => Quotient.sound (Setoid.symm h)⟩
  unfold fiber_card RationalShadowApproximation.reindex_sum_matrix
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun p => (p.2.1, p.1, p.2.2)) (fun p => (p.2.1, p.1, p.2.2)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨a, b, c⟩ h
    simp only [mem_coe, mem_filter, mem_product, Prod.mk.injEq, hq] at h ⊢
    exact ⟨h.1.2.1, ⟨⟨h.1.1, h.1.2.2⟩, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  · rintro ⟨b, a, c⟩ h
    simp only [mem_coe, mem_filter, mem_product, Prod.mk.injEq, hq] at h ⊢
    exact ⟨⟨h.2.1.1, h.1, h.2.1.2⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma one_le_fiber_card {Ω β : Type} {s : Finset Ω} (Y : Ω → β) {ω : Ω} (h : ω ∈ s) :
    1 ≤ fiber_card s Y ω :=
  Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨h, rfl⟩⟩

private lemma fiber_card_le_of_imp {Ω β γ : Type} {s t : Finset Ω} (hst : s ⊆ t) (Y : Ω → β) (Z : Ω → γ) (ω : Ω)
    (h : ∀ ω' ∈ s, Y ω' = Y ω → Z ω' = Z ω) : fiber_card s Y ω ≤ fiber_card t Z ω :=
  Finset.card_le_card fun ω' h_loc_10146 => by
    rw [Finset.mem_filter] at h_loc_10146 ⊢
    exact ⟨hst h_loc_10146.1, h ω' h_loc_10146.1 h_loc_10146.2⟩

private lemma fiber_card_eq_of_iff {Ω β γ : Type} {s : Finset Ω} (Y : Ω → β) (Z : Ω → γ) (ω : Ω)
    (h : ∀ ω' ∈ s, Y ω' = Y ω ↔ Z ω' = Z ω) : fiber_card s Y ω = fiber_card s Z ω :=
  congrArg Finset.card (Finset.filter_congr h)

theorem count_1 : Count_1 := by
  unfold Count_1
  intro hE η κ R₀ K _ _ P A B C N n₀ h_arg_12807 L hη h_le_3447 hκ h_loc_17468 hR₀ hA hB hC h_ne_zero_861 analytic_geometry hAN hBN h_le_1955 hR hm h_loc_24055 hsum height_bound_prod
    hres hL hdisj hcover h_le_3117
  have h_loc_19910 : (A ×ˢ B ×ˢ C).Nonempty := hA.product (hB.product hC)
  have h_loc_11690 : (0 : ℝ) < #(A ×ˢ B ×ˢ C) := by exact_mod_cast h_loc_19910.card_pos
  have h_loc_9058 : (#(A ×ˢ B ×ˢ C) : ℝ) = #A * #B * #C := by simp [mul_assoc]
  have h_ne_zero_1198 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have h_lt_849 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have h_lt_213 : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hA.card_pos.trans_le hAN
  have h_le_1119 : (0 : ℝ) < N := by linarith
  set m := Real.log N with h_arg_5314
  have hκη : 0 < κ * η := mul_pos hκ hη
  have h_le_1337 : 60 ≤ κ * η * m := by rw [div_le_iff₀ hκη] at hm; linarith
  have hm0 : 0 < m := by have := div_pos (by norm_num : (0 : ℝ) < 60) hκη; linarith
  have h_mem_1331 : 0 < η * m := mul_pos hη hm0
  set T := Real.exp (η * m) / 10 with h_arg_14208
  have hT : 0 < T := by positivity
  have h_loc_3903 : Real.log T = η * m - Real.log 10 := by
    rw [h_arg_14208, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
  have h_loc_6317 : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have h_loc_19140 : Real.log (10 * R₀) = Real.log 10 + Real.log R₀ := Real.log_mul (by norm_num) h_loc_6317.ne'
  have h_loc_15062 : 0 ≤ Real.log R₀ := Real.log_nonneg (by exact_mod_cast hR₀)
  set δ := η * m - Real.log (10 * R₀) with h_arg_13908
  have hδ : 9 / 10 * (η * m) ≤ δ := by rw [h_arg_13908]; linarith
  have prime_bound_le : 0 < δ := by linarith
  have h_mem_2306 : δ ≤ Real.log T := by rw [h_loc_3903, h_arg_13908, h_loc_19140]; linarith
  have h_loc_10152 : (N : ℝ) ^ (-η) = Real.exp (-(η * m)) := by
    rw [Real.rpow_def_of_pos h_le_1119]; congr 1; ring
  have hmem : ∀ ω ∈ A ×ˢ B ×ˢ C, ω.1 ∈ A ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω h => by simpa using h
  have htop : ∀ x y : K, Quotient.mk (⊤ : Setoid K) x = Quotient.mk ⊤ y := fun _ _ => Quotient.sound trivial
  obtain ⟨h_arg_9614, h_arg_10174⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = fiber_card (A ×ˢ B ×ˢ C) (fun ω => ω.1 + ω.2.1) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨h_arg_10853, h_arg_9274⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = fiber_card (A ×ˢ B ×ˢ C) (fun ω => ω.1 * ω.2.2) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨h_arg_13382, h_arg_8780⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = fiber_card (A ×ˢ B ×ˢ C) (fun ω => (Quotient.mk h_arg_12807 ω.2.2, ω.1 * ω.2.2)) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨h_arg_2987, h_arg_5207⟩ : ∃ f : RationalShadowApproximation K → K × K × K → ℕ, ∀ τ ω,
      f τ ω = fiber_card (τ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P τ.n ω.1)) ω := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h_arg_2308, h_arg_3268⟩ : ∃ f : RationalShadowApproximation K → K × K × K → ℕ, ∀ τ ω,
      f τ ω = fiber_card (τ.A' ×ˢ B ×ˢ C)
        (fun ω => (ω.1 * ω.2.2, Quotient.mk τ.lam ω.1, Quotient.mk τ.mu ω.2.2)) ω := ⟨_, fun _ _ => rfl⟩
  have shear_error_le_max : ∀ g : K × K × K → ℝ, ∑ ω ∈ A ×ˢ B ×ˢ C, g ω = ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, g ω := by
    intro g
    have hU : A ×ˢ B ×ˢ C = L.biUnion fun τ => τ.A' ×ˢ B ×ˢ C := by
      ext ⟨a, b, c⟩
      simp only [mem_product, mem_biUnion]
      rw [← hcover, mem_biUnion]
      constructor
      · rintro ⟨⟨τ, hτ, ha⟩, hb, hc⟩
        exact ⟨τ, hτ, ha, hb, hc⟩
      · rintro ⟨τ, hτ, ha, hb, hc⟩
        exact ⟨⟨τ, hτ, ha⟩, hb, hc⟩
    rw [hU, Finset.sum_biUnion]
    intro τ hτ τ' hτ' eva_108
    exact Finset.disjoint_product.mpr (Or.inl (hdisj hτ hτ' eva_108))
  have hsub : ∀ τ ∈ L, τ.A' ×ˢ B ×ˢ C ⊆ A ×ˢ B ×ˢ C :=
    fun τ hτ => Finset.product_subset_product_left (hL τ hτ).1.1
  have h_loc_6181 : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 1 ≤ h_arg_2987 τ ω ∧ h_arg_2987 τ ω ≤ h_arg_9614 ω := by
    intro τ hτ ω hω
    rw [h_arg_5207, h_arg_10174]
    exact ⟨one_le_fiber_card _ hω, fiber_card_le_of_imp (hsub τ hτ) _ _ ω fun ω' _ h => congrArg Prod.fst h⟩
  have h_le_3831 : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 1 ≤ h_arg_2308 τ ω ∧ h_arg_2308 τ ω ≤ h_arg_10853 ω := by
    intro τ hτ ω hω
    rw [h_arg_3268, h_arg_9274]
    exact ⟨one_le_fiber_card _ hω, fiber_card_le_of_imp (hsub τ hτ) _ _ ω fun ω' _ h => congrArg Prod.fst h⟩
  have h_loc_24891 : ∀ τ ∈ L, τ.rational_shadow_condition_1 P → ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, h_arg_2987 τ ω ≤ #C := by
    intro τ hτ hd ω hω
    obtain ⟨a₀, b₀, c₀⟩ := ω
    obtain ⟨ha, hb, hc⟩ : a₀ ∈ τ.A' ∧ b₀ ∈ B ∧ c₀ ∈ C := by simpa using hω
    rw [h_arg_5207]
    unfold fiber_card
    refine (Finset.card_le_card (?_ : _ ⊆ {a₀} ×ˢ {b₀} ×ˢ C)).trans (by simp)
    rintro ⟨a, b, c⟩ h
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq] at h ⊢
    have idempotent_1 : a = a₀ := hd a h.1.1 a₀ ha h.2.2
    subst idempotent_1
    exact ⟨rfl, add_left_cancel h.2.1, h.1.2.2⟩
  have hrx : ∀ τ ∈ L, ∀ ω, h_arg_2308 τ ω = #B * τ.reindex_sum_matrix C ω.1 ω.2.2 := fun τ _ ω => by
    rw [h_arg_3268, sum_quotient_fiber_eq_card_mul]
  have hstart : (RationalShadowApproximation.exists_nonzero_generators_with_one A n₀ h_arg_12807).local_log_height P B C = (∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (h_arg_9614 ω) +
      Real.log (h_arg_13382 ω) - Real.log #C - Real.log #B)) / #(A ×ˢ B ×ˢ C) := by
    rw [local_log_height_eq_sum P B C _ analytic_geometry]
    simp only [RationalShadowApproximation.exists_nonzero_generators_with_one]
    congr 1
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [h_arg_10174, h_arg_8780, fiber_card_eq_of_iff (fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P n₀ ω.1)) (fun ω => ω.1 + ω.2.1) ω,
      fiber_card_eq_of_iff (fun ω => (ω.1 * ω.2.2, Quotient.mk (⊤ : Setoid K) ω.1, Quotient.mk h_arg_12807 ω.2.2))
        (fun ω => (Quotient.mk h_arg_12807 ω.2.2, ω.1 * ω.2.2)) ω]
    · intro ω' _
      simp only [Prod.mk.injEq, htop ω'.1 ω.1, true_and]
      exact and_comm
    · intro ω' h_loc_10146
      simp only [Prod.mk.injEq, hres ω'.1 (hmem ω' h_loc_10146).1 ω.1 (hmem ω hω).1, and_true]
  have h_mem_411 : ∑ τ ∈ L, (#τ.A' / #A : ℝ) * τ.local_log_height P B C = (∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
      (Real.log (h_arg_2987 τ ω) + Real.log (h_arg_2308 τ ω) - Real.log #C - Real.log #B)) / #(A ×ˢ B ×ˢ C) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [local_log_height_eq_sum P B C τ analytic_geometry]
    simp only [← h_arg_5207, ← h_arg_3268]
    have hA' : (0 : ℝ) < #τ.A' := by exact_mod_cast (hL τ hτ).1.2.1.card_pos
    simp only [card_product, Nat.cast_mul]
    field_simp
  rw [joint_information_eq_log_sum] at h_loc_24055
  simp only [← h_arg_9274, ← h_arg_8780] at h_loc_24055
  have h_loc_21441 : (RationalShadowApproximation.exists_nonzero_generators_with_one A n₀ h_arg_12807).wedge_derivative_formula P B C ≤ 6 * m := by
    have hP := adic_bound_condition_of_nonempty h_loc_19910
    have hb : ∀ {α β : Type} (X : K × K × K → α) (Y : K × K × K → β) (t : Finset α) (M : ℝ),
        (∀ ω ∈ A ×ˢ B ×ˢ C, X ω ∈ t) → (#t : ℝ) ≤ M →
        (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).joint_information X Y ≤ Real.log M := by
      intro α β X Y t M hX hM
      obtain ⟨-, h1, h2, -⟩ := hE (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)) X Y Y hP
      have hsub : (A ×ˢ B ×ˢ C).image X ⊆ t := by
        intro x hx
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
        exact hX ω hω
      have hpos : (0 : ℝ) < #((A ×ˢ B ×ˢ C).image X) := by exact_mod_cast (h_loc_19910.image X).card_pos
      refine h1.trans (h2.trans (Real.log_le_log hpos ?_))
      exact (by exact_mod_cast Finset.card_le_card hsub : (#((A ×ˢ B ×ˢ C).image X) : ℝ) ≤ #t).trans hM
    have h_le_2857 : (#A : ℝ) ≤ N := by exact_mod_cast hAN
    have h_loc_9091 : (#B : ℝ) ≤ N := by exact_mod_cast hBN
    have h_loc_12959 : (#C : ℝ) ≤ N := by exact_mod_cast h_le_1955
    have hAC : (#(A * C) : ℝ) ≤ N * N := by
      calc (#(A * C) : ℝ) ≤ #A * #C := by exact_mod_cast Finset.card_mul_le
        _ ≤ N * N := by gcongr
    have h_loc_10205 : Real.log (N * N) = 2 * m := by rw [Real.log_mul h_le_1119.ne' h_le_1119.ne']; ring
    unfold RationalShadowApproximation.wedge_derivative_formula RationalShadowApproximation.exists_computable_theta_level
    simp only [RationalShadowApproximation.exists_nonzero_generators_with_one]
    have t1 := hb (fun ω => ω.1) (fun ω => exists_surjective_residue_map_1 P n₀ ω.1) A N (fun ω h => (hmem ω h).1) h_le_2857
    have t2 := hb (fun ω => ω.2.1) (fun ω => exists_surjective_residue_map_1 P n₀ ω.2.1) B N (fun ω h => (hmem ω h).2.1) h_loc_9091
    have matrix_submodule_bound_combined := hb (fun ω => ω.1) (fun ω => Quotient.mk (⊤ : Setoid K) ω.1) A N (fun ω h => (hmem ω h).1) h_le_2857
    have integral_base_of_positive_level := hb (fun ω => ω.2.2) (fun ω => Quotient.mk h_arg_12807 ω.2.2) C N (fun ω h => (hmem ω h).2.2) h_loc_12959
    have valuation_of_lie_reduction_1 := hb (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk (Setoid.comap Prod.snd h_arg_12807) (ω.1, ω.2.2)) (A * C)
      (N * N) (fun ω h => Finset.mul_mem_mul (hmem ω h).1 (hmem ω h).2.2) hAC
    rw [h_loc_10205] at valuation_of_lie_reduction_1
    linarith
  have h_le_7961 : (#{ω ∈ A ×ˢ B ×ˢ C | (h_arg_9614 ω : ℝ) ≤ #C * T} : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
    simp only [h_arg_10174]
    refine (card_small_fibers_le _ (A + B) _
      (fun ω hω => Finset.add_mem_add (hmem ω hω).1 (hmem ω hω).2.1) (by positivity)).trans ?_
    rw [h_loc_9058]
    calc (#(A + B) : ℝ) * (#C * T) ≤ (#A * #B * (N : ℝ) ^ (-η)) * (#C * T) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = #A * #B * #C * (Real.exp (-(η * m)) * Real.exp (η * m)) / 10 := by rw [h_loc_10152, h_arg_14208]; ring
      _ = #A * #B * #C / 10 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h_mem_49 : (#{ω ∈ A ×ˢ B ×ˢ C | (h_arg_10853 ω : ℝ) ≤ #B * T} : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
    simp only [h_arg_9274]
    refine (card_small_fibers_le _ (A * C) _
      (fun ω hω => Finset.mul_mem_mul (hmem ω hω).1 (hmem ω hω).2.2) (by positivity)).trans ?_
    rw [h_loc_9058]
    calc (#(A * C) : ℝ) * (#B * T) ≤ (#A * #C * (N : ℝ) ^ (-η)) * (#B * T) :=
          mul_le_mul_of_nonneg_right height_bound_prod (by positivity)
      _ = #A * #B * #C * (Real.exp (-(η * m)) * Real.exp (η * m)) / 10 := by rw [h_loc_10152, h_arg_14208]; ring
      _ = #A * #B * #C / 10 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h_loc_5818 : ∀ {x y : ℕ}, 1 ≤ x → x ≤ y → Real.log x ≤ Real.log y := fun hx hxy =>
    Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hxy)
  have he : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 0 ≤ Real.log (h_arg_9614 ω) - Real.log (h_arg_2987 τ ω) ∧
      0 ≤ Real.log (h_arg_10853 ω) - Real.log (h_arg_2308 τ ω) := fun τ hτ ω hω =>
    ⟨sub_nonneg.mpr (h_loc_5818 (h_loc_6181 τ hτ ω hω).1 (h_loc_6181 τ hτ ω hω).2),
      sub_nonneg.mpr (h_loc_5818 (h_le_3831 τ hτ ω hω).1 (h_le_3831 τ hτ ω hω).2)⟩
  have h_loc_17243 : ∀ τ ∈ L, (#(τ.A' ×ˢ B ×ˢ C) : ℝ) ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
      ((if (h_arg_9614 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) + 2 * (if (h_arg_10853 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
        2 / δ * ((Real.log (h_arg_9614 ω) - Real.log (h_arg_2987 τ ω)) +
          (Real.log (h_arg_10853 ω) - Real.log (h_arg_2308 τ ω)))) := by
    intro τ hτ
    have hg1 : ∀ ω, 0 ≤ (if (h_arg_9614 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) := fun ω => by split_ifs <;> norm_num
    have hg2 : ∀ ω, 0 ≤ (if (h_arg_10853 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) := fun ω => by split_ifs <;> norm_num
    rcases (hL τ hτ).2.2 with hd | hx
    · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      obtain ⟨he1, intertwine_transformed_operator⟩ := he τ hτ ω hω
      have hpos : 0 ≤ 2 / δ * ((Real.log (h_arg_9614 ω) - Real.log (h_arg_2987 τ ω)) +
          (Real.log (h_arg_10853 ω) - Real.log (h_arg_2308 τ ω))) := by positivity
      by_cases h1 : (h_arg_9614 ω : ℝ) ≤ #C * T
      · simp only [h1, ↓reduceIte]
        linarith [hg2 ω]
      · push Not at h1
        have level_ne_one : Real.log (#C * T) < Real.log (h_arg_9614 ω) := Real.log_lt_log (by positivity) h1
        rw [Real.log_mul h_lt_213.ne' hT.ne'] at level_ne_one
        have exc_100 : Real.log (h_arg_2987 τ ω) ≤ Real.log #C := h_loc_5818 (h_loc_6181 τ hτ ω hω).1 (h_loc_24891 τ hτ hd ω hω)
        have h_loc_21446 : δ ≤ (Real.log (h_arg_9614 ω) - Real.log (h_arg_2987 τ ω)) +
            (Real.log (h_arg_10853 ω) - Real.log (h_arg_2308 τ ω)) := by linarith
        have h2 : 2 ≤ 2 / δ * ((Real.log (h_arg_9614 ω) - Real.log (h_arg_2987 τ ω)) +
            (Real.log (h_arg_10853 ω) - Real.log (h_arg_2308 τ ω))) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ prime_bound_le]
          linarith
        linarith [hg1 ω, hg2 ω]
    · have hx' : (#(τ.A' ×ˢ B ×ˢ C) : ℝ) ≤
          2 * #{ω ∈ τ.A' ×ˢ B ×ˢ C | τ.reindex_sum_matrix C ω.1 ω.2.2 < R₀} := by
        rw [card_product, card_product, ← mul_assoc]
        exact_mod_cast hx
      refine hx'.trans ?_
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
      have hnn : ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 0 ≤ 2 * ((if (h_arg_10853 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
          1 / δ * ((Real.log (h_arg_9614 ω) - Real.log (h_arg_2987 τ ω)) +
            (Real.log (h_arg_10853 ω) - Real.log (h_arg_2308 τ ω)))) := fun ω hω => by
        obtain ⟨he1, intertwine_transformed_operator⟩ := he τ hτ ω hω
        have := hg2 ω
        positivity
      calc ∑ ω ∈ τ.A' ×ˢ B ×ˢ C with τ.reindex_sum_matrix C ω.1 ω.2.2 < R₀, 2 * ((1 : ℕ) : ℝ)
          ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C with τ.reindex_sum_matrix C ω.1 ω.2.2 < R₀,
              2 * ((if (h_arg_10853 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
                1 / δ * ((Real.log (h_arg_9614 ω) - Real.log (h_arg_2987 τ ω)) +
                  (Real.log (h_arg_10853 ω) - Real.log (h_arg_2308 τ ω)))) := by
            refine Finset.sum_le_sum fun ω h_loc_10146 => ?_
            obtain ⟨hω, hlt⟩ := Finset.mem_filter.mp h_loc_10146
            obtain ⟨he1, intertwine_transformed_operator⟩ := he τ hτ ω hω
            have hpos : 0 ≤ 1 / δ * ((Real.log (h_arg_9614 ω) - Real.log (h_arg_2987 τ ω)) +
                (Real.log (h_arg_10853 ω) - Real.log (h_arg_2308 τ ω))) := by positivity
            by_cases h2 : (h_arg_10853 ω : ℝ) ≤ #B * T
            · simp only [h2, ↓reduceIte]
              push_cast
              linarith
            · push Not at h2
              have level_ne_one : Real.log (#B * T) < Real.log (h_arg_10853 ω) := Real.log_lt_log (by positivity) h2
              rw [Real.log_mul h_lt_849.ne' hT.ne'] at level_ne_one
              have hlt' : (h_arg_2308 τ ω : ℝ) < #B * R₀ := by
                rw [hrx τ hτ ω]
                push_cast
                exact mul_lt_mul_of_pos_left (by exact_mod_cast hlt) h_lt_849
              have exc_100 : Real.log (h_arg_2308 τ ω) < Real.log (#B * R₀) :=
                Real.log_lt_log (by exact_mod_cast (h_le_3831 τ hτ ω hω).1) hlt'
              rw [Real.log_mul h_lt_849.ne' h_loc_6317.ne'] at exc_100
              have h_loc_21446 : δ ≤ (Real.log (h_arg_9614 ω) - Real.log (h_arg_2987 τ ω)) +
                  (Real.log (h_arg_10853 ω) - Real.log (h_arg_2308 τ ω)) := by
                rw [h_arg_13908, h_loc_19140]
                linarith
              have h3 : 1 ≤ 1 / δ * ((Real.log (h_arg_9614 ω) - Real.log (h_arg_2987 τ ω)) +
                  (Real.log (h_arg_10853 ω) - Real.log (h_arg_2308 τ ω))) := by
                rw [div_mul_eq_mul_div, le_div_iff₀ prime_bound_le]
                linarith
              push_cast
              linarith [hg2 ω]
        _ ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, 2 * ((if (h_arg_10853 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
                1 / δ * ((Real.log (h_arg_9614 ω) - Real.log (h_arg_2987 τ ω)) +
                  (Real.log (h_arg_10853 ω) - Real.log (h_arg_2308 τ ω)))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω hω _ => hnn ω hω
        _ ≤ _ := by
            refine Finset.sum_le_sum fun ω _ => ?_
            rw [mul_add, ← mul_assoc, mul_one_div]
            linarith [hg1 ω]
  have h_loc_19864 : (#(A ×ˢ B ×ˢ C) : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 + 2 * (#(A ×ˢ B ×ˢ C) / 10) +
      2 / δ * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (h_arg_9614 ω) - Real.log (h_arg_2987 τ ω)) +
        (Real.log (h_arg_10853 ω) - Real.log (h_arg_2308 τ ω))) := by
    have h1 : ∑ ω ∈ A ×ˢ B ×ˢ C, (if (h_arg_9614 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
      rw [Finset.sum_boole]
      exact h_le_7961
    have h2 : ∑ ω ∈ A ×ˢ B ×ˢ C, (if (h_arg_10853 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
      rw [Finset.sum_boole]
      exact h_mem_49
    rw [shear_error_le_max] at h1 h2
    calc (#(A ×ˢ B ×ˢ C) : ℝ) = ∑ τ ∈ L, (#(τ.A' ×ˢ B ×ˢ C) : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, shear_error_le_max]
          simp
      _ ≤ _ := Finset.sum_le_sum h_loc_17243
      _ = ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, (if (h_arg_9614 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) +
          2 * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, (if (h_arg_10853 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
          2 / δ * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (h_arg_9614 ω) - Real.log (h_arg_2987 τ ω)) +
            (Real.log (h_arg_10853 ω) - Real.log (h_arg_2308 τ ω))) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ _ := by gcongr
  have h_loc_12097 : ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (h_arg_9614 ω) - Real.log (h_arg_2987 τ ω)) +
        (Real.log (h_arg_10853 ω) - Real.log (h_arg_2308 τ ω))) =
      ∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (h_arg_9614 ω) + Real.log (h_arg_13382 ω) - Real.log #C - Real.log #B) -
      ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
        (Real.log (h_arg_2987 τ ω) + Real.log (h_arg_2308 τ ω) - Real.log #C - Real.log #B) +
      ∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (h_arg_10853 ω) - Real.log (h_arg_13382 ω)) := by
    rw [shear_error_le_max (fun ω => Real.log (h_arg_9614 ω) + Real.log (h_arg_13382 ω) - Real.log #C - Real.log #B),
      shear_error_le_max (fun ω => Real.log (h_arg_10853 ω) - Real.log (h_arg_13382 ω)), ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hstart, h_mem_411] at h_le_3117
  set S := ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (h_arg_9614 ω) - Real.log (h_arg_2987 τ ω)) +
    (Real.log (h_arg_10853 ω) - Real.log (h_arg_2308 τ ω))) with h_loc_17124
  have h_le_4745 : η / 70 * (RationalShadowApproximation.exists_nonzero_generators_with_one A n₀ h_arg_12807).wedge_derivative_formula P B C ≤ η / 70 * (6 * m) :=
    mul_le_mul_of_nonneg_left h_loc_21441 (by positivity)
  have h_le_8457 : S / #(A ×ˢ B ×ˢ C) ≤ η * m / 10 + 4 * Real.log 2 / κ := by
    rw [h_loc_12097, add_div, sub_div]
    linarith
  have hS : S ≤ #(A ×ˢ B ×ˢ C) * (η * m / 10 + 4 * Real.log 2 / κ) := by
    rw [div_le_iff₀ h_loc_11690] at h_le_8457
    linarith
  have h1 : 7 / 10 * #(A ×ˢ B ×ˢ C) ≤ 2 / δ * (#(A ×ˢ B ×ˢ C) * (η * m / 10 + 4 * Real.log 2 / κ)) :=
    (by linarith : 7 / 10 * (#(A ×ˢ B ×ˢ C) : ℝ) ≤ 2 / δ * S).trans
      (mul_le_mul_of_nonneg_left hS (by positivity))
  have h3 : 7 / 10 * δ ≤ 2 * (η * m / 10 + 4 * Real.log 2 / κ) := by
    have h_loc_21736 : (#(A ×ˢ B ×ˢ C) : ℝ) * (7 / 10) ≤
        #(A ×ˢ B ×ˢ C) * (2 * (η * m / 10 + 4 * Real.log 2 / κ) / δ) := by
      calc _ = 7 / 10 * (#(A ×ˢ B ×ˢ C) : ℝ) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    have := le_of_mul_le_mul_left h_loc_21736 h_loc_11690
    rwa [le_div_iff₀ prime_bound_le] at this
  have h5 := mul_le_mul_of_nonneg_right h3 hκ.le
  have abv_100 : 2 * (η * m / 10 + 4 * Real.log 2 / κ) * κ = η * m * κ / 5 + 8 * Real.log 2 := by
    field_simp
    ring
  have h7 : 9 / 10 * (η * m) * κ ≤ δ * κ := mul_le_mul_of_nonneg_right hδ hκ.le
  have h_loc_9582 : κ * η * m = η * m * κ := by ring
  have h_loc_5194 : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
  linarith

end Corollaries_1.SumProduct_1
