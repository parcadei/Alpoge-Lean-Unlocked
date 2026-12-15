module
public import P.RationalUltrascale_M24752
public import P.DistResidueMapLe_M30227
public import P.ConeOfNonnegativeFamily_M90789

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel)

theorem residue_mismatch_triangle {m : ℕ} (E : characteristic_locus → ZMod m) (V V' : characteristic_locus → ℤ) :
    thi_100 (fun ω => E ω ≠ derivation_residue_set m V' ω) ≤ thi_100 (fun ω => E ω ≠ derivation_residue_set m V ω) + thi_100 (fun ω => V ω ≠ V' ω) := by
  unfold thi_100
  calc IntegralFieldRealization.real {ω | E ω ≠ derivation_residue_set m V' ω} ≤ IntegralFieldRealization.real ({ω | E ω ≠ derivation_residue_set m V ω} ∪ {ω | V ω ≠ V' ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        by_contra hc
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc hω
        apply hω
        rw [hc.1]
        simp [derivation_residue_set, hc.2]
    _ ≤ IntegralFieldRealization.real {ω | E ω ≠ derivation_residue_set m V ω} + IntegralFieldRealization.real {ω | V ω ≠ V' ω} := measureReal_union_le _ _

theorem uniformization_coord {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → characteristic_locus → ZMod m}
    (hE : siegel_uniformization_1 fun ω α => E α ω) (α : σ) : siegel_uniformization_1 (E α) := by
  have hb : padic_coefficient_condition fun t : σ → ZMod m => t α := by
    intro c
    have key : ∀ c' : ZMod m, Nat.card {t : σ → ZMod m // t α = c'} = Nat.card {t : σ → ZMod m // t α = c} := by
      intro c'
      apply Nat.card_congr
      exact { toFun := fun t => ⟨t.1 + Pi.single α (c - c'), by simp [t.2]⟩
              invFun := fun t => ⟨t.1 - Pi.single α (c - c'), by simp [t.2]⟩
              left_inv := fun t => by ext; simp
              right_inv := fun t => by ext; simp }
    have hsum : ∑ c' : ZMod m, Nat.card {t : σ → ZMod m // t α = c'} = Fintype.card (σ → ZMod m) := by
      simp only [Nat.card_eq_fintype_card]
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv fun t : σ → ZMod m => t α)
    rw [Finset.sum_congr rfl fun c' _ => key c', Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    rw [← hsum, mul_comm]
  simpa [Function.comp_def] using hE.comp hb

theorem FlatUltrafilterModel.projection_sum_eq_zero_1 (w : FlatUltrafilterModel) {ι : Type} (s : Finset ι) (u : ι → w.A.M.F)
    (h : ∀ i ∈ s, (u i).mul_volume_ball_le_lintegral_of_circle_average = 0) : (prime_power_fiber_scaling_finset_sum s u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  have h' : ∀ i ∈ s.toList, (u i).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun i hi => h i (Finset.mem_toList.mp hi)
  generalize s.toList = l at h'
  induction l with
  | nil => exact Mri_100.projection_eq_zero_of_galois
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [Mri_100.filtration_sum_projection, h' i (by simp), ih fun j hj => h' j (by simp [hj]), add_zero]

theorem finset_sum_character_zero_1 {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type} (s : Finset ι) :
    prime_power_fiber_scaling_finset_sum s (fun _ => (0 : X)) = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, ih, box_zero_eq_top]

theorem Core.map_finset_sum_2 {K : Type} [Field K] {W : NormalizedMeasureAction K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.exi_102 (prime_power_fiber_scaling_finset_sum s u) = prime_power_fiber_scaling_finset_sum s fun i => c.exi_102 (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => exact c.relation_at_zero
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, c.map_pair_add, ih]

theorem joint_observable_of_uniformization {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → characteristic_locus → ZMod m}
    (hE : siegel_uniformization_1 fun ω α => E α ω) : joint_observable_condition E := by
  refine ⟨fun α => (uniformization_coord hE α).1, fun c => ?_⟩
  have h1 : thi_100 (fun ω => ∀ α, E α ω = c α) = 1 / Fintype.card (σ → ZMod m) := by
    rw [← hE.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  rw [h1, Finset.prod_congr rfl fun α _ => (uniformization_coord hE α).2 (c α), Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, one_div_pow]
  push_cast
  rfl

theorem metric_cone_finite_family_bound {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ ι : Type} [DecidableEq σ]
    [DecidableEq ι] {K : Set X} (hK : AdditivePairingCone K) (u : σ → X) (hu : ∀ α, u α ∈ K) (e : ι → σ) :
    ∀ s : Finset ι, (∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) → prime_power_fiber_scaling_finset_sum s (fun i => u (e i)) = prime_power_fiber_scaling_finset_sum (s.image e) u := by
  have hF : ∀ t : Finset σ, PrimeMeasureTheory_1.finite_family_measure_condition t u := fun t => ⟨K, hK, fun i _ => hu i⟩
  have hF' : ∀ t : Finset ι, PrimeMeasureTheory_1.finite_family_measure_condition t (fun i => u (e i)) := fun t => ⟨K, hK, fun i _ => hu _⟩
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp [PrimeMeasureTheory_1.sum_character_empty]
  | insert a s ha ih =>
    intro he
    have lie_bracket_eq_zero_of_ne : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj => he i (by simp [hi]) j (by simp [hj])
    have h_loc_7203 : e a ∉ s.image e := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro j hj h_ne_28
      exact ha ((he j (by simp [hj]) a (by simp) h_ne_28) ▸ hj)
    rw [(hF' _).insert_least_update ha, Finset.image_insert, (hF _).insert_least_update h_loc_7203, ih lie_bracket_eq_zero_of_ne]

theorem finset_difference_induction {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} [DecidableEq σ]
    {K : Set X} (hK : AdditivePairingCone K) (u : σ → X) (hu : ∀ α, u α ∈ K) :
    ∀ (n : ℕ) (t t' : Finset σ), (t \ t').card = n → t' ⊆ t → (∀ i ∈ t, i ∉ t' → u i = 0) →
      prime_power_fiber_scaling_finset_sum t u = prime_power_fiber_scaling_finset_sum t' u := by
  have hF : ∀ t : Finset σ, PrimeMeasureTheory_1.finite_family_measure_condition t u := fun t => ⟨K, hK, fun i _ => hu i⟩
  intro n
  induction n with
  | zero =>
    intro t t' hc hs _
    have h0 : t \ t' = ∅ := Finset.card_eq_zero.mp hc
    have : t = t' := by
      apply le_antisymm _ hs
      intro i hi
      by_contra h
      have : i ∈ t \ t' := Finset.mem_sdiff.mpr ⟨hi, h⟩
      simp [h0] at this
    rw [this]
  | succ n ih =>
    intro t t' hc hs h0
    obtain ⟨a, ha⟩ : (t \ t').Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.mem_sdiff] at ha
    rw [(hF t).erase ha.1, h0 a ha.1 ha.2, zero_box_add_1]
    apply ih
    · rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha)]
      omega
    · intro i hi
      exact Finset.mem_erase.mpr ⟨fun h => ha.2 (h ▸ hi), hs hi⟩
    · intro i hi hi'
      exact h0 i (Finset.mem_of_mem_erase hi) hi'

theorem FlatUltrafilterModel.uniformization_of_coordinate_family {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} [DecidableEq ι]
    (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, nonnegative_function_family_bound n (a α))
    (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : siegel_uniformization_1 fun ω α => E α ω) (s : Finset ι) (e : ι → σ)
    (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) :
    prime_power_fiber_scaling_finset_sum s (fun i => w.con_100 P n (a (e i)) (E (e i))) = prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P n (a α) (E α) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [FlatUltrafilterModel.con_100, dif_pos h7]
    rw [← Core.map_finset_sum_2, ← Core.map_finset_sum_2]
    congr 1
    have h_loc_10509 := uniformization_coord hE
    obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar (joint_observable_of_uniformization hE) (x := fun α => sum_filtration_increments (w.sys P h7) n (a α) (E α))
      fun α => ⟨(com_125.Cone.equivariant_sum_filtration_increments (w.sys P h7) (ha α)).preserved_under_nonneg_shift _ (h_loc_10509 α),
        (com_125.Cone.equivariant_sum_filtration_increments (w.sys P h7) (ha α)).eqv.exists_base_coordinates_of_galois_stable_line (h_loc_10509 α)⟩
    rw [metric_cone_finite_family_bound hK _ hmem e s he]
    symm
    apply finset_difference_induction hK _ hmem _ _ _ rfl (Finset.subset_univ _)
    intro α _ hα
    have hα' : ∀ i ∈ s, e i ≠ α := fun i hi h => hα (Finset.mem_image.mpr ⟨i, hi, h⟩)
    show sum_filtration_increments (w.sys P h7) n (a α) (E α) = 0
    rw [ha0 α hα']
    exact com_125.Cone.sum_filtration_increments_zero_1 (w.sys P h7) (h_loc_10509 α)
  · simp only [FlatUltrafilterModel.con_100, dif_neg h7]
    rw [finset_sum_character_zero_1, finset_sum_character_zero_1]

theorem ultrascale_ratio_lt_four_fifths (sc : RationalUltrascale) :
    (sc.G + sc.G + 2000 * (sc.G + sc.e / 2) * (2 * (sc.G + sc.e / 2) / (sc.e / 4))) /
        (18 * sc.e ^ 2 / (sc.G + sc.e / 2) * sc.ω.Λ) < 4 / 5 := by
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have he := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 / 100 := sc.linear_count_le_log_cube.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hΛ := sc.bound_trans_eq
  set G := sc.G
  set e := sc.e
  set Λ := sc.ω.Λ
  have hG : 100 ≤ G := hT.trans hle_120
  have hS : 0 < G + e / 2 := by linarith
  have hS2 : G + e / 2 ≤ 2 * G := by linarith
  have h_le_6996 : G ^ 20 ≤ e ^ 3 * Λ := by
    have h1 : G ^ 20 = e ^ 20 * (G / e) ^ 20 := by field_simp
    have h2 : e ^ 20 ≤ e ^ 3 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    have h_le_3902 : 0 ≤ Λ := le_trans (by positivity) hΛ
    calc G ^ 20 = e ^ 20 * (G / e) ^ 20 := h1
      _ ≤ e ^ 3 * Λ := mul_le_mul h2 hΛ (by positivity) (by positivity)
  have h_loc_19106 : (10 : ℝ) ^ 34 ≤ G ^ 17 := by
    calc (10 : ℝ) ^ 34 = 100 ^ 17 := by norm_num
      _ ≤ G ^ 17 := pow_le_pow_left₀ (by norm_num) hG 17
  have hden : 0 < 18 * e ^ 2 / (G + e / 2) * Λ := by
    have : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
    positivity
  rw [div_lt_iff₀ hden]
  have hnum : (G + G + 2000 * (G + e / 2) * (2 * (G + e / 2) / (e / 4))) * (G + e / 2) ≤ 128004 * G ^ 3 / e := by
    have h_loc_9582 : 2 * (G + e / 2) / (e / 4) = 8 * (G + e / 2) / e := by field_simp; ring
    rw [h_loc_9582]
    have h_loc_10555 : 2 * G ≤ 2 * G ^ 2 / e := by
      rw [le_div_iff₀ he]; nlinarith
    have : 2000 * (G + e / 2) * (8 * (G + e / 2) / e) ≤ 64000 * G ^ 2 / e := by
      rw [show 2000 * (G + e / 2) * (8 * (G + e / 2) / e) = 16000 * (G + e / 2) ^ 2 / e by ring]
      apply div_le_div_of_nonneg_right _ he.le
      nlinarith
    calc (G + G + 2000 * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2)
        ≤ (2 * G ^ 2 / e + 64000 * G ^ 2 / e) * (2 * G) := by
          apply mul_le_mul _ hS2 hS.le (by positivity); linarith
      _ = 128004 * G ^ 3 / e := by ring
  have hrhs : 128004 * G ^ 3 / e < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) := by
    rw [show 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) = 72 / 5 * e ^ 2 * Λ by field_simp; ring]
    rw [div_lt_iff₀ he]
    have : 128004 * G ^ 3 < 72 / 5 * G ^ 20 := by
      have h3 : 0 < G ^ 3 := by positivity
      have : G ^ 20 = G ^ 3 * G ^ 17 := by ring
      rw [this]; nlinarith
    nlinarith
  have h_lt_1189 := hS
  calc (G + G + 2000 * (G + e / 2) * (2 * (G + e / 2) / (e / 4)))
      = (G + G + 2000 * (G + e / 2) * (2 * (G + e / 2) / (e / 4))) * (G + e / 2) / (G + e / 2) := by
        field_simp
    _ < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) := by
        rw [div_lt_iff₀ h_lt_1189]; linarith

end com_125
