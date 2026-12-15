module
public import P.FgAdjoinAndIsTranscendenceBasis_M41338

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open int_102
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem lie_restriction_smul_le (c : K) (f : M.toint_102.admissible_endomorphisms) : res_100 (c • f) ≤ res_100 f := int_102.Sub.transform_smul_le c f ⊤
theorem zero_image_eq_bot : res_100 (0 : M.toint_102.admissible_endomorphisms) = ⊥ := support_eq_bot_iff_1.2 rfl

namespace Stab
variable {S : M.Sub Unit}

theorem top (f : M.toint_102.admissible_endomorphisms) : Stab f ⊤ := le_top
theorem box_parametrization_bot (f : M.toint_102.admissible_endomorphisms) : Stab f ⊥ := (int_102.Sub.transform_submodule_bot f).le

theorem coordinate_dichotomy_eq_of_same_class {u : M.toint_102.admissible_endomorphismsˣ} (h : Stab u.1 S) : S.transform_submodule u.1 = S :=
  Fin_101.eq_of_le_of_rank_ge h (eventually_bounded_unit_ratio u S).ge

theorem exi_104 {u : M.toint_102.admissible_endomorphismsˣ} (h : Stab u.1 S) : Stab (u⁻¹).1 S :=
  ((congrArg (fun T => T.transform_submodule (u⁻¹).1) (coordinate_dichotomy_eq_of_same_class h)).symm.trans (int_102.Sub.transform_inverse_cancel u S)).le
end Stab

def stabilizer_subalgebra (S : M.Sub Unit) : Subalgebra K M.toint_102.admissible_endomorphisms where
  carrier := {f | Stab f S}
  mul_mem' := Stab.mul
  add_mem' := Stab.add
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.tendsto_of_flat_valuation_transfer S).smul c

namespace SquareSummableGrading
variable (G : SquareSummableGrading M) {f g : M.toint_102.admissible_endomorphisms}

theorem eq_of_projection_mul_eq (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.ext_of_projections fun a => G.ext_of_mul_proj_eq fun b => h a b

theorem diagonal_mul_block_left (φ : ℤ → K) (f : M.toint_102.admissible_endomorphisms) (a b : ℤ) :
    G.π a * (G.fif_100 φ * f) * G.π b = φ a • (G.π a * f * G.π b) := by
  rw [← mul_assoc, G.projection_mul_spectral_sum, smul_mul_assoc, smul_mul_assoc]

theorem diagonal_mul_block_right (φ : ℤ → K) (f : M.toint_102.admissible_endomorphisms) (a b : ℤ) :
    G.π a * (f * G.fif_100 φ) * G.π b = φ b • (G.π a * f * G.π b) := by
  rw [← mul_assoc, mul_assoc _ (G.fif_100 φ), G.spectral_sum_mul_projection, mul_smul_comm]

theorem mul_eq_sum_support_product (s : Finset ℤ) (h : ∀ m ∉ s, f * G.π m = 0 ∨ G.π m * g = 0) :
    f * g = ∑ m ∈ s, f * G.π m * g := by
  have zero : ∀ m ∉ s, f * G.π m * g = 0 := fun m hm =>
    (h m hm).elim (fun h => by rw [h, zero_mul]) fun h => by rw [mul_assoc, h, mul_zero]
  rw [← sub_eq_zero]
  refine eq_zero_of_eventual_rank_bound G.tendsto_projection_remainder ((Filter.eventually_ge_atTop s).mono fun t ht => ?_)
  have : f * g - ∑ m ∈ s, f * G.π m * g = f * (1 - ∑ i ∈ t, G.π i) * g := by
    rw [Finset.sum_subset ht fun m _ hm => zero m hm, mul_sub, sub_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
  exact this ▸ (Fin_101.rank_mul_le_both _ _).1.trans (Fin_101.rank_mul_le_both _ _).2

theorem projection_intertwine_of_injective {σ : ℤ → ℤ} (h : ∀ a b, a ≠ σ b → G.π a * f * G.π b = 0) (hσ : Function.Injective σ)
    (b : ℤ) : f * G.π b = G.π (σ b) * f := G.ext_of_projections fun a => by
  rw [← mul_assoc, ← mul_assoc, G.graded_projection_mul]
  split_ifs with ha
  · subst ha
    refine G.ext_of_mul_proj_eq fun c => ?_
    by_cases hc : c = b
    · rw [hc, mul_assoc _ (G.π b), G.idem]
    · rw [mul_assoc _ (G.π b), G.ske_100 b c (Ne.symm hc), mul_zero, h (σ b) c fun e => hc (hσ e).symm]
  · rw [zero_mul]
    exact h a b ha

def one_le_valuation_of_integral_ratios (s : Set ℤ) : M.Sub Unit := ⨆ l ∈ s, res_100 (G.π l)
theorem upper_contribution_eq_closed_tail (i : ℤ) : G.finrank_le_sum_local_contributions i = G.one_le_valuation_of_integral_ratios (Set.Ici i) := rfl
theorem lower_contribution_eq_open_head (i : ℤ) : G.weight_lt_of_boundary_bound i = G.one_le_valuation_of_integral_ratios (Set.Iio i) := rfl
theorem transform_eq_sup_projected_images (f : M.toint_102.admissible_endomorphisms) (s : Set ℤ) : (G.one_le_valuation_of_integral_ratios s).transform_submodule f = ⨆ l ∈ s, res_100 (f * G.π l) := by
  rw [one_le_valuation_of_integral_ratios, ← G.dis_114, G.transform_projection_eq_supremum]

theorem representation_le_of_mem {s : Set ℤ} {l : ℤ} (h : l ∈ s) : res_100 (G.π l) ≤ G.one_le_valuation_of_integral_ratios s := le_iSup₂_of_le l h le_rfl
theorem restriction_le_iff_vanishes_off {s : Set ℤ} : res_100 f ≤ G.one_le_valuation_of_integral_ratios s ↔ ∀ a ∉ s, G.π a * f = 0 := by
  refine ⟨fun h a ha => ?_, fun h => ?_⟩
  · rw [← support_eq_bot_iff_1, im_real_matrix_mul, ← le_bot_iff]
    refine (int_102.Sub.transform_submodule_mono _ h).trans ?_
    rw [G.transform_eq_sup_projected_images]
    exact iSup₂_le fun l hl => le_of_eq (by rw [G.ske_100 a l (ne_of_mem_of_not_mem hl ha).symm, zero_image_eq_bot])
  · rw [one_le_valuation_of_integral_ratios, ← G.dis_114, support_le_iff_idempotent_mul_eq (G.frame_matrix_idempotent s)]
    refine G.ext_of_projections fun a => ?_
    rw [← mul_assoc, thi_100, projection_mul_spectral_sum]
    by_cases ha : a ∈ s
    · rw [Set.indicator_of_mem ha, Pi.one_apply, one_smul]
    · rw [Set.indicator_of_notMem ha, zero_smul, zero_mul, h a ha]

theorem transform_submodule_le_iff_blocks_zero {s t : Set ℤ} :
    (G.one_le_valuation_of_integral_ratios s).transform_submodule f ≤ G.one_le_valuation_of_integral_ratios t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a * f * G.π b = 0 := by
  rw [G.transform_eq_sup_projected_images, iSup₂_le_iff]
  simp only [G.restriction_le_iff_vanishes_off, ← mul_assoc]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

theorem filtered_map_le_iff_blocks_vanish {i j : ℤ} :
    (G.finrank_le_sum_local_contributions i).transform_submodule f ≤ G.finrank_le_sum_local_contributions j ↔ ∀ a < j, ∀ b ≥ i, G.π a * f * G.π b = 0 := by
  rw [G.upper_contribution_eq_closed_tail i, G.upper_contribution_eq_closed_tail j, transform_submodule_le_iff_blocks_zero]
  simp only [Set.mem_Ici, not_le, ge_iff_le]

theorem map_submodule_le_iff_blocks_vanish {i j : ℤ} :
    (G.weight_lt_of_boundary_bound i).transform_submodule f ≤ G.weight_lt_of_boundary_bound j ↔ ∀ a ≥ j, ∀ b < i, G.π a * f * G.π b = 0 := by
  rw [G.lower_contribution_eq_open_head i, G.lower_contribution_eq_open_head j, transform_submodule_le_iff_blocks_zero]
  simp only [Set.mem_Iio, not_lt, ge_iff_le]

theorem integer_family_stable (φ : ℤ → K) (s : Set ℤ) : Stab (G.fif_100 φ) (G.one_le_valuation_of_integral_ratios s) := by
  refine G.sta_104 (fun i => ?_) φ
  rw [Stab, G.transform_eq_sup_projected_images]
  refine iSup₂_le fun l hl => ?_
  rw [G.graded_projection_mul]
  split_ifs with h
  · exact G.representation_le_of_mem (by rwa [h])
  · rw [zero_image_eq_bot]
    exact bot_le

def EquivariantThetaMap (g : M.toint_102.admissible_endomorphisms) : Prop := ∀ a b, a ≤ b → G.π a * g * G.π b = G.π a * G.π b

variable {G}

theorem transform_submodule_le_succ : G.EquivariantThetaMap g ↔ ∀ i, (G.finrank_le_sum_local_contributions i).transform_submodule (g - 1) ≤ G.finrank_le_sum_local_contributions (i + 1) := by
  simp only [EquivariantThetaMap, filtered_map_le_iff_blocks_vanish, mul_sub, sub_mul, mul_one, sub_eq_zero]
  exact ⟨fun h i a ha b hb => h a b (by omega), fun h a b hab => h b a (by omega) b le_rfl⟩

theorem EquivariantThetaMap.trace_span_of_paired_scalars (h : G.EquivariantThetaMap g) (i : ℤ) : Stab g (G.finrank_le_sum_local_contributions i) :=
  G.filtered_map_le_iff_blocks_vanish.2 fun a ha b hb => by rw [h a b (by omega), G.ske_100 a b (by omega)]

theorem EquivariantThetaMap.mul (hf : G.EquivariantThetaMap f) (hg : G.EquivariantThetaMap g) : G.EquivariantThetaMap (f * g) := by
  intro a b hab
  have key : G.π a * (f * g) * G.π b = ∑ m ∈ Finset.Icc b a, G.π a * f * G.π m * (g * G.π b) := by
    rw [← mul_assoc, mul_assoc _ g]
    refine G.mul_eq_sum_support_product _ fun m hm => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hm | hm
    · exact .inr (by rw [← mul_assoc, hg m b (by omega), G.ske_100 m b (by omega)])
    · exact .inl (by rw [hf a m (by omega), G.ske_100 a m (by omega)])
  rw [key]
  rcases hab.lt_or_eq with hab | rfl
  · rw [Finset.Icc_eq_empty_of_lt hab, Finset.sum_empty, G.ske_100 a b hab.ne]
  · rw [Finset.Icc_self, Finset.sum_singleton, hf a a le_rfl, G.idem, ← mul_assoc, hg a a le_rfl, G.idem]

theorem EquivariantThetaMap.eq_one_of_frame_mul_eq (h : G.EquivariantThetaMap g) (h' : ∀ i, Stab g (G.weight_lt_of_boundary_bound i)) : g = 1 := G.eq_of_projection_mul_eq fun a b => by
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [G.map_submodule_le_iff_blocks_vanish.1 (h' a) a le_rfl b hab, G.ske_100 a b hab.ne']
end SquareSummableGrading
end Ari_102.PrimeLocalAnalysis
