module

public import P.FgAdjoinAndIsTranscendenceBasis_M41338

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open int_102
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem lie_restriction_smul_le (c : K) (f : M.toint_102.admissible_endomorphisms) : res_100 (c • f) ≤ res_100 f := Sub.transform_smul_le c f ⊤

theorem zero_image_eq_bot : res_100 (0 : M.toint_102.admissible_endomorphisms) = ⊥ := Sub.transform_zero ⊤

namespace Stab
variable {S : M.Sub Unit}

theorem top (f : M.toint_102.admissible_endomorphisms) : Stab f ⊤ := le_top

theorem box_parametrization_bot (f : M.toint_102.admissible_endomorphisms) : Stab f ⊥ := (Sub.transform_submodule_bot f).le

theorem coordinate_dichotomy_eq_of_same_class {u : M.toint_102.admissible_endomorphismsˣ} (h : Stab u.1 S) : S.transform_submodule u.1 = S :=
  Fin_101.eq_of_le_of_rank_ge h (eventually_bounded_unit_ratio u S).ge

theorem exi_104 {u : M.toint_102.admissible_endomorphismsˣ} (h : Stab u.1 S) : Stab (u⁻¹).1 S := by
  unfold Stab
  nth_rw 1 [← h.coordinate_dichotomy_eq_of_same_class]
  rw [← Sub.transform_submodule_mul, Units.inv_mul, Sub.transform_submodule_one]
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
  G.ext_of_projections fun a => G.ext_of_mul_proj_eq (h a)

theorem diagonal_mul_block_left (φ : ℤ → K) (f : M.toint_102.admissible_endomorphisms) (a b : ℤ) :
    G.π a * (G.fif_100 φ * f) * G.π b = φ a • (G.π a * f * G.π b) := by
  rw [← mul_assoc, G.projection_mul_spectral_sum, smul_mul_assoc, smul_mul_assoc]

theorem diagonal_mul_block_right (φ : ℤ → K) (f : M.toint_102.admissible_endomorphisms) (a b : ℤ) :
    G.π a * (f * G.fif_100 φ) * G.π b = φ b • (G.π a * f * G.π b) := by
  rw [mul_assoc, mul_assoc, G.spectral_sum_mul_projection, mul_smul_comm, mul_smul_comm, mul_assoc]

theorem mul_eq_sum_support_product (s : Finset ℤ) (h : ∀ m ∉ s, f * G.π m = 0 ∨ G.π m * g = 0) :
    f * g = ∑ m ∈ s, f * G.π m * g := by
  classical
  let χ : ℤ → K := fun m => if f * G.π m = 0 then 0 else 1
  have hχ : ∀ m, χ m • (f * G.π m) = f * G.π m := fun m => by
    by_cases hm : f * G.π m = 0 <;> simp [χ, hm]
  have h₁ : f = f * G.fif_100 χ := G.ext_of_mul_proj_eq fun m => by rw [mul_assoc, G.spectral_sum_mul_projection, mul_smul_comm, hχ]
  have h₂ : G.fif_100 χ * g = ∑ m ∈ s, χ m • (G.π m * g) := G.ext_of_projections fun k => by
    simp only [← mul_assoc, G.projection_mul_spectral_sum, Finset.mul_sum, mul_smul_comm, G.graded_projection_mul, smul_mul_assoc, ite_mul,
      zero_mul, smul_ite, smul_zero, Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rcases h k hk with h₀ | h₀ <;> simp [χ, h₀]
  calc f * g = f * (G.fif_100 χ * g) := by rw [← mul_assoc, ← h₁]
    _ = _ := by
      rw [h₂, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m      _ => by rw [mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, hχ]

theorem projection_intertwine_of_injective {σ : ℤ → ℤ} (h : ∀ a b, a ≠ σ b → G.π a * f * G.π b = 0) (hσ : Function.Injective σ)
    (b : ℤ) : f * G.π b = G.π (σ b) * f := by
  refine G.eq_of_projection_mul_eq fun a c => ?_
  rw [mul_assoc, mul_assoc, G.graded_projection_mul, ← mul_assoc (G.π a) (G.π (σ b)), G.graded_projection_mul]
  by_cases hb : b = c
  · subst hb
    by_cases ha : a = σ b
    · simp [ha, mul_assoc]
    · simp [ha, ← mul_assoc, h a b ha]
  · by_cases ha : a = σ b
    · simp [ha, hb, h _ c (hσ.ne hb)]
    · simp [ha, hb]

def one_le_valuation_of_integral_ratios (s : Set ℤ) : M.Sub Unit := ⨆ l ∈ s, res_100 (G.π l)

theorem upper_contribution_eq_closed_tail (i : ℤ) : G.finrank_le_sum_local_contributions i = G.one_le_valuation_of_integral_ratios (Set.Ici i) := rfl

theorem lower_contribution_eq_open_head (i : ℤ) : G.weight_lt_of_boundary_bound i = G.one_le_valuation_of_integral_ratios (Set.Iio i) := rfl

theorem transform_eq_sup_projected_images (f : M.toint_102.admissible_endomorphisms) (s : Set ℤ) : (G.one_le_valuation_of_integral_ratios s).transform_submodule f = ⨆ l ∈ s, res_100 (f * G.π l) := by
  simp only [one_le_valuation_of_integral_ratios, Fin_101.transform_i_sup, im_real_matrix_mul]

theorem representation_le_of_mem {s : Set ℤ} {l : ℤ} (h : l ∈ s) : res_100 (G.π l) ≤ G.one_le_valuation_of_integral_ratios s :=
  le_iSup₂ (f := fun l (_ : l ∈ s) => res_100 (G.π l)) l h

theorem restriction_le_iff_vanishes_off {s : Set ℤ} : res_100 f ≤ G.one_le_valuation_of_integral_ratios s ↔ ∀ a ∉ s, G.π a * f = 0 := by
  have eval_sum_elim_eq_algebra_map_mul : ∀ a, G.π a * (G.thi_100 s * f) = s.indicator (1 : ℤ → K) a • (G.π a * f) := fun a => by
    rw [← mul_assoc, thi_100, G.projection_mul_spectral_sum, smul_mul_assoc]
  rw [one_le_valuation_of_integral_ratios, ← G.dis_114, support_le_iff_idempotent_mul_eq (G.frame_matrix_idempotent s)]
  refine ⟨fun h a ha => ?_, fun h => G.ext_of_projections fun a => ?_⟩
  · rw [← h, eval_sum_elim_eq_algebra_map_mul, Set.indicator_of_notMem ha, zero_smul]
  · by_cases ha : a ∈ s <;> simp [eval_sum_elim_eq_algebra_map_mul, ha, h a]

theorem transform_submodule_le_iff_blocks_zero {s t : Set ℤ} :
    (G.one_le_valuation_of_integral_ratios s).transform_submodule f ≤ G.one_le_valuation_of_integral_ratios t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a * f * G.π b = 0 := by
  simp only [G.transform_eq_sup_projected_images, iSup_le_iff, G.restriction_le_iff_vanishes_off, mul_assoc]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

theorem filtered_map_le_iff_blocks_vanish {i j : ℤ} :
    (G.finrank_le_sum_local_contributions i).transform_submodule f ≤ G.finrank_le_sum_local_contributions j ↔ ∀ a < j, ∀ b ≥ i, G.π a * f * G.π b = 0 := by
  simp only [upper_contribution_eq_closed_tail, transform_submodule_le_iff_blocks_zero, Set.mem_Ici, not_le, ge_iff_le]

theorem map_submodule_le_iff_blocks_vanish {i j : ℤ} :
    (G.weight_lt_of_boundary_bound i).transform_submodule f ≤ G.weight_lt_of_boundary_bound j ↔ ∀ a ≥ j, ∀ b < i, G.π a * f * G.π b = 0 := by
  simp only [lower_contribution_eq_open_head, transform_submodule_le_iff_blocks_zero, Set.mem_Iio, not_lt, ge_iff_le]

theorem integer_family_stable (φ : ℤ → K) (s : Set ℤ) : Stab (G.fif_100 φ) (G.one_le_valuation_of_integral_ratios s) :=
  G.transform_submodule_le_iff_blocks_zero.2 fun a ha b hb => by
    rw [G.projection_mul_spectral_sum, smul_mul_assoc, G.ske_100 a b (by rintro rfl; exact ha hb), smul_zero]

def EquivariantThetaMap (g : M.toint_102.admissible_endomorphisms) : Prop := ∀ a b, a ≤ b → G.π a * g * G.π b = G.π a * G.π b

variable {G}

theorem transform_submodule_le_succ : G.EquivariantThetaMap g ↔ ∀ i, (G.finrank_le_sum_local_contributions i).transform_submodule (g - 1) ≤ G.finrank_le_sum_local_contributions (i + 1) := by
  simp only [filtered_map_le_iff_blocks_vanish, mul_sub, sub_mul, mul_one, sub_eq_zero]
  exact ⟨fun h i a ha b hb => h a b (by omega), fun h a b hab => h b a (by omega) b le_rfl⟩

theorem EquivariantThetaMap.trace_span_of_paired_scalars (h : G.EquivariantThetaMap g) (i : ℤ) : Stab g (G.finrank_le_sum_local_contributions i) :=
  G.filtered_map_le_iff_blocks_vanish.2 fun a ha b hb => by rw [h a b (by omega), G.ske_100 a b (by omega)]

theorem EquivariantThetaMap.mul (hf : G.EquivariantThetaMap f) (hg : G.EquivariantThetaMap g) : G.EquivariantThetaMap (f * g) := by
  refine transform_submodule_le_succ.2 fun i => ?_
  rw [show f * g - 1 = (f - 1) * g + (g - 1) by noncomm_ring]
  refine (Sub.transform_add_le_sup _ _ _).trans (sup_le ?_ (transform_submodule_le_succ.1 hg i))
  rw [Sub.transform_submodule_mul]
  exact (Sub.transform_submodule_mono _ (hg.trace_span_of_paired_scalars i)).trans (transform_submodule_le_succ.1 hf i)

theorem EquivariantThetaMap.eq_one_of_frame_mul_eq (h : G.EquivariantThetaMap g) (h' : ∀ i, Stab g (G.weight_lt_of_boundary_bound i)) : g = 1 := by
  refine G.eq_of_projection_mul_eq fun a b => ?_
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [G.map_submodule_le_iff_blocks_vanish.1 (h' a) a le_rfl b hab, G.ske_100 a b hab.ne']
end SquareSummableGrading
end Ari_102.PrimeLocalAnalysis
