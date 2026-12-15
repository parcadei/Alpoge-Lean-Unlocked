module

public import P.ProductTransferLeft_M99404
import P.LimitComparisonOfTendsto_M01027

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

open FiniteMatrixFamilies_1 in
theorem binary_lattice_integral_estimate (F : Flat) {S C : Type} {𝒰 : Filter S} [𝒰.NeBot] {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ)) {u : C → ∀ σ, Moc_101 (𝒜 σ)} (hu : binary_lattice_criterion 𝒰 u) {c₀ : C}
    (h₀ : ∀ᶠ σ in 𝒰, (u c₀ σ).Int_103) {h s : ℝ} (hh : 0 < h) (hs : h < s) {exists_residue_hom derivation_residue_set : FinitelyGeneratedRelAlgClosedBase C Unit}
    (bounded_field_representation : flat_valuation_transfer F 𝒰 h u (fun _ σ => Moc_101.finite_family_of_curried_bounds (𝒜 σ)) exists_residue_hom) (finite_place_sum : flat_valuation_transfer F 𝒰 s u (fun _ σ => Moc_101.finite_family_of_curried_bounds (𝒜 σ)) derivation_residue_set)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    (Fintype.card ρ : ℝ) ≤ derivation_residue_set.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v +
      (Fintype.card ρ : ℝ) ^ (1 - h / s) *
        ((exists_residue_hom.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) -
          exists_residue_hom.N (fun _ : ρ => ⟨(), 0⟩) a v) ^ (h / s) := by
  classical
  have hs0 := hh.trans hs
  have hD : (0 : ℝ) ≤ exists_residue_hom.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) -
      exists_residue_hom.N (fun _ : ρ => ⟨(), 0⟩) a v := by
    have := exists_residue_hom.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
      (Matrix.fromRows 1 0) (by
        rintro (i | r) i' hi
        · obtain rfl : i = i' := not_not.1 fun eva_108 => hi (Matrix.one_apply_ne eva_108)
          exact le_rfl
        · exact absurd rfl hi)
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at this
    exact sub_nonneg.2 (NNReal.coe_le_coe.2 this)
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    exact add_nonneg (NNReal.coe_nonneg _) (mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg hD _))
  refine le_add_mul_rpow_of_forall_gt (div_pos hh hs0) fun p hp => ?_
  have hp0 := hD.trans_lt hp
  have hB := bounded_field_representation (fun _ : ρ => ⟨(), 0⟩) a v
  have hY := bounded_field_representation (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)
  have hBs := finite_place_sum (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v
  have hw : ∀ x : ℝ, s * (h / s * x) = h * x := fun x => by field_simp
  simp only [hw] at hBs
  have hR : Tendsto (fun σ => ∑ i, (u (a i).c σ).inv_product_pos_and_le_inv_mul_pow) 𝒰 (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ => hu (a i).c
  have hG : Tendsto (fun σ => s + Real.pi * ∑ i, (u (a i).c σ).inv_product_pos_and_le_inv_mul_pow) 𝒰 (𝓝 s) := by
    simpa using (hR.const_mul Real.pi).const_add s
  refine log_bound_of_uniform_estimates (hlo_109 := exists_residue_hom.N (fun _ : ρ => ⟨(), 0⟩) a v) hh hs0 (by exact_mod_cast Fintype.card_pos) hp0
    fun n => ?_
  refine le_of_tendsto_of_tendsto (((tendsto_const_nhds.div hG hs0.ne').rexp).mul
    (tendsto_const_nhds.div hG hs0.ne').rexp) (limit_comparison_of_tendsto hh hs0 _ p n hR hG hBs hB) ?_
  filter_upwards [hA, h₀, (hY.sub hB).eventually_lt_const hp] with σ hσ mat_106 hlt
  refine local_matrix_family_estimate F (fun i => (u (a i).c σ).up (h * (a i).h)) v hh hs.le
    (sum_nonneg fun i _ => Moc_101.valuation_cover_nonneg _)
    (fun i => single_le_sum (f := fun i => (u (a i).c σ).inv_product_pos_and_le_inv_mul_pow) (fun i _ => Moc_101.valuation_cover_nonneg _) (mem_univ i)) le_rfl hp0
    (by simp) (by simp) ?_ (sub_lt_iff_lt_add'.1 hlt).le n
  rintro (i | r)
  exacts [Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _, mat_106.2.up (mul_zero h).ge]

end Ari_102.FiniteConfigurations
