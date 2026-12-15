import P.PlaneInterpolationBound_M03148

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {g k d : ℕ}

def tower_transform (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (μ : ℂ) (k : ℕ) (y : ℂ⸨X⸩) (j : Fin k) : ℂ :=
  μ ^ k * (Φ y).coeff (-((j : ℕ) : ℤ))

theorem series_equiv_map_smul (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (c : ℂ) (y : ℂ⸨X⸩) : Φ (c • y) = c • Φ y := by
  rw [← algebra_map_mul_eq_smul, map_mul, AlgEquiv.commutes, algebra_map_mul_eq_smul]

def ordered_family_ring_equiv {C C' : FixedPairDecomposition ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.OrderedFamilyIso C' μ Φ) : C.ring ≃ₐ[ℂ] C'.ring :=
  (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ h.2)

theorem exists_shifted_tower_transform (cl : Bou_101) {C C' : FixedPairDecomposition ℂ g} (hC' : C'.theta_value_entry_nonvanishing) {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}
    (h : C.OrderedFamilyIso C' μ Φ) {φ : C.ring} (hφ : laurent_series_condition k φ.1) : ∃ φ' : C'.ring,
      φ'.1 = shift C' k (tower_transform Φ μ k φ.1) ∧ ordered_family_ring_equiv h φ = (μ : ℂ)⁻¹ ^ k • φ' := by
  refine ⟨(μ : ℂ) ^ k • ordered_family_ring_equiv h φ, ?_,
    by rw [smul_smul, ← mul_pow, inv_mul_cancel₀ μ.ne_zero, one_pow, one_smul]⟩
  have wed_100 : ((μ : ℂ) ^ k • ordered_family_ring_equiv h φ : C'.ring).1 = (μ : ℂ) ^ k • Φ φ.1 := coe_smul_1 _ _
  obtain ⟨h₁, h₂⟩ := h.1 (-k) φ.1 hφ.2
  have h₃ := (cl g ℂ C' hC').2.1 _ ((μ : ℂ) ^ k • ordered_family_ring_equiv h φ).2 k (wed_100 ▸ laurent_order_condition_2.smul _ h₁)
  rw [h₃, wed_100, Finset.sum_range_succ, Finset.sum_range, add_comm, HahnSeries.coeff_smul, h₂, hφ.1]
  simp [shift, tower_transform]

theorem integrally_closed_iff_of_ordered_iso {C C' : FixedPairDecomposition ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.OrderedFamilyIso C' μ Φ) :
    IsIntegrallyClosed C.ring ↔ IsIntegrallyClosed C'.ring := by
  have e := (ordered_family_ring_equiv h).toRingEquiv
  exact ⟨fun _ => .of_equiv e, fun _ => .of_equiv e.symm⟩

theorem plane_coordinate_condition.ordered_family_jet_extension (cl : Bou_101) (sc : GradedScalingLift) {C C' : FixedPairDecomposition ℂ g} (hC : C.theta_value_entry_nonvanishing) (hC' : C'.theta_value_entry_nonvanishing)
    {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.OrderedFamilyIso C' μ Φ) (hk : 0 < k) (hg : 2 * g ≤ k) {a : Fin k → ℂ}
    {a' : Fin (k + 1) → ℂ} {u : GaloisEquivariantPlaneData k d} (hu : plane_coordinate_condition C' (tower_transform Φ μ k (shift C k a))
      (tower_transform Φ μ (k + 1) (shift C (k + 1) a')) u) : plane_coordinate_condition C a a' (u.eval_weighted_homogeneous_scale (μ : ℂ)⁻¹) := by
  intro φ f hφ hf
  have h_measurable_34 : laurent_series_condition k φ.1 := hφ ▸ (cl.exists_subset_shift_of_norm_le hC hg a).elim fun _ h => h.1 ▸ h.2
  have hfm : laurent_series_condition (k + 1) f.1 := hf ▸ (cl.exists_subset_shift_of_norm_le hC (hg.trans k.le_succ) a').elim fun _ h => h.1 ▸ h.2
  obtain ⟨φ', hφ', h_loc_15386⟩ := exists_shifted_tower_transform cl hC' h h_measurable_34
  obtain ⟨f', hf', lie_generators_eq_smul⟩ := exists_shifted_tower_transform cl hC' h hfm
  exact (sc k d _ u (inv_ne_zero μ.ne_zero) hk).2.2 _ _ (ordered_family_ring_equiv h) φ f φ' f' h_measurable_34 hfm h_loc_15386 lie_generators_eq_smul
    (hu φ' f' (hφ ▸ hφ') (hf ▸ hf'))

theorem continuous_on_rescaled_coeff {O : Set ℂ} {C : ℂ → FixedPairDecomposition ℂ g} {Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} {μ : ℂ → ℂ}
    (hΦ : ∀ j l, ContinuousOn (fun s => (Φ s ((C s).f j)).coeff l) O) (hμ : ContinuousOn μ O) (a : Fin k → ℂ)
    (j : Fin k) : ContinuousOn (fun s => tower_transform (Φ s) (μ s) k (shift (C s) k a) j) O := by
  simp only [tower_transform, shift, map_add, map_sum, series_equiv_map_smul, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    HahnSeries.coeff_smul]
  exact (hμ.pow k).mul ((hΦ _ _).add (continuousOn_finsetSum _ fun i _ => (hΦ i _).const_smul (a i)))

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
