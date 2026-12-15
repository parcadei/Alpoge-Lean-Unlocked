import P.SmoothDiscriminantChart_M02967
import P.IntegralFrameRootEstimate_M87253

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : GaloisEquivariantPlaneData k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}


theorem exists_dual_tangent_polynomial (hL : EquivariantRadialContraction) (hF : differential_field_condition) (hG : number_field_subfield_condition) {γ : ℕ} (hB : laurent_subalgebra_condition B γ) (hk : 0 < k)
    (hφ : laurent_series_condition k φ.1) (hf : laurent_series_condition (k + 1) f.1) (he : alg_hom_eq_of_separable_pow u.1 φ f = 0) (hN : IsIntegrallyClosed B)
    (hb : Dua_100 φ b) : ∃ (Δ : MvPolynomial (Fin 1) ℂ) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), SmoothDiscriminantChart φ f b u Δ x := by
  obtain ⟨Δ, x, hs, exists_weighted_homogeneous_monic_relation, hx, -, hreg⟩ := hG B γ k d φ f u hB hk hφ hf he hN
  have H := smooth_coordinates_of_local_inverse hF hB hk hφ hf he hb hx
  refine ⟨Δ, x, H, hs, fun ξ => ⟨fun h => ?_, fun h => ?_⟩, hreg⟩
  · have hn := (hL.analytic_family_specialization_1 1 _ _ hs).2.1 ξ h
    rw [zero_locus_eq_singleton_fiber, exists_weighted_homogeneous_monic_relation] at hn
    obtain ⟨z, hz⟩ := nonempty_of_ncard_ne_zero (hn.trans_gt hk).ne'
    exact hz.1 ▸ hz.2.1
  · obtain ⟨w, hw⟩ := nonempty_of_ncard_ne_zero ((H.homogeneous_system_ncard h).trans_gt hk).ne'
    obtain ⟨z, hz, -⟩ := (H.smooth_local_coordinate_fiber_condition h).surjOn hw
    have hz' : z ∈ (exists_bounded_integer_arrays u Δ).exists_nearby_value_with_bounded_finset ξ := zero_locus_eq_singleton_fiber u Δ ξ ▸ hz
    exact hz'.2 ▸ hs.2.1 z hz'.1

theorem SmoothDiscriminantChart.finrank_adjoin_le_card_of_galois_labels (H : SmoothDiscriminantChart φ f b u Δ x) (hL : EquivariantRadialContraction) : (exists_bounded_integer_arrays u Δ).finrank_adjoin_le_card_of_galois_labels = k := by
  obtain ⟨T, hT⟩ := H.cofinite.exists
  rw [← (hL.analytic_family_specialization_1 1 _ _ H.eventually_transfer_to_alg_closed_fields).2.1 (fun _ => T) ((H.binary_witt_polynomials _).2 hT), zero_locus_eq_singleton_fiber, (H.smooth_local_coordinate_fiber_condition hT).ncard_eq,
    H.homogeneous_system_ncard hT]

private theorem SmoothDiscriminantChart.analytic_order_of_discriminant (H : SmoothDiscriminantChart φ f b u Δ x) (hE : analytic_order_by_discriminant_vanishing) {l : ℕ}
    {β' : Fin l → Option ℂ} {e : Fin l → ℕ} {σ : Fin l → ℂ → ℂ × ℂ} {r : ℝ} (h : (exists_bounded_integer_arrays u Δ).boundary_chart_condition β' e σ r) (β : ℂ) :
    u.analytic_order_condition_2 β (if MvPolynomial.eval (fun _ => β) Δ = 0 then Finset.card {i | β' i = some β} else k) := by
  refine hE k d u _ (exists_bounded_integer_arrays u Δ) Prod.snd l β' e σ r H.pos H.eventually_transfer_to_alg_closed_fields h continuousOn_snd
    (H.cofinite.mono fun T hT => ?_) β
  rw [zero_locus_eq_singleton_fiber]
  exact ((H.bijOn T hT).comp (H.smooth_local_coordinate_fiber_condition hT)).congr fun z hz => (H.point z ⟨mem_univ _, hz.2⟩).2

private theorem meromorphic_branch_at_discriminant_root {X ι : Type} [TopologicalSpace X] {C : BoundaryClosedFlags X 1} {β' : ι → Option ℂ} {e : ι → ℕ}
    {σ : ι → ℂ → X} {r : ℝ} (h : C.boundary_chart_condition β' e σ r) {β : ℂ} (hβ : MvPolynomial.eval (fun _ => β) C.Δ = 0) {i : ι}
    {s : ℂ} (hs : s ∈ meromorphic_domain (e i) r) (hz : C.p (σ i s) 0 ∈ ball β r) : β' i = some β := by
  obtain ⟨-, hb, -, hp⟩ := h.2.2.1 i
  rw [(hp s hs).2, mem_ball_iff_norm] at hz
  obtain ⟨h₁, h₂⟩ := h.2.1 β hβ
  cases hi : β' i with
  | none =>
    rw [hi] at hz
    have h₃ : r⁻¹ < ‖(s ^ e i)⁻¹‖ := by
      rw [norm_inv, norm_pow]
      exact inv_strictAnti₀ (pow_pos (norm_pos_iff.2 hs.1) _) hs.2
    simp only [meromorphic_factor, Option.elim] at hz
    linarith [norm_le_norm_add_norm_sub' (s ^ e i)⁻¹ β]
  | some c =>
    rw [hi] at hz
    by_contra eva_108
    have h₃ := h₂ c (hb c hi) fun h => eva_108 (congrArg some h)
    have h₄ := norm_sub_le (c + s ^ e i - β) (s ^ e i)
    rw [add_sub_right_comm, add_sub_cancel_right, ← add_sub_right_comm, norm_pow] at h₄
    simp only [meromorphic_factor, Option.elim] at hz
    linarith [hs.2]

theorem SmoothDiscriminantChart.analytic_order_of_separable (H : SmoothDiscriminantChart φ f b u Δ x) (hL : EquivariantRadialContraction) (hE : analytic_order_by_discriminant_vanishing) {β : ℂ}
    (hβ : (u.F β).Separable) : u.analytic_order_condition_2 β k := by
  obtain ⟨l, β', e, σ, r, h⟩ := hL.level_seven_fiber_relations _ _ H.eventually_transfer_to_alg_closed_fields
  simpa only [ite_eq_right ((H.binary_witt_polynomials fun _ => β).2 hβ)] using H.analytic_order_of_discriminant hE h β

private theorem SmoothDiscriminantChart.ramified_branch_of_discriminant_zero (H : SmoothDiscriminantChart φ f b u Δ x) (hL : EquivariantRadialContraction) {l : ℕ} {β' : Fin l → Option ℂ}
    {e : Fin l → ℕ} {σ : Fin l → ℂ → ℂ × ℂ} {r : ℝ} (h : (exists_bounded_integer_arrays u Δ).boundary_chart_condition β' e σ r) {β : ℂ}
    (h0 : MvPolynomial.eval (fun _ => β) Δ = 0) :
    RamifiedBranchData u Δ β (fun i : {i // β' i = some β} => e i) (fun i => σ i) r where
  pos := h.1
  index_pos i := (h.2.2.1 i).1
  sum := by
    rw [← H.finrank_adjoin_le_card_of_galois_labels hL, ← (hL.meromorphic_differential_condition_2 _ _ l β' e σ r H.eventually_transfer_to_alg_closed_fields h).2.2.2.2.2.1 (some β) fun c hc => Option.some.inj hc ▸ h0]
    exact (Finset.sum_subtype _ (by simp) e).symm
  mem i s hs := by
    have := (h.2.2.1 i).2.2.2 s hs
    rwa [i.2] at this
  unique z hz := by
    obtain ⟨⟨i, s⟩, ⟨hs, rfl⟩, hu⟩ := h.2.2.2 z ⟨mem_univ _, hz.2⟩ (Or.inr ⟨β, h0, mem_ball_iff_norm.1 hz.1⟩)
    refine ⟨(⟨i, meromorphic_branch_at_discriminant_root h h0 hs hz.1⟩, s), ⟨hs, rfl⟩, fun p hp => ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hu (p.1.1, p.2) hp)
    exact Prod.ext (Subtype.ext h₁) h₂
  integral_of_derivation_valuation_bounds F hF i := (hL.meromorphic_differential_condition_2 _ _ l β' e σ r H.eventually_transfer_to_alg_closed_fields h).1 F i hF

theorem SmoothDiscriminantChart.exists_branch_with_analytic_order (H : SmoothDiscriminantChart φ f b u Δ x) (hL : EquivariantRadialContraction) (hE : analytic_order_by_discriminant_vanishing) {β : ℂ}
    (hβ : ¬ (u.F β).Separable) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ) (σ : ι → ℂ → ℂ × ℂ) (r : ℝ),
      RamifiedBranchData u Δ β e σ r ∧ u.analytic_order_condition_2 β (Fintype.card ι) := by
  obtain ⟨l, β', e, σ, r, h⟩ := hL.level_seven_fiber_relations _ _ H.eventually_transfer_to_alg_closed_fields
  have h0 : MvPolynomial.eval (fun _ => β) Δ = 0 := by_contra fun h0 => hβ ((H.binary_witt_polynomials fun _ => β).1 h0)
  refine ⟨_, _, _, _, r, H.ramified_branch_of_discriminant_zero hL h h0, ?_⟩
  have := H.analytic_order_of_discriminant hE h β
  rwa [ite_eq_left h0, ← Fintype.card_subtype] at this

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
