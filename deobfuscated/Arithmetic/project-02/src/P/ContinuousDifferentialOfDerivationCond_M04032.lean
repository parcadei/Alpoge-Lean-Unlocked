import P.ModelLiftingPrinciples_M45104
import P.ContinuousDifferentialOfDerivationCond_M23697

noncomputable section

open Set Filter Topology Metric

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7
open Genus_1

private def radial_function_subalgebra (l : EquivariantRadialContraction) {X : Type} [TopologicalSpace X] {m : ℕ} (U : BoundaryClosedFlags X m)
    (hU : U.radial_contraction_condition) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | Continuous f ∧ U.is_differentiable_function f}
  mul_mem' := fun hf hg => ⟨hf.1.mul hg.1, ((l.germ_control_of_bounded_norm m X U hU).2.1 _ _ hf.2 hg.2).2⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, ((l.germ_control_of_bounded_norm m X U hU).2.1 _ _ hf.2 hg.2).1⟩
  algebraMap_mem' := fun c => ⟨continuous_const, by
    have hc := (l.germ_control_of_bounded_norm m X U hU).1 (MvPolynomial.C c)
    simp only [MvPolynomial.eval_C] at hc
    exact hc⟩

theorem continuous_differential_of_derivation_conditions : field_derivation_compatibility := by
  intro l al complex_linear_part_basis transfer_definable_iff_from_distinguished_model mm invariant_eq_prod_one_sub_sq exists_ring_maps_with_nilpotent_images g n R _ _ _ _ M hg hM hs hinj
  have hd : (4 * g + 3) + 2 + 1 = 2 * g + (2 * g + 6) := by ring
  obtain ⟨a, a', h, hh, hlo_168⟩ := invariant_eq_prod_one_sub_sq g n (2 * g + 6) ((4 * g + 3) + 2) R M hM hs hinj le_rfl hd
  refine ⟨h, hh, fun m X _ U ρ ψ θ hρ h_le_1549 hU orbit_height affine_pullback_mem_of_matrix => ?_⟩
  let S := radial_function_subalgebra l U hU.1
  have hS : ∀ r : R, (fun x => ρ x r) ∈ S := fun r => ⟨hρ r, orbit_height r⟩
  have com_102 : ∀ x, (M.map (ρ x)).theta_value_entry_nonvanishing := fun x =>
    ⟨((complex_linear_part_basis.bounded_height_interpolation g R M.toFixedPairDecomposition hM.1).2.2.2.2 ℂ (ρ x)).1,
      fun i => ((complex_linear_part_basis.points R g M.toFixedPairDecomposition hM.1).2 _ (hM.2 i)).2.2.2.2.1 ℂ (ρ x) |>.1⟩
  obtain ⟨y, _, _, hy₁, hy₂, h_ne_zero_942, hy⟩ := transfer_definable_iff_from_distinguished_model g n (2 * g + 6) ((4 * g + 3) + 2) X S M.card_mul_error_le (fun x => M.map (ρ x))
    (fun _ j => a j) (fun _ j => a' j) (by omega) (by omega) hd (fun x => ⟨com_102 x, rfl⟩)
    (fun q => by rcases q with ⟨j, w⟩ | ⟨i, j⟩ <;> exact hS _) (fun _ => S.algebraMap_mem _)
    fun _ => S.algebraMap_mem _
  have h_loc_7661 : ∀ x, analytic_family_extension_condition (M.map (ρ x)) (fun j => a j) (fun j => a' j) (y x) := fun x => ((hy x).1 _).2 rfl
  have hyg : ∀ x, (y x).Num_100 ∧ Function.Injective fun i => ((y x).2 i).2 := fun x => hlo_168 (ρ x) (y x) (h_le_1549 x) (h_loc_7661 x)
  refine exists_ring_maps_with_nilpotent_images m (2 * g + 6) (4 * g + 3) n X U y ψ θ (by omega) (by omega) hU.2.isPreconnected
    (((continuous_pi fun i => (hy₁ i).1).prodMk (continuous_pi fun i => (hy₂ i).1)).prodMk
      (continuous_pi fun i => (h_ne_zero_942 i).1.1.prodMk (h_ne_zero_942 i).2.1)) (fun x => (hyg x).1) fun σ hσ => ?_
  have h_loc_23375 := ((al m X U hU.1).1 σ hσ).1
  have hmm := fun N e M' hm hb => mm g n (2 * g + 6) ((4 * g + 3) + 2) N e ((fun x => M.map (ρ x)) ∘ σ) M'
    (fun j => a j) (fun j => a' j) (y ∘ σ) hg (by omega) hd hm hb
    (fun i => ⟨h_loc_23375 _ (h_ne_zero_942 i).1.2, h_loc_23375 _ (h_ne_zero_942 i).2.2⟩) fun s => ⟨com_102 _, h_loc_7661 _, hyg _⟩
  obtain ⟨⟨N, e, M', hm, hb, hψ, hθ⟩, h_loc_10794⟩ := affine_pullback_mem_of_matrix σ hσ
  constructor
  · obtain ⟨u, hu, hn⟩ := hmm N e M' hm hb
    exact ⟨N, -e, u, hu, by simpa [neg_div] using hψ, fun he h₀ => hθ (neg_eq_zero.1 he) (hn.1 h₀)⟩
  · intro h₀
    obtain ⟨N, M', hm, hn⟩ := h_loc_10794 h₀
    obtain ⟨r, hr, -, wed_100, -⟩ := hm.2
    have hnb : ¬ (M' 0).CoprimeTripleSequence := fun ⟨T, hT, ten_101⟩ =>
      ArithmeticProducts.not_coprime_triple_sequence_1 complex_linear_part_basis.field_differential_condition hg (wed_100 0 (mem_ball_self hr)).2.1 hn.1
        ⟨T, hT, fun j hj => (ten_101 j hj).1⟩
    obtain ⟨u, hu, hn'⟩ := hmm N 0 M' hm hnb
    exact ⟨N, u, by simpa using hu, hn'.2 hn⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7
