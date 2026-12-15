import P.SubmodulePreorder_M78562

open Filter
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform prime_measure_space_2 Core)

namespace prime_open_set_estimate
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} (c : Core W) {n : ℕ}

theorem phi_measure_preserving : Fin_101.is_measure_preserving c.φ := c.eta_100

theorem map_torsion_action (N : Sig_100 c.W'.M) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) (x : c.W'.M.F) :
    c.exi_102 (unit_action_hom (N.tor p D t) • x) = unit_action_hom ((N.map (phi_measure_preserving c)).tor p D t) • c.exi_102 x := by
  rw [← N.map_104 (phi_measure_preserving c)]
  exact induced_map_units_smul (phi_measure_preserving c) _ x

theorem square_corner_map_iff {x y : c.W'.M.F} {δ : ℝ} : SquareCornerBounds (c.exi_102 x) (c.exi_102 y) δ ↔ SquareCornerBounds x y δ := square_corner_bounds_map_iff (phi_measure_preserving c)

theorem weighted_membership_map (N : Sig_100 c.W'.M) {x : c.W'.M.F} (h : N.weighted_witt_matrix_condition x) : (N.map (phi_measure_preserving c)).weighted_witt_matrix_condition (c.exi_102 x) :=
  (PrimeLocalAnalysis.map_weighted_matrix_condition c.φ ((phi_measure_preserving c) Unit)).2 h

theorem lift_independent_sum_compatible {ζ : IndependentSum c.W' n} {ξ : local_measure_index c.W' n} {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → characteristic_locus → ZMod (p ^ n)} {l : A} {N : Sig_100 c.W'.M} (h : level_set_compatibility ζ ξ Z l N) :
    level_set_compatibility (lift_independent_sum c ζ) (fun Z w a => c.exi_102 (ξ Z w a)) Z l (N.map (phi_measure_preserving c)) := by
  refine ⟨fun a => weighted_membership_map c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← map_torsion_action]
  exact (square_corner_map_iff c).2 hD

variable [NeZero p]

theorem sum_uniform_lift {ζ : IndependentSum c.W' n} {ξ : local_measure_index c.W' n} (h : SumUniformizationConditions ζ ξ) :
    SumUniformizationConditions (lift_independent_sum c ζ) fun Z w a => c.exi_102 (ξ Z w a) where
  base E a hE := congrArg c.exi_102 (h.base E a hE)
  pull Z L w a int_109 hL hw := congrArg c.exi_102 (h.pull Z L w a int_109 hL hw)
  modular_action_equivariance Z w a g int_109 hw := (c.map_smul_residue g _).symm.trans (congrArg c.exi_102 (h.modular_action_equivariance Z w a g int_109 hw))
  congr Z w w' a int_109 hw hd := congrArg c.exi_102 (h.congr Z w w' a int_109 hw hd)
  witt_transform_of_linear_independent Z l int_109 := by
    obtain ⟨_, hN⟩ := h.witt_transform_of_linear_independent Z l int_109
    exact ⟨_, lift_independent_sum_compatible c hN⟩
  scaled_box_comparison := by
    intro _ B _ _ _ _ Z Z' int_109 hZ'
    obtain ⟨V, hV, hV', tor⟩ := h.scaled_box_comparison (B := B) Z Z' int_109 hZ'
    refine ⟨V, hV, hV', fun b => ?_⟩
    obtain ⟨_, k, k'⟩ := tor b
    exact ⟨_, lift_independent_sum_compatible c k, lift_independent_sum_compatible c k'⟩
  finite_polynomial_system_estimate E a α γ i χ ne hE hl := congrArg c.exi_102 (h.finite_polynomial_system_estimate E a α γ i χ ne hE hl)

omit [NeZero p] in
theorem map_preserves_zero_constant {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {φ : Ω.toint_102.Hom c.W'.M.toint_102} (h : Fin_101.is_measure_preserving φ) (x : Ω.F) :
    Fin_101.map_mem_cone_of_maps_generators (c.φ.comp φ) (h.comp (phi_measure_preserving c) Unit) x = c.exi_102 (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) x) := Mri_100.ext rfl

def lift_residue_measure_family {ζ : IndependentSum c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → characteristic_locus → ZMod (p ^ n)}
    (b : ResidueMeasureFamily ζ κ j E) : ResidueMeasureFamily (lift_independent_sum c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  eta_100 β := (b.eta_100 β).comp (phi_measure_preserving c)
  ske_100 β β' N N' ne hN hN' := by
    rw [map_preserves_zero_constant c (b.eta_100 β), map_preserves_zero_constant c (b.eta_100 β'), (c.preserves_pairing_and_invariant _ _).1, b.ske_100 β β' N N' ne hN hN']
  residue_index_condition β y i hi := by rw [map_preserves_zero_constant c (b.eta_100 β), b.residue_index_condition β y i hi]; rfl
  rational_field_element β i hi := by rw [map_preserves_zero_constant c (b.eta_100 β), b.rational_field_element β i hi]; rfl

theorem independence_lift {ζ : IndependentSum c.W' n} {ξ : local_measure_index c.W' n} {κ : ℝ} (h : independent_sum_matrix_condition ζ ξ κ) :
    independent_sum_matrix_condition (lift_independent_sum c ζ) (fun Z w a => c.exi_102 (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨lift_residue_measure_family c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (square_corner_bounds_map_iff (phi_measure_preserving c)).2 (hD x hx)
  rw [induced_map_units_smul (phi_measure_preserving c), map_lie_weight_condition _ _ (phi_measure_preserving c)] at key
  exact key

end prime_open_set_estimate

theorem prime_open_set_estimate_holds : prime_open_set_estimate := fun _ _ _ _ c _ _ _ _ =>
  ⟨prime_open_set_estimate.sum_uniform_lift c, prime_open_set_estimate.independence_lift c⟩

end w_arith.AllDegreesForm_1
