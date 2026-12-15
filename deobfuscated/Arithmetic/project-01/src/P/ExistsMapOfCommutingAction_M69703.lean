import P.WeightedIrreducibilityBounds_M55354
import P.AuxiliaryQuarticBounds_M18829

set_option autoImplicit false
namespace UniformPoints_1.EffectiveEncoding
open estimate_le_of_index_le.ConvexCoordinateChart
open SmoothHypersurfaces_1.EffectiveForm_1.RecursiveMeasure (not_countable_image_ball pm)
open RecursivePolynomials (auxiliary_quartic_bounds auxiliary_bound_unpair complex_coordinate_auxiliary_bound)
def frame_kernel_comparison (n s : ℕ) (t : ℕ → ℂ) (b : ℕ) : Prop := Irreducible (coefficient_ratio_formula (auxiliary_quartic_bounds 0 t (Fin s → Option (Fin (n + 1))))) → RationalSymplecticTransport b (coefficient_ratio_formula (auxiliary_quartic_bounds 0 t (Fin s → Option (Fin (n + 1)))))
def admissible_parameter_pair (c : ℕ) : (ℕ → ℂ) → ℕ → Prop := frame_kernel_comparison c.unpair.1 c.unpair.2
theorem admissible_pair_eq_frame_comparison (n s : ℕ) : admissible_parameter_pair (n.pair s) = frame_kernel_comparison n s := by simp only [admissible_parameter_pair, Nat.unpair_pair]
theorem exists_map_of_commuting_action (K : NormalLevelSubgroup) {Γ : BoundedCoefficientFamily} {n : Γ.α → ℕ} (h : GeometricallyPrimeLinearPresentation Γ n) : SelfAdjointLieProjection Γ fun a => Fin (n a) := (K.prime_power_move_estimate Γ (fun _ => Unit) (fun _ => Unit) n).2.1 h
theorem formula_admissible_pair (K : NormalLevelSubgroup) (weierstrass_invariants_and_torsion_mem : valuation_extension_hypothesis_20) (Γ : BoundedCoefficientFamily) {c b : Γ.α → ℕ} (hc : GeometricallyPrimeLinearPresentation Γ c) (hb : GeometricallyPrimeLinearPresentation Γ b) : DefinableFormula Γ fun a => admissible_parameter_pair (c a) (Γ.arr a) (b a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have mem_subfield_of_algebraic_sequence : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have n : GeometricallyPrimeLinearPresentation Γ fun a => (c a).unpair.1 := not_countable_image_ball u1 hc
  have s : GeometricallyPrimeLinearPresentation Γ fun a => (c a).unpair.2 := not_countable_image_ball mem_subfield_of_algebraic_sequence hc
  have n1 : GeometricallyPrimeLinearPresentation Γ fun a => (c a).unpair.1 + 1 := not_countable_image_ball (g := fun e => e + 1) Primrec.succ n
  have p := ((K.cont_diff_and_polynomial_of_linear_generators Γ _ (exists_map_of_commuting_action K n1)).1 _ s).2.1 _ (complex_coordinate_auxiliary_bound K Γ 0 _)
  have a := weierstrass_invariants_and_torsion_mem Γ b _ _ hb n p
  exact a
theorem uniform_points_of_chart_data (log : estimate_le_of_index_le.ConvexCoordinateChart.polynomial_relation_condition_18) (exists_map_of_projective_relations : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup) (chart_primitive_recursive : estimate_le_of_index_le.ConvexCoordinateChart.computable_uniform_bound_condition) : UniformPoints_1.valuation_extension_of_transfer := by
  intro rc weierstrass_invariants_and_torsion_mem
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : GeometricallyPrimeLinearPresentation (((top L).reindex_sigma_of_admissible fun _ => ℕ).reindex_sigma_of_admissible fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := formula_admissible_pair exists_map_of_projective_relations weierstrass_invariants_and_torsion_mem _ k (exists_map_of_projective_relations.mor ((top L).reindex_sigma_of_admissible fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (exists_map_of_projective_relations.bdd ((top L).reindex_sigma_of_admissible fun _ => ℕ) (fun _ => Unit) (exists_map_of_projective_relations.prime_power_move_estimate _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (exists_map_of_projective_relations.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => admissible_parameter_pair z.1.1 z.1.2 b) f
  have co : ∀ n s t, ∃ b, frame_kernel_comparison n s t b := fun n s t => by
    by_contra z
    exact z ⟨0, fun h => (z ((rc n _ h).imp fun _ q _ => q)).elim⟩
  obtain ⟨G, c, h⟩ := chart_primitive_recursive L (fun a M => ∃ b ≤ M, admissible_parameter_pair a.1 a.2 b) (fun e => e.pair e) (Primrec₂.natPair.comp Primrec.id Primrec.id) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun s n l P d i => ?_⟩
  have cs : ∀ m : ℕ, GeometricallyPrimeLinearPresentation (top L) fun _ => m := fun m => ⟨fun _ => m, Primrec.const m, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := (((exists_map_of_projective_relations.cont_diff_and_polynomial_of_linear_generators (top L) _ (exists_map_of_commuting_action exists_map_of_projective_relations (cs (n + 1)))).1 _ (cs s)).1 (0, 0) P).1 d
  obtain ⟨W, wei_121⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend period_endomorphism_algebra.cd x 0 := ⟨fun _ => _, rfl⟩
  obtain ⟨b, lb, q⟩ := h s (n.pair s, fun n => W n.unpair.1 n.unpair.2) (pm l le_rfl)
  have q' : admissible_parameter_pair (n.pair s) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [admissible_pair_eq_frame_comparison, frame_kernel_comparison, auxiliary_bound_unpair W 0 x wei_121] at q'
  exact ⟨b, lb, q' i⟩
end UniformPoints_1.EffectiveEncoding
