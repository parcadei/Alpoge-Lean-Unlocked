import P.FieldRangeLeOfRatiosGenerate_M86899
import P.NotCountableImageBall_M88165
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.RecursivePolynomials
open estimate_le_of_index_le.ConvexCoordinateChart
open SmoothHypersurfaces_1.EffectiveForm_1.RecursiveMeasure (not_countable_image_ball pm)

def auxiliary_quartic_bounds (k : ℕ) (t : ℕ → ℂ) (T : Type) [period_endomorphism_algebra T] (i : T) : ℂ := t (k.pair (period_endomorphism_algebra.cd i))
def recursive_sequence_condition (R : ℕ → ℕ → ℕ) (m C N s r : ℕ) (t : ℕ → ℂ) (n : ℕ) : Prop :=
  IrreducibleChartCriterion m (auxiliary_quartic_bounds 0 t (Fin C)) (auxiliary_quartic_bounds 2 t (Fin N)) (auxiliary_quartic_bounds 3 t (Fin s ⊕ Fin r)) (auxiliary_quartic_bounds 4 t (Option (Fin r))) →
    LatticeSpanningWitness R n m (auxiliary_quartic_bounds 0 t (Fin C)) (auxiliary_quartic_bounds 1 t ℕ) (auxiliary_quartic_bounds 2 t (Fin N)) (auxiliary_quartic_bounds 3 t (Fin s ⊕ Fin r)) (auxiliary_quartic_bounds 4 t (Option (Fin r)))
def integral_transform_congruence (R : ℕ → ℕ → ℕ) (c : ℕ) : (ℕ → ℂ) → ℕ → Prop :=
  recursive_sequence_condition R c.unpair.1 c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.2
theorem encoded_predicate_apply (R : ℕ → ℕ → ℕ) (m C N s r : ℕ) : integral_transform_congruence R (m.pair (C.pair (N.pair (s.pair r)))) = recursive_sequence_condition R m C N s r := by
  simp only [integral_transform_congruence, Nat.unpair_pair]
theorem auxiliary_bound_unpair (W : ℕ → ℕ → ℂ) (k : ℕ) {T : Type} [period_endomorphism_algebra T] (x : T → ℂ) (h : W k = Function.extend period_endomorphism_algebra.cd x 0) : auxiliary_quartic_bounds k (fun n => W n.unpair.1 n.unpair.2) T = x :=
  _root_.funext fun i => by
    simp only [auxiliary_quartic_bounds, Nat.unpair_pair]
    rw [h]
    exact period_endomorphism_algebra.inj.extend_apply x 0 i
theorem complex_coordinate_auxiliary_bound (K : NormalLevelSubgroup) (Γ : BoundedCoefficientFamily) (k : ℕ) (ι : Γ.α → Type) [∀ a, period_endomorphism_algebra (ι a)] : complex_coordinate_condition Γ fun a => auxiliary_quartic_bounds k (Γ.arr a) (ι a) := by
  have i : GeometricallyPrimeLinearPresentation (Γ.reindex_sigma_of_admissible ι) fun z => period_endomorphism_algebra.cd z.2 := (K.mor Γ ι).2.2.2.1
  have j := not_countable_image_ball (g := fun e => k.pair e) (Primrec₂.natPair.comp (Primrec.const k) Primrec.id) i
  have a := K.homogeneous_term_weight.2.2.1 (Γ.reindex_sigma_of_admissible ι) _ j
  exact a
theorem definable_integral_transform (K : NormalLevelSubgroup) (uniform_points_of_normal_level : lattice_spanning_of_definable_chart) {R : ℕ → ℕ → ℕ} (hR : Primrec₂ R) (Γ : BoundedCoefficientFamily) {c n : Γ.α → ℕ} (hc : GeometricallyPrimeLinearPresentation Γ c) (hn : GeometricallyPrimeLinearPresentation Γ n) : DefinableFormula Γ fun a => integral_transform_congruence R (c a) (Γ.arr a) (n a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have mem_subfield_of_algebraic_sequence : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have c1 := not_countable_image_ball mem_subfield_of_algebraic_sequence hc
  have c2 := not_countable_image_ball mem_subfield_of_algebraic_sequence c1
  have curve_point_vanishing_of_fiber_hypotheses := not_countable_image_ball mem_subfield_of_algebraic_sequence c2
  have a := uniform_points_of_normal_level Γ R n _ _ _ _ _ _ _ _ _ _ hR hn (not_countable_image_ball u1 hc) (not_countable_image_ball u1 c1) (not_countable_image_ball u1 c2) (not_countable_image_ball u1 curve_point_vanishing_of_fiber_hypotheses) (not_countable_image_ball mem_subfield_of_algebraic_sequence curve_point_vanishing_of_fiber_hypotheses) (complex_coordinate_auxiliary_bound K Γ 0 _) (complex_coordinate_auxiliary_bound K Γ 1 fun _ => ℕ) (complex_coordinate_auxiliary_bound K Γ 2 _) (complex_coordinate_auxiliary_bound K Γ 3 _) (complex_coordinate_auxiliary_bound K Γ 4 _)
  exact a

theorem uniform_points_of_primrec (log : estimate_le_of_index_le.ConvexCoordinateChart.polynomial_relation_condition_18) (exists_map_of_projective_relations : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup) (chart_primitive_recursive : estimate_le_of_index_le.ConvexCoordinateChart.computable_uniform_bound_condition) (uniform_points_of_normal_level : UniformPoints_1.lattice_spanning_of_definable_chart) : UniformPoints_1.field_generator_of_intermediate_field_condition := by
  intro qc E R kl
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : GeometricallyPrimeLinearPresentation (((top L).reindex_sigma_of_admissible fun _ => ℕ).reindex_sigma_of_admissible fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := definable_integral_transform exists_map_of_projective_relations uniform_points_of_normal_level kl.1 _ k (exists_map_of_projective_relations.mor ((top L).reindex_sigma_of_admissible fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (exists_map_of_projective_relations.bdd ((top L).reindex_sigma_of_admissible fun _ => ℕ) (fun _ => Unit) (exists_map_of_projective_relations.prime_power_move_estimate _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (exists_map_of_projective_relations.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => integral_transform_congruence R z.1.1 z.1.2 b) f
  have p : ∀ {v : ℕ → ℕ}, Primrec v → Primrec fun e : ℕ => e.pair (v e) := fun h => Primrec₂.natPair.comp Primrec.id h
  have co : ∀ m C N s r t, ∃ n, recursive_sequence_condition R m C N s r t n := fun m C N s r t => by
    by_contra z
    exact z ⟨0, fun h => (z ((qc E R kl m C N s r _ (auxiliary_quartic_bounds 1 t ℕ) _ _ _ h).imp fun n q _ => q)).elim⟩
  obtain ⟨G, c, h⟩ := chart_primitive_recursive L (fun a M => ∃ b ≤ M, integral_transform_congruence R a.1 a.2 b) (fun e => e.pair (e.pair (e.pair (e.pair e)))) (p (p (p (p Primrec.id)))) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ _ _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun σ m C N s r κ e ξ η v hy l => ?_⟩
  have l' : m + C + N + s + r ≤ σ := l
  obtain ⟨W, wei_121, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend period_endomorphism_algebra.cd κ 0 ∧ W 1 = Function.extend period_endomorphism_algebra.cd e 0 ∧ W 2 = Function.extend period_endomorphism_algebra.cd ξ 0 ∧
      W 3 = Function.extend period_endomorphism_algebra.cd η 0 ∧ W 4 = Function.extend period_endomorphism_algebra.cd v 0 :=
    ⟨fun j => [Function.extend period_endomorphism_algebra.cd κ 0, Function.extend period_endomorphism_algebra.cd e 0, Function.extend period_endomorphism_algebra.cd ξ 0, Function.extend period_endomorphism_algebra.cd η 0, Function.extend period_endomorphism_algebra.cd v 0].getD j 0,
      rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨b, lb, q⟩ := h σ (m.pair (C.pair (N.pair (s.pair r))), fun n => W n.unpair.1 n.unpair.2)
    (pm (by omega) (pm (by omega) (pm (by omega) (pm (by omega) (by omega)))))
  have q' : integral_transform_congruence R (m.pair (C.pair (N.pair (s.pair r)))) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [encoded_predicate_apply, recursive_sequence_condition, auxiliary_bound_unpair W 0 κ wei_121, auxiliary_bound_unpair W 1 e tez_100, auxiliary_bound_unpair W 2 ξ twm_100, auxiliary_bound_unpair W 3 η analytic_tensor_entry, auxiliary_bound_unpair W 4 v invariant_period_coefficient] at q'
  exact ⟨b, lb, q' hy⟩

end UniformPoints_1.RecursivePolynomials
