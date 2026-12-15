import P.IsHypersurfacePresentation_M09621
import P.ExistsUniformLocalOscillationBound_M63538
set_option autoImplicit false

namespace estimate_le_of_index_le.PrimitiveRecursion

theorem exists_uniform_lattice_bound_1 (P : ℕ → E → Prop) (b : ℕ → ℕ) (h : Num_100 id P) (hb : Primrec b) : Num_100 id fun (k : ℕ) t => ∀ n < b k, P (k.pair n) t := by
  obtain ⟨φ, h⟩ := h
  refine ⟨.exists_polynomial_lift_with_support _ _ (thi_100 hb) Primrec₂.right (.all φ), fun k t => ?_⟩
  simp only [OrthogonalTripotentDecomposition.IsSaturated_1, Nat.unpair_pair, h, id]

theorem convex_chart_polynomial_theorem : estimate_le_of_index_le.ConvexCoordinateChart.polynomial_expression_condition := fun s => ⟨{
  G := Num_100 id
  add := ⟨.exists_polynomial_lift_with_support _ _ .id eventually_exists_algebraic_model .add, fun _ _ => eq_comm⟩
  mul := ⟨.exists_polynomial_lift_with_support _ _ .id eventually_exists_algebraic_model .mul, fun _ _ => eq_comm⟩
  nat := fun p h => (exists_uniform_lattice_bound_1 (fun _ _ => False) _ ⟨.and .one (.not .one), fun _ _ => (and_not_self_iff _).symm⟩ (exi_103 h).1).imp fun _ o k t => ((exi_103 h).2 k).trans (o k t)
  not := fun _ ⟨φ, h⟩ => ⟨.not φ, fun k t => not_congr (h k t)⟩
  and := fun _ _ ⟨φ, h⟩ ⟨ψ, h'⟩ => ⟨.and φ ψ, fun k t => and_congr (h k t) (h' k t)⟩
  exists_polynomial_lift_with_support := fun _ g v ⟨φ, h⟩ hg wed_100 => ⟨.exists_polynomial_lift_with_support g v hg wed_100 φ, fun k t => h (g k) (t ∘ v k)⟩
  exists_uniform_lattice_bound_1 := exists_uniform_lattice_bound_1
  all := fun P b ⟨φ, h⟩ hb => ⟨.not (.ex (.and (.exists_polynomial_lift_with_support _ _ .id (Primrec₂.const 1) .add) (.not (.exists_polynomial_lift_with_support _ _ .id (primrec_auxiliary_bound hb) φ)))), fun k t =>
    (forall_truncated_iff_no_counterexample (m := ConvexCoordinateChart.exists_iterate_close_to_constant) (fun _ _ _ => rfl) b k (P k) t).trans (not_congr (exists_congr fun _ => and_congr Iff.rfl (not_congr (h k _))))⟩
  search := fun P ⟨φ, h⟩ => s (fun a => P (Nat.pair a.1 a.2)) ⟨φ, fun _ e => h _ e⟩ }⟩

end estimate_le_of_index_le.PrimitiveRecursion
