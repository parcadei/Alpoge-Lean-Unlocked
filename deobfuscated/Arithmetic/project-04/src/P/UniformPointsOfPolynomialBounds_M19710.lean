import P.ScaleDominates_M61470
import P.ExistsIntermediateFieldWithIndepGenera_M82783
set_option autoImplicit false
namespace UniformPoints_1.ValuationIntegrality_7.C
open Set UniformBounds_1 UniformPoints_1.C
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)

theorem uniform_points_of_polynomial_bounds (intermediate_valuation_condition_holds_4 : UniformBounds_1.intermediate_valuation_condition_7) (fin : UniformBounds_1.complex_family_condition) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) : UniformPoints_1.C.intermediate_field_valuation_condition_43 := by
  intro k K _ _ _ _ h_loc_14453 σ _ _ z D exists_valuation_comparison_family
  classical
  have mem : ∀ μ m g, g ∈ valuation_filtration_piece D μ m ↔ ConvexEquivariantParametrization D μ m (fun _ => 1) g := fun μ m g => by
    obtain ⟨U, hU⟩ := (intermediate_valuation_condition_holds_4 k K h_loc_14453 σ z D exists_valuation_comparison_family μ m fun _ => 1).1
    exact ⟨fun h => (hU g).1 (Submodule.span_le.2 (fun a p => (hU a).2 p) h), fun h => Submodule.subset_span h⟩
  refine ⟨fun μ m => ⟨mem μ m, fun ⟨T, hT⟩ => ?_, fun p g h O o π u => ?_, fun p n a => ⟨p, exists_intermediate_field_with_indep_generators exists_valuation_comparison_family.tb n a⟩⟩, fun ι _ b w wei_121 => ⟨?_, fun h i => (mem _ _ _).2 fun O o => ?_⟩,
    fun F τ _ _ _ _ _ _ y D' f => ?_⟩
  · obtain ⟨δ, δ0, c, n, ν, h⟩ := fin k K h_loc_14453 σ z D exists_valuation_comparison_family _ fun i => (T.equivFin.symm i : K)
    refine fg_of_adjoin_ratios_eq_top (((Submodule.fg_span ((finite_range z).insert 1)).pow _).mul (Submodule.fg_span (finite_range ν))) (pow_ne_zero _ δ0) fun g p => h m m g fun O o => ?_
    exact (((intermediate_valuation_condition_holds_4 k K h_loc_14453 σ z D exists_valuation_comparison_family μ m fun _ => 1).2.2 g ((mem _ _ _).1 p)).2.2 _ (fun i => (T.equivFin.symm i : K))
      (fun O o q => hT O o fun t a => by simpa using q (T.equivFin ⟨t, a⟩)) O o).mono (one_mul _).le
  · obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (ex m (p O))
    rw [e, pow_add, ← mul_assoc, mul_comm]
    exact ((mem _ _ _).1 h O o π u).smul (by rw [mul_one, map_pow]; exact pow_le_one' u.2.1.le d)
  · refine ⟨((finite_range z).union (finite_range b)).toFinset, fun O _ h => max_eq_left (Nat.sInf_le ⟨one_pos, fun i π _ => ⟨z, fun j => h _ (by simp), ?_⟩⟩)⟩
    rw [ceilDiv_one, Nat.sub_self, pow_zero, mul_one, eval_complexity_bound, show (Matrix.of fun a c => D a (z c)) = 1 from Matrix.ext fun a c => (exists_valuation_comparison_family.dual a c).trans Matrix.one_apply.symm,
      Matrix.det_one, map_one, one_pow, mul_one]
    exact (O.valuation_le_one_iff _).2 (h _ (by simp))
  · have q := Nat.sInf_mem (s := {r | 0 < r ∧ ∀ i, UniformPoints_1.P.fin_100 D (fun _ => r) O w (b i) 1}) ⟨w, wei_121, fun i => h i O o⟩
    rw [combine_algebra_blocks, max_eq_right q.1]
    exact q.2 i
  · obtain ⟨z', e, tb, rfl, h⟩ := ext exists_valuation_comparison_family.tb f.tb
    obtain ⟨⟨E, even_coordinate_form, -⟩, r⟩ := exists_homogeneous_of_bounded_polynomial k K h_loc_14453 σ z' tb
    obtain ⟨complex_block_matrix, blo_104⟩ := r z D exists_valuation_comparison_family
    exact ⟨(eval_complexity_bound D z')⁻¹, inv_ne_zero complex_block_matrix, fun O o m g γ => ((rel k F K σ τ z' E D' e even_coordinate_form f h).2 O o m _ γ).symm.trans
      (exists_congr fun u => and_congr_right fun _ => by rw [blo_104 E even_coordinate_form u]; exact scaled_from_cols_weight_le O complex_block_matrix g _ γ m)⟩

end UniformPoints_1.ValuationIntegrality_7.C
