import P.InseparableResidueComparison_M45289
import P.PolynomialExpressionBoundMapOfMonomial_M12770

set_option autoImplicit false
noncomputable section

open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1.E
theorem submodule_condition_of_height_transfer : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → degree_bounds_iff_direction_ideal_and_span := by
  intro o _ N d k J _ _ _ _ G hG c cont_diff_at_smul_fderiv_apply
  have pt : ∀ x, power_series_evaluation_condition (gen G) (RingHom.id k) x ↔ WittCoordinateLift G x := fun x => ((o.gen N k J G).1 k (RingHom.id k) x).1
  have exists_computable_phase_bound : ∀ f, f ∈ exists_nsmul_mem_lattice_span (gen G) ↔ ∀ x, WittCoordinateLift G x → eval x f = 0 := fun f =>
    ⟨fun hf x hx => (((o.sat N k (gen G)).2.2.2.1 k _ x).1.2 ((pt x).2 hx)).2 f hf, fun h => o.radical N c k J G cont_diff_at_smul_fderiv_apply f k (RingHom.id k) fun x hx => h x ((pt x).1 hx)⟩
  refine ⟨fun h => ⟨fun K _ _ φ l hl => ?_, fun e g hg r => ?_, fun f hf hd => ?_⟩, fun ⟨sp, ln, exists_unit_intertwiner_2⟩ e => ⟨fun l hl => sp k (RingHom.id k) l fun x hx => hl x ((pt x).1 hx), fun g hg r => ?_, fun f hd v => ?_⟩⟩
  · letI := φ.toAlgebra
    refine funext fun i => (Module.forall_dual_apply_eq_zero_iff k (l i)).1 fun π => congrFun ((h 0).1 (fun i => π (l i)) fun x hx => ?_) i
    have := congrArg π (hl (φ ∘ x) (((o.gen N k J G).1 K φ _).1.2 ⟨fun e => hx.1 (funext fun i => (map_eq_zero φ).1 (congrFun e i)),
      fun j => (eval₂_comp φ x (G j)).symm.trans (by rw [hx.2 j, map_zero])⟩))
    rw [map_sum, map_zero] at this
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
    rw [mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_comm]
    rfl
  · obtain ⟨f, hf⟩ := (h e).2.1 g hg fun x hx l l' => by simpa [sub_eq_zero] using (exists_computable_phase_bound _).1 (r l l') x hx
    exact ⟨∑ i, C (f i) * X i, IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X k i).C_mul _, fun l => (exists_computable_phase_bound _).2 fun x hx => by simp [hf x hx l]⟩
  · obtain ⟨q, hq, rfl⟩ := (h 0).2.2 f hd ((exists_computable_phase_bound f).1 hf)
    refine sum_mem fun j _ => ?_
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (hq j).1), ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · obtain ⟨f, p, q⟩ := ln e g hg fun l l' => (exists_computable_phase_bound _).2 fun x hx => by simp [r x hx l l']
    obtain ⟨u, rfl⟩ := PolynomialCoefficients_15.polynomial_expression_bound_map_of_monomials p
    exact ⟨u, fun x hx l => by simpa [sub_eq_zero] using (exists_computable_phase_bound _).1 (q l) x hx⟩
  · obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (exists_unit_intertwiner_2 f ((exists_computable_phase_bound f).2 v) hd)
    exact ⟨fun j => C (u j), fun j => ⟨(totalDegree_C _).le, fun _ => trivial⟩, by simp only [smul_eq_C_mul]⟩
end ProjectiveVarieties_1.E
