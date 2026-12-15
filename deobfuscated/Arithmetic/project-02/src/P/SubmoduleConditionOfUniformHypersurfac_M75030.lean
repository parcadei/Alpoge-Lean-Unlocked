import P.DirectionalValuationData_M17190

noncomputable section

open Filter

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1

private lemma iterate_forward_difference_map {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] (g : G →+ G')
    (n : ℕ) (f : ℕ → G) : (fwdDiff 1)^[n] (fun k => g (f k)) = fun k => g ((fwdDiff 1)^[n] f k) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext k
    simp [fwdDiff, map_sub]

private lemma iterate_forward_difference_sub (n : ℕ) (f g : ℕ → ℝ) (m : ℕ) :
    (fwdDiff 1)^[n] (fun k => f k - g k) m = (fwdDiff 1)^[n] f m - (fwdDiff 1)^[n] g m := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    rw [show (fwdDiff 1 fun k => f k - g k) = fun k => fwdDiff 1 f k - fwdDiff 1 g k from
      funext fun k => by simp only [fwdDiff]; ring]

variable {n : ℕ} {X : Type} {U : BoundaryClosedFlags X (n + 1)}

private lemma flag_functional_eq_of_eventually_eq (hl : meromorphic_derivative_condition) {φ : X → ℝ} {b : ℝ}
    (h : ∀ᶠ L in exists_finite_coordinates_of_rel_prime n, (U.exists_branched_fibers_and_pullback L).residue_degree_eq_finrank_of_surjective φ = b) : U.flag_functional φ = b := by
  have := (hl n).1
  have hs : {b' | ∀ᶠ L in exists_finite_coordinates_of_rel_prime n, (U.exists_branched_fibers_and_pullback L).residue_degree_eq_finrank_of_surjective φ = b'} = {b} := by
    ext b'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h'
      obtain ⟨L, hL, hL'⟩ := (h.and h').exists
      exact hL'.symm.trans hL
    · rintro rfl
      exact h
  unfold BoundaryClosedFlags.flag_functional
  rw [hs, csSup_singleton]

variable [TopologicalSpace X]

private lemma radial_contraction_bound (hl : EquivariantRadialContraction) (hc : IntegralityAndDegreeGrowthBounds) (hU : U.radial_contraction_condition) {B : X → ℝ}
    (hB : U.SeparatedBasisData B) : ∀ᶠ L in exists_finite_coordinates_of_rel_prime n, ∀ m : ℕ, 1 ≤ m →
      (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.exists_spanning_families_of_power_bound (B + (k : ℝ) • U.α)) : ℝ)) m =
        m * U.finrank_adjoin_le_card_of_galois_labels + (U.exists_branched_fibers_and_pullback L).residue_degree_eq_finrank_of_surjective B + (U.exists_branched_fibers_and_pullback L).prime_matrix_condition_of_siegel_geometry := by
  filter_upwards [(hl.line n).2.2.2.2.2 X U hU, hc.differentiability_condition_20 n X U B hU hB] with L hL hG m hm
  obtain ⟨commuting_matrix_polynomial_relation, exists_weighted_homogeneous_monic_relation, -, -, hme_109, -⟩ := hL
  have h := congrFun (iterate_forward_difference_map (Int.castAddHom ℝ) n
    (fun k : ℕ => (dim (U.exists_spanning_families_of_power_bound (B + (k : ℝ) • U.α)) : ℤ))) m
  simp only [Int.coe_castAddHom, Int.cast_natCast] at h
  rw [h, hG m hm, Int.cast_natCast, hc.chart_compatibility X (U.exists_branched_fibers_and_pullback L) B m commuting_matrix_polynomial_relation (hme_109 B hB) hm, exists_weighted_homogeneous_monic_relation]

private lemma eventually_residue_map_zero (hl : EquivariantRadialContraction) (hU : U.radial_contraction_condition) :
    ∀ᶠ L in exists_finite_coordinates_of_rel_prime n, (U.exists_branched_fibers_and_pullback L).residue_degree_eq_finrank_of_surjective 0 = 0 := by
  filter_upwards [(hl.line n).2.2.2.2.2 X U hU] with L hL
  have h := ((hl.degree X (U.exists_branched_fibers_and_pullback L) hL.1).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
  simpa using h

private lemma exists_residue_degree_witness (hl : EquivariantRadialContraction) (hc : IntegralityAndDegreeGrowthBounds) (hU : U.radial_contraction_condition) {φ : X → ℝ}
    (hφ : U.IsMeromorphicUnitAtCusp φ) : ∃ b : ℝ, ∀ᶠ L in exists_finite_coordinates_of_rel_prime n, (U.exists_branched_fibers_and_pullback L).residue_degree_eq_finrank_of_surjective φ = b := by
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    have h0 := radial_contraction_bound hl hc hU ((hl.germ_control_of_bounded_norm (n + 1) X U hU).2.2.2.2.2.1)
    refine ⟨(fwdDiff 1)^[n] (fun k : ℕ => (dim (U.exists_spanning_families_of_power_bound (B + (k : ℝ) • U.α)) : ℝ)) 1 -
      (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.exists_spanning_families_of_power_bound ((0 : X → ℝ) + (k : ℝ) • U.α)) : ℝ)) 1, ?_⟩
    filter_upwards [radial_contraction_bound hl hc hU hB, h0, eventually_residue_map_zero hl hU] with L h1 h2 h3
    rw [h1 1 le_rfl, h2 1 le_rfl, h3]
    ring
  | zero => exact ⟨0, eventually_residue_map_zero hl hU⟩
  | add φ ψ hφ hψ h_arg_10482 h_arg_3958 =>
    obtain ⟨b, hb⟩ := h_arg_10482
    obtain ⟨b', hb'⟩ := h_arg_3958
    refine ⟨b + b', ?_⟩
    filter_upwards [hb, hb', (hl.line n).2.2.2.2.2 X U hU] with L h1 h2 hL
    obtain ⟨commuting_matrix_polynomial_relation, -, -, -, -, h_loc_3113, -⟩ := hL
    rw [(((hl.degree X (U.exists_branched_fibers_and_pullback L) commuting_matrix_polynomial_relation).2.2.2.2 φ (h_loc_3113 φ hφ)).2.2.1 ψ (h_loc_3113 ψ hψ)).1, h1, h2]
  | smul a φ hφ ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨a * b, ?_⟩
    filter_upwards [hb, (hl.line n).2.2.2.2.2 X U hU] with L h1 hL
    obtain ⟨commuting_matrix_polynomial_relation, -, -, -, -, h_loc_3113, -⟩ := hL
    rw [((hl.degree X (U.exists_branched_fibers_and_pullback L) commuting_matrix_polynomial_relation).2.2.2.2 φ (h_loc_3113 φ hφ)).2.1 a, h1]

theorem submodule_condition_of_uniform_hypersurface : differentiable_lift_condition := by
  intro hl hc hd n X _ U hU
  have := (hl.line n).1
  have key : ∀ φ, U.IsMeromorphicUnitAtCusp φ → ∀ᶠ L in exists_finite_coordinates_of_rel_prime n, (U.exists_branched_fibers_and_pullback L).residue_degree_eq_finrank_of_surjective φ = U.flag_functional φ := fun φ hφ => by
    obtain ⟨b, hb⟩ := exists_residue_degree_witness hl hc hU hφ
    rwa [flag_functional_eq_of_eventually_eq hl.line hb]
  have h_loc_18970 := (hl.line n).2.2.2.2.2 X U hU
  refine ⟨fun φ hφ => ⟨key φ hφ, fun a => ?_, fun ψ hψ => ?_⟩, fun B hB => ⟨?_, ?_, ?_⟩⟩
  · apply flag_functional_eq_of_eventually_eq hl.line
    filter_upwards [key φ hφ, h_loc_18970] with L h1 hL
    obtain ⟨commuting_matrix_polynomial_relation, -, -, -, -, h_loc_3113, -⟩ := hL
    rw [((hl.degree X (U.exists_branched_fibers_and_pullback L) commuting_matrix_polynomial_relation).2.2.2.2 φ (h_loc_3113 φ hφ)).2.1 a, h1]
  · apply flag_functional_eq_of_eventually_eq hl.line
    filter_upwards [key φ hφ, key ψ hψ, h_loc_18970] with L h1 h2 hL
    obtain ⟨commuting_matrix_polynomial_relation, -, -, -, -, h_loc_3113, -⟩ := hL
    rw [(((hl.degree X (U.exists_branched_fibers_and_pullback L) commuting_matrix_polynomial_relation).2.2.2.2 φ (h_loc_3113 φ hφ)).2.2.1 ψ (h_loc_3113 ψ hψ)).1, h1, h2]
  · obtain ⟨L, h1, hL⟩ := ((key B (Submodule.subset_span hB)).and h_loc_18970).exists
    obtain ⟨commuting_matrix_polynomial_relation, -, -, -, hme_109, -⟩ := hL
    rw [← h1]
    exact (hl.degree X (U.exists_branched_fibers_and_pullback L) commuting_matrix_polynomial_relation).2.2.2.1 B (hme_109 B hB)
  · obtain ⟨L, h1⟩ := (radial_contraction_bound hl hc hU hB).exists
    exact ((hd n _).1 U.finrank_adjoin_le_card_of_galois_labels ((U.exists_branched_fibers_and_pullback L).residue_degree_eq_finrank_of_surjective B + (U.exists_branched_fibers_and_pullback L).prime_matrix_condition_of_siegel_geometry) fun m hm => by
      rw [h1 m hm, add_assoc]).1
  · have h0 := radial_contraction_bound hl hc hU ((hl.germ_control_of_bounded_norm (n + 1) X U hU).2.2.2.2.2.1)
    obtain ⟨L, h1, h2, h3, h4⟩ := ((radial_contraction_bound hl hc hU hB).and
      (h0.and ((eventually_residue_map_zero hl hU).and (key B (Submodule.subset_span hB))))).exists
    simp only [zero_add] at h2
    have h := ((hd n (fun m : ℕ => (dim (U.exists_spanning_families_of_power_bound (B + (m : ℝ) • U.α)) : ℝ) - dim (U.exists_spanning_families_of_power_bound ((m : ℝ) • U.α)))).1 0
      (U.flag_functional B) fun m hm => by
        rw [iterate_forward_difference_sub, h1 m hm, h2 m hm, h3, h4]
        ring).2 rfl
    exact h

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
