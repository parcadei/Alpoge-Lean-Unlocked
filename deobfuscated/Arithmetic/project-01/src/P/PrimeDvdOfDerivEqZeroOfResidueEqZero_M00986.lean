import P.ResidueMatrixCondition_M90018
import P.PeriodCoordinateListHolds_M61749
import P.ToRealMul_M14486
import P.ToRealMul_M50828
import P.ComplexStructureFactorIdentities_M98114
import P.MatrixFieldConditionHolds_M57956

set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace TorsionPoints_1.P.RationalSiegelAction

variable {g : ℕ}

theorem to_real_mul (a b : SiegelGeometry.upper_half_plane_relation g ℚ) : SiegelGeometry.toR (a * b) = SiegelGeometry.toR a * SiegelGeometry.toR b := by
  ext i j; simp [SiegelGeometry.toR, Matrix.mul_apply]

theorem trace_to_real (a : SiegelGeometry.upper_half_plane_relation g ℚ) : (SiegelGeometry.toR a).trace = (a.trace : ℝ) := by
  simp [SiegelGeometry.toR, Matrix.trace]

theorem to_real_add (a b : SiegelGeometry.upper_half_plane_relation g ℚ) : SiegelGeometry.toR (a + b) = SiegelGeometry.toR a + SiegelGeometry.toR b := by
  ext i j; simp [SiegelGeometry.toR]

theorem to_real_rat_smul (r : ℚ) (a : SiegelGeometry.upper_half_plane_relation g ℚ) : SiegelGeometry.toR (r • a) = (r : ℝ) • SiegelGeometry.toR a := by
  ext i j; simp [SiegelGeometry.toR]

theorem to_real_zero : SiegelGeometry.toR (0 : SiegelGeometry.upper_half_plane_relation g ℚ) = 0 := by
  ext i j; simp [SiegelGeometry.toR]

theorem ske_100 (S : Set (SiegelGeometry.upper_half_plane_relation g ℚ)) (w : SiegelGeometry.upper_half_plane_relation g ℚ) (h : ∀ a ∈ S, (w * a).trace = 0) :
    ∀ Z ∈ SiegelGeometry.real_span_of_rational_matrices S, (SiegelGeometry.toR w * Z).trace = 0 := by
  intro Z int_109
  induction int_109 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    change (SiegelGeometry.toR w * SiegelGeometry.toR a).trace = 0
    rw [← to_real_mul, trace_to_real, h a ha, Rat.cast_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

theorem commute_local_parameter_pow (S : Set (SiegelGeometry.upper_half_plane_relation g ℚ)) (z : SiegelGeometry.upper_half_plane_relation g ℚ) (h : ∀ b ∈ S, z * b = b * z) :
    ∀ Y ∈ SiegelGeometry.real_span_of_rational_matrices S, Y * SiegelGeometry.toR z = SiegelGeometry.toR z * Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    change SiegelGeometry.toR b * SiegelGeometry.toR z = SiegelGeometry.toR z * SiegelGeometry.toR b
    rw [← to_real_mul, ← to_real_mul, h b hb]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]

theorem exists_spanning_field_generators {𝔩 : SiegelGeometry.Lie g} {τ : SiegelGeometry.WittCoordinateLift g} (hs : τ ∈ SiegelGeometry.exi_130 g) (commuting_matrix_polynomial_relation : SiegelGeometry.upper_half_plane_condition_1 𝔩)
    (hc : SiegelGeometry.complex_of_rooted_direction_system τ ∈ SiegelGeometry.derivation_residue_set 𝔩) : SiegelGeometry.lie_subspace_compatible 𝔩 τ :=
  ⟨hs, commuting_matrix_polynomial_relation, fun A hA => ((SiegelGeometry.period_coordinate_list_holds g).2.2 𝔩).2.2.1 _ hc _ ((((SiegelGeometry.period_coordinate_list_holds g).2.2 𝔩).2.1 A).2 hA)⟩

theorem eq_zero_of_residue_pairings {𝔩 : SiegelGeometry.Lie g} {τ : SiegelGeometry.WittCoordinateLift g} (hN : SiegelGeometry.lie_subspace_compatible 𝔩 τ) {w : SiegelGeometry.upper_half_plane_relation g ℚ} (hw : w ∈ 𝔩)
    (h : ∀ a ∈ 𝔩, (w * a).trace = 0) : w = 0 := by
  have h1 := (SiegelGeometry.lie_trace_nondegenerate g 𝔩 τ hN).2.1 (SiegelGeometry.toR w) ((((SiegelGeometry.period_coordinate_list_holds g).2.2 𝔩).2.1 w).2 hw)
    (ske_100 (𝔩 : Set (SiegelGeometry.upper_half_plane_relation g ℚ)) w h)
  ext i j
  have := congrArg (fun M => M i j) h1
  simpa [SiegelGeometry.toR] using this

theorem eval_weighted_homogeneous_scale {ι : Type} [Fintype ι] (a : Matrix ι ι ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ A : Matrix ι ι ℤ, (d : ℚ) • a = A.map (Int.cast : ℤ → ℚ) := by
  classical
  have hd : ∀ i j, (a i j).den ∣ ∏ p : ι × ι, (a p.1 p.2).den := fun i j =>
    Finset.dvd_prod_of_mem (fun p : ι × ι => (a p.1 p.2).den) (Finset.mem_univ (i, j))
  refine ⟨∏ p : ι × ι, (a p.1 p.2).den, Finset.prod_pos fun p _ => (a p.1 p.2).den_pos,
    Matrix.of fun i j => (((∏ p : ι × ι, (a p.1 p.2).den) / (a i j).den : ℕ) : ℤ) * (a i j).num, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  have e : ((∏ p : ι × ι, (a p.1 p.2).den : ℕ) : ℚ) =
      (((∏ p : ι × ι, (a p.1 p.2).den) / (a i j).den : ℕ) : ℚ) * (a i j).den := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (hd i j)]
  rw [e, mul_assoc, mul_comm ((a i j).den : ℚ) (a i j), Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]

theorem exists_approx_of_decomposition_invariant {τ : SiegelGeometry.WittCoordinateLift g} (hN : SiegelGeometry.lie_subspace_compatible (SiegelGeometry.subobject_of_weighted_submodule τ) τ) (a : SiegelGeometry.upper_half_plane_relation g ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ m ∈ SiegelGeometry.subobject_of_weighted_submodule τ, ∀ y ∈ SiegelGeometry.subobject_of_weighted_submodule τ, (((n : ℚ) • a - m) * y).trace = 0 := by
  have P := SiegelGeometry.lie_trace_nondegenerate g _ τ hN
  obtain ⟨N, hN'⟩ := P.2.2.1
  obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := (P.2.2.2.1 N).1 hN'
  obtain ⟨d, hd, A, hA⟩ := eval_weighted_homogeneous_scale a
  have hA' : (d : ℚ) • a = SiegelGeometry.exists_derivation_over_algebraic_extension A := hA
  obtain ⟨h1, h2⟩ := wed_100 A
  refine ⟨N * d, Nat.mul_pos height_cons_one_le_sum hd, _, h1, fun y hy => ?_⟩
  rw [Nat.cast_mul, ← smul_smul, hA']
  exact h2 y hy

def prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (𝔥 : SiegelGeometry.Lie g) : Submodule ℚ (SiegelGeometry.upper_half_plane_relation g ℚ) where
  carrier := {x | ∀ y ∈ 𝔥, x * y = y * x}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro y hy
    rw [Matrix.add_mul, Matrix.mul_add, ha y hy, hb y hy]
  zero_mem' := by simp
  smul_mem' := fun r x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro y hy
    rw [Matrix.smul_mul, Matrix.mul_smul, hx y hy]

theorem lie_centralizer_eq_submodule_centralizer (𝔥 : SiegelGeometry.Lie g) : (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero 𝔥 : Set (SiegelGeometry.upper_half_plane_relation g ℚ)) =
    MatrixSubmoduleGeometry.transcendental_div_of_algebraic_independent (𝔥.toSubmodule : Set (SiegelGeometry.upper_half_plane_relation g ℚ)) ((⊥ : Submodule ℚ (SiegelGeometry.upper_half_plane_relation g ℚ)) : Set (SiegelGeometry.upper_half_plane_relation g ℚ)) := by
  ext x
  show (∀ y ∈ 𝔥, x * y = y * x) ↔ ∀ y ∈ (𝔥.toSubmodule : Set (SiegelGeometry.upper_half_plane_relation g ℚ)),
    x * y - y * x ∈ ((⊥ : Submodule ℚ (SiegelGeometry.upper_half_plane_relation g ℚ)) : Set (SiegelGeometry.upper_half_plane_relation g ℚ))
  simp [sub_eq_zero]

def exists_common_valuation_denominator (𝔥 : SiegelGeometry.Lie g) : Submodule ℚ (SiegelGeometry.upper_half_plane_relation g ℚ) := 𝔥.toSubmodule ⊓ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero 𝔥

def adjoint_conjugate_bracket_coordinates (𝔥 : SiegelGeometry.Lie g) (τ : SiegelGeometry.WittCoordinateLift g) : Submodule ℚ (SiegelGeometry.upper_half_plane_relation g ℚ) where
  carrier := {z | z ∈ exists_common_valuation_denominator 𝔥 ∧ (SiegelGeometry.complex_of_rooted_direction_system τ * SiegelGeometry.toR z).trace = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨add_mem ha.1 hb.1, by rw [to_real_add, Matrix.mul_add, Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, by rw [to_real_zero, Matrix.mul_zero, Matrix.trace_zero]⟩
  smul_mem' := fun r z hz =>
    ⟨Submodule.smul_mem _ r hz.1, by rw [to_real_rat_smul, Matrix.mul_smul, Matrix.trace_smul, hz.2, smul_zero]⟩

theorem trace_product_eq_zero {𝔥 : SiegelGeometry.Lie g} {τ : SiegelGeometry.WittCoordinateLift g} {z : SiegelGeometry.upper_half_plane_relation g ℚ} (h : z ∈ adjoint_conjugate_bracket_coordinates 𝔥 τ) :
    z ∈ 𝔥 ∧ (∀ b ∈ 𝔥, z * b = b * z) ∧ (SiegelGeometry.complex_of_rooted_direction_system τ * SiegelGeometry.toR z).trace = 0 :=
  ⟨(Submodule.mem_inf.1 h.1).1, (Submodule.mem_inf.1 h.1).2, h.2⟩

def pp (U : Submodule ℚ (SiegelGeometry.upper_half_plane_relation g ℚ)) : Submodule ℚ (SiegelGeometry.upper_half_plane_relation g ℚ) where
  carrier := {x | ∀ y ∈ U, (x * y).trace = 0}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro y hy
    rw [Matrix.add_mul, Matrix.trace_add, ha y hy, hb y hy, add_zero]
  zero_mem' := by simp
  smul_mem' := fun r x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro y hy
    rw [Matrix.smul_mul, Matrix.trace_smul, hx y hy, smul_zero]

def mat_100 (𝔥 : SiegelGeometry.Lie g) (z : SiegelGeometry.upper_half_plane_relation g ℚ) (hz : ∀ b ∈ 𝔥, z * b = b * z) : SiegelGeometry.Lie g where
  carrier := {x | x ∈ 𝔥 ∧ (x * z).trace = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨add_mem ha.1 hb.1, by rw [Matrix.add_mul, Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  smul_mem' := fun r x hx =>
    ⟨𝔥.smul_mem r hx.1, by rw [Matrix.smul_mul, Matrix.trace_smul, hx.2, smul_zero]⟩
  lie_mem' := fun {x y} hx hy => ⟨𝔥.lie_mem hx.1 hy.1, by
    rw [Ring.lie_def, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm y, Matrix.mul_assoc, hz y hy.1, sub_self]⟩

theorem mem_of_commute_and_trace_eq_zero {𝔥 : SiegelGeometry.Lie g} {τ : SiegelGeometry.WittCoordinateLift g} (hc : SiegelGeometry.complex_of_rooted_direction_system τ ∈ SiegelGeometry.derivation_residue_set 𝔥) {z : SiegelGeometry.upper_half_plane_relation g ℚ}
    (hz : ∀ b ∈ 𝔥, z * b = b * z) (ht : (SiegelGeometry.complex_of_rooted_direction_system τ * SiegelGeometry.toR z).trace = 0) :
    SiegelGeometry.complex_of_rooted_direction_system τ ∈ SiegelGeometry.derivation_residue_set (mat_100 𝔥 z hz) := by
  obtain ⟨T, hT⟩ := ((SiegelGeometry.period_coordinate_list_holds g).1 𝔥.toSubmodule).2
  have e1 : (𝔥 : Set (SiegelGeometry.upper_half_plane_relation g ℚ)) = {A | ∀ B ∈ (T : Set (SiegelGeometry.upper_half_plane_relation g ℚ)), (B * A).trace = 0} :=
    Set.ext hT
  have e2 : ((mat_100 𝔥 z hz : SiegelGeometry.Lie g) : Set (SiegelGeometry.upper_half_plane_relation g ℚ)) =
      {A | ∀ B ∈ insert z (T : Set (SiegelGeometry.upper_half_plane_relation g ℚ)), (B * A).trace = 0} := by
    ext A
    have hA := hT A
    simp only [LieSubalgebra.mem_toSubmodule] at hA
    show (A ∈ 𝔥 ∧ (A * z).trace = 0) ↔ ∀ B ∈ insert z (T : Set (SiegelGeometry.upper_half_plane_relation g ℚ)), (B * A).trace = 0
    rw [Set.forall_mem_insert, hA, Matrix.trace_mul_comm A z]
    exact and_comm
  have h1 : SiegelGeometry.complex_of_rooted_direction_system τ ∈ SiegelGeometry.real_span_of_rational_matrices {A | ∀ B ∈ (T : Set (SiegelGeometry.upper_half_plane_relation g ℚ)), (B * A).trace = 0} := by
    rw [← e1]; exact hc
  rw [(SiegelGeometry.period_coordinate_list_holds g).2.1] at h1
  show SiegelGeometry.complex_of_rooted_direction_system τ ∈ SiegelGeometry.real_span_of_rational_matrices ((mat_100 𝔥 z hz : SiegelGeometry.Lie g) : Set (SiegelGeometry.upper_half_plane_relation g ℚ))
  rw [e2, (SiegelGeometry.period_coordinate_list_holds g).2.1, Set.forall_mem_insert]
  exact ⟨by rw [Matrix.trace_mul_comm]; exact ht, h1⟩

theorem equivariant_factor_comparison {𝔥 : SiegelGeometry.Lie g} {τ : SiegelGeometry.WittCoordinateLift g} (hs : τ ∈ SiegelGeometry.exi_130 g) (hc : SiegelGeometry.complex_of_rooted_direction_system τ ∈ SiegelGeometry.derivation_residue_set 𝔥) :
    ∀ x ∈ SiegelGeometry.subobject_of_weighted_submodule τ, ∀ z ∈ adjoint_conjugate_bracket_coordinates 𝔥 τ, (x * z).trace = 0 := by
  intro x hx z hz
  obtain ⟨-, bounded_integral_weighted_coeff, ht⟩ := trace_product_eq_zero hz
  exact (show x ∈ 𝔥 ∧ (x * z).trace = 0 from
    ((SiegelGeometry.exponential_coordinate_list_holds g).2.2.2.2 τ hs).2 _ (mem_of_commute_and_trace_eq_zero hc bounded_integral_weighted_coeff ht) hx).2

theorem exists_surjective_lie_charts {𝔥 : SiegelGeometry.Lie g} {τ : SiegelGeometry.WittCoordinateLift g} (hA : SiegelGeometry.finite_place_chordal_distance_properties.lie_lift_compatible 𝔥 τ) {a : SiegelGeometry.upper_half_plane_relation g ℚ} (ha : a ∈ 𝔥) :
    ∃ n : ℕ, 0 < n ∧ ∃ m ∈ SiegelGeometry.subobject_of_weighted_submodule τ, (n : ℚ) • a - m ∈ adjoint_conjugate_bracket_coordinates 𝔥 τ := by
  have hs := hA.1.1
  have height_condition_finitely_generated_subfield := (SiegelGeometry.exponential_coordinate_list_holds g).2.2.2.2 τ hs
  have h_loc_4948 := exists_spanning_field_generators hs height_condition_finitely_generated_subfield.1.2.1 height_condition_finitely_generated_subfield.1.2.2
  have hlo_162 := exists_spanning_field_generators hs hA.1.2.1 hA.1.2.2
  have le := height_condition_finitely_generated_subfield.2 𝔥 hA.1.2.2
  obtain ⟨n, hn, m, hm, ho⟩ := exists_approx_of_decomposition_invariant h_loc_4948 a
  refine ⟨n, hn, m, hm, ?_⟩
  set w := (n : ℚ) • a - m with h_loc_18223
  clear_value w
  have hw : w ∈ 𝔥 := by rw [h_loc_18223]; exact sub_mem (𝔥.smul_mem _ ha) (le hm)
  have hcz : ∀ b ∈ 𝔥, w * b = b * w := fun b hb => by
    have hl : w * b - b * w ∈ 𝔥 := by
      have := 𝔥.lie_mem hw hb
      rwa [Ring.lie_def] at this
    refine sub_eq_zero.1 (eq_zero_of_residue_pairings hlo_162 hl fun c hc => ?_)
    calc ((w * b - b * w) * c).trace = (w * (b * c - c * b)).trace := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc,
            Matrix.mul_assoc, Matrix.trace_mul_comm b, Matrix.mul_assoc]
      _ = 0 := ho _ (hA.2 b hb c hc)
  have trace_bound_of_entry_bounds : (SiegelGeometry.complex_of_rooted_direction_system τ * SiegelGeometry.toR w).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    exact ske_100 (SiegelGeometry.subobject_of_weighted_submodule τ : Set (SiegelGeometry.upper_half_plane_relation g ℚ)) w ho _ height_condition_finitely_generated_subfield.1.2.2
  show w ∈ exists_common_valuation_denominator 𝔥 ∧ (SiegelGeometry.complex_of_rooted_direction_system τ * SiegelGeometry.toR w).trace = 0
  exact ⟨Submodule.mem_inf.2 ⟨hw, (show ∀ y ∈ 𝔥, w * y = y * w from hcz)⟩, trace_bound_of_entry_bounds⟩

theorem transition_eq_lie_inter_bracket {𝔥 : SiegelGeometry.Lie g} {τ : SiegelGeometry.WittCoordinateLift g} (hA : SiegelGeometry.finite_place_chordal_distance_properties.lie_lift_compatible 𝔥 τ) :
    SiegelGeometry.finite_place_chordal_distance_properties.optional_place_transition (SiegelGeometry.subobject_of_weighted_submodule τ) = (𝔥.toSubmodule : Set (SiegelGeometry.upper_half_plane_relation g ℚ)) ∩ (pp (adjoint_conjugate_bracket_coordinates 𝔥 τ) : Set (SiegelGeometry.upper_half_plane_relation g ℚ)) := by
  have hs := hA.1.1
  have le := ((SiegelGeometry.exponential_coordinate_list_holds g).2.2.2.2 τ hs).2 𝔥 hA.1.2.2
  have d1 := equivariant_factor_comparison (𝔥 := 𝔥) hs hA.1.2.2
  have hlo_162 := exists_spanning_field_generators hs hA.1.2.1 hA.1.2.2
  ext x
  constructor
  · intro hx
    exact ⟨le hx, d1 x hx⟩
  · rintro ⟨hx, hp⟩
    have hx' : x ∈ 𝔥 := hx
    have hp' : ∀ y ∈ adjoint_conjugate_bracket_coordinates 𝔥 τ, (x * y).trace = 0 := hp
    obtain ⟨n, hn, m, hm, hw⟩ := exists_surjective_lie_charts hA hx'
    have wp : ∀ y ∈ adjoint_conjugate_bracket_coordinates 𝔥 τ, (((n : ℚ) • x - m) * y).trace = 0 := fun y hy => by
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, hp' y hy,
        d1 m hm y hy, smul_zero, sub_zero]
    have wei_121 : (n : ℚ) • x - m = 0 := by
      refine eq_zero_of_residue_pairings hlo_162 (trace_product_eq_zero hw).1 fun a ha => ?_
      obtain ⟨n', hn', m', hm', hw'⟩ := exists_surjective_lie_charts hA ha
      have h1 := wp _ hw'
      have h2 : (((n : ℚ) • x - m) * m').trace = 0 := by
        rw [Matrix.trace_mul_comm]; exact d1 m' hm' _ hw
      rw [Matrix.mul_sub, Matrix.trace_sub, h2, sub_zero, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_zero] at h1
      exact h1.resolve_left (by exact_mod_cast hn'.ne')
    have h3 : (n : ℚ) • x ∈ SiegelGeometry.subobject_of_weighted_submodule τ := by rw [sub_eq_zero.1 wei_121]; exact hm
    have := (SiegelGeometry.subobject_of_weighted_submodule τ).smul_mem ((n : ℚ)⁻¹) h3
    rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul] at this

end TorsionPoints_1.P.RationalSiegelAction

namespace TorsionPoints_1.P
open TorsionPoints_1.P.RationalSiegelAction

theorem associated_subspace_eq_span_orbit (rel : siegel_family_number_field_valuation_condition) (num : finite_fiber_closure) : finite_index_condition := by
  intro h R X τ 𝔥 hR h4 hA hX
  have hκ : Fintype.card (Fin h ⊕ Fin h) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨c1, hc1, map_zeta_ratio_inv_action⟩ := MatrixSubmoduleGeometry.Z.matrix_field_condition_holds_1 (Fin h ⊕ Fin h) R hR hκ
  obtain ⟨c2, nor_101, determinant_product_equations_of_fintype⟩ := MatrixSubmoduleGeometry.Z.matrix_condition_of_maximal_difference MatrixSubmoduleGeometry.intertwine_and_conjugate_hom (Fin h ⊕ Fin h) R hR hκ
  have norm_pow_sub_pow_le_3 : ∀ (k c Y : ℕ), c ≤ PolynomialMatrix_4.E k R → ((Y : ℝ) + 2) ^ c ≤ (exists_uniform_valuation_bound_of_is_algebraic k R Y : ℝ) := fun k c Y hc => by
    simp only [TorsionPoints_1.exists_uniform_valuation_bound_of_is_algebraic, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)]) hc
  have up : ∀ (a b c Y Z : ℕ), a < c → b < c → Y ≤ exists_uniform_valuation_bound_of_is_algebraic b R Z → (exists_uniform_valuation_bound_of_is_algebraic a R Y : ℝ) ≤ (exists_uniform_valuation_bound_of_is_algebraic c R Z : ℝ) :=
    fun a b c Y Z h1 h2 h3 => by exact_mod_cast num.1 a b c R Y Z hR h1 h2 h3
  have h_loc_20119 : ∀ a Y : ℕ, (Y : ℝ) ≤ (exists_uniform_valuation_bound_of_is_algebraic a R Y : ℝ) := fun a Y => by
    exact_mod_cast (num.2.1 a R Y hR).1
  have mono : ∀ (U : Set (SiegelGeometry.upper_half_plane_relation h ℚ)) (Y Z : ℝ), 0 ≤ Y → Y ≤ Z → MatrixSubmoduleGeometry.projective_point_field_condition U Y → MatrixSubmoduleGeometry.projective_point_field_condition U Z :=
    fun U Y Z h0 h1 hs => (determinant_product_equations_of_fintype Y h0).1 U Z h1 hs
  have hs := hA.1.1
  have h_loc_17317 : MatrixSubmoduleGeometry.projective_point_field_condition ((⊥ : Submodule ℚ (SiegelGeometry.upper_half_plane_relation h ℚ)) : Set (SiegelGeometry.upper_half_plane_relation h ℚ)) (X : ℝ) := fun x hx => by
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    subst hx; exact zero_mem _
  have sh : MatrixSubmoduleGeometry.projective_point_field_condition ((𝔥.toSubmodule : Submodule ℚ (SiegelGeometry.upper_half_plane_relation h ℚ)) : Set (SiegelGeometry.upper_half_plane_relation h ℚ)) (X : ℝ) := hX
  have h_loc_18210 : MatrixSubmoduleGeometry.projective_point_field_condition ((prime_dvd_of_deriv_eq_zero_of_residue_eq_zero 𝔥 : Submodule ℚ (SiegelGeometry.upper_half_plane_relation h ℚ)) : Set (SiegelGeometry.upper_half_plane_relation h ℚ)) (exists_uniform_valuation_bound_of_is_algebraic 2 R X : ℝ) := by
    rw [lie_centralizer_eq_submodule_centralizer]
    exact mono _ _ _ (by positivity) (norm_pow_sub_pow_le_3 2 c2 X nor_101) ((determinant_product_equations_of_fintype X (by positivity)).2.2 _ _ sh h_loc_17317).2.2
  have h_loc_9242 : MatrixSubmoduleGeometry.projective_point_field_condition ((exists_common_valuation_denominator 𝔥 : Submodule ℚ (SiegelGeometry.upper_half_plane_relation h ℚ)) : Set (SiegelGeometry.upper_half_plane_relation h ℚ)) (exists_uniform_valuation_bound_of_is_algebraic 3 R X : ℝ) := by
    have := ((determinant_product_equations_of_fintype (exists_uniform_valuation_bound_of_is_algebraic 2 R X) (by positivity)).2.2 _ _ (mono _ _ _ (by positivity) (h_loc_20119 2 X) sh) h_loc_18210).2.1
    exact mono _ _ _ (by positivity)
      ((norm_pow_sub_pow_le_3 2 c2 _ nor_101).trans (up 2 2 3 _ X (by norm_num) (by norm_num) le_rfl)) this
  have h_loc_6006 : MatrixSubmoduleGeometry.projective_point_field_condition ((adjoint_conjugate_bracket_coordinates 𝔥 τ : Submodule ℚ (SiegelGeometry.upper_half_plane_relation h ℚ)) : Set (SiegelGeometry.upper_half_plane_relation h ℚ)) (exists_uniform_valuation_bound_of_is_algebraic 6 R X : ℝ) := by
    have := rel h R (exists_uniform_valuation_bound_of_is_algebraic 3 R X) τ (exists_common_valuation_denominator 𝔥) hR h4 hs (fun z hz => ⟨hA.1.2.1 z (Submodule.mem_inf.1 hz).1,
      commute_local_parameter_pow (𝔥 : Set (SiegelGeometry.upper_half_plane_relation h ℚ)) z (Submodule.mem_inf.1 hz).2 _ hA.1.2.2⟩) h_loc_9242
    exact mono _ _ _ (by positivity) (up 5 3 6 _ X (by norm_num) (by norm_num) le_rfl) this
  have h_loc_2693 : MatrixSubmoduleGeometry.projective_point_field_condition ((pp (adjoint_conjugate_bracket_coordinates 𝔥 τ) : Submodule ℚ (SiegelGeometry.upper_half_plane_relation h ℚ)) : Set (SiegelGeometry.upper_half_plane_relation h ℚ)) (exists_uniform_valuation_bound_of_is_algebraic 7 R X : ℝ) := by
    have := (map_zeta_ratio_inv_action (adjoint_conjugate_bracket_coordinates 𝔥 τ) (exists_uniform_valuation_bound_of_is_algebraic 6 R X) (by positivity) h_loc_6006).1
    exact mono _ _ _ (by positivity)
      ((norm_pow_sub_pow_le_3 1 c1 _ hc1).trans (up 1 6 7 _ X (by norm_num) (by norm_num) le_rfl)) this
  have := ((determinant_product_equations_of_fintype (exists_uniform_valuation_bound_of_is_algebraic 7 R X) (by positivity)).2.2 _ _ (mono _ _ _ (by positivity) (h_loc_20119 7 X) sh) h_loc_2693).2.1
  rw [transition_eq_lie_inter_bracket hA]
  exact mono _ _ _ (by positivity)
    ((norm_pow_sub_pow_le_3 2 c2 _ nor_101).trans (up 2 7 9 _ X (by norm_num) (by norm_num) le_rfl)) this

end TorsionPoints_1.P
