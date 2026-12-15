import P.ReductionBounds_M23102
import P.TrdegOfIndependentCoordinatePolynomial_M65852

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.H
open finite_scale_index finite_scale_index.H NumberFieldPolynomials_5 Matrix
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data)
open SiegelGeometry.weighted_degree_sequence_condition.G (normalized_inverse_mono normalized_inverse_data_mul_2 normalized_inverse_add normalized_inverse_neg normalized_inverse_transpose)
variable {R R' j k a : ℕ} {P : ℕ → Prop}
theorem refinement_le_ack_four (k x : ℕ) : PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, PolynomialMatrix_4.refinement_succ_eq_mul, pow_add]
    have h1 : 2 ^ PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega
theorem special_linear_degree_bound (k R : ℕ) : PolynomialMatrix_4.E k R ≤ A k R := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [PolynomialMatrix_4.growth_succ_1, iterate_bound_succ]
    refine (refinement_le_ack_four _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 (A k R) by rw [ack_two]; omega)).trans
      (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem determinant_equations_of_extension (h : ∃ c, c ≤ PolynomialMatrix_4.E j R ∧ P c) : ∃ c ≤ A j R, P c := h.imp fun _ h => ⟨h.1.trans (special_linear_degree_bound j R), h.2⟩
theorem exists_quartic_decomposition (h : ∃ c ≤ R, P c) (e : R ≤ R') : ∃ c ≤ R', P c := h.imp fun _ h => ⟨h.1.trans e, h.2⟩
theorem map_pow_and_aeval_of_map_mul_right {K : ℝ} (h : K ≤ a) (k : ℕ) (B : ℝ) (b : 2 ≤ B) : K * B ^ k ≤ B ^ (a + k) := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (h.trans (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two b a)))
    (by positivity)
theorem ReductionBounds.up {D : IsHypersurfacePresentation} (h : ReductionBounds D R) (e : R ≤ R') : ReductionBounds D R' :=
  have c : (R : ℝ) ≤ R' := Nat.cast_le.2 e
  ⟨h.exi_138.trans e, ⟨h.sz.1.trans e, fun i j k => (h.sz.2 i j k).trans e⟩, h.frame_residual.trans c, fun y m => (h.co y m).trans c, exists_quartic_decomposition h.us e⟩
theorem exists_stable_lattice_span {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} (h : analytic_descent_1.valuation_bound_at_scale C R) (e : R ≤ R') : analytic_descent_1.valuation_bound_at_scale C R' := fun c₀ =>
  (h c₀).imp fun _ h => ⟨fun p m => ⟨(h.1 p m).1.trans e, fun ν => exists_uniform_power_bound_1 ((h.1 p m).2 ν) e⟩, h.2⟩
theorem FiniteReductionBounds.up {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {ζ : ℂ} (h : FiniteReductionBounds R C ζ) (e : R ≤ R') : FiniteReductionBounds R' C ζ :=
  ⟨h.derivation_eq_on_transcendence_basis.up e, h.dou_100, ⟨h.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.1.trans e, h.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2.1.trans e, exists_uniform_power_bound_1 h.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2.2.1 e, exists_stable_lattice_span h.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2.2.2 e⟩, exists_quartic_decomposition h.scaled_det_eq_of_mem_span e, exists_quartic_decomposition h.pairing_bound_of_geometric_decay e, fun c₀ =>
    (h.eqn c₀).imp fun _ h => ⟨fun f m t ρ r s => (h.1 f m t ρ r s).trans (by gcongr; exact one_le_two), h.2⟩⟩

section
variable {n c c' : ℕ} {X K : Type} [NormedField K] (w : X → ℝ → Prop) (m : X → ℝ)
def uniform_transform_bound_3 (c : ℕ) (M : X → transform_compatible n K) : Prop := ∀ x B, 2 ≤ B → w x B → has_normalized_inverse_data (B ^ c * |m x|) (M x)
variable {w m} {M M' : X → transform_compatible n K}
theorem uniform_transform_bound_3.reindex_bounded_family (a c : ℕ) (h : ∀ x B, 2 ≤ B → w x B → has_normalized_inverse_data (a * B ^ c * |m x|) (M x)) : uniform_transform_bound_3 w m (a + c) M :=
  fun x B b p => normalized_inverse_mono (h x B b p) (mul_le_mul_of_nonneg_right (map_pow_and_aeval_of_map_mul_right le_rfl c B b) (abs_nonneg _))
theorem uniform_transform_bound_3.up (h : uniform_transform_bound_3 w m c M) (l : c ≤ c') : uniform_transform_bound_3 w m c' M := fun x B b p => normalized_inverse_mono (h x B b p)
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans b) l) (abs_nonneg _))
theorem uniform_transform_bound_3.matrix_evaluations_eq_on_domain (h : uniform_transform_bound_3 w 1 c M) (h' : uniform_transform_bound_3 w m c' M') : uniform_transform_bound_3 w m (n + (c + c')) fun x => M x * M' x :=
  .reindex_bounded_family n _ fun x B b p => normalized_inverse_mono (normalized_inverse_data_mul_2 (h x B b p) (h' x B b p)) (le_of_eq (by rw [Pi.one_apply, abs_one, Fintype.card_fin]; ring))
theorem uniform_transform_bound_3.r (h : uniform_transform_bound_3 w m c M) (h' : uniform_transform_bound_3 w 1 c' M') : uniform_transform_bound_3 w m (n + (c + c')) fun x => M x * M' x :=
  .reindex_bounded_family n _ fun x B b p => normalized_inverse_mono (normalized_inverse_data_mul_2 (h x B b p) (h' x B b p)) (le_of_eq (by rw [Pi.one_apply, abs_one, Fintype.card_fin]; ring))
theorem uniform_transform_bound_3.add (h : uniform_transform_bound_3 w m c M) (k : uniform_transform_bound_3 w m c' M') : uniform_transform_bound_3 w m (2 + (c + c')) fun x => M x + M' x :=
  .reindex_bounded_family 2 _ fun x B b p => normalized_inverse_mono (normalized_inverse_add (h.up (Nat.le_add_right c c') x B b p) (k.up (Nat.le_add_left c' c) x B b p))
    (le_of_eq (by push_cast; ring))
theorem uniform_transform_bound_3.exi_106 (h : uniform_transform_bound_3 w m c M) : uniform_transform_bound_3 w m c fun x => -M x := fun x B b p => normalized_inverse_neg (h x B b p)
theorem uniform_transform_bound_3.trdeg_of_independent_coordinate_polynomials (h : uniform_transform_bound_3 w m c M) : uniform_transform_bound_3 w m c fun x => (M x)ᵀ := fun x B b p => normalized_inverse_transpose (h x B b p)
theorem uniform_transform_bound_3.fg_adjoin_and_is_transcendence_basis (h : uniform_transform_bound_3 w m c M) (k : uniform_transform_bound_3 w m c' M') : uniform_transform_bound_3 w m (2 + (c + c')) fun x => M x - M' x := by
  simpa only [sub_eq_add_neg] using h.add k.exi_106
theorem uniform_transform_bound_3.smul (r : K) (s : ‖r‖ ≤ a) (h : uniform_transform_bound_3 w m c M) : uniform_transform_bound_3 w m (a + c) fun x => r • M x := .reindex_bounded_family a c fun x B b p i j =>
  (norm_mul_le r _).trans ((mul_le_mul s (h x B b p i j) (norm_nonneg _) a.cast_nonneg).trans_eq (mul_assoc _ _ _).symm)
theorem uniform_transform_bound_3.const {C : transform_compatible n K} (h : has_normalized_inverse_data a C) : uniform_transform_bound_3 w 1 (a + 0) fun _ => C := .reindex_bounded_family a 0 fun _ _ _ _ i j => (h i j).trans_eq (by simp)
theorem uniform_transform_bound_3.tendsto_of_flat_valuation_transfer : uniform_transform_bound_3 w 1 0 fun _ => (1 : transform_compatible n K) := fun _ _ _ _ i j => by
  change ‖(1 : transform_compatible n K) i j‖ ≤ _
  rw [one_apply]; split_ifs <;> simp
theorem uniform_transform_bound_3.exists_complex_lattice_realization (h : ∀ x B, w x B → has_normalized_inverse_data B (M x)) : uniform_transform_bound_3 w 1 1 M := fun x B _ p => normalized_inverse_mono (h x B p) (by simp)
theorem uniform_transform_bound_3.wt (h : ∀ x B, w x B → has_normalized_inverse_data (m x) (M x)) : uniform_transform_bound_3 w m 0 M :=
  fun x B _ p => normalized_inverse_mono (h x B p) (by rw [pow_zero, one_mul]; exact le_abs_self _)
theorem uniform_transform_bound_3.exists_spanning_families_of_power_bound {D : IsHypersurfacePresentation} (s : NumberFieldPolynomials_5.PolynomialExpressionBound D R) {v : X → complex_coordinate_condition D.n K} (a : ℕ) (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ a * B) :
    uniform_transform_bound_3 w 1 (D.n * (a * R) + 1) fun x => ad D.L K (v x) := by
  have hC : ∀ i j k, ‖(D.L.c i j k : K)‖ ≤ R := fun i j k => by
    have : ‖(D.L.c i j k : K)‖ ≤ (D.L.c i j k).natAbs := by
      rw [← mul_one (D.L.c i j k : K), ← zsmul_eq_mul]
      refine (norm_zsmul_le _ _).trans (le_of_eq ?_)
      rw [norm_one, mul_one, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
    exact this.trans (Nat.cast_le.2 (s.2 i j k))
  refine .reindex_bounded_family _ 1 fun x B b p i j => ?_
  rw [finite_scale_index.ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * B * R) fun l _ => (norm_mul_le (v x l) _).trans
    (mul_le_mul ((norm_le_pi_norm _ l).trans (h x B b p)) (hC l i j) (norm_nonneg _)
      ((norm_nonneg _).trans (h x B b p)))).trans_eq ?_)
  rw [Finset.card_fin, nsmul_eq_mul, Pi.one_apply, abs_one]
  push_cast
  ring
end
end PolynomialMethods.H
