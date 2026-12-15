import P.SubmodulePreorder_M60356
import P.AuxiliaryHypothesis_M31360
import P.ExistsBoundedDegreeMap_M99968
import P.MatrixBoundsOfEntrywiseApprox_M44548
import Mathlib.RingTheory.WittVector.TeichmullerSeries

section

open Filter Topology
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.Pri_101

namespace prime_measure_square_corner_bounds
variable {L : Type} [CompleteValuedLattice L]

theorem dist_le_of_near_nonneg_pairing {x y : Mri_100 L} {δ : ℝ} (hδ : 0 ≤ δ) (h : SquareCornerBounds x y δ) : dist x y ≤
    δ * √(paired_integrals_eq_diagonal L) :=
  Mri_100.dist_le_of_mutual_shift hδ (fun a => h.1 a) fun a => h.2 a

theorem is_closed_square_corner_bounds (x : Mri_100 L) (δ : ℝ) : IsClosed {z : Mri_100 L | SquareCornerBounds x z δ} := by
  have eq : {z : Mri_100 L | SquareCornerBounds x z δ} = {z | x.represents_ultralimit_scalar_action (-δ) ≤ z} ∩ {z | z ≤ x.represents_ultralimit_scalar_action δ} := by
    ext z
    refine ⟨fun h => ⟨fun a => ?_, fun a => h.2 a⟩, fun h => ⟨fun a => ?_, fun a => h.2 a⟩⟩
    · simpa only [Mri_100.shift_step, sub_neg_eq_add, add_sub_cancel_right] using h.1 (a + δ)
    · simpa only [Mri_100.shift_step, sub_neg_eq_add, sub_add_cancel] using h.1 (a - δ)
  rw [eq]
  exact (Mri_100.is_closed_submodule_le.preimage (continuous_const.prodMk continuous_id)).inter
    (Mri_100.is_closed_submodule_le.preimage (continuous_id.prodMk continuous_const))

theorem tendsto_div_qparam_pow (p : ℕ) [Fact p.Prime] (C : ℝ) :
    Tendsto (fun D : ℕ => C / (p : ℝ) ^ D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem eq_of_square_corner_bounds (p : ℕ) [Fact p.Prime] {y y' : Mri_100 L} {c : ℝ}
    (h : ∀ᶠ D in atTop, SquareCornerBounds y y' (c / (p : ℝ) ^ D)) : y = y' := by
  have lim := (tendsto_div_qparam_pow p |c|).mul_const √(paired_integrals_eq_diagonal L)
  rw [zero_mul] at lim
  refine dist_le_zero.1 (ge_of_tendsto lim ?_)
  filter_upwards [h] with D hD
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
  exact dist_le_of_near_nonneg_pairing (div_nonneg (abs_nonneg c) pos.le)
    (hD.mono (div_le_div_of_nonneg_right (le_abs_self c) pos.le))

end prime_measure_square_corner_bounds

open prime_measure_square_corner_bounds in
theorem prime_residue_condition_valid : prime_measure_square_corner_bounds := by
  intro p _ M x
  refine ⟨fun ⟨c, hc⟩ => ?_, fun y y' ⟨c, hy⟩ ⟨c', hy'⟩ => ?_, fun y y' c hm hc h => ?_⟩
  · have pos : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D :=
        fun D => pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have analytic_bound_half_ball : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨D, hD, small⟩ := (hc.and ((tendsto_div_qparam_pow p |c|).mul_const √(paired_integrals_eq_diagonal (M.Sub Unit))
        |>.eventually (gt_mem_nhds (by rwa [zero_mul])))).exists
      refine ⟨D, fun D' hD' => ?_⟩
      rw [dist_comm]
      exact (dist_le_of_near_nonneg_pairing (div_nonneg (abs_nonneg c) (pos D).le)
        ((hD D' hD').mono (div_le_div_of_nonneg_right (le_abs_self c) (pos D).le))).trans_lt small
    have := Mri_100.exists_field_model_of_saturation (L := M.Sub Unit)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete analytic_bound_half_ball
    refine ⟨y, c, ?_⟩
    filter_upwards [hc] with D hD
    exact (is_closed_square_corner_bounds (x D) _).mem_of_tendsto hy ((eventually_ge_atTop D).mono hD)
  · refine eq_of_square_corner_bounds p (c := c + c') ?_
    filter_upwards [hy, hy'] with D hD hD'
    simpa only [add_div] using hD.symm.trans hD'
  · have bound := dist_le_of_near_nonneg_pairing hc h
    rwa [show paired_integrals_eq_diagonal (M.Sub Unit) = 1 from hm, Real.sqrt_one, mul_one] at bound

end w_arith.AllDegreesForm_1

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1
namespace prime_residue_condition_4

open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

variable {p : ℕ} [Fact p.Prime]

theorem exists_independent_constant_coeffs {A σ : Type} [Fintype A] (w : Matrix σ A (witt_vector_ring p)) (hw : IntegralDifferentialBasis w) :
    ∃ (i : σ ↪ A) (v : A → A → padic_matrix_set_transform p), LinearIndependent (padic_matrix_set_transform p) v ∧ ∀ α l, v (i α) l =
        (w α l).coeff 0 := by
  let r : σ → A → padic_matrix_set_transform p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (padic_matrix_set_transform p) r := hw
  have hs : LinearIndepOn (padic_matrix_set_transform p) id (Set.range r) :=
      (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (padic_matrix_set_transform p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) :=
    ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h =>
        hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → padic_matrix_set_transform p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl

theorem is_unit_det_of_independent_coeffs {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (witt_vector_ring p))
    (v : A → A → padic_matrix_set_transform p)
    (wed_100 : LinearIndependent (padic_matrix_set_transform p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have is_unit_of_matrix_base_change : (WittVector.constantCoeff : witt_vector_ring p →+* padic_matrix_set_transform p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have dif_105 : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← is_unit_of_matrix_base_change, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [dif_105]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp wed_100)).ne_zero

theorem option_block_inverse {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (witt_vector_ring p))
    (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : witt_vector_ring p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (witt_vector_ring p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : witt_vector_ring p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0
      (Matrix.of fun _ _ => (↑hu.unit⁻¹ : witt_vector_ring p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : witt_vector_ring p))]
  exact hu.mul_val_inv

end prime_residue_condition_4

open prime_residue_condition_4 in
theorem prime_residue_condition_holds_11 : prime_residue_condition_4 := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, wed_100, hvw⟩ := exists_independent_constant_coeffs w hw
  let h : Matrix A A (witt_vector_ring p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have height_bihomogeneous_le : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [height_bihomogeneous_le, hvw]
    · simp [h, hx]
  have hu := is_unit_det_of_independent_coeffs h v wed_100 hres
  exact ⟨i, _, option_block_inverse h hu, fun α => ⟨rfl, fun l => height_bihomogeneous_le α l⟩⟩

end w_arith.AllDegreesForm_1

end

section

open Filter
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.MetricCone Ari_102.Pri_101 Ari_102.Pri_101.EquivariantPrimeFamily
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs)

variable {p : ℕ} [Fact p.Prime]

private theorem level_pow_prime_pow (D e : ℕ) (t : padic_matrix_set_transform p) : pam_100 (D + e) t ^ p ^ e =
    pam_100 D t := by
  apply (iterateFrobeniusEquiv (padic_matrix_set_transform p) p D).injective
  conv_rhs => rw [pam_100, RingEquiv.apply_symm_apply,
    ← (iterateFrobeniusEquiv (padic_matrix_set_transform p) p (D + e)).apply_symm_apply t]
  simp only [pam_100, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add,
      add_comm e D]

private theorem discretized_weight_add_inv_pow (D e : ℕ) (a : ℝ) :
    dis_103 p (D + e) (a + 1 / (p : ℝ) ^ D) = dis_103 p (D + e) a + ((p ^ e : ℕ) : ℤ) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold dis_103
  rw [← Int.floor_add_natCast]
  congr 1
  rw [pow_add]
  push_cast
  field_simp

private def level_set_transfer_condition {K : Type} [Field K] {M : Fin_101.{0} K} (N : Sig_100 M) (p D : ℕ)
    (u : (Moc_101 M)ˣ) : Prop :=
  ∃ φ : ℝ → Kˣ, Cou_100 φ ∧ EquivariantAnalyticProjection p D φ ∧ u.1 = N.fif_100 fun a => (φ a : K)

section Periodic
variable {K : Type} [Field K] {M : Fin_101.{0} K} {N : Sig_100 M} {D : ℕ}

omit [Fact p.Prime] in
private theorem level_set_transfer_condition.exi_104 {u : (Moc_101 M)ˣ} (h : level_set_transfer_condition N p D u) :
    level_set_transfer_condition N p D u⁻¹ := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  refine ⟨fun a => (φ a)⁻¹, hs.map _, fun a => by simp only [hper a],
      Units.inv_eq_of_mul_eq_one_right ?_⟩
  beta_reduce
  rw [hu, Sig_100.fif_100, Sig_100.fif_100, ← countable_transform_mul (hs.map Units.val) (hs.map fun x : Kˣ => ((x⁻¹ : Kˣ) : K)),
    ← local_transfer_one (C := N.eli_100)]
  congr 1
  funext a
  simp

omit [Fact p.Prime] in
private theorem level_set_transfer_condition.mab_100 {u : (Moc_101 M)ˣ} (h : level_set_transfer_condition N p D u) {c : ℝ} {y : M.F}
    (hy : N.local_approximation_bound p D c y) :
    SquareCornerBounds (unit_action_hom u • y) y (c / (p : ℝ) ^ D) := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  obtain ⟨ψ, hs', h_loc_5859, hu'⟩ := level_set_transfer_condition.exi_104 ⟨φ, hs, hper, hu⟩
  refine square_bounds_iff_scaling.2 ⟨?_, ?_⟩
  · rw [hu]
    exact hy _ (hs.map _) fun a => by simp only [hper a]
  · rw [hu']
    exact hy _ (hs'.map _) fun a => by simp only [h_loc_5859 a]
end Periodic

section CMFieldProperties_1
variable {m : ℕ} {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)

private theorem torsion_level_shift (D e : ℕ) (s : (padic_matrix_set_transform p)ˣ) :
    level_set_transfer_condition (X.padic_value_prime_zpow 0) p D (((X.padic_value_prime_zpow 0).tor p D (s ^ p ^ e))⁻¹ * (X.padic_value_prime_zpow 0).tor p (D + e) s) := by
  refine ⟨fun a => s ^ (dis_103 p (D + e) a - ((p ^ e : ℕ) : ℤ) * dis_103 p D a),
    ((Cou_100.van_100 (measurable_id.mul_const _).floor).map₂
        (Cou_100.van_100 (measurable_id.mul_const _).floor)
      fun k k' : ℤ => s ^ (k - ((p ^ e : ℕ) : ℤ) * k')), fun a => ?_, ?_⟩
  · have h0 := discretized_weight_add_inv_pow (p := p) D 0 a
    rw [add_zero, pow_zero, Nat.cast_one] at h0
    simp only
    rw [discretized_weight_add_inv_pow, h0]
    congr 1
    ring
  · rw [Units.val_mul, ← map_inv, Sig_100.tor_fst, Sig_100.tor_fst, Sig_100.fif_100, Sig_100.fif_100, ← countable_transform_mul]
    · congr 1
      funext a
      simp only [Pi.mul_apply]
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
      congr 1
      rw [inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    · exact (Cou_100.van_100 (measurable_id.mul_const _).floor).map _
    · exact (Cou_100.van_100 (measurable_id.mul_const _).floor).map _

private theorem recursive_weight_unit_conjugation (D e : ℕ) (w : weighted_polynomial_submodule_of_lattice_pairs p m) (t : padic_matrix_set_transform p) : ∃ u : (Moc_101 Ω)ˣ,
    level_set_transfer_condition (X.padic_value_prime_zpow 0) p D u ∧
    X.recursive_weight_bound 0 w (D + e) (pam_100 (D + e) t) =
        unit_action_hom u⁻¹ * X.recursive_weight_bound 0 w D (pam_100 D t) * unit_action_hom u := by
  by_cases ht : pam_100 (D + e) t = 0
  · have ht' : pam_100 D t = 0 := by rw [← level_pow_prime_pow D e, ht,
                                          zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨1, ⟨fun _ => 1, Cou_100.const _, fun _ => rfl, ?_⟩, ?_⟩
    · simp only [Units.val_one]
      exact (local_transfer_one (C := (X.padic_value_prime_zpow 0).eli_100)).symm
    · rw [ht, ht', recursive_weight_bound_zero, recursive_weight_bound_zero, inv_one, map_one, one_mul, one_mul]
  · set s := Units.mk0 _ ht
    have hr : pam_100 D t ≠ 0 := by
      rw [← level_pow_prime_pow D e]
      exact pow_ne_zero _ ht
    have hrs : Units.mk0 _ hr = s ^ p ^ e := Units.ext (by simp [s, level_pow_prime_pow])
    refine ⟨_, torsion_level_shift X D e s, ?_⟩
    simp only [EquivariantPrimeFamily.recursive_weight_bound, ht, hr, ↓reduceDIte, hrs, map_mul, map_inv]
    group
    rfl

private theorem padic_transform_smul_identity (D : ℕ) (l : weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D (l :: u)) = X.recursive_weight_bound 0 l.1 D (pam_100 D l.2) • X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D u) := by
  simp only [exists_uniform_valuation_bound_of_is_algebraic, exists_simultaneous_valuation_decomposition, transform_weighted_pairs, List.map_cons, List.prod_cons, mul_smul]

private theorem transformed_pairs_local_approximation (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, (X.padic_value_prime_zpow 0).local_approximation_bound p D c (X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D u)) := by
  obtain ⟨c, hc⟩ := X.padic_bounded_level (u.map fun l => (l.1, fun k : ℕ => pam_100 k l.2))
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have e : X.bounded_comparison_of_total_degree (u.map fun l => (l.1, fun k : ℕ => pam_100 k l.2)) D D =
      X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D u) := by
    simp only [bounded_comparison_of_total_degree, prime_power_coordinate_family.at, transform_weighted_pairs, List.map_map]
    rfl
  exact e ▸ hD D

private theorem prime_list_criterion : submodule_prime_residue_hypothesis X := by
  intro u
  induction u with
  | nil =>
    refine ⟨0, Eventually.of_forall fun D D' _ => ?_⟩
    rw [zero_div]
    exact SquareCornerBounds.exists_root_reflection_matrix _ le_rfl
  | cons l u ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨c₁, h₁⟩ := transformed_pairs_local_approximation X u
    obtain ⟨c₂, h₂⟩ := transformed_pairs_local_approximation X (l :: u)
    refine ⟨c₂ + 3 * (c₁ + 3 * C), ?_⟩
    filter_upwards [hC, h₁, h₂] with D hC h₁ h₂ D' hD'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD'
    obtain ⟨v, wed_100, hg⟩ := recursive_weight_unit_conjugation X D e l.1 l.2
    rw [padic_transform_smul_identity] at h₂ ⊢
    rw [padic_transform_smul_identity, hg, mul_smul, mul_smul]
    have hxy := hC (D + e) hD'
    have n₁ := (wed_100.mab_100 (h₁.mab_100 hxy)).trans hxy.symm
    have n₃ : SquareCornerBounds (X.recursive_weight_bound 0 l.1 D (pam_100 D l.2) • unit_action_hom v • X.exists_uniform_valuation_bound_of_is_algebraic (D + e) (transform_weighted_pairs (D + e) u))
        (X.recursive_weight_bound 0 l.1 D (pam_100 D l.2) • X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D u)) ((c₁ + 3 * C) / (p : ℝ) ^ D) :=
      (n₁.smul _).mono (le_of_eq (by ring))
    have n₄ := wed_100.exi_104.mab_100 (h₂.mab_100 n₃.symm)
    exact (n₃.symm.trans n₄.symm).mono (le_of_eq (by ring))
end CMFieldProperties_1

theorem prime_integer_condition_holds : core_comparison_principle := fun _ _ _ _ _ X _ => prime_list_criterion X

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

def exists_teichmuller_expansion_mod_pow : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : witt_vector_ring p), ∃ t : ℕ → padic_matrix_set_transform p,
  (p : witt_vector_ring p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : witt_vector_ring p) ^ c * WittVector.teichmuller p (t c)

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

theorem prime_set_condition_holds : exists_teichmuller_expansion_mod_pow := by
  intro p _ n x
  cases n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n =>
    have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    refine ⟨fun i => ((_root_.frobeniusEquiv _ p).symm ^ i) (x.coeff i), ?_⟩
    convert h using 3
    · ext; simp
    · exact mul_comm _ _

end w_arith.AllDegreesForm_1.ExactFibreBounds

end
