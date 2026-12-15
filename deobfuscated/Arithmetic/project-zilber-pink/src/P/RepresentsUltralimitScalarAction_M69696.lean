module

public import P.LogQuadraticBound_M82282
import P.ExistsBoundedLocalIdealExpansion_M07929
import P.PairingSingletonEqIntegral_M11882

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.number_field_zeta_condition.PrimeDistributions_1
open MetricCone

section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}

private theorem sum_character_convolution (hY : arithmetic_coordinate_condition.BoundedDescendingFiltration r Y) (int_109 : arithmetic_coordinate_condition.BoundedDescendingFiltration r Z)
    (h0 : Y (-r) = Z (-r)) (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (arithmetic_coordinate_condition.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  let P : L → Prop := fun a => a = ⊥ ∨ ∃ j, a = Y j ∨ a = Z j
  have cmp : ∀ a b, P a → P b → a ≤ b ∨ b ≤ a := by
    rintro a b (rfl | ⟨i, rfl | rfl⟩) (rfl | ⟨j, rfl | rfl⟩)
    all_goals first
      | exact Or.inl bot_le | exact Or.inr bot_le | exact hc i j | exact (hc j i).symm
      | exact ((le_total i j).imp (hY.anti ·) (hY.anti ·)).symm
      | exact ((le_total i j).imp (int_109.anti ·) (int_109.anti ·)).symm
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 * r ≤ 2 ^ q := ⟨2 * r, Nat.lt_two_pow_self.le⟩
  have key (χ : L → ℝ) (h₀ : χ ⊥ = 0) := arithmetic_coordinate_condition.sublattice_induction_estimate hY int_109 hq h0 P
    (fun j => ⟨.inr ⟨j, .inl rfl⟩, .inr ⟨j, .inr rfl⟩⟩)
    (fun a b ha hb => (cmp a b ha hb).elim (fun h => (sup_eq_right.2 h).symm ▸ hb)
      fun h => (sup_eq_left.2 h).symm ▸ ha)
    (fun a b ha hb => (cmp a b ha hb).elim (fun h => (inf_eq_left.2 h).symm ▸ ha)
      fun h => (inf_eq_right.2 h).symm ▸ hb)
    χ h₀ 0 fun a b ha hb => by
      rcases cmp a b ha hb with h | h
      · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
      · rw [sup_eq_left.2 h, inf_eq_right.2 h]; linarith
  have h₁ := key (-χ ·) (by simp [h₀])
  simp only [mul_zero, sub_zero, ← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] at h₁
  exact le_antisymm h₁ (by simpa using key χ h₀)

end Order

section AdmissibleSequenceBounds
variable {K : Type} [Field K] {M : Fin_101.{0} K} {y y' : M.F} {ρ ρ' : ℕ}

private theorem sum_ioc_add_sum_ioc (f : ℤ → ℝ) {a b c : ℤ} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    ∑ i ∈ Finset.Ioc a b, f i + ∑ i ∈ Finset.Ioc b c, f i = ∑ i ∈ Finset.Ioc a c, f i := by
  rw [← Finset.sum_union (Finset.disjoint_left.2 fun i hi hi' => by
    simp only [Finset.mem_Ioc] at hi hi'; omega)]
  congr 1; ext i; simp only [Finset.mem_union, Finset.mem_Ioc]; omega

private theorem step_eq_top_below_neg_radius (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) {i : ℤ} (hi : i ≤ -(ρ : ℤ)) : y.step i = ⊤ := by
  have le := y.anti (show (i : ℝ) ≤ -(ρ : ℝ) by exact_mod_cast hi)
  rw [h.2.1] at le
  exact top_unique le

private theorem step_eq_bot_of_bound (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) {i : ℤ} (hi : (ρ : ℤ) < i) : y.step i = ⊥ := by
  have le := y.anti (show (ρ : ℝ) + 1 ≤ i by exact_mod_cast Int.add_one_le_iff.2 hi)
  rw [h.2.2] at le
  exact le_bot_iff.1 le

private theorem sum_steps_extend (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  have e1 := sum_ioc_add_sum_ioc (fun i : ℤ => φ (y.step i))
    (show -((ρ + k : ℕ) : ℤ) ≤ -(ρ : ℤ) by omega) (show -(ρ : ℤ) ≤ ρ by omega)
  have e2 := sum_ioc_add_sum_ioc (fun i : ℤ => φ (y.step i))
    (show -((ρ + k : ℕ) : ℤ) ≤ ρ by omega) (show (ρ : ℤ) ≤ (ρ + k : ℕ) by omega)
  have t1 : ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (-(ρ : ℤ)), φ (y.step i) = k * φ ⊤ := by
    rw [Finset.sum_congr rfl fun i hi => by rw [step_eq_top_below_neg_radius h (Finset.mem_Ioc.1 hi).2],
      Finset.sum_const,
      Int.card_Ioc, nsmul_eq_mul, show (-(ρ : ℤ) - -((ρ + k : ℕ) : ℤ)).toNat = k by omega]
  have t2 : ∑ i ∈ Finset.Ioc (ρ : ℤ) (ρ + k : ℕ), φ (y.step i) = k * φ ⊥ := by
    rw [Finset.sum_congr rfl fun i hi => by rw [step_eq_bot_of_bound h (Finset.mem_Ioc.1 hi).1],
      Finset.sum_const,
      Int.card_Ioc, nsmul_eq_mul, show (((ρ + k : ℕ) : ℤ) - ρ).toNat = k by omega]
  linarith

private theorem weighted_step_convolution_bound (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (h' : weighted_atlas_transform.is_bounded_integral_filtration y' ρ') (c : ℝ) :
    (y ⊞₂ y').step c =
      arithmetic_coordinate_condition.conv (ρ + ρ') (fun j : ℤ => y.step j) (fun j : ℤ => y'.step j) ⌈c⌉ := by
  have hy : scale_radius_condition_1 y 1 ((ρ + ρ' : ℕ) : ℝ) := scale_radius_one_iff.2 (h.hei_100 (Nat.le_add_right ρ ρ'))
  have hy' : scale_radius_condition_1 y' 1 ((ρ + ρ' : ℕ) : ℝ) := scale_radius_one_iff.2 (h'.hei_100 (Nat.le_add_left ρ' ρ))
  rw [scale_radius_condition_1.step_convolution_formula one_pos hy hy' c]
  simp only [div_one, mul_one, Nat.floor_natCast]

private theorem bounded_integral_filtration_add (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (h' : weighted_atlas_transform.is_bounded_integral_filtration y' ρ') :
    weighted_atlas_transform.is_bounded_integral_filtration (y ⊞₂ y') (ρ + ρ') := by
  refine ⟨fun a => by rw [weighted_step_convolution_bound h h', weighted_step_convolution_bound h h', Int.ceil_intCast], ?_, ?_⟩
  · have le := Mri_100.inf_step_le_sum_step y y' (-(ρ : ℝ)) (-(ρ' : ℝ))
    rw [h.2.1, h'.2.1, top_inf_eq,
      show -(ρ : ℝ) + -(ρ' : ℝ) = -((ρ + ρ' : ℕ) : ℝ) by push_cast; ring] at le
    exact top_unique le
  · rw [weighted_step_convolution_bound h h', show ((ρ + ρ' : ℕ) : ℝ) + 1 = ((ρ + ρ' + 1 : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    refine le_bot_iff.1 (Finset.sup_le fun j _ => ?_)
    dsimp only
    rcases le_or_gt j ρ with hj | hj
    · rw [step_eq_bot_of_bound h' (show (ρ' : ℤ) < ρ + ρ' + 1 - j by omega)]; exact inf_le_right
    · rw [step_eq_bot_of_bound h hj]; exact inf_le_left

theorem sum_steps_direct_sum (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (h' : weighted_atlas_transform.is_bounded_integral_filtration y' ρ') (hc : filtration_pair_condition_1 y y')
    (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) +
        ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  obtain ⟨r, hr⟩ : ∃ r, r = ρ + ρ' := ⟨_, rfl⟩
  rw [← hr]
  have hb : weighted_atlas_transform.is_bounded_integral_filtration (y ⊞₂ y') r := hr ▸ bounded_integral_filtration_add h h'
  have hconv : ∀ x : ℤ,
      arithmetic_coordinate_condition.conv r (fun j : ℤ => y.step j) (fun j : ℤ => y'.step j) x = (y ⊞₂ y').step x :=
    fun x => by rw [hr, weighted_step_convolution_bound h h', Int.ceil_intCast]
  have hy := (scale_radius_condition_1.discrete_filtration_and_step_eq_top one_pos (scale_radius_one_iff.2 (h.hei_100 (Nat.le_add_right ρ ρ'))) (r := r)
    (by rw [div_one, Nat.floor_natCast, hr])).1
  have hy' := (scale_radius_condition_1.discrete_filtration_and_step_eq_top one_pos (scale_radius_one_iff.2 (h'.hei_100 (Nat.le_add_left ρ' ρ))) (r := r)
    (by rw [div_one, Nat.floor_natCast, hr])).1
  simp only [mul_one] at hy hy'
  have h0 : y.step ((-(r : ℤ) : ℤ) : ℝ) = y'.step ((-(r : ℤ) : ℤ) : ℝ) := by
    rw [step_eq_top_below_neg_radius (h.hei_100 (hr ▸ Nat.le_add_right ρ ρ')) le_rfl,
      step_eq_top_below_neg_radius (h'.hei_100 (hr ▸ Nat.le_add_left ρ' ρ)) le_rfl]
  have main := sum_character_convolution hy hy' h0 (fun i j => hc i j) (fun S => φ S - φ ⊥) (sub_self _)
  simp only [hconv, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Int.card_Ioc, nsmul_eq_mul] at main
  have a1 := sum_steps_extend hb φ r
  have a2 := sum_steps_extend h φ ρ'
  have a3 := sum_steps_extend h' φ ρ
  rw [← hr] at a2
  rw [show ρ' + ρ = r by omega] at a3
  have hrR : (r : ℝ) = ρ + ρ' := by rw [hr]; push_cast; ring
  rw [show -((r + r : ℕ) : ℤ) = -(2 * r : ℤ) by push_cast; ring,
    show ((r + r : ℕ) : ℤ) = 2 * r by push_cast; ring] at a1
  rw [show (2 * (r : ℤ) - -(2 * r)).toNat = 4 * r by omega,
    show ((r : ℤ) - -r).toNat = 2 * r by omega] at main
  push_cast at main
  linear_combination -a1 + main + a2 + a3 - (φ ⊤ + φ ⊥) * hrR

theorem subspace_filtration_bound (U : M.Sub Unit) : weighted_atlas_transform.is_bounded_integral_filtration (Mri_100.algebraic_independent_of_adjoin_eq_top U : M.F) 1 := by
  refine ⟨fun a => ?_, Mri_100.step_eq_top_of_nonpos U (by norm_num),
    Mri_100.step_eq_bot_of_one_lt U (by norm_num)⟩
  have h0 : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_nonpos]
  have h1 : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by
    rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Int.cast_le, Int.ceil_le]
  simp only [Mri_100.single_step_apply, h0, h1]

end AdmissibleSequenceBounds

section ArithmeticHypotheses
variable {L : Type*} [CompleteValuedLattice L] {y y' w w' : Mri_100 L}

def satisfies_submodule_family (w y : Mri_100 L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b

theorem satisfies_submodule_family.filtration_pair_of_submodule_family (h : satisfies_submodule_family w y) (h' : satisfies_submodule_family w' y') (hc : filtration_pair_condition_1 y y') : filtration_pair_condition_1 w w' := by
  intro a b
  rcases h a with ha | ha | ⟨c, hca⟩
  · exact Or.inr (by rw [ha]; exact le_top)
  · exact Or.inl (by rw [ha]; exact bot_le)
  rcases h' b with hb | hb | ⟨e, h_loc_19195⟩
  · exact Or.inl (by rw [hb]; exact le_top)
  · exact Or.inr (by rw [hb]; exact bot_le)
  · rw [hca, h_loc_19195]; exact hc c e

theorem satisfies_submodule_family.represents_ultralimit_scalar_action (h : satisfies_submodule_family w y) (c : ℝ) : satisfies_submodule_family (w.represents_ultralimit_scalar_action c) y := fun a => by
  rw [Mri_100.shift_step]; exact h (a - c)

theorem scaled_filtration_compatible (y : Mri_100 L) (a : ℝ≥0) : satisfies_submodule_family (y.prime_weight_bound_of_uniform_estimate a) y := fun b => by
  rw [Mri_100.truncated_filtration_step]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨b, rfl⟩)
  · exact Or.inr (Or.inl rfl)

theorem smul_satisfies_submodule_family (y : Mri_100 L) (t : ℝ≥0) : satisfies_submodule_family (t • y) y := fun b => by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_smul', Mri_100.zero_step]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨b / t, Mri_100.smul_step_bounds ht y b⟩)

theorem residual_subspace_relation {U U' : L} (h : U' ≤ U) : filtration_pair_condition_1 (Mri_100.algebraic_independent_of_adjoin_eq_top U) (Mri_100.algebraic_independent_of_adjoin_eq_top U') := by
  intro a b
  simp only [Mri_100.single_step_apply]
  split_ifs <;> simp [h]

end ArithmeticHypotheses

section number_field_zeta_condition
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {y y' : A.M.F} {ρ ρ' : ℕ}

private theorem derivation_of_differential_mem_span (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  rw [SubspaceDegree.D,
    (scale_radius_one_iff.2 h).integral_step_eq_sum_1 one_pos d.deg d.degree_bound_of_coordinates_mem d.degree_top_1 (r := ρ) (by simp)]
  simp

theorem filtration_functional_add (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (h_loc_5030 : A.type_a_weight_parity_condition y') (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (h' : weighted_atlas_transform.is_bounded_integral_filtration y' ρ')
    (hc : filtration_pair_condition_1 y y') :
    d.D (y ⊞₂ y') = d.D y + d.D y' := by
  rw [derivation_of_differential_mem_span d (bounded_integral_filtration_add h h'), derivation_of_differential_mem_span d h, derivation_of_differential_mem_span d h', sum_steps_direct_sum h h' hc d.deg]
  ring

theorem leading_add (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (h' : weighted_atlas_transform.is_bounded_integral_filtration y' ρ') (hc : filtration_pair_condition_1 y y') (z : A.M.F) (r : ℕ)
    (t : ℚ) :
    d.leading_derivative_estimate (y ⊞₂ y') z (ρ + ρ') r t = d.leading_derivative_estimate y z ρ r t + d.leading_derivative_estimate y' z ρ' r t := by
  simp only [SubspaceDegree.leading_derivative_estimate]
  exact sum_steps_direct_sum h h' hc fun S =>
    d.finite_support_mul_log_norm (DenseRationalPlaceSystem.odd_block_subobject z r) (rational_row_matrix t r) S - Fin_101.eta_100 S * (z.mul_volume_ball_le_lintegral_of_circle_average * Real.log |(t : ℝ)|)

theorem discrepancy_of_residual_filtrations (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.homogeneous_gradient_estimate ℓ (Mri_100.algebraic_independent_of_adjoin_eq_top U) (Mri_100.algebraic_independent_of_adjoin_eq_top U') = A.prime_local_discrepancy ℓ U U' := by
  have hU : scale_radius_condition_1 (Mri_100.algebraic_independent_of_adjoin_eq_top U : A.M.F) 1 ((1 : ℕ) : ℝ) := scale_radius_one_iff.2 (subspace_filtration_bound U)
  have hU' : scale_radius_condition_1 (Mri_100.algebraic_independent_of_adjoin_eq_top U' : A.M.F) 1 ((1 : ℕ) : ℝ) := scale_radius_one_iff.2 (subspace_filtration_bound U')
  rw [DenseRationalPlaceSystem.step_average_lattice_relation ℓ one_pos hU hU']
  simp only [scale_radius_condition_1.sum_step_eq_finset_sup one_pos hU hU']
  simp only [Nat.cast_one, div_one, Nat.floor_one, mul_one, one_mul]
  rw [show Finset.Ioc (-2 : ℤ) 2 = {-1, 0, 1, 2} by decide,
    show Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} by decide]
  have r1 : (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (⊤ : A.M.Sub Unit)) (A.disjoint_average_norm_dist_bounds ℓ ⊤ ⊔ A.disjoint_average_norm_dist_bounds ℓ U) = 0 :=
    (A.pl ℓ).T.ree_100 le_sup_left
  have r2 :
      (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (⊤ : A.M.Sub Unit)) (A.disjoint_average_norm_dist_bounds ℓ U' ⊔ (A.disjoint_average_norm_dist_bounds ℓ ⊤ ⊔ A.disjoint_average_norm_dist_bounds ℓ U)) = 0 :=
    (A.pl ℓ).T.ree_100 (le_sup_left.trans le_sup_right)
  have add_le_mul_add_div : ∀ S : A.M.Sub Unit, (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ S) (A.disjoint_average_norm_dist_bounds ℓ S) = 0 := fun S =>
    (A.pl ℓ).T.ree_100 le_rfl
  simp [Mri_100.single_step_apply]
  rw [r1, r2, ite_eq_left (by norm_num), DenseRationalPlaceSystem.local_image_bot, bot_sup_eq, bot_sup_eq, add_le_mul_add_div, sup_comm U' U,
    sup_comm (A.disjoint_average_norm_dist_bounds ℓ U') (A.disjoint_average_norm_dist_bounds ℓ U)]
  simp [DenseRationalPlaceSystem.prime_local_discrepancy]

theorem degree_defect_smul {U U' : A.M.Sub Unit} (h : A.GeneratedSublattice U) (h' : A.GeneratedSublattice U') (t : ℝ≥0) (c c' : ℝ) :
    d.profile_distance ((t • Mri_100.algebraic_independent_of_adjoin_eq_top U).represents_ultralimit_scalar_action c) ((t • Mri_100.algebraic_independent_of_adjoin_eq_top U').represents_ultralimit_scalar_action c') =
      t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_local_discrepancy ℓ U U') := by
  have height_bound_scaled_monomial : (t • Mri_100.algebraic_independent_of_adjoin_eq_top U).represents_ultralimit_scalar_action c ⊞₂ (t • Mri_100.algebraic_independent_of_adjoin_eq_top U').represents_ultralimit_scalar_action c' =
      (t • (Mri_100.algebraic_independent_of_adjoin_eq_top (U ⊔ U') ⊞₂ Mri_100.algebraic_independent_of_adjoin_eq_top (U ⊓ U'))).represents_ultralimit_scalar_action (c' + c) := by
    rw [Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm (t • Mri_100.algebraic_independent_of_adjoin_eq_top U) ((t • Mri_100.algebraic_independent_of_adjoin_eq_top U').represents_ultralimit_scalar_action c'),
      Mri_100.scalar_action_add_left, Mri_100.shift_shift_1, MetricCone.binary_sum_comm (t • Mri_100.algebraic_independent_of_adjoin_eq_top U') (t • Mri_100.algebraic_independent_of_adjoin_eq_top U),
      ← MetricCone.smul_metric_cone_box, Mri_100.residual_rank_join_meet_identity]
  have hsup := DenseRationalPlaceSystem.generated_sublattice_sup h h'
  have hinf := DenseRationalPlaceSystem.generated_sublattice_inf h h'
  have hD : d.D ((t • Mri_100.algebraic_independent_of_adjoin_eq_top U).represents_ultralimit_scalar_action c ⊞₂ (t • Mri_100.algebraic_independent_of_adjoin_eq_top U').represents_ultralimit_scalar_action c') =
      -(t * (d.deg (U ⊔ U') + d.deg (U ⊓ U'))) := by
    rw [height_bound_scaled_monomial, d.density_shift_smul,
      filtration_functional_add d (DenseRationalPlaceSystem.type_a_weight_parity_condition.algebraic_independent_of_adjoin_eq_top hsup) (DenseRationalPlaceSystem.type_a_weight_parity_condition.algebraic_independent_of_adjoin_eq_top hinf) (subspace_filtration_bound _) (subspace_filtration_bound _)
      (residual_subspace_relation inf_le_sup), d.residual_rank_eq_neg, d.residual_rank_eq_neg]
    ring
  have hcol : ∀ ℓ : Nat.Primes,
      A.homogeneous_gradient_estimate ℓ ((t • Mri_100.algebraic_independent_of_adjoin_eq_top U).represents_ultralimit_scalar_action c) ((t • Mri_100.algebraic_independent_of_adjoin_eq_top U').represents_ultralimit_scalar_action c') =
      t * A.prime_local_discrepancy ℓ U U' := fun ℓ => by rw [DenseRationalPlaceSystem.gradient_shift_invariant, DenseRationalPlaceSystem.gradient_smul, discrepancy_of_residual_filtrations]
  simp only [SubspaceDegree.profile_distance, hD, d.density_shift_smul, d.residual_rank_eq_neg, hcol, mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring

theorem exists_supported_approximation (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (hy : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (a : ℝ≥0) : ∃ w, A.type_a_weight_parity_condition w ∧ d.D w ≤ d.D y ∧
    dist w (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation ≤ 2 ∧ weighted_atlas_transform.is_bounded_integral_filtration w (2 * ⌈(a : ℝ)⌉₊) ∧ satisfies_submodule_family w y := by
  have hm := RealScaleEstimates.pairing_singleton_eq_integral A
  set n := ⌈(a : ℝ)⌉₊
  have hx : weighted_atlas_transform.is_bounded_integral_filtration (y.prime_weight_bound_of_uniform_estimate n) n := RealScaleEstimates.truncation_bounded hy n
  set m := (y.prime_weight_bound_of_uniform_estimate n).mul_volume_ball_le_lintegral_of_circle_average with h_arg_5314
  have hmn : |m| ≤ n := RealScaleEstimates.abs_action_le_of_bounded_filtration hm hx.exists_computable_growth_exponent (Nat.cast_nonneg _)
  have k₁ : -m ≤ (⌈-m⌉ : ℤ) := Int.le_ceil _
  have k₂ : ((⌈-m⌉ : ℤ) : ℝ) < -m + 1 := Int.ceil_lt_add_one _
  refine ⟨(y.prime_weight_bound_of_uniform_estimate n).represents_ultralimit_scalar_action (⌈-m⌉ : ℤ), (exists_map_of_commuting_action.prime_weight_bound_of_uniform_estimate n).represents_ultralimit_scalar_action _, ?_, ?_, ?_,
    (scaled_filtration_compatible y n).represents_ultralimit_scalar_action _⟩
  · rw [RealScaleEstimates.height_scalar_action]; exact d.level_bound_antitone exists_map_of_commuting_action n
  · have e₁ : dist ((y.prime_weight_bound_of_uniform_estimate n).represents_ultralimit_scalar_action (⌈-m⌉ : ℤ)) (y.prime_weight_bound_of_uniform_estimate n).exists_maximal_ideal_of_valuation ≤ 1 := by
      rw [← Mri_100.scalar_action_preserves_valuation hm (y.prime_weight_bound_of_uniform_estimate n) (⌈-m⌉ : ℤ), RealScaleEstimates.dist_normalized_eq_abs_shift hm]
      simp only [Mri_100.first_moment_translate, hm, mul_one, ← h_arg_5314]
      rw [abs_le]; constructor <;> linarith
    have e₂ : dist (y.prime_weight_bound_of_uniform_estimate n).exists_maximal_ideal_of_valuation (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation ≤ 1 := by
      refine (Mri_100.dist_normalize_le_of_zero hm _ _).trans ((RealScaleEstimates.dist_prime_weights_le_abs_sub hm y _ _).trans ?_)
      have c₁ : (a : ℝ) ≤ n := Nat.le_ceil _
      have c₂ : (n : ℝ) < a + 1 := Nat.ceil_lt_add_one a.coe_nonneg
      push_cast
      rw [abs_le]; constructor <;> linarith
    linarith [dist_triangle ((y.prime_weight_bound_of_uniform_estimate n).represents_ultralimit_scalar_action (⌈-m⌉ : ℤ)) (y.prime_weight_bound_of_uniform_estimate n).exists_maximal_ideal_of_valuation (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation]
  · refine (hx.represents_ultralimit_scalar_action _).hei_100 ?_
    rw [abs_le] at hmn
    have v₁ : -(n : ℤ) ≤ ⌈-m⌉ := by exact_mod_cast (show -(n : ℝ) ≤ (⌈-m⌉ : ℤ) by linarith)
    have v₂ : ⌈-m⌉ < (n : ℤ) + 1 := by exact_mod_cast (show ((⌈-m⌉ : ℤ) : ℝ) < n + 1 by linarith)
    omega

end number_field_zeta_condition

end Ari_102.number_field_zeta_condition.PrimeDistributions_1
