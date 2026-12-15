module
public import P.Bounded_M57040
public import P.IdealMorphismTransport_M63213
public import P.WeightedSumEqTarget_M86776
public import P.ExistsSmallIntegerKernelVector_M69166
public import P.TorusApproximationInjective_M74848
public import P.ResidueCharacterPowPeriod_M78028

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RankOneRootRelations

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem upper_triangular_index_cardinality (g : ℕ) : Fintype.card (upper_triangular_indices g) = lattice_pair_comparison g := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm, lattice_pair_comparison]

private theorem period_degree_pow {d : ℕ} {F : polynomial_index_space_1 g} (hF : period_degree_condition d F) (e : ℕ) :
    period_degree_condition (d * e) (F ^ e) := by
  induction e with
  | zero => simpa using constant_has_degree_zero (g := g) 1
  | succ e ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hF

private theorem period_degree_prod {ι : Type*} (s : Finset ι) (d : ι → ℕ) (F : ι → polynomial_index_space_1 g)
    (hF : ∀ i ∈ s, period_degree_condition (d i) (F i)) : period_degree_condition (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_has_degree_zero (g := g) 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem polynomial_matrix_of_weighted_degree (hM : 0 < M) {ι : Type} [Fintype ι] (Y : ι → polynomial_index_space_1 g) (w e : ι → ℕ)
    {H E W : ℕ} (hH : 1 ≤ H) (h_loc_20671 : ∀ i, polynomial_matrix_bounds M (w i) H E (Y i)) (hwe : ∑ i, w i * e i = W)
    (hde : ∑ i, e i ≤ W) :
    polynomial_matrix_bounds M W (2 ^ (lattice_pair_comparison g * Fintype.card ι) * (2 ^ lattice_pair_comparison g * H) ^ W)
      ((E + lattice_pair_comparison g) * W + lattice_pair_comparison g * Fintype.card ι) (∏ i, Y i ^ e i) := by
  have h := finite_theta_sum_bound hM Finset.univ (fun i => w i * e i)
    (fun i => (2 ^ Fintype.card (upper_triangular_indices g) * H) ^ e i) (fun i => (E + Fintype.card (upper_triangular_indices g)) * e i)
    (fun i => Y i ^ e i) fun i _ => (h_loc_20671 i).pow hM (e i)
  rw [hwe, upper_triangular_index_cardinality] at h
  refine h.mono ?_ ?_
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm (Fintype.card ι)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.2 (by positivity)) hde)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm (Fintype.card ι)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hde) _

private theorem eight_mul_sq_ne_zero (hM : 0 < M) :
    haveI : NeZero (8 * M ^ 2) := ⟨by positivity⟩
    Fintype.card (height_frame_type g M) = bombieri_lang_height_bound_8 g M := by
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  simp only [height_frame_type, Der_100, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, bombieri_lang_height_bound_8]
  ring_nf

theorem weighted_matrix_bound (hM : 0 < M) {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → polynomial_index_space_1 g)
    (Y : height_frame_type g M → ι → polynomial_index_space_1 g) (w : ι → ℕ) {k H E C : ℕ} (i₀ : ι)
    (hcard : lattice_pair_comparison g + 2 ≤ Fintype.card ι) (hi₀ : w i₀ = 1) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ k) (hH : 1 ≤ H)
    (hC : 1 ≤ C) (hX : ∀ i, X i ∈ rational_polynomial_subalgebra g M ∧ period_degree_condition (w i) (X i))
    (hY : ∀ (Γ : SmoothDomainSurjection g M) (i : ι), Γ.torus_approximation_of_linear_maps (Y Γ.modular_permutation_data i) = X i)
    (h_loc_20671 : ∀ κ i, polynomial_matrix_bounds M (w i) H E (Y κ i)) (h_mem_816 : fourier_vanishing_criterion_1 g M C) :
    ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ P.totalDegree ≤ height_parameter_bound g M (Fintype.card ι) k C ∧
      ∑ a ∈ P.support, (P.coeff a).natAbs ≤ absolute_value_ackermann_bound g M (Fintype.card ι) k H E C ∧ aeval X P = 0 := by
  classical
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = height_parameter_bound_1 g M r k C := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = height_parameter_bound g M r k C := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = C * (W + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = lattice_pair_height_parameter_bound g M r k H E C := ⟨_, rfl⟩
  rw [← hr, ← hW]
  have hk : 1 ≤ k := hi₀ ▸ (hw i₀).2
  have hr1 : 1 ≤ r := by omega
  have hS' : S = 2 * (bombieri_lang_height_bound_8 g M * (8 * M ^ 2)) * (3 * C * k * r) ^ lattice_pair_comparison g := by
    rw [hS, height_parameter_bound_1]
    ring
  have hlo_102 : 0 < bombieri_lang_height_bound_8 g M := by
    unfold bombieri_lang_height_bound_8
    have := Nat.factorial_pos (M ^ (2 * g))
    positivity
  have h_lt_1189 : 1 ≤ S := by
    rw [hS']
    have : 0 < 3 * C * k * r := by positivity
    have := pow_pos this (lattice_pair_comparison g)
    have : 0 < 8 * M ^ 2 := by positivity
    nlinarith [Nat.mul_le_mul hlo_102 this]
  have h_loc_8291 : W = r * k * (S - 1) := by rw [hW, hS, height_parameter_bound]
  have hsub : Fintype.card {j // j ≠ i₀} = r - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hr]
  have hsum : ∑ j : {j // j ≠ i₀}, w j * (S - 1) ≤ W := by
    calc ∑ j : {j // j ≠ i₀}, w j * (S - 1) ≤ ∑ _j : {j // j ≠ i₀}, k * (S - 1) :=
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hw j).2
      _ = (r - 1) * (k * (S - 1)) := by rw [Finset.sum_const, Finset.card_univ, hsub, smul_eq_mul]
      _ ≤ W := by rw [h_loc_8291, mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.sub_le r 1)
  set e := weighted_exponent_vector w i₀ W (S - 1)
  have hwe : ∀ a, ∑ i, w i * e a i = W := fun a => weighted_sum_eq_target hi₀ hsum a
  have hde : ∀ a, ∑ i, e a i ≤ W := fun a => sum_encoded_exponents_le (fun i => (hw i).1) hi₀ hsum a
  have h_monic_17 : ∀ κ a, polynomial_matrix_bounds M W (2 ^ (lattice_pair_comparison g * r) * (2 ^ lattice_pair_comparison g * H) ^ W)
      ((E + lattice_pair_comparison g) * W + lattice_pair_comparison g * r) (∏ i, Y κ i ^ e a i) := fun κ a => by
    rw [hr]
    exact polynomial_matrix_of_weighted_degree hM (Y κ) w (fun i => e a i) hH (h_loc_20671 κ) (hwe a) (hde a)
  choose wt hwt using fun κ a m => (h_monic_17 κ a).2.2 m
  let dec : (upper_triangular_indices g → Fin (2 * T + 1)) → upper_triangular_indices g → ℤ := fun i p => (i p : ℤ) - T
  let Mat : Matrix (height_frame_type g M × (upper_triangular_indices g → Fin (2 * T + 1)) × Fin (8 * M ^ 2))
      ({j // j ≠ i₀} → Fin (S - 1 + 1)) ℤ := fun x a =>
    if triangular_index_weight_1 (dec x.2.1) ≤ (T : ℤ) then wt x.1 a (dec x.2.1) x.2.2 else 0
  have h_le_3085 : ∀ x a, |Mat x a| ≤ (A : ℤ) := by
    rintro ⟨κ, i, j⟩ a
    simp only [Mat]
    split_ifs with trace_bound_of_entry_bounds
    · obtain ⟨-, hb⟩ := hwt κ a (dec i)
      have height_comparison_of_auxiliary_hypotheses : (triangular_index_weight_1 (dec i)).toNat + 1 ≤ T + 1 := by omega
      calc |wt κ a (dec i) j| ≤ ∑ j', |wt κ a (dec i) j'| :=
            Finset.single_le_sum (f := fun j' => |wt κ a (dec i) j'|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ j)
        _ ≤ _ := hb
        _ ≤ (A : ℤ) := by
          rw [hA, lattice_pair_height_parameter_bound, ← hW, ← hT]
          exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left height_comparison_of_auxiliary_hypotheses _)
    · simp
  have hcol : Fintype.card ({j // j ≠ i₀} → Fin (S - 1 + 1)) = S ^ (r - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, hsub, Nat.sub_add_cancel h_lt_1189]
  have hrows : 2 * Fintype.card (height_frame_type g M × (upper_triangular_indices g → Fin (2 * T + 1)) × Fin (8 * M ^ 2)) ≤
      Fintype.card ({j // j ≠ i₀} → Fin (S - 1 + 1)) := by
    rw [hcol, Fintype.card_prod (height_frame_type g M), eight_mul_sq_ne_zero hM, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, upper_triangular_index_cardinality, hT, h_loc_8291, hS']
    have h := pigeonhole_power_estimate (lattice_pair_comparison g) r k C (bombieri_lang_height_bound_8 g M * (8 * M ^ 2)) (by omega) hk hC
    calc _ = 2 * (bombieri_lang_height_bound_8 g M * (8 * M ^ 2) * (2 * (C * (r * k * (2 * (bombieri_lang_height_bound_8 g M * (8 * M ^ 2)) *
          (3 * C * k * r) ^ lattice_pair_comparison g - 1) + 1)) + 1) ^ lattice_pair_comparison g) := by ring
      _ ≤ _ := h
  obtain ⟨c, hc0, hcM, hcb⟩ := w_arith.AnalyticHypotheses.exists_small_integer_kernel_vector Mat A h_le_3085 hrows Fintype.card_pos
  rw [hcol] at hcb
  let P : MvPolynomial ι ℤ := ∑ a, monomial (e a) (c a)
  have h_inj_139 : Function.Injective e := exponent_encoding_injective w i₀ W (S - 1)
  have hcoeff : ∀ b, P.coeff (e b) = c b := fun b => by
    simp only [P, coeff_sum, coeff_monomial, h_inj_139.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsupp : P.support ⊆ Finset.univ.image e := fun b hb => by
    rw [mem_support_iff] at hb
    by_contra hn
    refine hb ?_
    simp only [P, coeff_sum, coeff_monomial]
    exact Finset.sum_eq_zero fun a _ =>
      ite_eq_right_iff.2 fun h => absurd (Finset.mem_image.2 ⟨a, Finset.mem_univ a, h⟩) hn
  have h_loc_21108 : aeval X P = ∑ a, (c a : ℂ) • ∏ i, X i ^ e a i := by
    simp only [P, map_sum, aeval_monomial]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.prod_fintype _ _ fun i => pow_zero _, Int.cast_smul_eq_zsmul, zsmul_eq_mul, eq_intCast]
  refine ⟨P, fun hP => ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 hc0
    exact hb (by rw [← hcoeff b, hP]; simp)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => (totalDegree_monomial_le _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact hde a
  · calc ∑ b ∈ P.support, (P.coeff b).natAbs ≤ ∑ b ∈ Finset.univ.image e, (P.coeff b).natAbs :=
          Finset.sum_le_sum_of_subset hsupp
      _ = ∑ a, (c a).natAbs := by
          rw [Finset.sum_image fun a _ b _ h => h_inj_139 h]
          simp only [hcoeff]
      _ ≤ ∑ _a : {j // j ≠ i₀} → Fin (S - 1 + 1), S ^ (r - 1) * (A + 1) := Finset.sum_le_sum fun a _ => by
          have h := hcb a
          rw [← Int.natCast_natAbs] at h
          exact_mod_cast h
      _ = absolute_value_ackermann_bound g M r k H E C := by
          rw [Finset.sum_const, Finset.card_univ, hcol, smul_eq_mul, absolute_value_ackermann_bound, ← hS, ← hA, mul_assoc]
  ·
    have h_mem_2435 : ∀ a, ∏ i, X i ^ e a i ∈ rational_polynomial_subalgebra g M ∧ period_degree_condition W (∏ i, X i ^ e a i) := fun a => by
      refine ⟨Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hX i).1 _, ?_⟩
      have h := period_degree_prod Finset.univ (fun i => w i * e a i) (fun i => X i ^ e a i)
        fun i _ => period_degree_pow (hX i).2 (e a i)
      rwa [hwe a] at h
    rw [h_loc_21108]
    refine h_mem_816 W _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span (h_mem_2435 a)))
      fun Γ G _ hG m hm => ?_
    have positive_matrix_family_data : Γ.torus_approximation_of_linear_maps (∑ a, (c a : ℂ) • ∏ i, Y Γ.modular_permutation_data i ^ e a i) = ∑ a, (c a : ℂ) • ∏ i, X i ^ e a i := by
      simp only [map_sum, map_smul, map_prod, map_pow, hY]
    rw [Γ.torus_approximation_injective (hG.trans positive_matrix_family_data.symm), map_sum]
    simp only [map_smul, smul_eq_mul]
    by_cases hadm : triangular_exponent_condition m
    · have h_le_4108 : triangular_index_weight_1 m ≤ (T : ℤ) := by rw [hT]; push_cast; exact hm
      have height_bound_scaled_monomial : ∀ p, |m p| ≤ (T : ℤ) := abs_entry_le_triangular_weight_bound hadm h_le_4108
      let i : upper_triangular_indices g → Fin (2 * T + 1) := fun p =>
        ⟨(m p + T).toNat, by have := abs_le.1 (height_bound_scaled_monomial p); omega⟩
      have h_mem_1416 : dec i = m := funext fun p => by
        have := abs_le.1 (height_bound_scaled_monomial p)
        simp only [dec, i]
        omega
      have height_bihomogeneous_le : ∀ j, ∑ a, wt Γ.modular_permutation_data a m j * c a = 0 := fun j => by
        have h := congrFun hcM (Γ.modular_permutation_data, i, j)
        simp only [mulVec, dotProduct, Mat, h_mem_1416, h_le_4108, ite_true, Pi.zero_apply] at h
        exact h
      simp only [fun a => (hwt Γ.modular_permutation_data a m).1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h := congrArg (fun z : ℤ => (z : ℂ) * residue_character_component M ^ (j : ℕ)) (height_bihomogeneous_le j)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, zero_mul, Finset.sum_mul] at h
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    · refine Finset.sum_eq_zero fun a _ => ?_
      rw [(h_monic_17 Γ.modular_permutation_data a).1.fourier_coefficient_eq_zero_of_not_triangular hM W hadm, mul_zero]

end w_arith.AbelianHeights_1.RankOneRootRelations
