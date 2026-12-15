import P.ThetaCoefficientNeZero_M18722
import P.ThetaValueTable_M68268
import P.ExistsJointModularModel_M25856
import P.TorusApproximationOfLinearMaps_M59292
import P.ExistsLinearCoefficientProjections_M88681
import P.PlaneInterpolationBound_M11068
import P.ExistsAnalyticInverseAdd_M67294
import P.ThetaBoundSq_M22267

namespace NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

open Matrix LinearIndependenceBounds

open MatrixSubmodules_4 Module in
theorem witt_level_evaluation : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E N,
    Fintype.card κ ≤ N → IsInvariantCoveringOn j E → real_matrix_bound_condition (blockDiagonal fun _ : Fin 4 => j) N →
    integral_matrix_compatibility_1 j E (trace_matrix_size_bound N) := by
  intro κ _ _ j E N hN h hF T hT
  obtain ⟨_, hs⟩ := h.exists_adjoint_star_ring
  let i : integral_matrix_subring j →ₗ[ℤ] Matrix κ κ ℤ := (integral_matrix_subring j).subtype.toAddMonoidHom.toIntLinearMap
  have hi : Function.Injective i := Subtype.val_injective
  have : Module.Finite ℤ (integral_matrix_subring j) := .of_injective i hi
  have : Module.IsTorsionFree ℤ (integral_matrix_subring j) := hi.moduleIsTorsionFree i (map_smul i)
  obtain ⟨n, hn, hx⟩ := (hF.uniform_integral_matrix_bound_1 h hs).exists_smul_mem_bounded_closure (h.integral_matrix_positive_trace hs) (by simpa using hN)
    ((LinearMap.finrank_le_finrank_of_injective hi).trans (by
      rw [finrank_matrix, finrank_self, mul_one, sq]
      exact Nat.mul_le_mul hN hN)) ⟨T, hT⟩
  refine ⟨n, hn, ?_⟩
  have := AddSubgroup.mem_map_of_mem (integral_matrix_subring j).subtype.toAddMonoidHom hx
  rw [AddMonoidHom.map_closure] at this
  refine AddSubgroup.closure_mono ?_ this
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y.2, le_of_eq_of_le ?_ hy⟩
  change (y.1 * (E⁻¹ * y.1ᵀ * E)).trace = ((star y).1 * y.1).trace
  rw [mul_assoc, ← hs, nonsing_inv_mul_cancel_left _ _ h.matrix_sum_identity, trace_mul_comm]

theorem valuation_cover_of_finite_data : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
    Fintype.card κ ≤ t → IsInvariantCoveringOn j E → integral_matrix_compatibility_1 j E t → ∀ e ∈ integral_matrix_subring j, e * e = e →
      integral_matrix_compatibility j e (growth_index_bound (t * t)).factorial := by
  intro κ _ _ j E t hκ hE hS e he eval_product_coeff_relation
  obtain ⟨F, adjoint, norm⟩ := hE.positive_definite_adjoint_identity
  have matrix_condition_of_level_bound : F.frame_index_condition (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀,
      (AddSubgroup.mem_map_iff_mem (f := (integral_matrix_subring j).subtype.toAddMonoidHom)
      Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_),
      rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans
      (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hx, hw⟩ := matrix_condition_of_level_bound.exists_adjoint_frame
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext eval_product_coeff_relation)
  have key : (w : Matrix κ κ ℤ) * E⁻¹ * ∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k =
      (growth_index_bound (t * t)).factorial • e := by
    rw [mul_assoc, Finset.mul_sum]
    simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul,
      adjoint, mul_assoc]
      using congrArg Subtype.val hw
  refine ⟨∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k, ?_, ?_, ?_, fun v y hy =>
    ⟨((w : Matrix κ κ ℤ) * E⁻¹) *ᵥ y, ?_⟩⟩
  · simp [transpose_sum, hE.alternating, mul_assoc]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      rw [mul_assoc, show _ * e = _ from congrArg Subtype.val (hx k)]
  · change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
    rw [map_sum, Finset.mul_sum]
    refine posSemidef_sum _ fun k _ => ?_
    have c : j * _ = _ * j := (x k).2 j rfl
    convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix
      (x k : Matrix κ κ ℤ))
      using 1
    rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc,
      ← mul_assoc,
      ← transpose_mul, c, transpose_mul]
    rfl
  · have c := congrArg (fun A => (Int.castRingHom ℝ).mapMatrix A *ᵥ v) key
    simp only [map_mul _ (_ * _), map_nsmul, ← mulVec_mulVec, smul_mulVec] at c
    refine c.symm.trans (funext fun i => ?_)
    rw [show (Int.castRingHom ℝ).mapMatrix _ *ᵥ v = _ from hy]
    exact ((Int.castRingHom ℝ).map_mulVec _ y i).symm

section
open Polynomial Finset

theorem exists_decomposition_of_trace_bound : ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (h : Matrix κ κ ℤ) (P : Matrix κ κ ℝ) (t : ℕ), Fintype.card κ ≤ t → P.PosDef →
    (P * h.map ((↑) : ℤ → ℝ)).PosDef → h.trace ≤ t → ∃ (r : ℕ) (q : Fin r → ℤ[X]),
      r ≤ (weight_factor_condition t).factorial ∧
      ∑ i, aeval h (q i) * h * aeval h (q i) = (weight_factor_condition t).factorial ^ 2 • 1 := by
  intro κ _ _ h P t hκ hP hh ht
  unfold weight_factor_condition
  obtain ⟨l, hl, hχ, tr⟩ := exists_positive_roots_charpoly hP hh
  obtain ⟨n, c, E, O, hE, hO, dvd, sc, v⟩ := exists_linear_coefficient_projections hl hχ
  have lt (i) : l i ≤ t :=
    (single_le_sum (fun j _ => (hl j).le) (mem_univ i)).trans (tr.ge.trans (by exact_mod_cast ht))
  have norm_sq_mul_pow_le_sum_of_squares (x : ℝ) (p : 0 < x) (q : x ≤ t + 1) : ∏ i, (x + l i) ≤ ((2 * t + 1) ^ t : ℕ) := by
    refine (prod_le_prod₀ (fun i _ => (add_pos p (hl i)).le) fun i _ =>
      add_le_add q (lt i)).trans ?_
    rw [prod_const, card_univ]
    exact_mod_cast (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hκ)
  obtain ⟨D, u, D₀, hD, a, ha⟩ :=
    exists_bounded_modular_inverse_multiplier (E := E) (B := (2 * t + 1) ^ t) hχ fun i => by
    obtain ⟨b, hb⟩ := dvd
    have z : aeval (l i) h.charpoly = 0 := by
      rw [← eval_map_algebraMap, hχ, eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    have e := congrArg (aeval (l i)) hb
    have f := v (l i)
    rw [map_mul, z, zero_mul, map_sub] at e
    rw [map_add] at f
    have := prod_pos fun j (_ : j ∈ univ) => add_pos (hl i) (hl j)
    constructor <;> linarith [norm_sq_mul_pow_le_sum_of_squares _ (hl i) ((lt i).trans (by linarith))]
  have B₀ : 0 < (2 * t + 1) ^ t := by positivity
  obtain ⟨m, hm⟩ :=
    Nat.dvd_factorial D₀ (hD.trans (Nat.pow_le_pow_right B₀ (hκ.trans (Nat.le_add_right t 2))))
  let w (x : range n × range n) : ℕ :=
    (if Even x.1.1 then c x.1 else 0) * if Even x.2.1 then 0 else c x.2
  let q (j : Σ x, Fin (w x)) : ℤ[X] := (m : ℤ[X]) * u * X ^ ((j.1.1.1 + j.1.2.1) / 2)
  have e : ∑ j, q j * X * q j = ((m : ℤ[X]) * u) ^ 2 * (E * O) := by
    rw [Fintype.sum_sigma, hE, hO, ← sum_coe_sort (range n), ← sum_coe_sort (range n), sum_mul_sum,
      ← Fintype.sum_prod_type', mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [q, sum_const, card_univ, Fintype.card_fin, w]
    split_ifs with e₁ e₂ e₂
    · simp
    · obtain ⟨i, hi⟩ := e₁.add_odd (Nat.not_even_iff_odd.1 e₂)
      rw [smul_mul_smul_comm, ← pow_add, hi, show (2 * i + 1) / 2 = i by omega, mul_smul_comm]
      congr 1
      ring
    all_goals simp
  refine ⟨_, q ∘ (Fintype.equivFin _).symm, le_trans ?_ (Nat.self_le_factorial _), ?_⟩
  · have s : ∑ k ∈ range n, c k ≤ (2 * t + 1) ^ t :=
      Nat.cast_le (α := ℝ).1 (sc.trans_le (norm_sq_mul_pow_le_sum_of_squares 1 one_pos (by linarith [t.cast_nonneg (α := ℝ)])))
    rw [Fintype.card_sigma]
    refine (sum_le_sum (g := fun x : range n × range n => c x.1 * c x.2) fun x _ => ?_).trans ?_
    · rw [Fintype.card_fin]
      exact Nat.mul_le_mul (by split_ifs <;> simp) (by split_ifs <;> simp)
    · rw [Fintype.sum_prod_type' (f := fun x y : range n => c x * c y), ← sum_mul_sum, sum_coe_sort,
        ← sq]
      exact (Nat.pow_le_pow_left s 2).trans (Nat.pow_le_pow_right B₀ (Nat.le_add_left 2 t))
  · obtain ⟨b, hb⟩ := dvd
    have f : ∑ j, q j * X * q j = ((D * m : ℕ) : ℤ[X]) ^ 2 +
        h.charpoly * ((m : ℤ[X]) ^ 2 * (a * (E * u + D) - u ^ 2 * E * b)) := by
      rw [e]
      push_cast
      linear_combination (m : ℤ[X]) ^ 2 * (E * u + D) * ha - (m : ℤ[X]) ^ 2 * u ^ 2 * E * hb
    have := congrArg (aeval h) f
    rw [map_add, map_mul, aeval_self_charpoly, zero_mul, add_zero, map_sum, map_pow,
      map_natCast] at this
    simp only [map_mul (aeval h) _ (q _), map_mul (aeval h) (q _), aeval_X] at this
    rw [hm, nsmul_eq_mul, mul_one, Nat.cast_pow, ← this]
    exact Equiv.sum_comp (Fintype.equivFin _).symm fun j => aeval h (q j) * h * aeval h (q j)

end

section
open Polynomial

theorem matrix_condition_of_factorial_bound : ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
    (W : Matrix (Fin h) (Fin h) ℂ) j Ω, 2 * h ≤ t → period_subgroup_matrix_condition Λ W → FlatGradedFrame (period_matrix_1 W) j →
    integral_matrix_compatibility_1 j (-J (Fin h) ℤ) t → lattice_matrix_condition Λ Ω t.factorial →
      period_matrix_relation_1 Ω W (extension_degree_bound_2 t).factorial := by
  have scale_reduction_of_atlas := exists_decomposition_of_trace_bound
  unfold extension_degree_bound_2
  generalize weight_factor_condition = H at scale_reduction_of_atlas ⊢
  rintro g h t Λ W j' Ω ht ⟨hW, M, Q, h_loc_19311, hQ, hM⟩ p' span ⟨h_mem_2487, N, N₀, h₁, h₂⟩
  obtain ⟨j, p, pr⟩ := exists_flat_frame_of_orbit_approximation h_mem_2487
  obtain ⟨j'', p'', integral_realization⟩ := exists_flat_frame_of_orbit_approximation hW
  obtain rfl : j' = j'' := p'.presentation_support_restriction (p'.1.trans p''.1.symm)
  have le : g ≤ h := by simpa [h_loc_19311] using (rank_mul_le_left Q M).trans (rank_le_width Q)
  have card : Fintype.card (Fin g ⊕ Fin g) ≤ t := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have card' : Fintype.card (Fin h ⊕ Fin h) ≤ t := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨A, hA, legendre_parameter⟩ :=
    FlatGradedFrame.projective_matrix_descent p' p (T := N⁻¹ * Q) fun m => mem_period_lattice_iff.1 (h₁ _ (by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u]
    exact hQ _ (mem_period_lattice_iff.2 ⟨m, rfl⟩)))
  obtain ⟨B, hB, h_le_5680⟩ :=
    FlatGradedFrame.projective_matrix_descent p p' (T := M * (t.factorial • N)) fun m => mem_period_lattice_iff.1 (by
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hM _).1 (h₂ _ (mem_period_lattice_iff.2 ⟨m, rfl⟩)))
  obtain ⟨r, hr, a, ha, short, free⟩ := pr.exi_117 integral_realization (IsInvariantCoveringOn.graded_frame_lattice_transfer integral_realization card' span)
    (Nat.factorial_ne_zero _) t.factorial_ne_zero (Nat.mul_le_mul card card') legendre_parameter h_le_5680
      (FlatGradedFrame.frame_mul_injective p (by
      have c : (t.factorial • (1 : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ)).map ((↑) : ℤ →
        ℂ) = t.factorial • 1 :=
        (map_nsmul (Int.castRingHom ℂ).mapMatrix _ 1).trans (by rw [map_one])
      rw [map_int_cast_mul_2, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, c, ← Matrix.mul_assoc,
        Matrix.mul_assoc N⁻¹,
        ← Matrix.mul_assoc Q, h_loc_19311, Matrix.one_mul, Matrix.mul_smul, nonsing_inv_mul _ u,
          Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]))
  obtain ⟨r', q, hr', hq⟩ := scale_reduction_of_atlas _ _ _ (factorial_square_matrix_bound t) (card.trans le_add_self) pr.positive
    (pr.weighted_gram_sum_pos_def integral_realization ha free) (by
      rw [trace_sum, factorial_square_matrix_bound]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => short i).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast le_add_right (Nat.mul_le_mul_right _ hr))
  have mem : ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i ∈ integral_matrix_subring j := mem_self_intertwiners_iff.1
    (sum_mem fun i _ => mul_mem_intertwiners (pr.polarization_adjoint_integral integral_realization (ha i)) (ha i))
  have pull := pr.sum_transpose_aeval_mul integral_realization.alternating a rfl
  generalize ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i = s at hq mem pull
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial (le_self_add (a := H (factorial_square_matrix_bound t)) (b := t * t))
  let Φ (x : Fin r' × Fin r) := c • (a x.2 * aeval s (q x.1))
  choose T hT using fun x =>
    p.exists_period_intertwiner p' (a := Φ x) (nsmul_mem (mul_mem_intertwiners (ha _)
    (mem_self_intertwiners_iff.2 (by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => zsmul_mem (pow_mem mem i) _))) c)
  refine ⟨r' * r, (Nat.mul_le_mul hr' (hr.trans (Nat.self_le_factorial _))).trans
    (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)),
    T ∘ finProdFinEquiv.symm, Φ ∘ finProdFinEquiv.symm, fun i => hT _,
    (finProdFinEquiv.symm.sum_comp fun x => (Φ x)ᵀ * J (Fin h) ℤ * Φ x).trans ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, neg_inj] at pull
  simp only [Φ, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← Finset.smul_sum, pull,
    ← Finset.mul_sum, hq, hc,
    mul_one, smul_smul]
  congr 1
  ring

end

section

theorem finite_group_factorial_bound : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (integral_matrix_subring j)) (E : G → Matrix κ κ ℤ) (t : ℕ),
      Fintype.card κ ≤ t →
    Fintype.card G ≤ t → complex_structure_condition j t.factorial → (∀ s, IsPolarizationOfExponent j (E s) t.factorial) →
    (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
    (∀ γ s u (a b : integral_matrix_subring j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
      E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
    ∃ (r : ℕ) (y : Fin r → integral_matrix_subring j),
      IsPolarizationOfExponent j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k))
        (factorial_field_degree_bound t).factorial := by
  intro κ G _ _ _ _ j α E t hκ hG dual hE tr move
  unfold factorial_field_degree_bound
  classical
  have k₀ := t.factorial_ne_zero
  have G₀ : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  obtain ⟨L, hL⟩ := exists_scaled_matrix_lift (α := α) hE k₀
  obtain ⟨F, adjoint, inner⟩ := exists_auxiliary_of_orbit_approximation hE k₀ tr move
  have dim : Module.finrank ℝ (EuclideanSpace ℝ ((G × κ) × G × κ)) ≤ t * t * (t * t) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod]
    gcongr
  have matrix_condition_of_level_bound : F.frame_index_condition (field_degree_threshold t) := fun A => by
    obtain ⟨n, n₀, hn⟩ := exi_139 dim InnerProductRingAction.lattice_condition_of_norm_data (by
      positivity) (exists_integral_trace_denominator inner hL dual) A
    refine ⟨n, n₀, AddSubgroup.closure_mono (fun b hb => ?_) hn⟩
    refine LE.le.trans (α := ℝ) hb (Nat.cast_le.2 (le_add_right ?_))
    gcongr
  have hε : ∀ s u, (L 1).1 s u = t.factorial • 1 := fun s u => by rw [hL, Pi.one_apply, map_one]
  obtain ⟨r, x, w, hx, hw⟩ :=
    matrix_condition_of_level_bound.exists_scaled_adjoint_frame (dim.trans (le_add_left le_self_add))
    (mul_ne_zero G₀ k₀) (le_add_left (le_add_left (Nat.mul_le_mul_right _ hG))) (e := L 1)
    (Subtype.ext (Matrix.ext fun s u => by
      rw [Subring.coe_mul, mul_apply, AddSubmonoidClass.coe_nsmul, Matrix.smul_apply]
      simp [hε, mul_assoc]))
  obtain ⟨X, key⟩ := matrix_family_eigenrelation hE k₀ hε (fun i => adjoint (x i)) hx hw
  exact ⟨r, fun i => (x i).1 1 1, polarization_of_sum_conjugates hE (by positivity) key⟩

end

theorem polarization_factorial_exponent : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ arithmetic_scheme_data) (χ : G →* arithmetic_scheme_data) (E : Matrix κ κ ℤ)
      (t : ℕ),
    Fintype.card κ ≤ t → complex_structure_condition j t.factorial → IsPolarizationOfExponent j E t.factorial →
      representation_character_compatibility j ρ χ E →
    (∀ s a, matrix_correspondence j j a → ∃ a', matrix_correspondence j j a' ∧ mat_104 (ρ s) (ρ s) a a') →
    ∃ E', IsPolarizationOfExponent j E' (field_degree_bound t).factorial ∧ ∀ s,
      integral_matrix_pair_condition (ρ s) (χ s) E' E' := by
  have h := finite_group_factorial_bound
  unfold field_degree_bound
  generalize factorial_field_degree_bound = H at h ⊢
  intro κ G _ _ _ j ρ χ E t hκ dual cont_diff_and_polynomial_of_linear_generators ⟨conj, keep⟩ lin
  obtain ⟨α, hα⟩ := exists_action_by_matrix_conjugation lin
  choose F alt pos conj using conj
  have hF s := integral_pair_iff_matrix_action.1 (conj s)
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (arithmetic_scheme_data.galois_prime_set_estimate (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : arithmetic_scheme_data) = (X.map (↑)).trace := by
      simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul,
      sub_self, mul_zero]
  have adjoint (γ s u) (a b : integral_matrix_subring j) (e : F u * b = (a : Matrix κ κ ℤ)ᵀ * F s) :
      F (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * F (γ * s) := arithmetic_scheme_data.map_injective_1 (by
    rw [map_int_matrix_mul, map_int_matrix_mul, transpose_map, hα, hα, hF, hF, matrix_add_action_mul,
      matrix_add_action_mul, ← hF, ← hF,
      ← matrix_action_mul_right, ← matrix_action_transpose_mul, ← transpose_map, ← map_int_matrix_mul,
        ← map_int_matrix_mul, e])
  let π : arithmetic_scheme_data →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := ((π.mapMatrix.toMonoidHom.comp ρ).prod (π.toMonoidHom.comp χ)).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 ∧ π (χ s) = 1 :=
    Prod.ext_iff.1 (congrArg Units.val hs)
  have fix (s) {u} (hu : u ∈ φ.ker) : F (s * u) = F s := arithmetic_scheme_data.map_injective_1 (by
    rw [hF, hF, matrix_add_action_mul, ← integral_pair_iff_matrix_action.1 (keep u (ker hu).1 (ker hu).2)])
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    (cont_diff_and_polynomial_of_linear_generators.equivariant_period_action (alt 1) (pos 1) (conj 1)).polarized_automorphism_preserves_adjoint t.factorial_ne_zero (trace u)
      (fun a b e => by
        simpa only [mul_one, ← fix 1 hu, one_mul] using adjoint u 1 1 a b e) fun a => by
        have := congrArg π.mapMatrix (hα u a)
        rw [map_mul, map_mul, (ker hu).1, (ker (inv_mem hu)).1, one_mul, mul_one] at this
        exact this.symm
  have inj := Units.val_injective.comp (QuotientGroup.kerLift_injective φ)
  let _ := Fintype.ofInjective _ inj
  have d := Nat.factorial_dvd_factorial (le_self_add (a := t) (b := (16 ^ t) ^ t * 16))
  let D : G ⧸ φ.ker → Matrix κ κ ℤ := Quotient.lift F fun s u e => by
    rw [← fix s (QuotientGroup.leftRel_apply.1 e), mul_inv_cancel_left]
  obtain ⟨r, y, k⟩ := h κ (G ⧸ φ.ker) j (QuotientGroup.lift _ α one) D _ (hκ.trans le_self_add)
    ((Fintype.card_le_of_injective _ inj).trans (le_add_left (by
      rw [Fintype.card_prod, ← Fintype.card_congr of, Fintype.card_fun, Fintype.card_fun, ZMod.card]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.pow_le_pow_right (by
        decide) hκ) _).trans
        (Nat.pow_le_pow_right (by positivity) hκ))))) (dual.integral_condition_of_dvd d)
    (by rintro ⟨s⟩; exact (cont_diff_and_polynomial_of_linear_generators.equivariant_period_action (alt s) (pos s) (conj s)).integral_condition_of_dvd d) (by
      rintro ⟨s⟩; exact trace s)
    (by rintro ⟨γ⟩ ⟨s⟩ ⟨u⟩; exact adjoint γ s u)
  refine ⟨_, k, fun γ => integral_pair_iff_matrix_action.2 ?_⟩
  change (Int.castRingHom arithmetic_scheme_data).mapMatrix _ = matrix_add_action ρ χ γ
    ((Int.castRingHom arithmetic_scheme_data).mapMatrix _)
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ =>
    (Fintype.sum_equiv (Equiv.mulLeft (γ : G ⧸ φ.ker)) _ _ ?_).symm
  have term (s) : ((α s (y i) : Matrix κ κ ℤ)ᵀ * F s * α s (y i)).map ((↑) : ℤ → arithmetic_scheme_data) =
      matrix_add_action ρ χ s (((y i : Matrix κ κ ℤ).map (↑))ᵀ * E.map (↑) * (y i : Matrix κ κ ℤ).map
        (↑)) := by
    rw [map_int_matrix_mul, map_int_matrix_mul, transpose_map, hα, hF, matrix_action_mul_right,
      matrix_action_transpose_mul]
  rintro ⟨s⟩
  exact ((congrArg _ (term s)).trans (matrix_add_action_mul ρ χ γ s _).symm).trans (term (γ * s)).symm

end NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

section

open ExplicitBounds_1 ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

open NumberField LinearIndependenceBounds MatrixSubmodules_4 Height

def field_degree_bound_2 (b n S : ℕ) : ℕ := finite_height_bound b n (field_degree_bound_1 b S).factorial
  (uniformization_size_bound b n S (field_count_bound b (field_degree_bound_1 b S).factorial))

structure Bounded_1 (b n S : ℕ) : Prop where
  polarization_single_add_sub : uniformization_principle b n fun F => ∀ χ, equivariant_character_condition χ →
    ∃ P, IsPolarizationOfExponent F.complex P (field_degree_bound_1 b S).factorial ∧ ∀ s,
      integral_matrix_pair_condition (F.law s) (χ s) P P
  equations : ∀ (K : faltings_data) [NumberField K] (A : AbelianVariety_2 K),
    Module.finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
    abelian_variety_bound b n A → abelian_variety_height_condition_2 (field_degree_bound_2 b n S) (logHeight₁ · ≤ field_degree_bound_2 b n S) A
  theta_table_of_lists : ∀ (K : faltings_data) [NumberField K] (A : AbelianVariety_2 K), 2 ≤ n →
    Module.finrank ℚ K ≤ min b n →
    (discr K).natAbs ≤ n → abelian_variety_bound b n A →
      ∃ m, ∃ c : The_100 (faltings_bound A) (field_degree_bound_1 b S).factorial m,
        c.theta_value_entry_nonvanishing K n ∧ c.projective_point_field_condition (field_degree_bound_3 b n S) ∧ c.Isw_100 A
  classes : ∀ g ≤ b, uniform_field_bound g (min b n) n (field_size_bound b n S)

def number_field_integrality_condition_11 : Prop :=
  ∀ e C, NumberFieldPolynomials_2.degree_coefficient_bounds e C → ∀ b n E, recursive_integrality_bound e C b ≤ E →
    Bounded_1 b n (field_complexity_bound b n E)

end NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

end

section

open ExplicitBounds_1 ExplicitBounds_1.ArithmeticBounds
namespace NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

open LinearIndependenceBounds MatrixSubmodules_4

attribute [local irreducible] Computable

attribute [local fun_prop] IdealMatrices.computable_tower_constant computable_number_field_degree_bound
    computable_matrix_norm_scale
  computable_matrix_norm computable_polynomial_matrix computable_differential_dimension_bound computable_growth_index_bound

@[fun_prop] theorem computable_tuple_height_weight : Computable tuple_height_weight :=
  IntegerDegree.computable_list_sum_1 (IntegerDegree.computable_list_map computable_integer_tuple_list
    (IntegerDegree.computable_list_length .snd))

@[fun_prop] theorem computable_matrix_parameter : Computable trace_matrix_size_bound := by
  unfold trace_matrix_size_bound
  fun_prop

@[fun_prop] theorem computable_matrix_size_bound : Computable matrix_size_bound_4 := by
  unfold matrix_size_bound_4
  fun_prop

@[fun_prop] theorem computable_number_field_degree_bound_1 : Computable IdealMatrices.number_field_degree_bound := by
  unfold IdealMatrices.number_field_degree_bound
  fun_prop

@[fun_prop] theorem computable_number_field_parameter_1 : Computable field_degree_bound_4 := by
  unfold field_degree_bound_4
  fun_prop

@[fun_prop] theorem computable_number_field_function : Computable field_degree_threshold := by
  unfold field_degree_threshold
  fun_prop

@[fun_prop] theorem computable_field_auxiliary : Computable factorial_field_degree_bound := by
  unfold factorial_field_degree_bound
  fun_prop

@[fun_prop] theorem computable_field_constant : Computable weight_factor_condition := by
  unfold weight_factor_condition
  fun_prop

@[fun_prop] theorem computable_height_error : Computable height_error_term := by
  unfold height_error_term
  fun_prop

@[fun_prop] theorem computable_binary_polynomial_size_bound : Computable three_pow_height_error_add_index := by
  unfold three_pow_height_error_add_index
  fun_prop

@[fun_prop] theorem computable_extension_degree_bound : Computable factorial_two_pow_mul_self := by
  unfold factorial_two_pow_mul_self
  fun_prop

@[fun_prop] theorem computable_auxiliary_degree_bound_3 : Computable hom_family_extension_degree_bound := by
  unfold hom_family_extension_degree_bound
  fun_prop

@[fun_prop] theorem computable_field_bound_2 : Computable field_size_bound_3 := by
  unfold field_size_bound_3
  fun_prop

variable {α : Type} [Primcodable α] {b n S k : α → ℕ} (hb : Computable b) (hS : Computable S)
include hb hS

@[fun_prop] theorem computable_arithmetic_bound_2 : Computable fun a => counting_tower_bound (b a) (S a) := by
  unfold counting_tower_bound
  fun_prop

@[fun_prop] theorem computable_polynomial_level_bound : Computable fun a => polynomial_level_bound (b a) (S a) := by
  unfold polynomial_level_bound
  fun_prop

@[fun_prop] theorem computable_submodule_bound_2 : Computable fun a => submodule_bound_of_finite_ring_bounds (b a) (S a) := by
  unfold submodule_bound_of_finite_ring_bounds
  fun_prop

@[fun_prop] theorem computable_field_count_bound : Computable fun a => field_count_bound (b a) (S a) := by
  unfold field_count_bound
  fun_prop

@[fun_prop] theorem computable_field_degree_bound :
    Computable fun a => field_degree_bound_1 (b a) (S a) := by
  unfold field_degree_bound_1 field_degree_bound
  fun_prop

@[fun_prop] theorem computable_indexed_field_bound (hk : Computable k) :
    Computable fun a => field_size_bound_1 (b a) (S a) (k a) := by
  unfold field_size_bound_1 extension_degree_bound_2
  fun_prop

@[fun_prop] theorem computable_number_field_matrix_bound (hk : Computable k) :
    Computable fun a => number_field_matrix_bound (b a) (S a) (k a) := by
  simp only [number_field_matrix_bound, ← tuple_height_weight.eq_1]
  fun_prop

@[fun_prop] theorem computable_indexed_field_parameter (hk : Computable k) :
    Computable fun a => extension_degree_sum_bound (b a) (S a) (k a) := by
  have s : ∀ m (f : ℕ → ℕ), ∑ g ∈ .range m, f g = ((List.range m).map f).sum := fun _ _ => rfl
  simp only [extension_degree_sum_bound, s]
  fun_prop

variable (hn : Computable n)
include hn

@[fun_prop] theorem computable_field_complexity_bound : Computable fun a => field_complexity_bound (b a) (n a) (S a) := by
  simp only [field_complexity_bound]
  fun_prop

@[fun_prop] theorem computable_integral_bound_2 (hk : Computable k) :
    Computable fun a => finite_height_bound (b a) (n a) (k a) (S a) := by
  unfold finite_height_bound
  fun_prop

@[fun_prop] theorem computable_indexed_field_bound_1 (hk : Computable k) :
    Computable fun a => uniformization_size_bound (b a) (n a) (S a) (k a) := by
  have u : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + height_error_term B := by
    fun_prop
  have v : Computable fun x : ℕ × ℕ =>
    x.2 + 3 ^ (IdealMatrices.towerConst_1 x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by fun_prop
  have d : Computable fun a => (((16 * k a) ^ 2) ^ (2 * b a)).factorial * b a + (16 * k a) ^ 2 := by
    fun_prop
  have w : Computable fun a => field_size_bound_1 (b a) (S a) (k a) + (b a + b a + 1 + k a) := by fun_prop
  simpa only [uniformization_size_bound] using u.comp (IntegerDegree.computable_nat_add_3
    (IntegerDegree.computable_nat_add_3 (v.comp (hn.pair d))
    (v.comp (hn.pair (computable_number_field_degree_bound_1.comp (IntegerDegree.computable_nat_add_3 hb hk))))) w)

theorem computable_field_dimension_bound : Computable fun a => field_degree_bound_2 (b a) (n a) (S a) := by
  unfold field_degree_bound_2
  fun_prop

theorem computable_field_dimension_parameter : Computable fun a => field_degree_bound_3 (b a) (n a) (S a) := by
  have k := IntegerDegree.computable_factorial_1 (computable_field_degree_bound hb hS)
  have l := computable_field_count_bound hb k
  have B := computable_indexed_field_bound_1 hb hS hn l
  have D := IntegerDegree.computable_nat_add_3 (IntegerDegree.computable_nat_add_3
    (computable_integral_bound_2 hb B hn k)
    (IntegerDegree.com_126 (IntegerDegree.com_126 hn B)
      (IntegerDegree.com_126 (.const 2) (IntegerDegree.computable_polynomial_part_pow l (.const 2))))) B
  have u : Computable fun H => (H * H) ^ H * 2 ^ H * H ^ H + H := by fun_prop
  simpa only [field_degree_bound_3] using
    IntegerDegree.computable_nat_add_3 (u.comp (IntegerDegree.computable_polynomial_part_pow (.const 3)
      (IntegerDegree.com_126 D D))) (IntegerDegree.computable_nat_add_3
      (IntegerDegree.computable_nat_add_3 k D) D)

theorem computable_uniform_field_bound : Computable fun a => field_size_bound (b a) (n a) (S a) := by
  unfold field_size_bound
  fun_prop

end NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

end
