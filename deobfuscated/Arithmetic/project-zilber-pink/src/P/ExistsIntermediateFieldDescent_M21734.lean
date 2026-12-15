import P.FgAdjoinAndIsTranscendenceBasis_M90426
import P.TendstoOfFlatValuationTransfer_M28043

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.A
open Matrix finite_scale_index.L finite_scale_index.E.comm_ring_condition Module
open indexed_polynomial_row (polynomial_base recursive_degree_bound_1)
variable {n l : ℕ} [Fact l.Prime] {L : IntegralLieBracket n}

abbrev up : transform_compatible n ℤ_[l] →+* transform_compatible n ℚ_[l] := (algebraMap ℤ_[l] ℚ_[l]).mapMatrix
abbrev exi_145 : transform_compatible n ℤ_[l] →+* transform_compatible n (ZMod l) := (PadicInt.toZMod (p := l)).mapMatrix
theorem eq_of_lift_congruent : Function.Injective (up (n := n) (l := l)) := Matrix.map_injective Subtype.val_injective
theorem exists_polynomial_exponential_preimage {A : transform_compatible n ℚ_[l]} (h : ‖A‖ ≤ 1) : ∃ B, up B = A := ⟨of fun i j => ⟨A i j, norm_le_one_iff_integral.1 h i j⟩, rfl⟩
theorem exists_padic_integer_lift {x : complex_coordinate_condition n ℚ_[l]} (h : ‖x‖ ≤ 1) : ∃ y : complex_coordinate_condition n ℤ_[l], (fun i => algebraMap ℤ_[l] ℚ_[l] (y i)) = x :=
  ⟨fun i => ⟨x i, (norm_le_pi_norm x i).trans h⟩, rfl⟩
theorem norm_padic_integer_vector_le_one (y : complex_coordinate_condition n ℤ_[l]) : ‖fun i => algebraMap ℤ_[l] ℚ_[l] (y i)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (y i).2
theorem matrix_ext_of_eval_eq_1 {z : ℤ_[l]} : PadicInt.toZMod z = 0 ↔ ‖algebraMap ℤ_[l] ℚ_[l] z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]; rfl
theorem affine_subgroup_product_formula {A B : transform_compatible n ℤ_[l]} (h : ‖up A - up B‖ < 1) : exi_145 A = exi_145 B := by
  rw [← map_sub] at h
  rw [← sub_eq_zero, ← map_sub]
  exact Matrix.ext fun i j => matrix_ext_of_eval_eq_1.2 ((matrix_norm_lt_iff one_pos).1 h i j)

omit [Fact l.Prime] in
theorem trace_compl_eq_finrank_ker {K : Type} [Field K] {u : transform_compatible n K} (h : u * u = u) : (1 - u).trace = finrank K (LinearMap.ker (toLin' u)) := by
  rw [← trace_toLin'_eq]
  exact LinearMap.IsProj.trace ⟨fun x => show u *ᵥ (1 - u) *ᵥ x = 0 by rw [mulVec_mulVec, mul_sub, mul_one, h, sub_self, zero_mulVec],
    fun x m => show (1 - u) *ᵥ x = x by rw [sub_mulVec, one_mulVec, show u *ᵥ x = 0 from m, sub_zero]⟩
omit [Fact l.Prime] in
theorem map_eq_zero_of_kernel {K : Type} [Field K] {Y : transform_compatible n K} {ρ : ℕ} (h : Y.charpoly.coeff ρ ≠ 0) : finrank K (LinearMap.ker (toLin' Y)) ≤ ρ :=
  (Submodule.finrank_mono (t := End.maxGenEigenspace (toLin' Y) 0) fun x m => (End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simpa using m⟩).trans
    ((LinearMap.finrank_maxGenEigenspace_zero_eq _).trans_le (Polynomial.natTrailingDegree_le_of_ne_zero (by rwa [charpoly_toLin'])))
theorem lt_finrank_ker_of_coeff_zero (ln : n < l) {Y u : transform_compatible n ℤ_[l]} (id : u * u = u) {k ρ : ℕ} (a : exi_145 Y ^ (k + 1) = exi_145 u)
    (h : ∀ i ≤ ρ, (exi_145 Y).charpoly.coeff i = 0) : ρ < finrank ℚ_[l] (LinearMap.ker (toLin' (up u))) := by
  have id' : exi_145 u * exi_145 u = exi_145 u := by rw [← map_mul, id]
  have e1 := trace_compl_eq_finrank_ker (u := up u) (by rw [← map_mul, id])
  have e2 := trace_compl_eq_finrank_ker id'
  rw [← map_one up, ← map_sub, ← map_natCast (algebraMap ℤ_[l] ℚ_[l])] at e1
  rw [← map_one exi_145, ← map_sub] at e2
  have spe_100 := (AddMonoidHom.map_trace (PadicInt.toZMod (p := l)) (1 - u)).trans e2
  rw [Subtype.val_injective ((AddMonoidHom.map_trace (algebraMap ℤ_[l] ℚ_[l]) (1 - u)).trans e1), map_natCast,
    ZMod.natCast_eq_natCast_iff] at spe_100
  rw [spe_100.eq_of_lt_of_lt ((Submodule.finrank_le _).trans_lt (by simpa using ln)) ((Submodule.finrank_le _).trans_lt (by simpa using ln))]
  refine lt_of_lt_of_le ?_ (Submodule.finrank_mono (s := End.maxGenEigenspace (toLin' (exi_145 Y)) 0) fun x m => ?_)
  · rw [LinearMap.finrank_maxGenEigenspace_zero_eq, charpoly_toLin']
    exact Polynomial.le_natTrailingDegree (charpoly_monic _).ne_zero fun i m => h i (Nat.lt_succ_iff.1 m)
  · obtain ⟨j, hj⟩ := (End.mem_maxGenEigenspace _ _ _).1 m
    rw [zero_smul, sub_zero] at hj
    rw [← IsIdempotentElem.pow_succ_eq j id', ← a, ← pow_mul, toLin'_pow]
    exact End.pow_map_zero_of_le (by nlinarith) hj

omit [Fact l.Prime] in
theorem is_nilpotent_of_commutator_eq_self {K : Type} [Field K] [CharZero K] {X H : transform_compatible n K} (h : X * H - H * X = X) : IsNilpotent X := by
  by_contra nn
  refine Set.infinite_of_injective_forall_mem (Nat.cast_injective (R := K)) (fun j => End.hasEigenvalue_of_hasEigenvector
    (x := X ^ j) ⟨End.mem_eigenspace_iff.2 ?_, fun z => nn ⟨j, z⟩⟩)
    (End.finite_hasEigenvalue (LinearMap.mulRight K H - LinearMap.mulLeft K H))
  show X ^ j * H - H * X ^ j = _
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_assoc, eq_add_of_sub_eq h, mul_add, ← mul_assoc, eq_add_of_sub_eq ih, Nat.cast_succ, add_smul,
      one_smul, add_mul, smul_mul_assoc, mul_assoc]; abel

omit [Fact l.Prime] in
theorem nilpotent_ad_projection {k : Type} [Field k] (u : (scaled_mul_mem_filtration L k).det ≠ 0) {P : transform_compatible n k} (id : P * P = P) (uniform_bound_self_adjoint_integral_matrix : Pᵀ * scaled_mul_mem_filtration L k = scaled_mul_mem_filtration L k * P) {y : complex_coordinate_condition n k}
    (m : P *ᵥ y = y) (c : ad L k y * P = P * ad L k y) (nil : IsNilpotent (ad L k y)) : ∃ h, (ad L k y * P) *ᵥ h = y := by
  by_contra f
  have kf : ∀ x y, (P *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration L k *ᵥ y = x ⬝ᵥ scaled_mul_mem_filtration L k *ᵥ P *ᵥ y := fun x y => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, uniform_bound_self_adjoint_integral_matrix]
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad L k y * P).mulVecLin) f inferInstance
  obtain ⟨z, hz⟩ : ∃ z, ∀ x, x ⬝ᵥ scaled_mul_mem_filtration L k *ᵥ z = φ x := ⟨(scaled_mul_mem_filtration L k)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u.isUnit, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  have e : ad L k y *ᵥ P *ᵥ z = 0 := trace_orthogonality_criterion u fun x => by
    rw [← neg_eq_zero, ← ad_skew_adjoint, ← kf, mulVec_mulVec, ← c, hz]
    exact q.le ⟨_, ⟨x, rfl⟩, rfl⟩
  have e' := ad_mul_vec_eq_commutator (L := L) y (P *ᵥ z)
  rw [e, ad_zero_2, eq_comm, sub_eq_zero] at e'
  refine p ?_
  rw [← hz, ← m, kf, dot_killing_mul_vec_eq_trace_2]
  exact (isNilpotent_trace_of_isNilpotent (Commute.isNilpotent_mul_right e' nil)).eq_zero

variable {π : transform_compatible n ℚ_[l]} {V : polynomial_base n ℚ_[l]}
theorem ad_commutes_with_projection (u : (scaled_mul_mem_filtration L ℚ_[l]).det ≠ 0) (h : IsScaledOrthogonalProjection L π V) {y : complex_coordinate_condition n ℚ_[l]} (m : ∀ x ∈ V, ad L ℚ_[l] y *ᵥ x ∈ V) :
    ad L ℚ_[l] y * π = π * ad L ℚ_[l] y := ext_iff_mulVec.2 fun x => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← projection_fixes_subspace_1 h (m _ (spectral_projection_mem_eigenspace h x)), ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
  exact trace_orthogonality_criterion u fun w => by
    rw [← scaled_projection_self_adjoint h, ← neg_eq_zero, ← ad_skew_adjoint, ← projection_fixes_subspace_1 h (m _ (spectral_projection_mem_eigenspace h w)), scaled_projection_self_adjoint h, mulVec_sub π, projection_fixes_subspace_1 h (spectral_projection_mem_eigenspace h x), sub_self,
      mulVec_zero, dotProduct_zero]

theorem exists_nonzero_nilpotent_bracket (ln : n < l) (u1 : ‖(scaled_mul_mem_filtration L ℚ_[l]).det‖ = 1) (h : IsScaledOrthogonalProjection L π V) {y : complex_coordinate_condition n ℚ_[l]} (m : y ∈ V) (n1 : ‖y‖ = 1) {k : ℕ}
    (t : ‖ad L ℚ_[l] y ^ (k + 1)‖ < 1) : ∃ x ∈ V, ∃ z ∈ V, ad L ℚ_[l] x *ᵥ z ≠ 0 ∧ IsNilpotent (ad L ℚ_[l] (ad L ℚ_[l] x *ᵥ z)) := by
  have c := ad_commutes_with_projection (norm_ne_zero_iff.1 (u1.trans_ne one_ne_zero)) h (h.2.2.2.2 y m)
  obtain ⟨x, homogeneous_relation_matrix, mem_succ_of_bounded_iteration, d⟩ : ∃ x ∈ V, ‖x‖ ≤ 1 ∧ ‖(ad L ℚ_[l] x - 1) *ᵥ y‖ < 1 := by
    have f := projection_fixes_subspace_1 h m
    obtain ⟨P, rfl⟩ := exists_polynomial_exponential_preimage ((recursive_bound_iff_norm_le zero_le_one).1 h.1)
    obtain ⟨y, rfl⟩ := exists_padic_integer_lift n1.le
    rw [← map_matrix_ad] at c t
    obtain ⟨x, hx⟩ := nilpotent_ad_projection (L := L) (P := exi_145 P) (y := fun i => PadicInt.toZMod (y i)) (by
        rw [← map_scaled_matrix (PadicInt.toZMod (p := l)), ← RingHom.map_det, Ne, matrix_ext_of_eval_eq_1, RingHom.map_det, map_scaled_matrix, u1]; exact lt_irrefl 1)
      (by rw [← map_mul, eq_of_lift_congruent ((map_mul _ _ _).trans h.2.1)]) (by
        have lower_block_projection_1 : Pᵀ * scaled_mul_mem_filtration L ℤ_[l] = scaled_mul_mem_filtration L ℤ_[l] * P := eq_of_lift_congruent (by rw [map_mul, map_mul, map_scaled_matrix]; exact h.2.2.1)
        have := congrArg exi_145 lower_block_projection_1
        rw [map_mul, map_mul, map_scaled_matrix] at this
        exact this)
      (by rw [map_matrix_mul_vec_1, show P *ᵥ y = y from funext fun i => Subtype.val_injective (congrFun ((map_matrix_mul_vec_1 _ P y).symm.trans f) i)])
      (by rw [← map_matrix_ad, ← map_mul, ← map_mul, eq_of_lift_congruent ((map_mul _ _ _).trans (c.trans (map_mul _ _ _).symm))])
      ⟨k + 1, by rw [← map_matrix_ad, ← map_pow, affine_subgroup_product_formula (B := 0) (by rwa [map_zero, sub_zero, map_pow]), map_zero]⟩
    choose x' hx' using fun i => ZMod.ringHom_surjective (PadicInt.toZMod (p := l)) (x i)
    rw [← funext hx', ← map_matrix_ad, ← map_mul, map_matrix_mul_vec_1] at hx
    refine ⟨_, neg_mem (spectral_projection_mem_eigenspace h _), (norm_neg _).trans_le ((norm_mul_vec_le_of_norm_le_one ((recursive_bound_iff_norm_le zero_le_one).1 h.1) _).trans (norm_padic_integer_vector_le_one x')), ?_⟩
    rw [sub_mulVec, one_mulVec, ad_neg_2, neg_mulVec, ← ad_mul_vec_eq_neg_swap, mulVec_mulVec, ← map_matrix_ad, ← map_mul, map_matrix_mul_vec_1]
    exact (pi_norm_lt_iff one_pos).2 fun i => by
      rw [Pi.sub_apply, ← map_sub, ← matrix_ext_of_eval_eq_1, map_sub, congrFun hx i, sub_self]
  have h_loc_2993 := (prime_linear_presentation_add (L := L) x).trans mem_succ_of_bounded_iteration
  obtain ⟨Q, h_loc_20795, mQ, differential_coefficient_eval, id, -, cl⟩ := lie_representation_subquotient (norm_sub_le_of_ultrametric h_loc_2993 E.comm_ring_condition.pow_le_pow_of_exponent_bound)
  have coordinate_row_pairing : ad L ℚ_[l] x - 1 ∈ trace_span_of_paired_scalars V := sub_mem (h.2.2.2.2 x homogeneous_relation_matrix) (one_mem _)
  obtain ⟨z, hz⟩ : ∃ z, z = y - ((ad L ℚ_[l] x - 1) * Q) *ᵥ y := ⟨_, rfl⟩
  have z0 : z ≠ 0 := fun e => by
    rw [hz, sub_eq_zero, differential_coefficient_eval, ← mulVec_mulVec] at e
    exact (n1.symm.trans_le ((congrArg norm e).trans_le (norm_mul_vec_le_of_norm_le_one h_loc_20795 _))).not_gt d
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero := (cl z).1 (by rw [hz, mulVec_sub, mulVec_mulVec, id, sub_self])
  rw [map_sub, toLin'_one, ← End.one_eq_id, ← one_smul ℚ_[l] (1 : End _ _)] at prime_dvd_of_deriv_eq_zero_of_residue_eq_zero
  exact ⟨x, homogeneous_relation_matrix, z, hz ▸ sub_mem m (mul_mem coordinate_row_pairing (mQ (trace_span_of_paired_scalars V).toSubmodule fun k => (trace_span_of_paired_scalars V).pow_mem coordinate_row_pairing k) y m), fun e => (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.isolate_weight_component (c := -1) (by simp [e]) z0).ne
    (by simp), n, ad_pow_eq_zero_of_weight_one ln mem_succ_of_bounded_iteration (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.map ((Commute.refl _).sub_left ((Commute.one_left _).smul_left _)) (orthogonal_parity_ad_of_norm_le_one mem_succ_of_bounded_iteration))⟩

theorem bounded_weighted_family_estimate {d m : ℕ} {F : MvPolynomial (Fin d) ℤ_[l]} (hom : F.IsHomogeneous m) (m0 : m ≠ 0) (h : m < d) :
    ∃ c : Fin d → ℤ_[l], (fun i => PadicInt.toZMod (c i)) ≠ 0 ∧ PadicInt.toZMod (MvPolynomial.eval c F) = 0 := by
  classical
  replace hom := hom.map (PadicInt.toZMod (p := l))
  have z0 : MvPolynomial.eval (0 : Fin d → ZMod l) (MvPolynomial.map (PadicInt.toZMod (p := l)) F) = 0 := by
    rw [MvPolynomial.eval_zero]; exact hom.coeff_eq_zero (d := 0) (by simpa using m0.symm)
  have exists_monic_division_degree_bound := char_dvd_card_solutions l (hom.totalDegree_le.trans_lt (h.trans_eq (Fintype.card_fin d).symm))
  obtain ⟨⟨c, hc⟩, c0⟩ := Fintype.exists_ne_of_one_lt_card ((Fact.out : l.Prime).one_lt.trans_le (Nat.le_of_dvd
    (Fintype.card_pos_iff.2 ⟨⟨0, z0⟩⟩) exists_monic_division_degree_bound)) ⟨0, z0⟩
  choose c' hc' using fun i => ZMod.ringHom_surjective (PadicInt.toZMod (p := l)) (c i)
  obtain rfl : (fun i => PadicInt.toZMod (c' i)) = c := funext hc'
  refine ⟨c', fun e => c0 (Subtype.ext e), Eq.trans ?_ hc⟩
  rw [MvPolynomial.eval_map]
  exact MvPolynomial.eval₂_comp _ _ _
theorem subspace_closed_under_bracket {h x y : complex_coordinate_condition n ℚ_[l]} (n1 : ‖h‖ ≤ 1) (a : SubspaceDivisorData (toLin' (ad L ℚ_[l] h)) x) (b : SubspaceDivisorData (toLin' (ad L ℚ_[l] h)) y) :
    SubspaceDivisorData (toLin' (ad L ℚ_[l] h)) (ad L ℚ_[l] x *ᵥ y) := by simpa using ad_preserves_generalized_eigenspace n1 (c := 0) (by simp) a (by simpa using b)

set_option maxHeartbeats 1000000 in
theorem number_field_valuation_condition_holds_15 : exists_nonzero_bracket_with_nilpotent_ad := by
  rintro n L l _ ⟨J, blo_104⟩ ln u1 π V h
  induction hd : finrank ℚ_[l] V using Nat.strong_induction_on generalizing π V with
  | _ d ih =>
  intro nonarchimedean_sum_le_one_mul
  by_contra no
  have u := killing_det_ne_zero (R := ℚ_[l]) blo_104
  obtain ⟨V', hV'⟩ : ∃ V', V' = Submodule.span ℚ_[l] {w | ∃ a ∈ V, ∃ b ∈ V, w = ad L ℚ_[l] a *ᵥ b} := ⟨_, rfl⟩
  have le : V' ≤ V := hV' ▸ Submodule.span_le.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact h.2.2.2.2 a p b q)
  have exists_integral_commutator_expansion : ∀ a ∈ V, ∀ b ∈ V, ad L ℚ_[l] a *ᵥ b ∈ V' := fun a p b q => hV' ▸ Submodule.subset_span ⟨a, p, b, q, rfl⟩
  obtain ⟨P, rfl⟩ := exists_polynomial_exponential_preimage ((recursive_bound_iff_norm_le zero_le_one).1 h.1)
  obtain ⟨j, hj⟩ : ∃ j : complex_coordinate_condition n ℤ_[l] →ₗ[ℤ_[l]] complex_coordinate_condition n ℚ_[l], ∀ x, j x = fun i => algebraMap ℤ_[l] ℚ_[l] (x i) :=
    ⟨(Algebra.linearMap ℤ_[l] ℚ_[l]).compLeft _, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℤ_[l] (complex_coordinate_condition n ℤ_[l]), ∀ x, x ∈ N ↔ j x ∈ V' := ⟨(V'.restrictScalars _).comap j, fun _ => Iff.rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : N →ₗ[ℤ_[l]] End ℤ_[l] (complex_coordinate_condition n ℤ_[l]), ∀ x, φ x = toLin' (ad L ℤ_[l] x.1 * P) :=
    ⟨(toLin' (R := ℤ_[l]) (m := Fin n) (n := Fin n)).toLinearMap ∘ₗ LinearMap.mulRight _ P ∘ₗ matrix_to_derivation_polynomial L ℤ_[l] ∘ₗ N.subtype, fun _ => rfl⟩
  let b := finBasis ℤ_[l] N
  have ev : ∀ c i, MvPolynomial.eval c ((φ.polyCharpoly b).coeff i) = (ad L ℤ_[l] (b.equivFun.symm c).1 * P).charpoly.coeff i :=
    fun c i => by
    have := φ.polyCharpoly_coeff_eval b (b.equivFun.symm c) i
    rwa [hφ, charpoly_toLin', ← b.equivFun_apply, LinearEquiv.apply_symm_apply] at this
  have gen : ∀ c₀, ∃ c, finrank ℚ_[l] (LinearMap.ker (toLin' (ad L ℚ_[l] (j (b.equivFun.symm (c₀ + (l : ℤ_[l]) ^ 3 • c)).1) * up P))) ≤
      φ.nilRank := fun c₀ => by
    by_contra! z
    refine φ.polyCharpoly_coeff_nilRank_ne_zero b (MvPolynomial.funext_set (fun i => Set.range fun t => c₀ i + (l : ℤ_[l]) ^ 3 * t)
      (fun i => Set.infinite_range_of_injective fun s t e => mul_left_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.2
        (Fact.out : l.Prime).ne_zero)) (add_left_cancel e)) fun x m => ?_)
    choose c hc using fun i => m i trivial
    obtain rfl : c₀ + (l : ℤ_[l]) ^ 3 • c = x := funext hc
    rw [map_zero, ev]
    refine by_contra fun k => (z c).not_ge (map_eq_zero_of_kernel ?_)
    rw [hj, ← map_matrix_ad, ← map_mul, RingHom.mapMatrix_apply, charpoly_map, Polynomial.coeff_map]
    exact fun e => k (Subtype.val_injective e)
  have rk : finrank ℚ_[l] V' ≤ finrank ℤ_[l] N := (Submodule.finrank_mono (t := Submodule.span ℚ_[l] (Set.range fun i => j (b i).1))
    fun x m => by
      obtain ⟨k, hk⟩ := (aeval_map_subring (l := l) ‖x‖ one_pos).exists
      obtain ⟨y, hy⟩ := exists_padic_integer_lift (x := (l : ℚ_[l]) ^ k • x) (by rw [norm_smul, norm_pow]; exact hk.le)
      rw [← hj] at hy
      have := congrArg (j ∘ₗ N.subtype) (b.sum_repr ⟨y, (hN y).2 (hy ▸ V'.smul_mem _ m)⟩)
      rw [map_sum] at this
      refine (Submodule.smul_mem_iff _ (pow_ne_zero k (analytic_at_of_local_condition (l := l)))).1 ((this.trans hy) ▸ sum_mem fun i _ => ?_)
      rw [map_smul]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
  have dg : n - φ.nilRank < finrank ℤ_[l] N := by
    obtain ⟨c, hc⟩ := gen 0
    have homogeneous_relation_matrix := (hN _).1 (b.equivFun.symm (0 + (l : ℤ_[l]) ^ 3 • c)).2
    generalize j _ = x at hc homogeneous_relation_matrix
    have e := (toLin' (ad L ℚ_[l] x * up P)).finrank_range_add_finrank_ker
    have lt := Submodule.finrank_lt_finrank_of_lt (s := LinearMap.range (toLin' (ad L ℚ_[l] x * up P))) (t := V') (lt_of_le_not_ge
      (by rintro _ ⟨w, rfl⟩; rw [toLin'_apply, ← mulVec_mulVec]; exact exists_integral_commutator_expansion x (le homogeneous_relation_matrix) _ (spectral_projection_mem_eigenspace h w)) fun ge => by
        obtain ⟨w, hw⟩ := ge homogeneous_relation_matrix
        rw [toLin'_apply, ← mulVec_mulVec] at hw
        refine no ⟨x, le homogeneous_relation_matrix, _, spectral_projection_mem_eigenspace h w, fun z => ?_, hw.symm ▸ is_nilpotent_of_commutator_eq_self ((ad_mul_vec_eq_commutator x _).symm.trans (congrArg _ hw))⟩
        obtain ⟨a, p, q⟩ := nonarchimedean_sum_le_one_mul
        refine q fun b' r => ?_
        obtain ⟨w', hw'⟩ := ge (exists_integral_commutator_expansion a p b' r)
        rw [← hw, z, ad_zero_2, zero_mul, map_zero] at hw'
        exact hw'.symm)
    rw [finrank_fin_fun] at e
    have d0 : 0 < finrank ℤ_[l] N := (Nat.zero_le _).trans_lt (lt.trans_le rk)
    exact (Nat.sub_lt_iff_lt_add' (φ.nilRank_le_finrank.trans_eq (finrank_fin_fun _))).2
      (e.symm.trans_lt ((Nat.add_lt_add_of_lt_of_le (lt.trans_le rk) hc).trans_eq (add_comm _ _)))
  have hom := (φ.polyCharpoly_coeff_isHomogeneous b φ.nilRank (n - φ.nilRank) (by
    rw [finrank_fin_fun]; exact Nat.add_sub_cancel' (φ.nilRank_le_finrank.trans_eq (finrank_fin_fun _))))
  obtain ⟨c, c0, hc⟩ : ∃ c : _ → ℤ_[l], (fun i => PadicInt.toZMod (c i)) ≠ 0 ∧ (φ.nilRank = n ∨
      PadicInt.toZMod (MvPolynomial.eval c ((φ.polyCharpoly b).coeff φ.nilRank)) = 0) := by
    by_cases z : n - φ.nilRank = 0
    · exact ⟨1, fun e => one_ne_zero ((map_one _).symm.trans (congrFun e ⟨0, z ▸ dg⟩)), .inl (le_antisymm
        (φ.nilRank_le_finrank.trans_eq (finrank_fin_fun _)) (Nat.sub_eq_zero_iff_le.1 z))⟩
    exact (bounded_weighted_family_estimate hom z dg).imp fun _ k => ⟨k.1, .inr k.2⟩
  obtain ⟨c', hc'⟩ := gen c
  rw [ev] at hc
  rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul] at hc'
  have lo := φ.nilRank_le_natTrailingDegree_charpoly (b.equivFun.symm c)
  rw [hφ, charpoly_toLin'] at lo
  obtain ⟨⟨w, monodromy_sup⟩, hw⟩ : ∃ w, w = b.equivFun.symm c' := ⟨_, rfl⟩
  obtain ⟨⟨Y, measure_normalization_constant⟩, hY⟩ : ∃ w, w = b.equivFun.symm c := ⟨_, rfl⟩
  rw [← hY] at hc hc' lo
  rw [← hw] at hc'
  have my := (hN Y).1 measure_normalization_constant
  have n1 : ‖j Y‖ = 1 := le_antisymm (hj Y ▸ norm_padic_integer_vector_le_one Y) (not_lt.1 fun lt => c0 (by
    rw [hj] at lt
    have h_le_6101 := (pi_norm_lt_iff one_pos).1 lt
    choose t ht using fun i => (PadicInt.norm_lt_one_iff_dvd (Y i)).1 (h_le_6101 i)
    obtain rfl : Y = (l : ℤ_[l]) • t := funext ht
    rw [map_smul, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], V'.smul_mem_iff analytic_at_of_local_condition] at my
    have := congrArg b.equivFun (show (l : ℤ_[l]) • (⟨t, (hN t).2 my⟩ : N) = _ from hY)
    rw [LinearEquiv.apply_symm_apply, map_smul] at this
    exact funext fun i => by simp [← this]))
  have split_variable_equiv : up (ad L ℤ_[l] Y) = ad L ℚ_[l] (j Y) := hj Y ▸ map_matrix_ad _ Y
  generalize j Y = y at *
  have ny := (prime_linear_presentation_add (L := L) y).trans n1.le
  have exists_residue_unit_generator := ad_commutes_with_projection u h (h.2.2.2.2 y (le my))
  obtain ⟨Q, h_loc_20795, mQ, differential_coefficient_eval, id, ⟨k, hk⟩, cl⟩ := lie_representation_subquotient ((padic_value_prime_zpow ny _).trans ny)
  have c2 : Commute (ad L ℚ_[l] y * ad L ℚ_[l] y) (up P) := Commute.mul_left exists_residue_unit_generator exists_residue_unit_generator
  have coordinate_field_const : Commute Q (up P) := (mQ (coordinate_linear_map_2 (up P) 0).toSubmodule fun k => ⟨c2.pow_left k, mul_zero _⟩).1
  have auxiliary_polynomial_substitution_1 : (ad L ℚ_[l] y * ad L ℚ_[l] y)ᵀ * scaled_mul_mem_filtration L ℚ_[l] = scaled_mul_mem_filtration L ℚ_[l] * (ad L ℚ_[l] y * ad L ℚ_[l] y) := by
    rw [transpose_mul, mul_assoc, transpose_ad_mul_eq_neg_mul_ad, mul_neg, ← mul_assoc, transpose_ad_mul_eq_neg_mul_ad, neg_mul, neg_neg, mul_assoc]
  have sQ : Qᵀ * scaled_mul_mem_filtration L ℚ_[l] = scaled_mul_mem_filtration L ℚ_[l] * Q := mQ (LinearMap.eqLocus (LinearMap.mulRight _ (scaled_mul_mem_filtration L ℚ_[l]) ∘ₗ
    (transposeLinearEquiv _ _ _ _).toLinearMap) (LinearMap.mulLeft _ (scaled_mul_mem_filtration L ℚ_[l]))) fun k =>
      show ((ad L ℚ_[l] y * ad L ℚ_[l] y) ^ k)ᵀ * scaled_mul_mem_filtration L ℚ_[l] = scaled_mul_mem_filtration L ℚ_[l] * (ad L ℚ_[l] y * ad L ℚ_[l] y) ^ k by
        rw [transpose_pow]
        exact (SemiconjBy.pow_right (a := scaled_mul_mem_filtration L ℚ_[l]) (x := ad L ℚ_[l] y * ad L ℚ_[l] y) auxiliary_polynomial_substitution_1.symm k).eq.symm
  have h_loc_25144 : ∀ x, (ad L ℚ_[l] y * ad L ℚ_[l] y * Q) *ᵥ x = 0 ↔ SubspaceDivisorData (toLin' (ad L ℚ_[l] y)) x := fun x => (cl x).trans (by
    rw [toLin'_mul]
    exact ⟨fun a => closure_inverse_power_eq (m := 2) (orthogonal_parity_ad_of_norm_le_one n1.le) (by rw [pow_two]; exact a), fun a => a.mul (Commute.refl _) (orthogonal_parity_ad_of_norm_le_one n1.le)⟩)
  have sU : (ad L ℚ_[l] y * ad L ℚ_[l] y * Q)ᵀ * scaled_mul_mem_filtration L ℚ_[l] = scaled_mul_mem_filtration L ℚ_[l] * (ad L ℚ_[l] y * ad L ℚ_[l] y * Q) := by
    rw [transpose_mul, mul_assoc, auxiliary_polynomial_substitution_1, ← mul_assoc, sQ, mul_assoc, ← differential_coefficient_eval]
  have h_loc_11205 := c2.mul_left coordinate_field_const
  obtain ⟨U, hU⟩ := exists_polynomial_exponential_preimage ((padic_value_prime_zpow ((padic_value_prime_zpow ny _).trans ny) Q).trans h_loc_20795)
  have shifted_commutator_sandwich_eq_zero : ∀ x, ad L ℚ_[l] y *ᵥ x = 0 → up U *ᵥ x = 0 := fun x e => by
    rw [hU, differential_coefficient_eval, ← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_zero, mulVec_zero]
  have mul_106 : ∀ x, ad L ℚ_[l] y *ᵥ (ad L ℚ_[l] y * Q) *ᵥ x = up U *ᵥ x := fun x => by rw [hU, mulVec_mulVec, mul_assoc]
  have sz : ∀ x ∈ V, (ad L ℚ_[l] y * Q) *ᵥ x ∈ V := fun x m => by
    rw [← projection_fixes_subspace_1 h m, mulVec_mulVec, (Commute.mul_left exists_residue_unit_generator coordinate_field_const).eq, ← mulVec_mulVec]; exact spectral_projection_mem_eigenspace h _
  rw [← hU] at id hk h_loc_25144 sU h_loc_11205
  obtain ⟨E, hE⟩ : ∃ E : polynomial_base n ℚ_[l], ∀ x, x ∈ E ↔ x ∈ V ∧ up U *ᵥ x = 0 := ⟨V ⊓ LinearMap.ker (up U).mulVecLin, fun _ => Iff.rfl⟩
  have analytic_condition_on_extension : ∀ x ∈ V, x - up U *ᵥ x ∈ E := fun x m => (hE _).2 ⟨sub_mem m (mul_106 x ▸ h.2.2.2.2 y (le my) _ (sz x m)), by
    rw [mulVec_sub, mulVec_mulVec, id, sub_self]⟩
  by_cases all : V ≤ E
  · obtain ⟨k, hk⟩ := exists_small_ad_power ln n1.le (hV' ▸ my) fun x m => (h_loc_25144 x).1 ((hE x).1 (all m)).2
    exact no (exists_nonzero_nilpotent_bracket ln u1 h (le my) n1 hk)
  have restricted_exponent_type : E ≤ V := fun x m => ((hE x).1 m).1
  by_cases norm_bound_operator_action : ∃ x ∈ E, ¬ E ≤ exists_bounded_integer_kernel_generators L x
  · have c1 : Commute (1 - up U) (up P) := (Commute.one_left _).sub_left h_loc_11205
    obtain ⟨x, p, z, q, r⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge restricted_exponent_type all)) ((1 - up U) * up P) E
      ⟨(recursive_bound_iff_norm_le zero_le_one).2 ((padic_value_prime_zpow (norm_sub_le_of_ultrametric finite_scale_index.E.comm_ring_condition.pow_le_pow_of_exponent_bound (norm_le_one_iff_integral.2 fun i j => (U i j).2)) _).trans ((recursive_bound_iff_norm_le zero_le_one).1 h.1)),
        IsIdempotentElem.mul_of_commute c1 (IsIdempotentElem.one_sub id) h.2.1,
        by rw [transpose_mul, mul_assoc, transpose_sub, transpose_one, sub_mul, one_mul, sU, ← mul_one_sub, ← mul_assoc, h.2.2.1,
          mul_assoc, c1.eq], le_antisymm (by
          rintro _ ⟨x, rfl⟩
          rw [mulVecLin_apply, ← mulVec_mulVec, sub_mulVec, one_mulVec]; exact analytic_condition_on_extension _ (spectral_projection_mem_eigenspace h x)) fun x m => ⟨x, by
          rw [mulVecLin_apply, ← mulVec_mulVec, projection_fixes_subspace_1 h (restricted_exponent_type m), sub_mulVec, one_mulVec, ((hE x).1 m).2, sub_zero]⟩,
        fun a p a' q => (hE _).2 ⟨h.2.2.2.2 a (restricted_exponent_type p) a' (restricted_exponent_type q), (h_loc_25144 _).2
          (subspace_closed_under_bracket n1.le ((h_loc_25144 a).1 ((hE a).1 p).2) ((h_loc_25144 a').1 ((hE a').1 q).2))⟩⟩ rfl norm_bound_operator_action
    exact no ⟨x, restricted_exponent_type p, z, restricted_exponent_type q, r⟩
  push Not at norm_bound_operator_action
  have odd_box_size_mul_square : V ⊓ exists_bounded_integer_kernel_generators L y = E := le_antisymm (fun x m => (hE x).2 ⟨m.1, shifted_commutator_sandwich_eq_zero x m.2⟩) (le_inf restricted_exponent_type (norm_bound_operator_action y ((hE y).2 ⟨le my, shifted_commutator_sandwich_eq_zero y (ad_mul_vec_self_1 y)⟩)))
  obtain ⟨v, ⟨wed_100, ev⟩, -⟩ := bounded_decomposition_estimate (b := 1) (le my) (add_mem (le my) (V.smul_of_tower_mem ((l : ℤ_[l]) ^ 3) (le ((hN w).1 monodromy_sup)))) h.2.2.2.2
    le_rfl n1.le (odd_box_size_mul_square.symm ▸ norm_bound_operator_action) (fun x m => ⟨_, sz x m, (norm_mul_vec_le_of_norm_le_one ((padic_value_prime_zpow ny Q).trans h_loc_20795) x).trans_eq (one_mul _).symm,
      mul_106 x ▸ (odd_box_size_mul_square.ge (analytic_condition_on_extension x m)).2⟩) (by
      rw [one_pow, one_mul, add_sub_cancel_left, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
        Nat.cast_pow, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (hj w ▸ norm_padic_integer_vector_le_one w))
  have commuting_span_involution_bound := (admissible_matrix_of_ad_mem (π' := 0) wed_100 fun x m => ⟨ad_commutes_with_projection u h (h.2.2.2.2 x m), mul_zero _⟩).2.1
  have term_le_of_neg_translate : finrank ℚ_[l] (LinearMap.ker (toLin' (up (U * P)))) ≤ φ.nilRank := ((finrank_map_mul_vec_of_injective_on (f := v) fun x _ e =>
    norm_le_zero_iff.1 ((norm_le_norm_mul_vec wed_100 x).trans_eq (by rw [e, norm_zero]))).symm.trans_le (Submodule.finrank_mono (by
      rintro _ ⟨x, m, rfl⟩
      have := (ev.le ⟨_, odd_box_size_mul_square.ge ((hE _).2 ⟨spectral_projection_mem_eigenspace h x, (mulVec_mulVec _ _ _).trans (map_mul up U P ▸ m)⟩), rfl⟩).2
      rw [mulVecLin_apply, mulVec_mulVec, commuting_span_involution_bound, ← mulVec_mulVec] at this
      rw [LinearMap.mem_ker, toLin'_apply, ← mulVec_mulVec]
      exact mem_fixed_kernel_iff.1 this))).trans hc'
  have eighth_power_derivation_identity : U * P * (U * P) = U * P := eq_of_lift_congruent (by
    simp only [map_mul]; exact IsIdempotentElem.mul_of_commute h_loc_11205 id h.2.1)
  have a2 : exi_145 (ad L ℤ_[l] Y * P) ^ (2 * k + 1 + 1) = exi_145 (U * P) := by
    rw [← map_pow]
    refine affine_subgroup_product_formula ?_
    rw [map_pow, map_mul, map_mul, split_variable_equiv, Commute.mul_pow exists_residue_unit_generator, IsIdempotentElem.pow_succ_eq _ h.2.1, ← sub_mul,
      show 2 * k + 1 + 1 = 2 * (k + 1) from rfl, pow_mul, pow_two]
    exact (galois_valuation_estimate ((recursive_bound_iff_norm_le zero_le_one).1 h.1) _).trans_lt hk
  have co : ∀ i < φ.nilRank, (exi_145 (ad L ℤ_[l] Y * P)).charpoly.coeff i = 0 := fun i m => by
    rw [RingHom.mapMatrix_apply, charpoly_map, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (m.trans_le lo),
      map_zero]
  rcases hc with hc | hc
  · obtain ⟨x, p, q⟩ := SetLike.not_le_iff_exists.1 all
    have n0 : n ≠ 0 := by rintro rfl; exact q (Subsingleton.elim 0 x ▸ zero_mem E)
    have lt := lt_finrank_ker_of_coeff_zero ln eighth_power_derivation_identity a2 (ρ := n - 1) fun i m => co i (by omega)
    have := Submodule.eq_top_of_finrank_eq (S := LinearMap.ker (toLin' (up (U * P)))) (le_antisymm (Submodule.finrank_le _)
      (by rw [finrank_fin_fun]; exact (by omega : n ≤ n - 1 + 1).trans lt))
    exact q ((hE x).2 ⟨p, by rw [← projection_fixes_subspace_1 h p, mulVec_mulVec, ← map_mul]; exact this.ge (x := x) trivial⟩)
  · exact (lt_finrank_ker_of_coeff_zero ln eighth_power_derivation_identity a2 fun i m => m.eq_or_lt.elim (fun e => by
      rw [e, RingHom.mapMatrix_apply, charpoly_map, Polynomial.coeff_map, hc]) (co i)).not_ge term_le_of_neg_translate

end finite_scale_index.integral_polynomial_hypothesis.A
