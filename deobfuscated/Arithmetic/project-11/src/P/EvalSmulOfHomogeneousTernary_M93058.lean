import P.Value_M61093
import P.HeightZero_M20233

noncomputable section
namespace ExplicitBounds_1.ArithmeticCoordinates.absolute_value_condition_12
open w_arith
open D Polynomial

variable {F : Type} [Field F]

private theorem eval_smul_of_homogeneous_ternary {K : Type} [Field K] {n : ℕ} {P : OrthogonalTripotentDecomposition K}
    (hP : P.IsHomogeneous n)
    (c x z : K) : MvPolynomial.eval ![c * x, c * z] P = c ^ n * MvPolynomial.eval ![x, z] P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := support_exponents_add_eq_degree hP hm
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  rw [← h, pow_add]
  ring

private theorem value_smul_of_weighted_homogeneous {K : Type} [Field K] {n : ℕ} {H : (OrthogonalTripotentDecomposition K)[X]}
    (hH : ∀ i, (H.coeff i).IsHomogeneous (n - i)) (hz : ∀ i, n < i → H.coeff i = 0) (c x y z : K) :
    value_1 H (c * x) (c * y) (c * z) = c ^ n * value_1 H x y z := by
  have hd : H.natDegree < n + 1 := Nat.lt_succ_of_le
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 hz)
  unfold value_1
  rw [Polynomial.eval₂_eq_sum_range' _ hd, Polynomial.eval₂_eq_sum_range' _ hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [eval_smul_of_homogeneous_ternary (hH i), mul_pow,
    show c ^ n = c ^ (n - i) * c ^ i by rw [← pow_add, Nat.sub_add_cancel hi]]
  ring

private theorem value_lift_smul {K : Type} [Field K] [Algebra F K] {n : ℕ} {H : (OrthogonalTripotentDecomposition F)[X]}
    (hH : ∀ i, (H.coeff i).IsHomogeneous (n - i)) (hz : ∀ i, n < i → H.coeff i = 0) (c x y z : K) :
    value_1 (lift K H) (c * x) (c * y) (c * z) = c ^ n * value_1 (lift K H) x y z :=
  value_smul_of_weighted_homogeneous (fun i => by rw [lift, Polynomial.coeff_map]; exact (hH i).map _)
    (fun i hi => by rw [lift, Polynomial.coeff_map, hz i hi, map_zero]) c x y z

private theorem monic_division_eval (K : Type) [Field K] [Algebra F K] (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F)
    (lam : OrthogonalTripotentDecomposition F)
    (x y z : K) :
    value_1 (lift K (specialize_bivariate_coeffs_2 G α β lam)) x y z = algebraMap F K α * value_1 (lift K (exists_monic_division_degree_bound 0 G)) x y z +
      algebraMap F K β * value_1 (lift K (exists_monic_division_degree_bound 1 G)) x y z +
      MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F K) lam) * value_1
          (lift K (derivative G)) x y z := by
  simp only [value_1, lift, specialize_bivariate_coeffs_2, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval₂_add,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.map_C, MvPolynomial.eval_C]

private theorem atlas_endomorphism_evaluation {K : Type} [Field K] (P : OrthogonalTripotentDecomposition K) (t : K) :
    (atlas_endomorphism P).eval t = MvPolynomial.eval ![1, t] P := by
  have h : (Polynomial.evalRingHom t).comp atlas_endomorphism = MvPolynomial.eval ![1, t] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [atlas_endomorphism]
    · intro i
      fin_cases i <;> simp [atlas_endomorphism]
  exact RingHom.congr_fun h P

private theorem period_series_relation (N : ℕ) : (N * (1 * (N - 1)) + 1) * (N * 2) ≤ 2 * N ^ 3 := by
  rcases N with _ | M
  · simp
  · simp only [one_mul, Nat.add_sub_cancel]
    nlinarith [Nat.zero_le (M * M), Nat.zero_le M]

theorem singular_chart_discriminant_criterion [CharZero F] {N : ℕ} {G : (OrthogonalTripotentDecomposition F)[X]} (hF : CommonFormallyEtaleHypersurfaceChart 1 N G)
    (hΔ : exists_residue_specialization G (derivative G) ≠ 0)
    (eval2_smul_of_is_homogeneous : ∀ x y z : AlgebraicClosure F, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 →
      value_1 (lift _ (exists_monic_division_degree_bound 0 G)) x y z ≠ 0 ∨ value_1 (lift _ (exists_monic_division_degree_bound 1 G)) x y z ≠ 0 ∨
        value_1 (lift _ (derivative G)) x y z ≠ 0) :
    ∃ j : ℕ, j ≤ 2 * N ^ 3 ∧ ∀ x y z : AlgebraicClosure F, x ≠ 0 ∨ z ≠ 0 →
      MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) (exists_residue_specialization G (derivative G))) = 0 →
      value_1 (lift _ G) x y z = 0 → value_1 (lift _ (specialize_bivariate_coeffs_2 G 1 j (MvPolynomial.C ((j : F) ^ 2)))) x y z
          ≠ 0 := by
  classical
  have : CharZero (AlgebraicClosure F) := charZero_of_injective_algebraMap
      (algebraMap F _).injective
  have h_loc_15054 : (MvPolynomial.map (algebraMap F (AlgebraicClosure F))
      (exists_residue_specialization G (derivative G))).IsHomogeneous
      (N * (1 * (N - 1))) := (Curves_1.resultant_derivative_homogeneous hF).map _
  have h_ne_zero_829 : MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (exists_residue_specialization G (derivative G)) ≠ 0 := by
    intro h
    apply hΔ
    apply MvPolynomial.map_injective _ (algebraMap F (AlgebraicClosure F)).injective
    rw [map_zero]
    exact h
  obtain ⟨p, hp⟩ : ∃ p : (AlgebraicClosure F)[X],
      p = atlas_endomorphism (MvPolynomial.map (algebraMap F (AlgebraicClosure F))
          (exists_residue_specialization G (derivative G))) :=
    ⟨_, rfl⟩
  have hp0 : p ≠ 0 := by
    intro h
    refine h_ne_zero_829 (homogeneous_ext_of_atlas_eq h_loc_15054 (MvPolynomial.isHomogeneous_zero _ _ _) ?_)
    rw [← hp, h, map_zero]
  have hT : p.roots.toFinset.card ≤ N * (1 * (N - 1)) :=
    (Multiset.toFinset_card_le _).trans ((card_roots' p).trans
      (hp ▸ (nat_degree_atlas_endomorphism_le _).trans (h_loc_15054.totalDegree h_ne_zero_829).le))
  obtain ⟨B, hB⟩ : ∃ B : Finset (AlgebraicClosure F × AlgebraicClosure F),
      B = insert (0, 1) (p.roots.toFinset.image fun t => (1, t)) := ⟨_, rfl⟩
  have hBc : B.card ≤ N * (1 * (N - 1)) + 1 := by
    rw [hB]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans hT) 1)
  have h_measurable_43 : (lift (AlgebraicClosure F) G).Monic := hF.monic.map _
  obtain ⟨distinguished_filtration, uniform_points_of_torsion_orbit_sum⟩ : ∃ distinguished_filtration : AlgebraicClosure F × AlgebraicClosure F → Finset (AlgebraicClosure F),
      ∀ b, distinguished_filtration b = ((lift (AlgebraicClosure F) G).map
          (MvPolynomial.eval ![b.1, b.2])).roots.toFinset :=
    ⟨_, fun _ => rfl⟩
  have h_le_838 : ∀ b, (distinguished_filtration b).card ≤ N := fun b => by
    rw [uniform_points_of_torsion_orbit_sum]
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (le_of_eq ?_))
    rw [h_measurable_43.natDegree_map, lift, hF.monic.natDegree_map, hF.deg]
  obtain ⟨Q, hQ⟩ : ∃ Q : AlgebraicClosure F × AlgebraicClosure F → AlgebraicClosure F →
      (AlgebraicClosure F)[X],
      ∀ b y, Q b y = C (value_1 (lift _ (derivative G)) b.1 y b.2) * X ^ 2 +
        C (value_1 (lift _ (exists_monic_division_degree_bound 1 G)) b.1 y b.2) * X + C (value_1 (lift _ (exists_monic_division_degree_bound 0 G)) b.1 y b.2) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨J, blo_104⟩ : ∃ J : Finset (AlgebraicClosure F),
      J = B.biUnion fun b => (distinguished_filtration b).biUnion fun y => (Q b y).roots.toFinset := ⟨_, rfl⟩
  have h_mem_999 : J.card ≤ B.card * (N * 2) := by
    rw [blo_104]
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (N * 2) fun b _ => ?_).trans (le_of_eq (smul_eq_mul _ _))
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 2 fun y _ => ?_).trans ?_
    · rw [hQ]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_quadratic_le)
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right 2 (h_le_838 b)
  have hlt : J.card < ((Finset.range (2 * N ^ 3 + 1)).image fun j : ℕ =>
      (j : AlgebraicClosure F)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (h_mem_999.trans ((Nat.mul_le_mul_right _ hBc).trans (period_series_relation N)))
  obtain ⟨e, he, h_loc_991⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
  refine ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), fun x y z hxz h_arg_4580 hG hf => h_loc_991 ?_⟩
  obtain ⟨c, hc, hb⟩ : ∃ c : AlgebraicClosure F, c ≠ 0 ∧ (c * x, c * z) ∈ B := by
    rw [hB]
    by_cases hx : x = 0
    · have hz : z ≠ 0 := hxz.resolve_left (not_not.2 hx)
      refine ⟨z⁻¹, inv_ne_zero hz, ?_⟩
      rw [hx, mul_zero, inv_mul_cancel₀ hz]
      exact Finset.mem_insert_self _ _
    · refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
      rw [inv_mul_cancel₀ hx]
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x⁻¹ * z, ?_, rfl⟩)
      rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def, hp, atlas_endomorphism_evaluation]
      have h := eval_smul_of_homogeneous_ternary h_loc_15054 x⁻¹ x z
      rw [inv_mul_cancel₀ hx, h_arg_4580, mul_zero] at h
      exact h
  have h_loc_6693 : ∀ i, (G.coeff i).IsHomogeneous (N - i) := fun i => by
    by_cases hi : i ≤ N
    · have h := hF.hom i hi
      rwa [one_mul] at h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hF.deg]; omega)]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  have h_loc_3456 : ∀ i, N < i → G.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hF.deg]; exact hi)
  have h_loc_6098 : ∀ i, ((specialize_bivariate_coeffs_2 G 1 (j : F) (MvPolynomial.C ((j : F) ^ 2))).coeff i).IsHomogeneous
      (N - 1 - i) :=
    fun i => by
      have h := Curves_1.coeff_is_homogeneous_1 ⟨hF.monic, hF.deg, hF.hom⟩ le_rfl
        (MvPolynomial.isHomogeneous_C (Fin 2) ((j : F) ^ 2)) 1 (j : F) i
      rwa [show N - 1 - i = 1 * N - 1 - 1 * i by omega]
  have hfz : ∀ i, N - 1 < i → (specialize_bivariate_coeffs_2 G 1 (j : F) (MvPolynomial.C ((j : F) ^ 2))).coeff i = 0 :=
      fun i hi => by
    exact Curves_1.coeff_transform_eq_zero_of_le ⟨hF.monic, hF.deg, hF.hom⟩ (by omega)
  have h_loc_1919 : value_1 (lift _ G) (c * x) (c * y) (c * z) = 0 := by
    rw [value_lift_smul h_loc_6693 h_loc_3456, hG, mul_zero]
  have hfb := value_lift_smul (K := AlgebraicClosure F) h_loc_6098 hfz c x y z
  rw [hf, mul_zero, monic_division_eval] at hfb
  simp only [map_one, map_natCast, map_pow, one_mul] at hfb
  have eva_108 : c * x ≠ 0 ∨ c * y ≠ 0 ∨ c * z ≠ 0 := by
    rcases hxz with h | h
    · exact Or.inl (mul_ne_zero hc h)
    · exact Or.inr (Or.inr (mul_ne_zero hc h))
  have h_ne_zero_368 : Q (c * x, c * z) (c * y) ≠ 0 := by
    intro h0
    rw [hQ] at h0
    rcases eval2_smul_of_is_homogeneous _ _ _ eva_108 with h | h | h
    · apply h
      simpa using congrArg (fun q => Polynomial.coeff q 0) h0
    · apply h
      simpa using congrArg (fun q => Polynomial.coeff q 1) h0
    · apply h
      simpa using congrArg (fun q => Polynomial.coeff q 2) h0
  have hy : c * y ∈ distinguished_filtration (c * x, c * z) := by
    rw [uniform_points_of_torsion_orbit_sum, Multiset.mem_toFinset, mem_roots ((h_measurable_43.map _).ne_zero), IsRoot.def,
        Polynomial.eval_map]
    exact h_loc_1919
  have scaled_root_bound : (Q (c * x, c * z) (c * y)).IsRoot (j : AlgebraicClosure F) := by
    rw [hQ, IsRoot.def]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination hfb
  rw [blo_104]
  exact Finset.mem_biUnion.2 ⟨_, hb, Finset.mem_biUnion.2
      ⟨_, hy, Multiset.mem_toFinset.2 ((mem_roots h_ne_zero_368).2 scaled_root_bound)⟩⟩

end ExplicitBounds_1.ArithmeticCoordinates.absolute_value_condition_12
