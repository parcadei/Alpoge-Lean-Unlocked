import Mathlib
import P.ExistsBoundedIntegerKernelGenerators_M39599
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis
open Matrix
open indexed_polynomial_row (local_bracket_compatibility recursive_degree_bound_1)

theorem matrix_congruent_iff_map_zmod_eq {n : ℕ} (N : ℕ) (A B : transform_compatible n ℤ) :
    ConjugatePeriodLattice N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  constructor
  · intro h; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]; simpa [Matrix.sub_apply] using h i j
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm] at this; simpa [Matrix.sub_apply] using this

theorem level_intertwines_ad_and_preserves_lattice (D : IsHypersurfacePresentation) (M : ℕ) (γ : matrix_transformation_group D.n) (h : γ ∈ D.norm_kronecker_eq_mul M) :
    (∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) ∧ ConjugatePeriodLattice M γ.1 1 := by
  unfold IsHypersurfacePresentation.norm_kronecker_eq_mul at h
  induction h using Subgroup.closure_induction with
  | mem x hx => exact ⟨hx.1.1, hx.2⟩
  | one => exact ⟨fun x => by simp, fun i j => by simp⟩
  | mul x y _ _ hx hy =>
    refine ⟨fun a => ?_, ?_⟩
    · rw [Units.val_mul, Matrix.mul_assoc, hy.1 a, ← Matrix.mul_assoc, hx.1, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    · rw [matrix_congruent_iff_map_zmod_eq] at hx hy ⊢
      rw [Units.val_mul, map_mul, hx.2, hy.2, map_one, mul_one]
  | inv x _ hx =>
    refine ⟨fun a => ?_, ?_⟩
    · have h1 := hx.1 ((x⁻¹).1 *ᵥ a)
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at h1
      have h2 : (x⁻¹).1 * x.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h3 : x.1 * (x⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc (x⁻¹).1 * ad D.L ℤ a = (x⁻¹).1 * (ad D.L ℤ a * x.1) * (x⁻¹).1 := by
            rw [Matrix.mul_assoc (x⁻¹).1, Matrix.mul_assoc (ad D.L ℤ a), h3, Matrix.mul_one]
        _ = (x⁻¹).1 * (x.1 * ad D.L ℤ ((x⁻¹).1 *ᵥ a)) * (x⁻¹).1 := by rw [h1]
        _ = ad D.L ℤ ((x⁻¹).1 *ᵥ a) * (x⁻¹).1 := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    · rw [matrix_congruent_iff_map_zmod_eq] at hx ⊢
      have h2 : (x⁻¹).1 * x.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have := congrArg (Int.castRingHom (ZMod M)).mapMatrix h2
      rw [map_mul, hx.2, map_one, mul_one] at this; rw [map_one]; exact this

theorem det_ne_zero_of_mod_three {n : ℕ} (S : transform_compatible n ℤ) (m : ℕ) (h3 : ¬ 3 ∣ m)
    (hS : (Int.castRingHom (ZMod 3)).mapMatrix S = (m : ZMod 3) • (1 : transform_compatible n (ZMod 3))) : S.det ≠ 0 := by
  intro h0
  have h1 : ((S.det : ℤ) : ZMod 3) = ((m : ZMod 3)) ^ n := by
    have := RingHom.map_det (Int.castRingHom (ZMod 3)) S
    rw [hS, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at this
    simpa using this
  rw [h0, Int.cast_zero] at h1
  have hm : (m : ZMod 3) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact h3
  exact pow_ne_zero n hm h1.symm

theorem eq_zero_of_mul_eq_zero_of_det_ne_zero {n : ℕ} (A S : transform_compatible n ℤ) (hd : S.det ≠ 0) (h : A * S = 0) : A = 0 := by
  have : A * (S * S.adjugate) = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at this
  exact (smul_eq_zero.mp this).resolve_left hd

theorem three_smul_zmod_matrix {n : ℕ} (Y : transform_compatible n (ZMod 3)) : (3 : ℤ) • Y = 0 := by
  have h : (3 : ZMod 3) = 0 := rfl
  ext i j; simp [zsmul_eq_mul, h]

theorem level_three_cube_torsion_trivial {n : ℕ} (δ : matrix_transformation_group n) (h1 : ConjugatePeriodLattice 3 δ.1 1) (h3 : δ ^ 3 = 1) : δ = 1 := by
  obtain ⟨B, hB⟩ : ∃ B : transform_compatible n ℤ, δ.1 = 1 + (3 : ℤ) • B := by
    refine ⟨Matrix.of fun i j => (δ.1 - 1) i j / 3, ?_⟩
    ext i j
    have := Int.mul_ediv_cancel' (h1 i j)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Nat.cast_ofNat] at this ⊢
    rw [this, Matrix.sub_apply]; ring
  have wed_100 : δ.1 ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, h3, Units.val_one]
  rw [hB] at wed_100
  have hE : B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) = 0 := by
    have h_loc_102 : (9 : ℤ) • (B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2)) = (1 + (3 : ℤ) • B) ^ 3 - 1 := by noncomm_ring
    rw [wed_100, sub_self] at h_loc_102
    exact (smul_eq_zero.mp h_loc_102).resolve_left (by norm_num)
  have hd : (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2 : transform_compatible n ℤ).det ≠ 0 := by
    apply det_ne_zero_of_mod_three _ 1 (by norm_num)
    rw [map_add, map_add, map_zsmul, map_zsmul, three_smul_zmod_matrix, three_smul_zmod_matrix, map_one]; simp
  have hB0 := eq_zero_of_mul_eq_zero_of_det_ne_zero _ _ hd hE
  apply Units.ext; rw [hB, hB0]; simp

theorem level_three_torsion_free_2 {n : ℕ} (γ : matrix_transformation_group n) (h1 : ConjugatePeriodLattice 3 γ.1 1) : ∀ m : ℕ, 0 < m → γ ^ m = 1 → γ = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hγ
    by_cases h3 : 3 ∣ m
    · obtain ⟨m', rfl⟩ := h3
      have hδ : γ ^ m' = 1 := by
        apply level_three_cube_torsion_trivial
        · rw [matrix_congruent_iff_map_zmod_eq] at h1 ⊢; rw [Units.val_pow_eq_pow_val, map_pow, h1, map_one, one_pow]
        · rw [← pow_mul, mul_comm]; exact hγ
      exact ih m' (by omega) (by omega) hδ
    · have hS := mul_geom_sum γ.1 m
      rw [← Units.val_pow_eq_pow_val, hγ, Units.val_one, sub_self] at hS
      have hd := det_ne_zero_of_mod_three (∑ i ∈ Finset.range m, γ.1 ^ i) m h3 (by
        rw [matrix_congruent_iff_map_zmod_eq, map_one] at h1
        rw [map_sum]; simp only [map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul])
      exact Units.ext (sub_eq_zero.mp (eq_zero_of_mul_eq_zero_of_det_ne_zero _ _ hd hS))

theorem ad_add_4 {n : ℕ} (L : IntegralLieBracket n) (R : Type) [CommRing R] (x z : complex_coordinate_condition n R) :
    ad L R (x + z) = ad L R x + ad L R z := by
  unfold ad; simp [add_smul, Finset.sum_add_distrib]

theorem ad_smul_1 {n : ℕ} (L : IntegralLieBracket n) (R : Type) [CommRing R] (t : R) (x : complex_coordinate_condition n R) :
    ad L R (t • x) = t • ad L R x := by
  unfold ad; simp [Finset.smul_sum, smul_smul]

theorem ad_map {n : ℕ} (L : IntegralLieBracket n) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : complex_coordinate_condition n R) :
    ad L S (f ∘ a) = f.mapMatrix (ad L R a) := by
  unfold ad; ext i j
  simp [Matrix.sum_apply, map_sum, Matrix.smul_apply, Matrix.map_apply, RingHom.mapMatrix_apply]

def coordinate_matrix_linear_map {n : ℕ} (L : IntegralLieBracket n) (R : Type) [CommRing R] : complex_coordinate_condition n R →ₗ[R] transform_compatible n R where
  toFun := ad L R
  map_add' := ad_add_4 L R
  map_smul' := ad_smul_1 L R

theorem adjoint_matrix_intertwines_1 {n : ℕ} (L : IntegralLieBracket n) (R : Type) [CommRing R] (γ : transform_compatible n ℤ)
    (h : ∀ x, γ * ad L ℤ x = ad L ℤ (γ *ᵥ x) * γ) (x : complex_coordinate_condition n R) :
    (Int.castRingHom R).mapMatrix γ * ad L R x =
      ad L R ((Int.castRingHom R).mapMatrix γ *ᵥ x) * (Int.castRingHom R).mapMatrix γ := by
  set g := (Int.castRingHom R).mapMatrix γ with hg
  have key : (LinearMap.mulLeft R g).comp (coordinate_matrix_linear_map L R) =
      (LinearMap.mulRight R g).comp ((coordinate_matrix_linear_map L R).comp (Matrix.mulVecLin g)) := by
    apply (Pi.basisFun R (Fin n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, coordinate_matrix_linear_map, LinearMap.coe_mk, AddHom.coe_mk]
    have e : (Pi.single i 1 : complex_coordinate_condition n R) = (Int.castRingHom R) ∘ (Pi.single i 1 : complex_coordinate_condition n ℤ) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_apply, hj]
    have e2 : g *ᵥ ((Int.castRingHom R) ∘ (Pi.single i 1 : complex_coordinate_condition n ℤ)) = (Int.castRingHom R) ∘ (γ *ᵥ Pi.single i 1) := by
      ext j; rw [Function.comp_apply, RingHom.map_mulVec]; rfl
    rw [e, e2, ad_map, ad_map, hg, ← map_mul, h, map_mul]
  have := congrArg (fun φ => φ x) key
  simpa [coordinate_matrix_linear_map] using this

theorem dot_product_mul_vec_eq_trace_ad_mul_ad {n : ℕ} (L : IntegralLieBracket n) (R : Type) [CommRing R] (x z : complex_coordinate_condition n R) :
    x ⬝ᵥ (scaled_mul_mem_filtration L R *ᵥ z) = (ad L R x * ad L R z).trace := by
  have ht : ∀ i j, ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map Int.cast).trace = ((L.c i * L.c j).trace : R) := by
    intro i j
    change ((Int.castRingHom R).mapMatrix (L.c i) * (Int.castRingHom R).mapMatrix (L.c j)).trace = _
    rw [← map_mul]; simp [Matrix.trace, Matrix.diag, map_sum, RingHom.mapMatrix_apply]
  unfold scaled_mul_mem_filtration ad
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, ht]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem invariant_form_mul_vec (D : IsHypersurfacePresentation) (δ : matrix_transformation_group D.n) (hA : ∀ x, δ.1 * ad D.L ℤ x = ad D.L ℤ (δ.1 *ᵥ x) * δ.1)
    (y : complex_coordinate_condition D.n ℝ) (hy : arithmeticAction_1 δ y = y) (x : complex_coordinate_condition D.n ℝ) :
    ((Int.castRingHom ℝ).mapMatrix δ.1 *ᵥ x) ⬝ᵥ (D.exists_exponential_summability y *ᵥ ((Int.castRingHom ℝ).mapMatrix δ.1 *ᵥ x)) =
      x ⬝ᵥ (D.exists_exponential_summability y *ᵥ x) := by
  set g := (Int.castRingHom ℝ).mapMatrix δ.1 with hg
  set gi := (Int.castRingHom ℝ).mapMatrix (δ⁻¹).1 with hgi
  have h1 : g * gi = 1 := by rw [hg, hgi, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have h_le_1577 := adjoint_matrix_intertwines_1 D.L ℝ δ.1 hA
  have hgy : g *ᵥ y = y := hy
  have hcomm : g * ad D.L ℝ y = ad D.L ℝ y * g := by rw [h_le_1577, hgy]
  have hconj : ∀ v, ad D.L ℝ (g *ᵥ v) = g * ad D.L ℝ v * gi := by
    intro v; rw [h_le_1577, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hB : ∀ u v, (g *ᵥ u) ⬝ᵥ (scaled_mul_mem_filtration D.L ℝ *ᵥ (g *ᵥ v)) = u ⬝ᵥ (scaled_mul_mem_filtration D.L ℝ *ᵥ v) := by
    intro u v
    rw [dot_product_mul_vec_eq_trace_ad_mul_ad, dot_product_mul_vec_eq_trace_ad_mul_ad, hconj, hconj]
    have : g * ad D.L ℝ u * gi * (g * ad D.L ℝ v * gi) = g * (ad D.L ℝ u * ad D.L ℝ v * gi) := by
      have h2 : gi * g = 1 := mul_eq_one_comm.mp h1
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc gi g, h2, Matrix.one_mul]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc (ad D.L ℝ u * ad D.L ℝ v) gi g, mul_eq_one_comm.mp h1, Matrix.mul_one]
  have nor_101 : g * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) = (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) * g := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, pow_two,
      ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  unfold IsHypersurfacePresentation.exists_exponential_summability
  simp only [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]
  rw [show (1 + (2:ℝ) • ad D.L ℝ y ^ 2) *ᵥ (g *ᵥ x) = g *ᵥ ((1 + (2:ℝ) • ad D.L ℝ y ^ 2) *ᵥ x) by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, nor_101], hB]

theorem exists_quadratic_lower_bound {n : ℕ} (P : transform_compatible n ℝ) (hP : P.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : complex_coordinate_condition n ℝ, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ (P *ᵥ x) := by
  have one_sub_commutes_ad : Continuous fun x : complex_coordinate_condition n ℝ => x ⬝ᵥ (P *ᵥ x) := by fun_prop
  have hpos : ∀ x : complex_coordinate_condition n ℝ, x ≠ 0 → 0 < x ⬝ᵥ (P *ᵥ x) := fun x hx => by
    simpa using hP.dotProduct_mulVec_pos hx
  have hhom : ∀ (t : ℝ) (x : complex_coordinate_condition n ℝ), (t • x) ⬝ᵥ (P *ᵥ (t • x)) = t ^ 2 * (x ⬝ᵥ (P *ᵥ x)) := by
    intro t x; rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  by_cases eva_108 : (Metric.sphere (0 : complex_coordinate_condition n ℝ) 1).Nonempty
  · obtain ⟨x₀, hx₀, stable_subspace_of_commuting_span⟩ := (isCompact_sphere (0 : complex_coordinate_condition n ℝ) 1).exists_isMinOn eva_108 one_sub_commutes_ad.continuousOn
    have h_ne_zero_1128 : x₀ ≠ 0 := by
      intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hx₀; norm_num at hx₀
    refine ⟨_, hpos x₀ h_ne_zero_1128, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : complex_coordinate_condition n ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have := stable_subspace_of_commuting_span hu
      simp only [Set.mem_setOf_eq] at this
      rw [hhom] at this
      have e : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      calc x₀ ⬝ᵥ (P *ᵥ x₀) * ‖x‖ ^ 2 ≤ (‖x‖⁻¹ ^ 2 * (x ⬝ᵥ (P *ᵥ x))) * ‖x‖ ^ 2 := by gcongr
        _ = x ⬝ᵥ (P *ᵥ x) := by field_simp
  · refine ⟨1, one_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · exfalso; apply eva_108; refine ⟨‖x‖⁻¹ • x, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

theorem bounded_powers_finite_order {n : ℕ} (γ : matrix_transformation_group n) (B : ℕ) (hB : ∀ k : ℕ, ∀ i j, |((γ ^ k).1 i j)| ≤ B) :
    ∃ m, 0 < m ∧ γ ^ m = 1 := by
  have hS : (Set.range (fun f : Fin n → Fin n → Finset.Icc (-(B : ℤ)) B => (Matrix.of fun i j => (f i j : ℤ) : transform_compatible n ℤ))).Finite :=
    Set.finite_range _
  obtain ⟨a, b, hab, he⟩ := hS.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => (γ ^ k).1)
    (fun k => Set.mem_range.mpr ⟨fun i j => ⟨(γ ^ k).1 i j, Finset.mem_Icc.mpr (abs_le.mp (hB k i j))⟩, by ext; simp⟩)
  refine ⟨b - a, by omega, ?_⟩
  have h : γ ^ a = γ ^ b := Units.ext he
  rw [← Nat.add_sub_cancel' hab.le, pow_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem eq_one_of_arithmetic_fixed_point (D : IsHypersurfacePresentation) (γ : matrix_transformation_group D.n) (hγ : γ ∈ D.norm_kronecker_eq_mul 3) (y : complex_coordinate_condition D.n ℝ) (hy : y ∈ D.X) (h : arithmeticAction_1 γ y = y) :
    γ = 1 := by
  have h3 := (level_intertwines_ad_and_preserves_lattice D 3 γ hγ).2
  have h_mem_1423 : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨c, hc, hQ⟩ := exists_quadratic_lower_bound (D.exists_exponential_summability y) h_mem_1423.2
  have ten_101 : ∀ k : ℕ, arithmeticAction_1 (γ ^ k) y = y := by
    intro k; induction k with
    | zero => simp [arithmeticAction_1]
    | succ k ih =>
      have h' : γ.1.map (Int.castRingHom ℝ) *ᵥ y = y := h
      have ih' : (γ ^ k).1.map (Int.castRingHom ℝ) *ᵥ y = y := ih
      rw [pow_succ]; unfold arithmeticAction_1
      show ((γ ^ k).1 * γ.1).map (Int.castRingHom ℝ) *ᵥ y = y
      rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, h', ih']
  set T : ℝ := ∑ j, (Pi.single j 1 : complex_coordinate_condition D.n ℝ) ⬝ᵥ (D.exists_exponential_summability y *ᵥ Pi.single j 1) / c
  have hb : ∀ k : ℕ, ∀ i j, |((γ ^ k).1 i j)| ≤ ⌈T⌉₊ := by
    intro k i j
    have hl := (level_intertwines_ad_and_preserves_lattice D 3 (γ ^ k) (Subgroup.pow_mem _ hγ k)).1
    have hq := invariant_form_mul_vec D (γ ^ k) hl y (ten_101 k) (Pi.single j 1)
    set v := (Int.castRingHom ℝ).mapMatrix (γ ^ k).1 *ᵥ Pi.single j 1
    have h_loc_18471 : v i = ((γ ^ k).1 i j : ℝ) := by simp [v, Matrix.mulVec_single, RingHom.mapMatrix_apply]
    have h1 := hQ v
    rw [hq] at h1
    have h_loc_21870 : |v i| ≤ ‖v‖ := by have := norm_le_pi_norm v i; rwa [Real.norm_eq_abs] at this
    have hj : (Pi.single j 1 : complex_coordinate_condition D.n ℝ) ⬝ᵥ (D.exists_exponential_summability y *ᵥ Pi.single j 1) / c ≤ T := by
      apply Finset.single_le_sum (f := fun j => (Pi.single j 1 : complex_coordinate_condition D.n ℝ) ⬝ᵥ (D.exists_exponential_summability y *ᵥ Pi.single j 1) / c)
        (fun j _ => div_nonneg (le_of_lt (by
          have := hQ (Pi.single j 1); have hp := exists_quadratic_lower_bound (D.exists_exponential_summability y) h_mem_1423.2
          exact lt_of_lt_of_le (mul_pos hc (by simp)) this)) hc.le) (Finset.mem_univ j)
    have hsq : ((γ ^ k).1 i j : ℝ) ^ 2 ≤ T := by
      rw [← h_loc_18471]
      calc v i ^ 2 = |v i| ^ 2 := (sq_abs _).symm
        _ ≤ ‖v‖ ^ 2 := by gcongr
        _ ≤ _ := by rw [le_div_iff₀ hc]; linarith
        _ ≤ T := hj
    have hz : |((γ ^ k).1 i j)| ≤ ((γ ^ k).1 i j) ^ 2 := by
      by_cases ha : (γ ^ k).1 i j = 0
      · simp [ha]
      · have := Int.one_le_abs ha; nlinarith [sq_abs ((γ ^ k).1 i j)]
    have h_mem_1236 : (|((γ ^ k).1 i j)| : ℝ) ≤ ⌈T⌉₊ := by
      calc (|((γ ^ k).1 i j)| : ℝ) ≤ (((γ ^ k).1 i j) ^ 2 : ℤ) := by exact_mod_cast hz
        _ ≤ T := by push_cast; exact hsq
        _ ≤ ⌈T⌉₊ := Nat.le_ceil T
    exact_mod_cast h_mem_1236
  obtain ⟨m, hm, h_le_3720⟩ := bounded_powers_finite_order γ _ hb
  exact level_three_torsion_free_2 γ h3 m hm h_le_3720

section padic
variable {l : ℕ} [Fact l.Prime]

abbrev padic_reduction (l : ℕ) [Fact l.Prime] (j : ℕ) : ℤ_[l] →+* ℤ_[l] ⧸ Ideal.span {(l : ℤ_[l]) ^ j} :=
  Ideal.Quotient.mk _

theorem residue_eq_iff_norm_sub_le (j : ℕ) (a b : ℤ_[l]) : padic_reduction l j a = padic_reduction l j b ↔ ‖a - b‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := by
  rw [Ideal.Quotient.eq, PadicInt.norm_le_pow_iff_mem_span_pow]

theorem padic_residue_eq_of_dvd (j : ℕ) (a b : ℤ) (h : ((l ^ j : ℕ) : ℤ) ∣ a - b) : padic_reduction l j (a : ℤ_[l]) = padic_reduction l j b := by
  rw [residue_eq_iff_norm_sub_le, ← Int.cast_sub, PadicInt.norm_int_le_pow_iff_dvd]; exact_mod_cast h

theorem one_lt_prime_cast : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt

theorem padic_eq_zero_of_residues_zero (a : ℤ_[l]) (h : ∀ j, padic_reduction l j a = padic_reduction l j 0) : a = 0 := by
  have hb : ∀ j : ℕ, ‖a‖ ≤ ((l : ℝ)⁻¹) ^ j := fun j => by
    have := (residue_eq_iff_norm_sub_le j a 0).mp (h j); rw [sub_zero] at this; rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this
  have ht : Filter.Tendsto (fun j : ℕ => ((l : ℝ)⁻¹) ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ one_lt_prime_cast)
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hb)

theorem matrix_map_injective_1 {n : ℕ} (A B : transform_compatible n ℤ_[l]) (h : ∀ j, (padic_reduction l j).mapMatrix A = (padic_reduction l j).mapMatrix B) :
    A = B := by
  ext a b; rw [← sub_eq_zero]; apply padic_eq_zero_of_residues_zero; intro j; rw [map_sub, map_zero, sub_eq_zero]
  exact congrFun (congrFun (h j) a) b

theorem padic_matrix_reduction_eq {n : ℕ} (j : ℕ) (A B : transform_compatible n ℤ) (h : ConjugatePeriodLattice (l ^ j) A B) :
    (padic_reduction l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix A) =
      (padic_reduction l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix B) := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
  apply padic_residue_eq_of_dvd; simpa [Matrix.sub_apply] using h a b

theorem exists_padic_of_compatible_residues (s : ℕ → ℤ) (hs : ∀ j j', j ≤ j' → ((l ^ j : ℕ) : ℤ) ∣ s j' - s j) :
    ∃ z : ℤ_[l], ∀ j, padic_reduction l j z = padic_reduction l j (s j) := by
  have hc : CauchySeq (fun j => (s j : ℤ_[l])) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_prime_cast (l := l)))
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_eq_norm, ← Int.cast_sub]
    have : ‖((s m - s N : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(N : ℤ)) :=
      PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast hs N m hm)
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this; linarith
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, fun j => (residue_eq_iff_norm_sub_le j _ _).mpr ?_⟩
  have ht : Filter.Tendsto (fun m => ‖(s m : ℤ_[l]) - s j‖) Filter.atTop (nhds ‖z - s j‖) :=
    (hz.sub_const _).norm
  apply le_of_tendsto ht
  rw [Filter.eventually_atTop]; refine ⟨j, fun m hm => ?_⟩
  rw [← Int.cast_sub]; exact PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast hs j m hm)

theorem exists_padic_matrix_lift {n : ℕ} (v : ℕ → transform_compatible n ℤ) (wed_100 : ∀ j j', j ≤ j' → ConjugatePeriodLattice (l ^ j) (v j) (v j')) :
    ∃ Z : transform_compatible n ℤ_[l], ∀ j, (padic_reduction l j).mapMatrix Z = (padic_reduction l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (v j)) := by
  have H : ∀ a b, ∃ z : ℤ_[l], ∀ j, padic_reduction l j z = padic_reduction l j (v j a b) := fun a b =>
    exists_padic_of_compatible_residues (fun j => v j a b) (fun j j' h => by
      have := wed_100 j j' h a b; rw [Matrix.sub_apply] at this; rw [dvd_sub_comm]; exact this)
  choose Z int_109 using H
  refine ⟨Matrix.of Z, fun j => ?_⟩
  ext a b; simpa [RingHom.mapMatrix_apply] using int_109 a b j

theorem exists_prime_power_norm_bound (N : ℕ) (hN : 0 < N) : ∃ e : ℕ, e ∣ e ∧ l ^ e ∣ N ∧
    ∀ x : ℤ_[l], ‖x‖ ≤ (l : ℝ) ^ (-(e : ℤ)) → ‖(x : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨e, t, ht, hNe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' l (Fact.out : l.Prime).ne_one
  refine ⟨e, dvd_rfl, ⟨t, hNe⟩, fun x hx => ?_⟩
  have height_comparison_of_auxiliary_hypotheses : ‖(t : ℤ_[l])‖ = 1 := by
    have h1 : ¬ ‖((t : ℤ) : ℤ_[l])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]; exact_mod_cast ht
    have h2 := PadicInt.norm_le_one (t : ℤ_[l])
    rw [Int.cast_natCast] at h1; linarith [not_lt.mp h1]
  have : ‖(N : ℤ_[l])‖ = (l : ℝ) ^ (-(e : ℤ)) := by
    rw [hNe, Nat.cast_mul, norm_mul, height_comparison_of_auxiliary_hypotheses, mul_one, Nat.cast_pow, PadicInt.norm_p_pow]
  rw [← PadicInt.norm_def, ← PadicInt.coe_natCast, ← PadicInt.norm_def, this]; exact hx

end padic

section exists_uniform_witnesses
variable {n : ℕ} (L : IntegralLieBracket n)

def matrix_index_condition_1 (R : Type) [CommRing R] (g : transform_compatible n R) (i : Fin n) : Prop :=
  g * ad L R (Pi.single i 1) = ad L R (g *ᵥ Pi.single i 1) * g

theorem one_mul_vec_single {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin n) :
    f ∘ (Pi.single i 1 : complex_coordinate_condition n R) = Pi.single i 1 := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem ring_hom_comp_mul_vec_1 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : transform_compatible n R) (v : complex_coordinate_condition n R) :
    f ∘ (M *ᵥ v) = f.mapMatrix M *ᵥ (f ∘ v) := funext fun i => RingHom.map_mulVec f M v i

theorem single_row_condition_iff {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : transform_compatible n R) (i : Fin n) :
    f.mapMatrix (g * ad L R (Pi.single i 1)) = f.mapMatrix (ad L R (g *ᵥ Pi.single i 1) * g) ↔
      matrix_index_condition_1 L S (f.mapMatrix g) i := by
  unfold matrix_index_condition_1
  rw [map_mul, map_mul, ← ad_map, ← ad_map, ring_hom_comp_mul_vec_1, one_mul_vec_single]

theorem intertwine_ad_of_bracket_preserving (R : Type) [CommRing R] (g : transform_compatible n R) (hb : ∀ i, matrix_index_condition_1 L R g i) (x : complex_coordinate_condition n R) :
    g * ad L R x = ad L R (g *ᵥ x) * g := by
  have key : (LinearMap.mulLeft R g).comp (coordinate_matrix_linear_map L R) =
      (LinearMap.mulRight R g).comp ((coordinate_matrix_linear_map L R).comp (Matrix.mulVecLin g)) := by
    apply (Pi.basisFun R (Fin n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, coordinate_matrix_linear_map, LinearMap.coe_mk, AddHom.coe_mk]
    exact hb i
  have := congrArg (fun φ => φ x) key
  simpa [coordinate_matrix_linear_map] using this
end exists_uniform_witnesses

section ub
variable {l : ℕ} [Fact l.Prime]

theorem norm_sum_le_of_nonarchimedean {ι : Type} (s : Finset ι) (f : ι → ℚ_[l]) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem matrix_bound_mul {n : ℕ} (X Y : transform_compatible n ℚ_[l]) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : recursive_degree_bound_1 a X) (hY : recursive_degree_bound_1 b Y) :
    recursive_degree_bound_1 (a * b) (X * Y) := by
  intro i j; rw [Matrix.mul_apply]
  apply norm_sum_le_of_nonarchimedean _ _ _ (mul_nonneg ha hb); intro k _
  rw [norm_mul]; exact mul_le_mul (hX i k) (hY k j) (norm_nonneg _) ha

theorem degree_bound_add_max {n : ℕ} (X Y : transform_compatible n ℚ_[l]) (a b : ℝ) (hX : recursive_degree_bound_1 a X) (hY : recursive_degree_bound_1 b Y) : recursive_degree_bound_1 (max a b) (X + Y) := by
  intro i j; rw [Matrix.add_apply]; exact (Padic.nonarchimedean _ _).trans (max_le_max (hX i j) (hY i j))

theorem recursive_degree_bound_sub {n : ℕ} (X Y : transform_compatible n ℚ_[l]) (a b : ℝ) (hX : recursive_degree_bound_1 a X) (hY : recursive_degree_bound_1 b Y) : recursive_degree_bound_1 (max a b) (X - Y) := by
  intro i j; rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (Padic.nonarchimedean _ _).trans (max_le_max (hX i j) (by rw [norm_neg]; exact hY i j))

theorem matrix_bound_mono_1 {n : ℕ} (X : transform_compatible n ℚ_[l]) (a b : ℝ) (h : a ≤ b) (hX : recursive_degree_bound_1 a X) : recursive_degree_bound_1 b X :=
  fun i j => (hX i j).trans h

theorem matrix_bound_one {n : ℕ} : recursive_degree_bound_1 1 (1 : transform_compatible n ℚ_[l]) := by
  intro i j; by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

theorem degree_bound_pow {n : ℕ} (X : transform_compatible n ℚ_[l]) (hX : recursive_degree_bound_1 1 X) : ∀ m : ℕ, recursive_degree_bound_1 1 (X ^ m) := by
  intro m; induction m with
  | zero => simpa using matrix_bound_one
  | succ m ih => rw [pow_succ]; simpa using matrix_bound_mul _ _ 1 1 zero_le_one zero_le_one ih hX

theorem matrix_bound_sub_powers {n : ℕ} (X Y : transform_compatible n ℚ_[l]) (ε : ℝ) (hε : 0 ≤ ε) (hX : recursive_degree_bound_1 1 X) (hY : recursive_degree_bound_1 1 Y) (h : recursive_degree_bound_1 ε (X - Y)) :
    ∀ m : ℕ, recursive_degree_bound_1 ε (X ^ m - Y ^ m) := by
  intro m; induction m with
  | zero => intro i j; simp [hε]
  | succ m ih =>
    have e : X ^ (m + 1) - Y ^ (m + 1) = X ^ m * (X - Y) + (X ^ m - Y ^ m) * Y := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [e]
    have h1 := matrix_bound_mul _ _ 1 ε zero_le_one hε (degree_bound_pow X hX m) h
    have h2 := matrix_bound_mul _ _ ε 1 hε zero_le_one ih hY
    rw [one_mul] at h1; rw [mul_one] at h2
    simpa using degree_bound_add_max _ _ _ _ h1 h2

theorem matrix_zero_of_geometric_bounds {n : ℕ} (T : transform_compatible n ℚ_[l]) (C : ℝ) (h : ∀ j : ℕ, recursive_degree_bound_1 (C * (l : ℝ) ^ (-(j : ℤ))) T) : T = 0 := by
  ext a b
  have ht : Filter.Tendsto (fun j : ℕ => C * ((l : ℝ)⁻¹) ^ j) Filter.atTop (nhds (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ one_lt_prime_cast)).const_mul C
  rw [mul_zero] at ht
  have hb : ∀ j : ℕ, ‖T a b‖ ≤ C * ((l : ℝ)⁻¹) ^ j := fun j => by
    have := h j a b; rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hb)

theorem norm_mul_vec_apply_le {n : ℕ} (X : transform_compatible n ℚ_[l]) (u : complex_coordinate_condition n ℚ_[l]) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : recursive_degree_bound_1 a X)
    (hu : ∀ i, ‖u i‖ ≤ b) : ∀ i, ‖(X *ᵥ u) i‖ ≤ a * b := by
  intro i; simp only [Matrix.mulVec, dotProduct]
  apply norm_sum_le_of_nonarchimedean _ _ _ (mul_nonneg ha hb); intro k _
  rw [norm_mul]; exact mul_le_mul (hX i k) (hu k) (norm_nonneg _) ha

theorem padic_norm_three_mul_pow_le (j : ℕ) : ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := by
  rw [Nat.cast_mul, norm_mul, Nat.cast_pow, Padic.norm_p_pow]
  have : ‖((3 : ℕ) : ℚ_[l])‖ ≤ 1 := by
    have := Padic.norm_int_le_one (p := l) 3; simpa using this
  calc ‖((3 : ℕ) : ℚ_[l])‖ * (l : ℝ) ^ (-(j : ℤ)) ≤ 1 * (l : ℝ) ^ (-(j : ℤ)) := by gcongr
    _ = _ := one_mul _
end ub

theorem exists_pos_nat_common_denominator {ι : Type} [Fintype ι] (f : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∃ g : ι → ℤ, ∀ i, (g i : ℚ) = d * f i := by
  classical
  have hd : ∀ i, ∃ q : ℕ, (∏ j, (f j).den) = (f i).den * q := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose q hq using hd
  refine ⟨∏ i, (f i).den, Finset.prod_pos fun i _ => (f i).den_pos, fun i => (q i : ℤ) * (f i).num, fun i => ?_⟩
  have e1 : ((f i).num : ℚ) = f i * (f i).den := (Rat.mul_den_eq_num (f i)).symm
  have e2 : ((∏ j, (f j).den : ℕ) : ℚ) = (f i).den * q i := by exact_mod_cast hq i
  rw [e2]; push_cast [e1]; ring

theorem eq_zero_of_eq_three_smul_mul_vec {ι : Type} [Fintype ι] [DecidableEq ι] (τ : ι → ℤ) (G : Matrix ι ι ℤ) (h : τ = (3 : ℤ) • (G *ᵥ τ)) : τ = 0 := by
  have hk : ∀ k : ℕ, τ = ((3 : ℤ) ^ k) • (G ^ k *ᵥ τ) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      conv_lhs => rw [h, ih]
      rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, ← pow_succ', ← pow_succ']
  funext i
  have h_loc_17015 : ((3 : ℤ) ^ (τ i).natAbs) ∣ τ i := by
    have := congrFun (hk (τ i).natAbs) i
    rw [Pi.smul_apply, smul_eq_mul] at this
    exact ⟨_, this⟩
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h_loc_17015
  rw [Int.natAbs_pow]; exact Nat.lt_pow_self (by norm_num)

theorem eq_add_three_smul_of_congruent {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℤ)
    (h : (Int.castRingHom (ZMod 3)).mapMatrix A = (Int.castRingHom (ZMod 3)).mapMatrix B) :
    A = B + (3 : ℤ) • Matrix.of fun a b => (A - B) a b / 3 := by
  ext a b
  have e := congrFun (congrFun h a) b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at e
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.sub_apply]
  rw [Int.mul_ediv_cancel' (by rw [dvd_sub_comm]; exact_mod_cast e)]; ring

theorem fixed_of_cube_fixed_mod_three {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : Matrix ι ι ℤ)
    (hψ : (Int.castRingHom (ZMod 3)).mapMatrix ψ = 1) (v : ι → ℤ) (h3 : ψ ^ 3 *ᵥ v = v) : ψ *ᵥ v = v := by
  have hB := eq_add_three_smul_of_congruent ψ 1 (by rw [hψ, map_one])
  set B := Matrix.of fun a b => (ψ - 1) a b / 3
  have hE : ψ ^ 3 - 1 = (9 : ℤ) • ((1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) * B) := by rw [hB]; noncomm_ring
  have h0 : (ψ ^ 3 - 1) *ᵥ v = 0 := by rw [Matrix.sub_mulVec, h3, Matrix.one_mulVec, sub_self]
  rw [hE, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at h0
  have h1 : (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) *ᵥ (B *ᵥ v) = 0 := by
    have := (smul_eq_zero.mp h0).resolve_left (by norm_num); exact this
  have hw : B *ᵥ v = (3 : ℤ) • ((-(B + B ^ 2)) *ᵥ (B *ᵥ v)) := by
    funext i
    have h_integrable_63 := congrFun h1 i
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h_integrable_63
    simp only [Matrix.neg_mulVec, Matrix.add_mulVec, Pi.smul_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul]
    linear_combination h_integrable_63
  have hw0 := eq_zero_of_eq_three_smul_mul_vec _ _ hw
  rw [hB, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hw0, smul_zero, add_zero]

theorem fixed_of_periodic_mod_three_1 {ι : Type} [Fintype ι] [DecidableEq ι] (g : Matrix ι ι ℤ)
    (hg : (Int.castRingHom (ZMod 3)).mapMatrix g = 1) (v : ι → ℤ) : ∀ m : ℕ, 0 < m → g ^ m *ᵥ v = v → g *ᵥ v = v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm wed_100
    by_cases h3 : 3 ∣ m
    · obtain ⟨m', rfl⟩ := h3
      have hψ : (Int.castRingHom (ZMod 3)).mapMatrix (g ^ m') = 1 := by rw [map_pow, hg, one_pow]
      have h1 := fixed_of_cube_fixed_mod_three (g ^ m') hψ v (by rw [← pow_mul, mul_comm]; exact wed_100)
      exact ih m' (by omega) (by omega) h1
    · have hS := eq_add_three_smul_of_congruent (∑ i ∈ Finset.range m, g ^ i) ((m : ℤ) • 1) (by
        rw [map_sum, map_zsmul, map_one]; simp only [map_pow, hg, one_pow, Finset.sum_const, Finset.card_range]
        rw [natCast_zsmul])
      set T := Matrix.of fun a b => (∑ i ∈ Finset.range m, g ^ i - (m : ℤ) • 1) a b / 3
      set τ := (g - 1) *ᵥ v
      have h0 : (∑ i ∈ Finset.range m, g ^ i) *ᵥ τ = 0 := by
        rw [Matrix.mulVec_mulVec, geom_sum_mul, Matrix.sub_mulVec, wed_100, Matrix.one_mulVec, sub_self]
      rw [hS, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      obtain ⟨t, ht⟩ : ∃ t : ℤ, (m : ℤ) * m = 1 + 3 * t := by
        have : ((m : ℤ) * m - 1) % 3 = 0 := by
          have thr_100 : (m : ℤ) % 3 = 1 ∨ (m : ℤ) % 3 = 2 := by omega
          rcases thr_100 with h | h <;> simp [Int.sub_emod, Int.mul_emod, h]
        exact ⟨((m : ℤ) * m - 1) / 3, by omega⟩
      have hτ : τ = (3 : ℤ) • ((-((m : ℤ) • T) - t • 1) *ᵥ τ) := by
        funext i
        have h_loc_20358 := congrFun h0 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h_loc_20358
        simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
          Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
        linear_combination (m : ℤ) * h_loc_20358 - τ i * ht
      have h_le_4907 := eq_zero_of_eq_three_smul_mul_vec _ _ hτ
      have : (g - 1) *ᵥ v = 0 := h_le_4907
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this; exact this

section exists_common_valuation_denominator

theorem ad_mul_vec_antisymm_1 {n : ℕ} (L : IntegralLieBracket n) (R : Type) [CommRing R] (x z : complex_coordinate_condition n R) :
    ad L R x *ᵥ z = -(ad L R z *ᵥ x) := by
  funext k
  simp only [ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [L.alt]; push_cast; ring

theorem matrix_ext_mul_vec_2 {n : ℕ} {R : Type} [CommRing R] (A B : transform_compatible n R) (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B := by
  ext i j; have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem matrix_ext_dot_mul_vec {n : ℕ} (A B : transform_compatible n ℝ) (h : ∀ x z, x ⬝ᵥ (A *ᵥ z) = x ⬝ᵥ (B *ᵥ z)) : A = B := by
  ext i j; have := h (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem rational_matrix_commutes_ad (D : IsHypersurfacePresentation) (ω : transform_compatible D.n ℚ) (hω : ω ∈ W.matrix_sequence_congruence D) (R : Type) [Field R] [CharZero R] (x : complex_coordinate_condition D.n R) :
    (Rat.castHom R).mapMatrix ω * ad D.L R x = ad D.L R x * (Rat.castHom R).mapMatrix ω := by
  set g := (Rat.castHom R).mapMatrix ω with hg
  have key : (LinearMap.mulLeft R g).comp (coordinate_matrix_linear_map D.L R) = (LinearMap.mulRight R g).comp (coordinate_matrix_linear_map D.L R) := by
    apply (Pi.basisFun R (Fin D.n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      coordinate_matrix_linear_map, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← one_mul_vec_single (Rat.castHom R) i, ad_map, hg, ← map_mul, ← map_mul, hω]
  have := congrArg (fun φ => φ x) key
  simpa [coordinate_matrix_linear_map] using this

theorem ad_intertwine_rational (D : IsHypersurfacePresentation) (ω : transform_compatible D.n ℚ) (hω : ω ∈ W.matrix_sequence_congruence D) (R : Type) [Field R] [CharZero R] (x : complex_coordinate_condition D.n R) :
    ad D.L R ((Rat.castHom R).mapMatrix ω *ᵥ x) = (Rat.castHom R).mapMatrix ω * ad D.L R x := by
  apply matrix_ext_mul_vec_2; intro z
  rw [ad_mul_vec_antisymm_1, Matrix.mulVec_mulVec, ← rational_matrix_commutes_ad D ω hω R z, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ad_mul_vec_antisymm_1 D.L R z x, Matrix.mulVec_neg, neg_neg]

theorem form_self_adjoint_at_basepoint (D : IsHypersurfacePresentation) (ω : transform_compatible D.n ℚ) (hω : ω ∈ W.matrix_sequence_congruence D) :
    ((Rat.castHom ℝ).mapMatrix ω)ᵀ * D.exists_exponential_summability D.y₀ = D.exists_exponential_summability D.y₀ * (Rat.castHom ℝ).mapMatrix ω := by
  set g := (Rat.castHom ℝ).mapMatrix ω with hg
  have hk : gᵀ * scaled_mul_mem_filtration D.L ℝ = scaled_mul_mem_filtration D.L ℝ * g := by
    apply matrix_ext_dot_mul_vec; intro x z
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dot_product_mul_vec_eq_trace_ad_mul_ad, dot_product_mul_vec_eq_trace_ad_mul_ad, ad_intertwine_rational D ω hω ℝ, ad_intertwine_rational D ω hω ℝ, ← Matrix.mul_assoc, ← rational_matrix_commutes_ad D ω hω ℝ x,
      Matrix.mul_assoc]
  have hc := rational_matrix_commutes_ad D ω hω ℝ D.y₀
  rw [← hg] at hc
  have nor_101 : g * (1 + (2 : ℝ) • ad D.L ℝ D.y₀ ^ 2) = (1 + (2 : ℝ) • ad D.L ℝ D.y₀ ^ 2) * g := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, pow_two,
      ← Matrix.mul_assoc, hc, Matrix.mul_assoc, hc, Matrix.mul_assoc]
  unfold IsHypersurfacePresentation.exists_exponential_summability
  rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, hk, Matrix.mul_assoc, nor_101, Matrix.mul_assoc]

theorem exists_two_sided_matrix_inverse {n : ℕ} (P : transform_compatible n ℝ) (hP : P.PosDef) : ∃ B IsRationalIsomorphismWithDenominators : transform_compatible n ℝ, Bᵀ * B = P ∧ B * IsRationalIsomorphismWithDenominators = 1 ∧ IsRationalIsomorphismWithDenominators * B = 1 := by
  classical
  set U := (hP.1.eigenvectorUnitary : transform_compatible n ℝ) with h_arg_1752
  have dedekind_valuation : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hP.1.eigenvectorUnitary.2
  have double_le_scaled_pow : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hP.1.eigenvectorUnitary.2
  have hst : (star U)ᵀ = U := by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have commuting_matrix_polynomial_relation := hP.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at commuting_matrix_polynomial_relation
  set s : Fin n → ℝ := fun i => Real.sqrt (hP.1.eigenvalues i) with hs
  have hs0 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (hP.eigenvalues_pos i)
  have hss : diagonal s * diagonal s = diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
    simp [hs, Real.mul_self_sqrt (le_of_lt (hP.eigenvalues_pos i))]
  have hsi : diagonal s * diagonal (fun i => (s i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; rw [← Matrix.diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hs0 i).ne'
  have his : diagonal (fun i => (s i)⁻¹) * diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; rw [← Matrix.diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hs0 i).ne'
  refine ⟨diagonal s * star U, U * diagonal (fun i => (s i)⁻¹), ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.diagonal_transpose, hst, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal s),
      hss, ← Matrix.mul_assoc]
    exact commuting_matrix_polynomial_relation.symm
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (star U), double_le_scaled_pow, Matrix.one_mul, hsi]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), his, Matrix.one_mul, dedekind_valuation]

theorem self_adjoint_entry_trace_bound {n : ℕ} (P : transform_compatible n ℝ) (hP : P.PosDef) : ∃ K : ℝ, 0 ≤ K ∧ ∀ A : transform_compatible n ℝ, Aᵀ * P = P * A →
    ∀ i j, |A i j| ≤ K * (1 + (A * A).trace) := by
  obtain ⟨B, IsRationalIsomorphismWithDenominators, h1, h2, h3⟩ := exists_two_sided_matrix_inverse P hP
  set CyclotomicBaseField : Fin n → Fin n → ℝ := fun i j => ∑ a, ∑ b, |IsRationalIsomorphismWithDenominators i a| * |B b j|
  have hKf : ∀ i j, 0 ≤ CyclotomicBaseField i j := fun i j => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨∑ i, ∑ j, CyclotomicBaseField i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hKf i j, fun A hA i j => ?_⟩
  set A' := B * A * IsRationalIsomorphismWithDenominators with hA'
  have h_loc_8548 : IsRationalIsomorphismWithDenominatorsᵀ * Bᵀ = 1 := by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
  have e1 : Aᵀ * Bᵀ = Bᵀ * A' := by
    have this : Aᵀ * P * IsRationalIsomorphismWithDenominators = P * A * IsRationalIsomorphismWithDenominators := by rw [hA]
    rw [← h1] at this
    calc Aᵀ * Bᵀ = Aᵀ * (Bᵀ * B) * IsRationalIsomorphismWithDenominators := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
      _ = Bᵀ * B * A * IsRationalIsomorphismWithDenominators := this
      _ = Bᵀ * A' := by rw [hA']; simp only [Matrix.mul_assoc]
  have hsym : A'ᵀ = A' := by
    rw [hA', Matrix.transpose_mul, Matrix.transpose_mul, ← hA', e1, ← Matrix.mul_assoc, h_loc_8548, Matrix.one_mul]
  have trace_bound_of_entry_bounds : (A * A).trace = (A' * A').trace := by
    have e2 : A' * A' = B * (A * A) * IsRationalIsomorphismWithDenominators := by
      rw [hA']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc IsRationalIsomorphismWithDenominators B, h3, Matrix.one_mul]
    rw [e2, Matrix.trace_mul_comm (B * (A * A)) IsRationalIsomorphismWithDenominators, ← Matrix.mul_assoc, h3, Matrix.one_mul]
  have hsq : ∀ a b, A' a b ^ 2 ≤ (A' * A').trace := by
    have e : (A' * A').trace = ∑ a, ∑ b, A' a b ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      have := congrFun (congrFun hsym a) b
      rw [Matrix.transpose_apply] at this; rw [this]; ring
    intro a b; rw [e]
    calc A' a b ^ 2 ≤ ∑ b', A' a b' ^ 2 :=
          Finset.single_le_sum (f := fun b' => A' a b' ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      _ ≤ ∑ a', ∑ b', A' a' b' ^ 2 := Finset.single_le_sum (f := fun a' => ∑ b', A' a' b' ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have habs : ∀ a b, |A' a b| ≤ 1 + (A * A).trace := fun a b => by
    rw [trace_bound_of_entry_bounds]; nlinarith [hsq a b, abs_nonneg (A' a b), sq_abs (A' a b), sq_nonneg (|A' a b| - 1)]
  have h_mem_1180 : A = IsRationalIsomorphismWithDenominators * A' * B := by
    rw [hA']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc IsRationalIsomorphismWithDenominators B, h3, Matrix.one_mul, Matrix.mul_one]
  have h_loc_576 : A i j = ∑ a, ∑ b, IsRationalIsomorphismWithDenominators i a * A' a b * B b j := by
    conv_lhs => rw [h_mem_1180]
    simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hpos : 0 ≤ 1 + (A * A).trace := by linarith [habs i i, abs_nonneg (A' i i)]
  calc |A i j| ≤ ∑ a, ∑ b, |IsRationalIsomorphismWithDenominators i a| * |A' a b| * |B b j| := by
        rw [h_loc_576]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => by rw [abs_mul, abs_mul])))
    _ ≤ ∑ a, ∑ b, |IsRationalIsomorphismWithDenominators i a| * (1 + (A * A).trace) * |B b j| := by gcongr with a _ b _; exact habs a b
    _ = CyclotomicBaseField i j * (1 + (A * A).trace) := by
        simp only [CyclotomicBaseField, Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
    _ ≤ (∑ i, ∑ j, CyclotomicBaseField i j) * (1 + (A * A).trace) := by
        apply mul_le_mul_of_nonneg_right _ hpos
        exact (Finset.single_le_sum (f := fun j => CyclotomicBaseField i j) (fun j _ => hKf i j) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, CyclotomicBaseField i j) (fun i _ => Finset.sum_nonneg fun j _ => hKf i j)
            (Finset.mem_univ i))
end exists_common_valuation_denominator

section h_arg_5145

def conjugation_matrix {n : ℕ} (g gi : transform_compatible n ℤ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ :=
  Matrix.of fun p q => g p.1 q.1 * gi q.2 p.2

def matrix_entry_function {n : ℕ} (Ω : transform_compatible n ℤ) : Fin n × Fin n → ℤ := fun p => Ω p.1 p.2

theorem vectorize_conjugation {n : ℕ} (g gi Ω : transform_compatible n ℤ) : conjugation_matrix g gi *ᵥ matrix_entry_function Ω = matrix_entry_function (g * Ω * gi) := by
  funext p
  simp only [conjugation_matrix, matrix_entry_function, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro _ _; apply Finset.sum_congr rfl; intro _ _; ring

theorem conjugation_pow_mul_vec {n : ℕ} (g gi : transform_compatible n ℤ) (k : ℕ) : ∀ Ω : transform_compatible n ℤ,
    conjugation_matrix g gi ^ k *ᵥ matrix_entry_function Ω = matrix_entry_function (g ^ k * Ω * gi ^ k) := by
  induction k with
  | zero => intro Ω; simp
  | succ k ih =>
    intro Ω
    rw [pow_succ, ← Matrix.mulVec_mulVec, vectorize_conjugation, ih, pow_succ g, pow_succ' gi]
    simp only [Matrix.mul_assoc]

theorem conjugation_matrix_mod_three {n : ℕ} (g gi : transform_compatible n ℤ) (hg : ConjugatePeriodLattice 3 g 1) (hgi : ConjugatePeriodLattice 3 gi 1) :
    (Int.castRingHom (ZMod 3)).mapMatrix (conjugation_matrix g gi) = 1 := by
  rw [matrix_congruent_iff_map_zmod_eq, map_one] at hg hgi
  ext ⟨a, b⟩ ⟨c, d⟩
  have e1 := congrFun (congrFun hg a) c
  have e2 := congrFun (congrFun hgi d) b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at e1 e2 ⊢
  simp only [conjugation_matrix, Matrix.of_apply, map_mul, e1, e2, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = c <;> by_cases h2 : d = b <;> simp [h1, h2, eq_comm] <;> exact fun h => h2 h.symm

theorem rational_commutant_smul_mem (D : IsHypersurfacePresentation) (ω : transform_compatible D.n ℚ) (hω : ω ∈ W.matrix_sequence_congruence D) (t : ℚ) : t • ω ∈ W.matrix_sequence_congruence D := by
  have h : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  show ∀ z, t • ω * ad D.L ℚ z = ad D.L ℚ z * (t • ω)
  intro z; rw [Matrix.smul_mul, h z, Matrix.mul_smul]

theorem rational_commutant_conjugate_mem (D : IsHypersurfacePresentation) (γ : matrix_transformation_group D.n) (hγ : γ ∈ D.norm_kronecker_eq_mul 3) (ω : transform_compatible D.n ℚ) (hω : ω ∈ W.matrix_sequence_congruence D) :
    (Int.castRingHom ℚ).mapMatrix γ.1 * ω * (Int.castRingHom ℚ).mapMatrix (γ⁻¹).1 ∈ W.matrix_sequence_congruence D := by
  have h1 := adjoint_matrix_intertwines_1 D.L ℚ γ.1 (level_intertwines_ad_and_preserves_lattice D 3 γ hγ).1
  have h2 := adjoint_matrix_intertwines_1 D.L ℚ (γ⁻¹).1 (level_intertwines_ad_and_preserves_lattice D 3 γ⁻¹ (Subgroup.inv_mem _ hγ)).1
  have h_loc_10146 : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  set g := (Int.castRingHom ℚ).mapMatrix γ.1
  set gi := (Int.castRingHom ℚ).mapMatrix (γ⁻¹).1
  have h_loc_22757 : g * gi = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  show ∀ z, g * ω * gi * ad D.L ℚ z = ad D.L ℚ z * (g * ω * gi)
  intro z
  calc g * ω * gi * ad D.L ℚ z = g * ω * (gi * ad D.L ℚ z) := by rw [Matrix.mul_assoc]
    _ = g * ω * (ad D.L ℚ (gi *ᵥ z) * gi) := by rw [h2]
    _ = g * (ω * ad D.L ℚ (gi *ᵥ z)) * gi := by simp only [Matrix.mul_assoc]
    _ = g * (ad D.L ℚ (gi *ᵥ z) * ω) * gi := by rw [h_loc_10146]
    _ = (g * ad D.L ℚ (gi *ᵥ z)) * ω * gi := by simp only [Matrix.mul_assoc]
    _ = ad D.L ℚ (g *ᵥ (gi *ᵥ z)) * g * ω * gi := by rw [h1]
    _ = ad D.L ℚ z * (g * ω * gi) := by rw [Matrix.mulVec_mulVec, h_loc_22757, Matrix.one_mulVec]; simp only [Matrix.mul_assoc]

theorem group_commutes_with_rational_commutant (D : IsHypersurfacePresentation) (γ : matrix_transformation_group D.n) (hγ : γ ∈ D.norm_kronecker_eq_mul 3) (ω : transform_compatible D.n ℚ) (hω : ω ∈ W.matrix_sequence_congruence D) :
    (Int.castRingHom ℚ).mapMatrix γ.1 * ω = ω * (Int.castRingHom ℚ).mapMatrix γ.1 := by
  obtain ⟨d, hd, f, hf⟩ := exists_pos_nat_common_denominator (fun p : Fin D.n × Fin D.n => ω p.1 p.2)
  set Ω : transform_compatible D.n ℤ := Matrix.of fun i j => f (i, j) with h_arg_14319
  have h_mem_2487 : (Int.castRingHom ℚ).mapMatrix Ω = (d : ℚ) • ω := by
    ext i j; simp [Ω, hf, RingHom.mapMatrix_apply]
  set X : ℕ → transform_compatible D.n ℤ := fun k => (γ ^ k).1 * Ω * ((γ ^ k)⁻¹).1 with hX
  have h_loc_8274 : ∀ k, (Int.castRingHom ℚ).mapMatrix (X k) ∈ W.matrix_sequence_congruence D := by
    intro k
    have := rational_commutant_conjugate_mem D (γ ^ k) (Subgroup.pow_mem _ hγ k) _ (rational_commutant_smul_mem D ω hω d)
    rw [← h_mem_2487, ← map_mul, ← map_mul] at this
    exact this
  have trace_bound_of_entry_bounds : ∀ k, (X k * X k).trace = (Ω * Ω).trace := by
    intro k
    have hu : ((γ ^ k)⁻¹).1 * (γ ^ k).1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have e : X k * X k = (γ ^ k).1 * (Ω * Ω) * ((γ ^ k)⁻¹).1 := by
      simp only [X, Matrix.mul_assoc]; rw [← Matrix.mul_assoc ((γ ^ k)⁻¹).1 (γ ^ k).1, hu, Matrix.one_mul]
    rw [e, Matrix.trace_mul_comm ((γ ^ k).1 * (Ω * Ω)), ← Matrix.mul_assoc, hu, Matrix.one_mul]
  obtain ⟨K, hK0, hK⟩ := self_adjoint_entry_trace_bound _ D.mem.2
  have h_loc_17422 : ∀ k, (Int.castRingHom ℝ).mapMatrix (X k) =
      (Rat.castHom ℝ).mapMatrix ((Int.castRingHom ℚ).mapMatrix (X k)) := by
    intro k; ext i j; simp [RingHom.mapMatrix_apply]
  set has_normalized_inverse_data : ℕ := ⌈K * (1 + |((Ω * Ω).trace : ℝ)|)⌉₊
  have noe_100 : ∀ k i j, |X k i j| ≤ has_normalized_inverse_data := by
    intro k i j
    have hsa := form_self_adjoint_at_basepoint D _ (h_loc_8274 k)
    rw [← h_loc_17422] at hsa
    have h1 := hK _ hsa i j
    have h_loc_19622 : ((Int.castRingHom ℝ).mapMatrix (X k) * (Int.castRingHom ℝ).mapMatrix (X k)).trace =
        ((Ω * Ω).trace : ℝ) := by
      rw [← map_mul, ← trace_bound_of_entry_bounds k]; simp [Matrix.trace, RingHom.mapMatrix_apply]
    rw [h_loc_19622] at h1
    have h2 : |(X k i j : ℝ)| ≤ K * (1 + |((Ω * Ω).trace : ℝ)|) := by
      have e : ((Int.castRingHom ℝ).mapMatrix (X k)) i j = (X k i j : ℝ) := by simp [RingHom.mapMatrix_apply]
      rw [e] at h1
      exact h1.trans (by gcongr; exact le_abs_self _)
    have h3 : ((|X k i j| : ℤ) : ℝ) ≤ (has_normalized_inverse_data : ℝ) := by rw [Int.cast_abs]; exact h2.trans (Nat.le_ceil _)
    exact_mod_cast h3
  have hS : (Set.range (fun g : Fin D.n → Fin D.n → Finset.Icc (-(has_normalized_inverse_data : ℤ)) has_normalized_inverse_data =>
      (Matrix.of fun i j => (g i j : ℤ) : transform_compatible D.n ℤ))).Finite := Set.finite_range _
  obtain ⟨a, b, hab, he⟩ := hS.exists_lt_map_eq_of_forall_mem (f := X)
    (fun k => Set.mem_range.mpr ⟨fun i j => ⟨X k i j, Finset.mem_Icc.mpr (abs_le.mp (noe_100 k i j))⟩, by ext; simp⟩)
  have hu1 : ((γ ^ a)⁻¹).1 * (γ ^ a).1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hu2 : (γ ^ a).1 * ((γ ^ a)⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hXm : X (b - a) = Ω := by
    have hb : γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add]; congr 1; omega
    have e : X b = (γ ^ a).1 * X (b - a) * ((γ ^ a)⁻¹).1 := by
      simp only [X, hb, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    have h_loc_2332 : X a = (γ ^ a).1 * Ω * ((γ ^ a)⁻¹).1 := rfl
    rw [← he, h_loc_2332] at e
    calc X (b - a) = ((γ ^ a)⁻¹).1 * ((γ ^ a).1 * X (b - a) * ((γ ^ a)⁻¹).1) * (γ ^ a).1 := by
          simp only [Matrix.mul_assoc]; rw [hu1, Matrix.mul_one, ← Matrix.mul_assoc, hu1, Matrix.one_mul]
      _ = ((γ ^ a)⁻¹).1 * ((γ ^ a).1 * Ω * ((γ ^ a)⁻¹).1) * (γ ^ a).1 := by rw [← e]
      _ = Ω := by simp only [Matrix.mul_assoc]; rw [hu1, Matrix.mul_one, ← Matrix.mul_assoc, hu1, Matrix.one_mul]
  have hper : conjugation_matrix γ.1 (γ⁻¹).1 ^ (b - a) *ᵥ matrix_entry_function Ω = matrix_entry_function Ω := by
    rw [conjugation_pow_mul_vec, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow]
    have : (γ ^ (b - a)).1 * Ω * ((γ ^ (b - a))⁻¹).1 = X (b - a) := rfl
    rw [this, hXm]
  have hfix := fixed_of_periodic_mod_three_1 _ (conjugation_matrix_mod_three _ _ (level_intertwines_ad_and_preserves_lattice D 3 γ hγ).2 (level_intertwines_ad_and_preserves_lattice D 3 γ⁻¹ (Subgroup.inv_mem _ hγ)).2)
    _ (b - a) (by omega) hper
  rw [vectorize_conjugation] at hfix
  have hc : γ.1 * Ω * (γ⁻¹).1 = Ω := by ext i j; exact congrFun hfix (i, j)
  have nor_101 : γ.1 * Ω = Ω * γ.1 := by
    calc γ.1 * Ω = γ.1 * Ω * ((γ⁻¹).1 * γ.1) := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
      _ = Ω * γ.1 := by rw [← Matrix.mul_assoc, hc]
  have := congrArg (Int.castRingHom ℚ).mapMatrix nor_101
  rw [map_mul, map_mul, h_mem_2487, Matrix.mul_smul, Matrix.smul_mul] at this
  exact smul_right_injective _ (by exact_mod_cast hd.ne' : (d : ℚ) ≠ 0) this
end h_arg_5145

section main
variable {l : ℕ} [Fact l.Prime]

theorem matrix_congruent_of_dvd {n : ℕ} (N M : ℕ) (h : N ∣ M) (A B : transform_compatible n ℤ) (hA : ConjugatePeriodLattice M A B) : ConjugatePeriodLattice N A B :=
  fun i j => dvd_trans (Int.natCast_dvd_natCast.mpr h) (hA i j)

theorem integer_matrix_cast_comp {n : ℕ} (j : ℕ) (A : transform_compatible n ℤ) :
    (padic_reduction l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix A) =
      ((padic_reduction l j).comp (Int.castRingHom ℤ_[l])).mapMatrix A := by
  ext a b; rfl

theorem matrix_congruent_inv {n : ℕ} (N : ℕ) (A B : matrix_transformation_group n) (h : ConjugatePeriodLattice N A.1 B.1) : ConjugatePeriodLattice N (A⁻¹).1 (B⁻¹).1 := by
  rw [matrix_congruent_iff_map_zmod_eq] at *
  have hA : (Int.castRingHom (ZMod N)).mapMatrix (A⁻¹).1 * (Int.castRingHom (ZMod N)).mapMatrix A.1 = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hB : (Int.castRingHom (ZMod N)).mapMatrix B.1 * (Int.castRingHom (ZMod N)).mapMatrix (B⁻¹).1 = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  calc (Int.castRingHom (ZMod N)).mapMatrix (A⁻¹).1 = (Int.castRingHom (ZMod N)).mapMatrix (A⁻¹).1 *
        ((Int.castRingHom (ZMod N)).mapMatrix B.1 * (Int.castRingHom (ZMod N)).mapMatrix (B⁻¹).1) := by rw [hB, mul_one]
    _ = _ := by rw [← h, ← mul_assoc, hA, one_mul]

theorem complex_integer_matrix_apply {n : ℕ} (A : transform_compatible n ℤ) (a b : Fin n) : (E.complex_linear_map_of_rational (l := l) (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A)) a b = ((A a b : ℤ) : ℚ_[l]) := by
  simp [E.complex_linear_map_of_rational, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le]

theorem complexify_int_matrix {n : ℕ} (A : transform_compatible n ℤ) : E.complex_linear_map_of_rational (l := l) (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A) = (Int.castRingHom ℚ_[l]).mapMatrix A := by
  ext a b; rw [complex_integer_matrix_apply]; simp [RingHom.mapMatrix_apply]

theorem complex_integer_matrix_degree {n : ℕ} (A : transform_compatible n ℤ) : recursive_degree_bound_1 1 (E.complex_linear_map_of_rational (l := l) (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A)) := fun a b => by
  rw [complex_integer_matrix_apply]; exact Padic.norm_int_le_one _

theorem padic_norm_other_prime (p : ℕ) (hp : p.Prime) (hl : l ≠ p) : ‖(p : ℚ_[l])‖ = 1 := by
  have e : ‖(p : ℚ_[l])‖ = ‖((p : ℤ) : ℤ_[l])‖ := by rw [PadicInt.norm_def]; push_cast; rfl
  have h1 : ‖((p : ℤ) : ℤ_[l])‖ ≤ 1 := PadicInt.norm_le_one _
  have h2 : ¬ ‖((p : ℤ) : ℤ_[l])‖ < 1 := by
    rw [PadicInt.norm_int_lt_one_iff_dvd]
    intro h
    have : l ∣ p := by exact_mod_cast h
    exact hl ((Nat.prime_dvd_prime_iff_eq (Fact.out) hp).mp this)
  rw [e]; linarith [not_lt.mp h2]

theorem vector_zero_of_geometric_bounds {n : ℕ} (V : complex_coordinate_condition n ℚ_[l]) (C : ℝ) (h : ∀ j : ℕ, ∀ i, ‖V i‖ ≤ C * (l : ℝ) ^ (-(j : ℤ))) : V = 0 := by
  funext i
  have ht : Filter.Tendsto (fun j : ℕ => C * ((l : ℝ)⁻¹) ^ j) Filter.atTop (nhds (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ one_lt_prime_cast)).const_mul C
  rw [mul_zero] at ht
  have hb : ∀ j : ℕ, ‖V i‖ ≤ C * ((l : ℝ)⁻¹) ^ j := fun j => by
    have := h j i; rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hb)

theorem degree_bound_sub_swap {n : ℕ} (X Y : transform_compatible n ℚ_[l]) (ε : ℝ) (h : recursive_degree_bound_1 ε (X - Y)) : recursive_degree_bound_1 ε (Y - X) := fun a b => by
  rw [show (Y - X) a b = -((X - Y) a b) by simp, norm_neg]; exact h a b

theorem padic_linear_map_difference_bound {n : ℕ} (p N : ℕ) (mat_106 : ‖(p : ℚ_[l])‖ = 1) (X Y : transform_compatible n ℚ) (h : multivariate_polynomial_analytic_hypothesis.Eqv p N X Y) :
    recursive_degree_bound_1 ‖(N : ℚ_[l])‖ (E.complex_linear_map_of_rational (l := l) X - E.complex_linear_map_of_rational (l := l) Y) := by
  obtain ⟨j', A, hA⟩ := h
  intro a b
  have h1 := congrFun (congrFun hA a) b
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, smul_eq_mul] at h1
  have h2 := congrArg (Rat.cast : ℚ → ℚ_[l]) h1
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast] at h2
  have hz : ((multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A a b : ℚ) : ℚ_[l]) = ((A a b : ℤ) : ℚ_[l]) := by simp [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le]
  rw [hz] at h2
  have hn := congrArg norm h2
  rw [norm_mul, norm_mul, norm_pow, mat_106, one_pow, one_mul] at hn
  show ‖((X a b : ℚ) : ℚ_[l]) - ((Y a b : ℚ) : ℚ_[l])‖ ≤ _
  rw [hn]; exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)

theorem number_field_valuation_estimate_3 : frobenius_intertwining_matrix_criterion := by
  intro D C k y R σ p v r₀ γ c block_sum_equiv e x w 𝔱 δ₀ δ hp hγ hL l _ hl
  have hpp : p.Prime := v.hp.1
  have hlo_200 : 0 < l := (Fact.out : l.Prime).pos
  have h_loc_24748 : ∀ j : ℕ, multivariate_polynomial_analytic_hypothesis.Ari_100 p (3 * l ^ j) := fun j =>
    ⟨Nat.mul_pos (by norm_num) (pow_pos hlo_200 j), dvd_mul_right 3 _,
      Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_primes Nat.prime_three hpp).mpr (by omega),
        Nat.Coprime.pow_left j ((Nat.coprime_primes (Fact.out) hpp).mpr hl)⟩⟩
  have h_loc_17015 : ∀ j j', j ≤ j' → 3 * l ^ j ∣ 3 * l ^ j' := fun j j' h => mul_dvd_mul_left 3 (pow_dvd_pow l h)
  have h_le_7797 := hL.cyclotomic_exponents_compatible
  have h_loc_9611 : ∀ M, multivariate_polynomial_analytic_hypothesis.Ari_100 p M → w M ∈ D.norm_kronecker_eq_mul 3 := fun M hM => (h_le_7797 M hM).1
  have hcmp : ∀ j j', j ≤ j' → ConjugatePeriodLattice (l ^ j) (w (3 * l ^ j)).1 (w (3 * l ^ j')).1 := fun j j' h =>
    matrix_congruent_of_dvd (l ^ j) (3 * l ^ j) (dvd_mul_left _ _) _ _ ((h_le_7797 _ (h_loc_24748 j)).2 _ (h_loc_24748 j') (h_loc_17015 j j' h))
  obtain ⟨Z, int_109⟩ := exists_padic_matrix_lift (l := l) (fun j => (w (3 * l ^ j)).1) hcmp
  obtain ⟨satisfies_polynomial_system_1, h_loc_5685⟩ := exists_padic_matrix_lift (l := l) (fun j => ((w (3 * l ^ j))⁻¹).1) (fun j j' h => matrix_congruent_inv _ _ _ (hcmp j j' h))
  have h_loc_14442 : Z * satisfies_polynomial_system_1 = 1 := by
    apply matrix_map_injective_1; intro j
    rw [map_mul, int_109 j, h_loc_5685 j, ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, map_one]
  have h_loc_11456 : satisfies_polynomial_system_1 * Z = 1 := mul_eq_one_comm.mp h_loc_14442
  set wronskian_linear_combination_eventually : transform_compatible D.n ℚ_[l] := (PadicInt.Coe.ringHom).mapMatrix Z with h_loc_14994
  set h_loc_24067 : transform_compatible D.n ℚ_[l] := (PadicInt.Coe.ringHom).mapMatrix satisfies_polynomial_system_1 with h_arg_11072
  have h_loc_14036 : wronskian_linear_combination_eventually * h_loc_24067 = 1 := by rw [h_loc_14994, h_arg_11072, ← map_mul, h_loc_14442, map_one]
  have h_loc_11863 : h_loc_24067 * wronskian_linear_combination_eventually = 1 := by rw [h_loc_14994, h_arg_11072, ← map_mul, h_loc_11456, map_one]
  have h_loc_18538 : ∀ a b, wronskian_linear_combination_eventually a b = ((Z a b : ℤ_[l]) : ℚ_[l]) := fun a b => rfl
  have polynomial_condition_6 : recursive_degree_bound_1 1 wronskian_linear_combination_eventually := fun a b => by rw [h_loc_18538, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _
  have h_loc_15843 : ∀ M, multivariate_polynomial_analytic_hypothesis.Ari_100 p M → recursive_degree_bound_1 ‖(M : ℚ_[l])‖ (wronskian_linear_combination_eventually - E.complex_linear_map_of_rational (l := l) (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (w M).1)) := by
    intro M hM
    obtain ⟨e', -, hle, hnorm⟩ := exists_prime_power_norm_bound (l := l) M hM.1
    have hM' : multivariate_polynomial_analytic_hypothesis.Ari_100 p (M * (3 * l ^ e')) := ⟨Nat.mul_pos hM.1 (h_loc_24748 e').1, dvd_mul_of_dvd_left hM.2.1 _,
      Nat.coprime_mul_iff_left.mpr ⟨hM.2.2, (h_loc_24748 e').2.2⟩⟩
    intro a b
    have h_loc_576 : (wronskian_linear_combination_eventually - E.complex_linear_map_of_rational (l := l) (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (w M).1) : transform_compatible D.n ℚ_[l]) a b =
        ((Z a b - (((w M).1 a b : ℤ) : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) := by
      rw [Matrix.sub_apply, h_loc_18538, complex_integer_matrix_apply]; push_cast; rfl
    rw [h_loc_576]; apply hnorm
    have h1 : ‖Z a b - (((w (3 * l ^ e')).1 a b : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(e' : ℤ)) := by
      have := congrFun (congrFun (int_109 e') a) b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
      exact (residue_eq_iff_norm_sub_le e' _ _).mp this
    have h2 : ‖((((w (3 * l ^ e')).1 a b - (w M).1 a b : ℤ)) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(e' : ℤ)) := by
      rw [PadicInt.norm_int_le_pow_iff_dvd]
      have c1 := (h_le_7797 _ (h_loc_24748 e')).2 _ hM' (dvd_mul_left _ _) a b
      have c2 := (h_le_7797 _ hM).2 _ hM' (dvd_mul_right _ _) a b
      rw [Matrix.sub_apply] at c1 c2
      have d1 : (l : ℤ) ^ e' ∣ (w (3 * l ^ e')).1 a b - (w (M * (3 * l ^ e'))).1 a b :=
        dvd_trans (by push_cast; exact Dvd.intro_left _ rfl) c1
      have d2 : (l : ℤ) ^ e' ∣ (w M).1 a b - (w (M * (3 * l ^ e'))).1 a b :=
        dvd_trans (by exact_mod_cast hle) c2
      have := dvd_sub d1 d2
      rw [show (w (3 * l ^ e')).1 a b - (w (M * (3 * l ^ e'))).1 a b - ((w M).1 a b - (w (M * (3 * l ^ e'))).1 a b)
        = (w (3 * l ^ e')).1 a b - (w M).1 a b by ring] at this
      exact_mod_cast this
    have : Z a b - (((w M).1 a b : ℤ) : ℤ_[l]) = (Z a b - (((w (3 * l ^ e')).1 a b : ℤ) : ℤ_[l])) +
        ((((w (3 * l ^ e')).1 a b - (w M).1 a b : ℤ)) : ℤ_[l]) := by push_cast; ring
    rw [this]; exact (PadicInt.nonarchimedean _ _).trans (max_le h1 h2)
  have h_loc_19016 : ∀ i, matrix_index_condition_1 D.L ℤ_[l] Z i := by
    intro i; unfold matrix_index_condition_1
    apply matrix_map_injective_1; intro j
    rw [single_row_condition_iff, int_109 j, integer_matrix_cast_comp, ← single_row_condition_iff, ← integer_matrix_cast_comp, ← integer_matrix_cast_comp,
      (level_intertwines_ad_and_preserves_lattice D 3 _ (h_loc_9611 _ (h_loc_24748 j))).1]
  have h_le_8262 : local_bracket_compatibility D.L wronskian_linear_combination_eventually := by
    refine ⟨⟨⟨⟨wronskian_linear_combination_eventually, h_loc_24067, h_loc_14036, h_loc_11863⟩, rfl⟩, fun indexed_univariate_polynomial => ?_⟩, polynomial_condition_6, ?_⟩
    · apply intertwine_ad_of_bracket_preserving; intro i
      exact (single_row_condition_iff D.L PadicInt.Coe.ringHom _ i).mp (congrArg _ (h_loc_19016 i))
    · rw [Matrix.inv_eq_right_inv h_loc_14036]; intro a b
      show ‖((satisfies_polynomial_system_1 a b : ℤ_[l]) : ℚ_[l])‖ ≤ 1
      rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one _

  have h_loc_3778 : ∀ ω ∈ W.matrix_sequence_congruence D, wronskian_linear_combination_eventually * E.complex_linear_map_of_rational (l := l) ω = E.complex_linear_map_of_rational (l := l) ω * wronskian_linear_combination_eventually := by
    intro ω hω
    obtain ⟨d, hd, f, hf⟩ := exists_pos_nat_common_denominator (fun exists_coordinate_slice_degree_lt_three : Fin D.n × Fin D.n => ω exists_coordinate_slice_degree_lt_three.1 exists_coordinate_slice_degree_lt_three.2)
    set Ω : transform_compatible D.n ℤ := Matrix.of fun i j => f (i, j) with h_arg_14319
    have h_mem_2487 : (Int.castRingHom ℚ).mapMatrix Ω = (d : ℚ) • ω := by ext i j; simp [Ω, hf, RingHom.mapMatrix_apply]
    have hcomm : ∀ j, (w (3 * l ^ j)).1 * Ω = Ω * (w (3 * l ^ j)).1 := by
      intro j
      have h := group_commutes_with_rational_commutant D _ (h_loc_9611 _ (h_loc_24748 j)) ω hω
      apply Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
      show (Int.castRingHom ℚ).mapMatrix ((w (3 * l ^ j)).1 * Ω) = (Int.castRingHom ℚ).mapMatrix (Ω * (w (3 * l ^ j)).1)
      rw [map_mul, map_mul, h_mem_2487, Matrix.mul_smul, Matrix.smul_mul, h]
    have h_loc_12754 : Z * (Int.castRingHom ℤ_[l]).mapMatrix Ω = (Int.castRingHom ℤ_[l]).mapMatrix Ω * Z := by
      apply matrix_map_injective_1; intro j
      set q := (padic_reduction l j).mapMatrix (m := Fin D.n)
      set ci := (Int.castRingHom ℤ_[l]).mapMatrix (m := Fin D.n)
      calc q (Z * ci Ω) = q Z * q (ci Ω) := map_mul _ _ _
        _ = q (ci (w (3 * l ^ j)).1) * q (ci Ω) := by rw [int_109 j]
        _ = q (ci ((w (3 * l ^ j)).1 * Ω)) := by rw [map_mul ci, map_mul q]
        _ = q (ci (Ω * (w (3 * l ^ j)).1)) := by rw [hcomm j]
        _ = q (ci Ω) * q (ci (w (3 * l ^ j)).1) := by rw [map_mul ci, map_mul q]
        _ = q (ci Ω * Z) := by rw [map_mul q, int_109 j]
    have h_loc_12611 : (PadicInt.Coe.ringHom).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix Ω) = (d : ℚ_[l]) • E.complex_linear_map_of_rational (l := l) ω := by
      ext i j
      have h := congrArg (Rat.cast : ℚ → ℚ_[l]) (hf (i, j))
      push_cast at h
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, E.complex_linear_map_of_rational, smul_eq_mul, Ω, Matrix.of_apply]
      rw [← h]; rfl
    have := congrArg (PadicInt.Coe.ringHom).mapMatrix h_loc_12754
    rw [map_mul, map_mul, h_loc_12611, ← h_loc_14994, Matrix.mul_smul, Matrix.smul_mul] at this
    exact smul_right_injective _ (by exact_mod_cast hd.ne' : (d : ℚ_[l]) ≠ 0) this
  have hlim := R.lim σ γ hγ l
  have h_loc_9370 : recursive_degree_bound_1 1 (R.ϱ l σ) := hlim.1.2.1
  have h_loc_15541 : wronskian_linear_combination_eventually * E.complex_linear_map_of_rational (l := l) δ ^ e = R.ϱ l σ ^ (c * e) * wronskian_linear_combination_eventually := by
    set Δ := E.complex_linear_map_of_rational (l := l) δ ^ e with h_loc_24320
    set ϱ := R.ϱ l σ with h_arg_6095
    set K₀ : ℝ := 1 + ∑ a, ∑ b, ‖Δ a b‖ with h_arg_8071
    have h_loc_544 : 0 ≤ ∑ a, ∑ b, ‖Δ a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hK₀ : 1 ≤ K₀ := by linarith
    have hΔ : recursive_degree_bound_1 K₀ Δ := fun a b => by
      have h1 : ‖Δ a b‖ ≤ ∑ b', ‖Δ a b'‖ :=
        Finset.single_le_sum (f := fun b' => ‖Δ a b'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
      have h2 : ∑ b', ‖Δ a b'‖ ≤ ∑ a', ∑ b', ‖Δ a' b'‖ := Finset.single_le_sum (f := fun a' => ∑ b', ‖Δ a' b'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
      linarith
    apply sub_eq_zero.mp
    apply matrix_zero_of_geometric_bounds _ K₀; intro j
    have hN : 0 < 3 * l ^ j := (h_loc_24748 j).1
    have hε := padic_norm_three_mul_pow_le (l := l) j
    have hε0 : 0 ≤ ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ := norm_nonneg _
    have hlj : 0 ≤ (l : ℝ) ^ (-(j : ℤ)) := by positivity
    set ε := ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ with h_arg_3884
    set w' := E.complex_linear_map_of_rational (l := l) (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (w (3 * l ^ j)).1) with h_arg_11535
    set g' := E.complex_linear_map_of_rational (l := l) (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (γ (3 * l ^ j))) with h_arg_9642
    have hW' : recursive_degree_bound_1 ε (wronskian_linear_combination_eventually - w') := h_loc_15843 _ (h_loc_24748 j)
    have hg' : recursive_degree_bound_1 ε (ϱ - g') := hlim.2 _ hN
    have hw1 : recursive_degree_bound_1 1 w' := complex_integer_matrix_degree _
    have hg1 : recursive_degree_bound_1 1 g' := complex_integer_matrix_degree _
    have hX : w' * Δ = E.complex_linear_map_of_rational (l := l) (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (w (3 * l ^ j)).1 * δ ^ e) := by
      show (Rat.castHom ℚ_[l]).mapMatrix _ * (Rat.castHom ℚ_[l]).mapMatrix δ ^ e = (Rat.castHom ℚ_[l]).mapMatrix _
      rw [map_mul, map_pow]
    have hY : g' ^ (c * e) * w' = E.complex_linear_map_of_rational (l := l) (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (γ (3 * l ^ j) ^ (c * e) * (w (3 * l ^ j)).1)) := by
      show ((Rat.castHom ℚ_[l]).mapMatrix ((Int.castRingHom ℚ).mapMatrix _)) ^ (c * e) *
          (Rat.castHom ℚ_[l]).mapMatrix ((Int.castRingHom ℚ).mapMatrix _) =
        (Rat.castHom ℚ_[l]).mapMatrix ((Int.castRingHom ℚ).mapMatrix _)
      rw [map_mul, map_mul, map_pow, map_pow]
    have h_loc_5482 : recursive_degree_bound_1 ε (w' * Δ - g' ^ (c * e) * w') := by
      rw [hX, hY]; exact padic_linear_map_difference_bound p _ (padic_norm_other_prime p hpp hl) _ _ (hL.frob.2.2.2.2.2.2.2 _ (h_loc_24748 j))
    have finite_prime_condition_of_max_valuation_diff : wronskian_linear_combination_eventually * Δ - ϱ ^ (c * e) * wronskian_linear_combination_eventually = (wronskian_linear_combination_eventually - w') * Δ + (w' * Δ - g' ^ (c * e) * w') +
        (g' ^ (c * e) - ϱ ^ (c * e)) * w' + ϱ ^ (c * e) * (w' - wronskian_linear_combination_eventually) := by noncomm_ring
    rw [finite_prime_condition_of_max_valuation_diff]
    have evr_100 := matrix_bound_mul _ _ _ _ hε0 (by linarith) hW' hΔ
    have def_100 := matrix_bound_mul _ _ _ _ hε0 zero_le_one
      (matrix_bound_sub_powers g' ϱ ε hε0 hg1 h_loc_9370 (degree_bound_sub_swap _ _ _ hg') (c * e)) hw1
    have par_102 := matrix_bound_mul _ _ _ _ zero_le_one hε0 (degree_bound_pow ϱ h_loc_9370 (c * e)) (degree_bound_sub_swap _ _ _ hW')
    have szp_100 := degree_bound_add_max _ _ _ _ (degree_bound_add_max _ _ _ _ (degree_bound_add_max _ _ _ _ evr_100 h_loc_5482) def_100) par_102
    apply matrix_bound_mono_1 _ _ _ _ szp_100
    simp only [mul_one, one_mul]
    have t1 : ε * K₀ ≤ K₀ * (l : ℝ) ^ (-(j : ℤ)) := by nlinarith
    have t2 : ε ≤ K₀ * (l : ℝ) ^ (-(j : ℤ)) := by nlinarith
    exact max_le (max_le (max_le t1 t2) t2) t2
  have h_loc_20120 : ∀ a ∈ 𝔱, R.ϱ l σ *ᵥ wronskian_linear_combination_eventually *ᵥ indexed_polynomial_row.coordinate_lift_mul_vec (l := l) a = wronskian_linear_combination_eventually *ᵥ indexed_polynomial_row.coordinate_lift_mul_vec (l := l) a := by
    intro a ha
    obtain ⟨d, hd, f, hf⟩ := exists_pos_nat_common_denominator a
    have hcf : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero f = (d : ℚ) • a := by funext i; simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, hf]
    have hca : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero f ∈ 𝔱 := by rw [hcf]; exact Submodule.smul_mem _ _ ha
    set u : complex_coordinate_condition D.n ℚ_[l] := indexed_polynomial_row.coordinate_lift_mul_vec (l := l) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero f) with h_arg_9824
    have hu : u = (d : ℚ_[l]) • indexed_polynomial_row.coordinate_lift_mul_vec (l := l) a := by
      funext i; simp [u, indexed_polynomial_row.coordinate_lift_mul_vec, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, hf]
    have hui : u = (Int.castRingHom ℚ_[l]) ∘ f := by funext i; simp [u, indexed_polynomial_row.coordinate_lift_mul_vec, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
    have hu1 : ∀ i, ‖u i‖ ≤ 1 := fun i => by rw [hui]; exact Padic.norm_int_le_one _
    have hV : R.ϱ l σ *ᵥ (wronskian_linear_combination_eventually *ᵥ u) - wronskian_linear_combination_eventually *ᵥ u = 0 := by
      apply vector_zero_of_geometric_bounds _ 1; intro j
      have hN : 0 < 3 * l ^ j := (h_loc_24748 j).1
      have hε := padic_norm_three_mul_pow_le (l := l) j
      have hε0 : 0 ≤ ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ := norm_nonneg _
      set ε := ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ with h_arg_3884
      set w' := E.complex_linear_map_of_rational (l := l) (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (w (3 * l ^ j)).1) with h_arg_11535
      set g' := E.complex_linear_map_of_rational (l := l) (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (γ (3 * l ^ j))) with h_arg_9642
      have hW' : recursive_degree_bound_1 ε (wronskian_linear_combination_eventually - w') := h_loc_15843 _ (h_loc_24748 j)
      have hg' : recursive_degree_bound_1 ε (R.ϱ l σ - g') := hlim.2 _ hN
      have hw1 : recursive_degree_bound_1 1 w' := complex_integer_matrix_degree _
      have integral_polynomial_hypothesis_of_aux_conditions : R.ϱ l σ *ᵥ (wronskian_linear_combination_eventually *ᵥ u) - wronskian_linear_combination_eventually *ᵥ u = R.ϱ l σ *ᵥ ((wronskian_linear_combination_eventually - w') *ᵥ u) + (R.ϱ l σ - g') *ᵥ (w' *ᵥ u) +
          (g' *ᵥ (w' *ᵥ u) - w' *ᵥ u) + (w' - wronskian_linear_combination_eventually) *ᵥ u := by
        simp only [Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
      have hint : g' *ᵥ (w' *ᵥ u) - w' *ᵥ u = (Int.castRingHom ℚ_[l]) ∘
          (γ (3 * l ^ j) *ᵥ (w (3 * l ^ j)).1 *ᵥ f - (w (3 * l ^ j)).1 *ᵥ f) := by
        rw [h_arg_9642, h_arg_11535, complexify_int_matrix, complexify_int_matrix, hui, ← ring_hom_comp_mul_vec_1, ← ring_hom_comp_mul_vec_1]
        funext i; simp
      intro i
      rw [integral_polynomial_hypothesis_of_aux_conditions]
      have t1 := norm_mul_vec_apply_le _ _ _ _ zero_le_one (mul_nonneg hε0 zero_le_one) h_loc_9370
        (norm_mul_vec_apply_le _ _ _ _ hε0 zero_le_one hW' hu1) i
      have t2 := norm_mul_vec_apply_le _ _ _ _ hε0 (mul_nonneg zero_le_one zero_le_one) hg'
        (norm_mul_vec_apply_le _ _ _ _ zero_le_one zero_le_one hw1 hu1) i
      have matrix_submodule_bound_combined : ‖(g' *ᵥ (w' *ᵥ u) - w' *ᵥ u) i‖ ≤ ε := by
        rw [hint]
        obtain ⟨t, ht⟩ := hL.fix _ (h_loc_24748 j) f hca i
        simp only [Function.comp_apply, Pi.sub_apply] at ht ⊢
        rw [ht, map_mul, norm_mul]
        exact mul_le_of_le_one_right hε0 (by simpa using Padic.norm_int_le_one (p := l) t)
      have integral_base_of_positive_level := norm_mul_vec_apply_le _ _ _ _ hε0 zero_le_one (degree_bound_sub_swap _ _ _ hW') hu1 i
      simp only [Pi.add_apply]
      refine (Padic.nonarchimedean _ _).trans (max_le ((Padic.nonarchimedean _ _).trans (max_le
        ((Padic.nonarchimedean _ _).trans (max_le ?_ ?_)) ?_)) ?_)
      · linarith
      · linarith
      · linarith
      · linarith
    rw [hu, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_sub] at hV
    exact sub_eq_zero.mp ((smul_eq_zero.mp hV).resolve_left (by exact_mod_cast hd.ne'))
  exact ⟨wronskian_linear_combination_eventually, h_loc_15843, h_le_8262, h_loc_3778, h_loc_15541, h_loc_20120⟩
end main

end finite_scale_index.integral_polynomial_hypothesis
