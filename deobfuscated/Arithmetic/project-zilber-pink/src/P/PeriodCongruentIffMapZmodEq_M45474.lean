import Mathlib
import P.EquivariantDomainMap_M96860
import P.SiegelZilberPinkHeightBound_M91952
import P.HeightBoundReduction_M84747

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Matrix IsHypersurfacePresentation
open Top (BoundedLieFiltration)


theorem period_congruent_iff_map_zmod_eq {n N : ℕ} {A B : transform_compatible n ℤ} :
    ConjugatePeriodLattice N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  constructor
  · intro h
    ext i j
    have := h i j
    rw [Matrix.sub_apply] at this
    simpa [RingHom.mapMatrix_apply] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (dvd_sub_comm.1 this)
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    rw [Matrix.sub_apply]
    exact dvd_sub_comm.1 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this)

theorem eq_zero_of_mul_eq_zero_det_ne_zero_1 {n : ℕ} {X S : transform_compatible n ℤ} (h : X * S = 0) (d : S.det ≠ 0) : X = 0 := by
  have e : X * (S * S.adjugate) = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at e
  ext i j
  have := congrFun (congrFun e i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_eq_zero] at this
  exact this.resolve_left d

theorem eq_zero_of_prime_pow_congruent {n : ℕ} (X : transform_compatible n ℤ) (p : ℕ) (hp : p.Prime) (h3 : ConjugatePeriodLattice 3 X 0) (h : (X + 1) ^ p = 1) : X = 0 := by
  set φ := (Int.castRingHom (ZMod 3)).mapMatrix (m := Fin n)
  have hX : φ X = 0 := by rw [← map_zero φ]; exact period_congruent_iff_map_zmod_eq.1 h3
  by_cases projection_eq_of_bracket_eq_zero : p = 3
  · subst projection_eq_of_bracket_eq_zero
    obtain ⟨B, rfl⟩ : ∃ B : transform_compatible n ℤ, X = (3 : ℤ) • B := ⟨Matrix.of fun i j => X i j / 3, by
      ext i j
      have := h3 i j
      rw [Matrix.sub_apply, Matrix.zero_apply, sub_zero] at this
      have h' : (3 : ℤ) ∣ X i j := by exact_mod_cast this
      simpa using (Int.mul_ediv_cancel' h').symm⟩
    have e : (9 : ℤ) • (B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2)) = 0 := by
      rw [← sub_eq_zero.2 h]
      noncomm_ring
    have e' : B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) = 0 := by
      ext i j
      have := congrFun (congrFun e i) j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_eq_zero] at this
      simpa using this
    have hB : B = 0 := by
      refine eq_zero_of_mul_eq_zero_det_ne_zero_1 e' fun d => ?_
      have : φ (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) = 1 := by
        have unit_equation_ratio_height_le : ∀ M : transform_compatible n (ZMod 3), (3 : ℤ) • M = 0 := fun M => by
          ext i j
          simp only [Matrix.smul_apply, Matrix.zero_apply, zsmul_eq_mul]
          rw [show ((3 : ℤ) : ZMod 3) = 0 from rfl, zero_mul]
        simp only [map_add, map_one, map_zsmul, map_pow, unit_equation_ratio_height_le, add_zero]
      have d' := congrArg (Int.castRingHom (ZMod 3)) d
      rw [RingHom.map_det, this, Matrix.det_one, map_zero] at d'
      exact one_ne_zero d'
    simp [hB]
  · let S : transform_compatible n ℤ := ∑ m ∈ Finset.range p, X ^ m * ((p.choose (m + 1) : ℕ) : transform_compatible n ℤ)
    have hS : X * S = 0 := by
      have e := (Commute.one_right X).add_pow p
      rw [Finset.sum_range_succ'] at e
      simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, h] at e
      have e2 : ∑ m ∈ Finset.range p, X ^ (m + 1) * ((p.choose (m + 1) : ℕ) : transform_compatible n ℤ) = 0 := by
        simpa using e.symm
      rw [← e2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_succ', Matrix.mul_assoc]
    refine eq_zero_of_mul_eq_zero_det_ne_zero_1 hS fun d => ?_
    have h_loc_13001 : φ S = ((p : ℕ) : transform_compatible n (ZMod 3)) := by
      simp only [S, map_sum, map_mul, map_pow, map_natCast, hX]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [zero_pow hb]
      · intro h0; exact absurd (Finset.mem_range.2 hp.pos) h0
    have d' := congrArg (Int.castRingHom (ZMod 3)) d
    rw [RingHom.map_det, h_loc_13001, map_zero, ← Matrix.diagonal_natCast, Matrix.det_diagonal, Finset.prod_const] at d'
    have : ((p : ℕ) : ZMod 3) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h_loc_11285
      exact projection_eq_of_bracket_eq_zero ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h_loc_11285).symm
    exact pow_ne_zero _ this d'

theorem eq_one_of_finite_order_congruent {n : ℕ} (γ : GL (Fin n) ℤ) (h3 : ConjugatePeriodLattice 3 γ.1 1) (hf : IsOfFinOrder γ) : γ = 1 := by
  by_contra eva_108
  have ho : orderOf γ ≠ 1 := fun h => eva_108 (orderOf_eq_one_iff.1 h)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd ho
  have hδ : orderOf (γ ^ (orderOf γ / p)) = p := orderOf_pow_orderOf_div hf.orderOf_pos.ne' hpd
  have curve_point_vanishing_of_fiber_hypotheses : ∀ k : ℕ, ConjugatePeriodLattice 3 (γ ^ k).1 1 := fun k => by
    rw [period_congruent_iff_map_zmod_eq, Units.val_pow_eq_pow_val, map_pow, period_congruent_iff_map_zmod_eq.1 h3, map_one, one_pow]
  have := eq_zero_of_prime_pow_congruent ((γ ^ (orderOf γ / p)).1 - 1) p hp (fun i j => by simpa using curve_point_vanishing_of_fiber_hypotheses _ i j)
    (by
      have hq := pow_orderOf_eq_one (γ ^ (orderOf γ / p))
      rw [hδ] at hq
      rw [sub_add_cancel, ← Units.val_pow_eq_pow_val, hq, Units.val_one])
  have h1 : γ ^ (orderOf γ / p) = 1 := Units.ext (by simpa [sub_eq_zero] using this)
  rw [h1, orderOf_one] at hδ
  exact hp.one_lt.ne hδ

theorem exists_pos_def_lower_bound {n : ℕ} (Q : transform_compatible n ℝ) (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : complex_coordinate_condition n ℝ, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ (Q *ᵥ x) := by
  set f : complex_coordinate_condition n ℝ → ℝ := fun x => x ⬝ᵥ (Q *ᵥ x) with hfd
  have hf : Continuous f := by fun_prop
  have hom : ∀ (a : ℝ) x, f (a • x) = a ^ 2 * f x := by
    intro a x; simp only [f, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  by_cases hS : (Metric.sphere (0 : complex_coordinate_condition n ℝ) 1).Nonempty
  · obtain ⟨x₀, hx₀, stable_subspace_of_commuting_span⟩ := (isCompact_sphere (0 : complex_coordinate_condition n ℝ) 1).exists_isMinOn hS hf.continuousOn
    have x0 : x₀ ≠ 0 := by rintro rfl; simp at hx₀
    have c0 : 0 < f x₀ := by simpa [f] using hQ.dotProduct_mulVec_pos x0
    refine ⟨f x₀, c0, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [f]
    · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hm := isMinOn_iff.1 stable_subspace_of_commuting_span (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
      rw [hom] at hm
      calc f x₀ * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * f x * ‖x‖ ^ 2 := by gcongr
        _ = f x := by field_simp
  · refine ⟨1, one_pos, fun x => ?_⟩
    have : x = 0 := by
      by_contra hx
      exact hS ⟨‖x‖⁻¹ • x, by simp [norm_smul, (norm_pos_iff.2 hx).ne']⟩
    subst this; simp [f]

theorem finite_integral_isometries {n : ℕ} (Q : transform_compatible n ℝ) (hQ : Q.PosDef) :
    {A : transform_compatible n ℤ | ∀ z : complex_coordinate_condition n ℝ, (A.map (Int.castRingHom ℝ) *ᵥ z) ⬝ᵥ (Q *ᵥ (A.map (Int.castRingHom ℝ) *ᵥ z)) =
      z ⬝ᵥ (Q *ᵥ z)}.Finite := by
  obtain ⟨c, c0, hc⟩ := exists_pos_def_lower_bound Q hQ
  set K : ℝ := ∑ j : Fin n, |(Pi.single j (1 : ℝ) : complex_coordinate_condition n ℝ) ⬝ᵥ (Q *ᵥ Pi.single j 1)| / c
  set B : ℤ := (⌈K⌉₊ : ℤ)
  refine (Set.finite_Icc (α := Fin n → Fin n → ℤ) (fun _ _ => -B) (fun _ _ => B)).subset fun (A : transform_compatible n ℤ) hA => ?_
  have norm_sq_mul_pow_le_sum_of_squares : ∀ i j, |A i j| ≤ B := by
    intro i j
    have hcol := hA (Pi.single j 1)
    rw [Matrix.mulVec_single_one] at hcol
    have h1 : c * ‖(A.map (Int.castRingHom ℝ)).col j‖ ^ 2 ≤ |(Pi.single j (1 : ℝ) : complex_coordinate_condition n ℝ) ⬝ᵥ (Q *ᵥ Pi.single j 1)| :=
      (hc _).trans (hcol.le.trans (le_abs_self _))
    have h2 : ‖(A.map (Int.castRingHom ℝ)).col j‖ ^ 2 ≤ K := by
      refine ((le_div_iff₀' c0).2 h1).trans ?_
      exact Finset.single_le_sum (f := fun j : Fin n => |(Pi.single j (1 : ℝ) : complex_coordinate_condition n ℝ) ⬝ᵥ (Q *ᵥ Pi.single j 1)| / c)
        (fun j _ => div_nonneg (abs_nonneg _) c0.le) (Finset.mem_univ j)
    have h3 : ((A i j : ℝ)) ^ 2 ≤ K := by
      refine le_trans ?_ h2
      have := norm_le_pi_norm ((A.map (Int.castRingHom ℝ)).col j) i
      simp only [Matrix.col_apply, Matrix.map_apply, eq_intCast, Real.norm_eq_abs] at this
      calc ((A i j : ℝ)) ^ 2 = |(A i j : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ _ := by gcongr
    have h4 : (|A i j| : ℝ) ≤ K := by
      rcases eq_or_ne (A i j) 0 with h0 | h0
      · rw [h0]; simp; exact le_trans (sq_nonneg _) (h0 ▸ h3)
      · have : (1 : ℝ) ≤ |(A i j : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        calc (|A i j| : ℝ) = |(A i j : ℝ)| := by push_cast; rfl
          _ ≤ |(A i j : ℝ)| ^ 2 := by nlinarith
          _ = (A i j : ℝ) ^ 2 := sq_abs _
          _ ≤ K := h3
    have : (|A i j| : ℝ) ≤ (B : ℝ) := h4.trans (by simp [B]; exact Nat.le_ceil K)
    exact_mod_cast this
  exact ⟨fun i j => (abs_le.1 (norm_sq_mul_pow_le_sum_of_squares i j)).1, fun i j => (abs_le.1 (norm_sq_mul_pow_le_sum_of_squares i j)).2⟩

theorem arithmetic_action_mul {n : ℕ} (a b : matrix_transformation_group n) (y : complex_coordinate_condition n ℝ) : arithmeticAction_1 (a * b) y = arithmeticAction_1 a (arithmeticAction_1 b y) := by
  show ((a.1 * b.1).map (Int.castRingHom ℝ)) *ᵥ y = (a.1.map (Int.castRingHom ℝ)) *ᵥ ((b.1.map (Int.castRingHom ℝ)) *ᵥ y)
  rw [Matrix.map_mul, Matrix.mulVec_mulVec]

theorem one_arithmetic_action {n : ℕ} (y : complex_coordinate_condition n ℝ) : arithmeticAction_1 (1 : matrix_transformation_group n) y = y := by
  show ((1 : transform_compatible n ℤ).map (Int.castRingHom ℝ)) *ᵥ y = y
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem real_matrix_condition_one {n : ℕ} {L : IntegralLieBracket n} {J₀ : complex_coordinate_condition n ℝ} : real_matrix_condition L J₀ 1 := by
  refine ⟨fun x => by simp, ?_⟩
  rw [show arithmeticAction_1 (1 : matrix_transformation_group n) = id from funext one_arithmetic_action, Set.image_id]

theorem real_matrix_condition_mul {n : ℕ} {L : IntegralLieBracket n} {J₀ : complex_coordinate_condition n ℝ} {a b : matrix_transformation_group n} (ha : real_matrix_condition L J₀ a) (hb : real_matrix_condition L J₀ b) :
    real_matrix_condition L J₀ (a * b) := by
  refine ⟨fun x => ?_, ?_⟩
  · show a.1 * b.1 * ad L ℤ x = ad L ℤ ((a.1 * b.1) *ᵥ x) * (a.1 * b.1)
    calc a.1 * b.1 * ad L ℤ x = a.1 * (b.1 * ad L ℤ x) := Matrix.mul_assoc _ _ _
      _ = a.1 * (ad L ℤ (b.1 *ᵥ x) * b.1) := by rw [hb.1]
      _ = (a.1 * ad L ℤ (b.1 *ᵥ x)) * b.1 := (Matrix.mul_assoc _ _ _).symm
      _ = (ad L ℤ (a.1 *ᵥ (b.1 *ᵥ x)) * a.1) * b.1 := by rw [ha.1]
      _ = ad L ℤ ((a.1 * b.1) *ᵥ x) * (a.1 * b.1) := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rw [show arithmeticAction_1 (a * b) = arithmeticAction_1 a ∘ arithmeticAction_1 b from funext (arithmetic_action_mul a b), Set.image_comp, hb.2, ha.2]

theorem real_matrix_condition_inv {n : ℕ} {L : IntegralLieBracket n} {J₀ : complex_coordinate_condition n ℝ} {a : matrix_transformation_group n} (ha : real_matrix_condition L J₀ a) : real_matrix_condition L J₀ a⁻¹ := by
  refine ⟨fun x => ?_, ?_⟩
  · have e := ha.1 ((a⁻¹ : matrix_transformation_group n).1 *ᵥ x)
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at e
    calc (a⁻¹ : matrix_transformation_group n).1 * ad L ℤ x = (a⁻¹ : matrix_transformation_group n).1 * ad L ℤ x * (a.1 * (a⁻¹ : matrix_transformation_group n).1) := by
          rw [Units.mul_inv, Matrix.mul_one]
      _ = (a⁻¹ : matrix_transformation_group n).1 * (ad L ℤ x * a.1) * (a⁻¹ : matrix_transformation_group n).1 := by simp only [Matrix.mul_assoc]
      _ = (a⁻¹ : matrix_transformation_group n).1 * (a.1 * ad L ℤ ((a⁻¹ : matrix_transformation_group n).1 *ᵥ x)) * (a⁻¹ : matrix_transformation_group n).1 := by rw [e]
      _ = ad L ℤ ((a⁻¹ : matrix_transformation_group n).1 *ᵥ x) * (a⁻¹ : matrix_transformation_group n).1 := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← ha.2] at hw
      obtain ⟨v, wed_100, rfl⟩ := hw
      rwa [← arithmetic_action_mul, inv_mul_cancel, one_arithmetic_action]
    · intro hz
      refine ⟨arithmeticAction_1 a z, ?_, ?_⟩
      · rw [← ha.2]; exact ⟨z, hz, rfl⟩
      · rw [← arithmetic_action_mul, inv_mul_cancel, one_arithmetic_action]

theorem congruent_one_mul_1 {n N : ℕ} {A B : transform_compatible n ℤ} (ha : ConjugatePeriodLattice N A 1) (hb : ConjugatePeriodLattice N B 1) : ConjugatePeriodLattice N (A * B) 1 :=
  period_congruent_iff_map_zmod_eq.2 (by rw [map_mul, period_congruent_iff_map_zmod_eq.1 ha, period_congruent_iff_map_zmod_eq.1 hb, map_one, one_mul])

theorem conjugate_lattice_of_dvd {n M M' : ℕ} {A B : transform_compatible n ℤ} (hd : M ∣ M') (h : ConjugatePeriodLattice M' A B) : ConjugatePeriodLattice M A B :=
  fun i j => dvd_trans (Int.natCast_dvd_natCast.2 hd) (h i j)

theorem level_matrix_congruence {D : IsHypersurfacePresentation} {M : ℕ} {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul M) : real_matrix_condition D.L D.y₀ γ ∧ ConjugatePeriodLattice M γ.1 1 := by
  have h' : γ ∈ Subgroup.closure {γ : matrix_transformation_group D.n | real_matrix_condition D.L D.y₀ γ ∧ ConjugatePeriodLattice M γ.1 1} := h
  clear h
  induction h' using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨real_matrix_condition_one, fun i j => by simp⟩
  | mul x y _ _ hx hy => exact ⟨real_matrix_condition_mul hx.1 hy.1, congruent_one_mul_1 hx.2 hy.2⟩
  | inv x _ hx =>
    refine ⟨real_matrix_condition_inv hx.1, period_congruent_iff_map_zmod_eq.2 ?_⟩
    calc (Int.castRingHom (ZMod M)).mapMatrix (x⁻¹ : matrix_transformation_group D.n).1
        = (Int.castRingHom (ZMod M)).mapMatrix (x⁻¹ : matrix_transformation_group D.n).1 * (Int.castRingHom (ZMod M)).mapMatrix x.1 := by
          rw [period_congruent_iff_map_zmod_eq.1 hx.2, map_one, mul_one]
      _ = (Int.castRingHom (ZMod M)).mapMatrix 1 := by rw [← map_mul, Units.inv_mul]

theorem mem_level_of_conjugate_period_lattice {D : IsHypersurfacePresentation} {M : ℕ} {γ : matrix_transformation_group D.n} (h1 : real_matrix_condition D.L D.y₀ γ) (h2 : ConjugatePeriodLattice M γ.1 1) : γ ∈ D.norm_kronecker_eq_mul M :=
  Subgroup.subset_closure ⟨h1, h2⟩

theorem arithmetic_action_mem_3 {D : IsHypersurfacePresentation} {γ : matrix_transformation_group D.n} (h : real_matrix_condition D.L D.y₀ γ) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) : arithmeticAction_1 γ y ∈ D.X := by
  show arithmeticAction_1 γ y ∈ prime_quotient_substitution_relations D.L D.y₀
  rw [← h.2]; exact ⟨y, hy, rfl⟩

theorem ad_int_eq_sum {n : ℕ} (L : IntegralLieBracket n) (x : complex_coordinate_condition n ℤ) : ad L ℤ x = ∑ i, x i • L.c i := by
  simp only [ad]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

theorem intertwine_real_ad {n : ℕ} (L : IntegralLieBracket n) (g : transform_compatible n ℤ) (h : ∀ x, g * ad L ℤ x = ad L ℤ (g *ᵥ x) * g) (x : complex_coordinate_condition n ℝ) :
    g.map (Int.castRingHom ℝ) * ad L ℝ x = ad L ℝ (g.map (Int.castRingHom ℝ) *ᵥ x) * g.map (Int.castRingHom ℝ) := by
  set directional_data_of_sequence := g.map (Int.castRingHom ℝ) with h_loc_23712
  set nat_matrix_to_real : Fin n → transform_compatible n ℝ := fun i => (L.c i).map (Int.castRingHom ℝ) with hcR
  have h_loc_13845 : ∀ z : complex_coordinate_condition n ℝ, ad L ℝ z = ∑ i, z i • nat_matrix_to_real i := fun z => rfl
  have hb : ∀ i, g * L.c i = (∑ k, g k i • L.c k) * g := fun i => by
    have e := h (Pi.single i 1)
    have e1 : ad L ℤ (Pi.single i 1) = L.c i := by
      rw [ad_int_eq_sum]; simp [Pi.single_apply]
    have e2 : g *ᵥ Pi.single i 1 = fun k => g k i := by
      funext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [e1, e2, ad_int_eq_sum] at e
    exact e
  have h_mem_1178 : ∀ i, directional_data_of_sequence * nat_matrix_to_real i = (∑ k, (g k i : ℝ) • nat_matrix_to_real k) * directional_data_of_sequence := fun i => by
    have e := congrArg (Int.castRingHom ℝ).mapMatrix (hb i)
    simp only [map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply] at e
    simp only [h_loc_23712, hcR, e, ← Int.cast_smul_eq_zsmul ℝ]
  calc directional_data_of_sequence * ad L ℝ x = ∑ i, x i • (directional_data_of_sequence * nat_matrix_to_real i) := by
        rw [h_loc_13845, Finset.mul_sum]; simp only [Matrix.mul_smul]
    _ = ∑ i, x i • ((∑ k, (g k i : ℝ) • nat_matrix_to_real k) * directional_data_of_sequence) := by simp only [h_mem_1178]
    _ = ∑ k, ∑ i, (x i * (g k i : ℝ)) • (nat_matrix_to_real k * directional_data_of_sequence) := by
        simp only [Finset.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
    _ = (∑ k, (directional_data_of_sequence *ᵥ x) k • nat_matrix_to_real k) * directional_data_of_sequence := by
        simp only [Finset.sum_mul, Matrix.smul_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, h_loc_23712, Matrix.map_apply, eq_intCast]
        refine Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    _ = ad L ℝ (directional_data_of_sequence *ᵥ x) * directional_data_of_sequence := by rw [h_loc_13845]

theorem real_trace_structure_mul {n : ℕ} (L : IntegralLieBracket n) (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → ℝ) * (L.c j).map (Int.cast : ℤ → ℝ)).trace = (((L.c i * L.c j).trace : ℤ) : ℝ) := by
  show ((L.c i).map (Int.castRingHom ℝ) * (L.c j).map (Int.castRingHom ℝ)).trace = _
  rw [← Matrix.map_mul]
  simp [Matrix.trace, Matrix.diag]

theorem dot_killing_mul_vec_eq_trace_1 {n : ℕ} (L : IntegralLieBracket n) (u w : complex_coordinate_condition n ℝ) : u ⬝ᵥ (scaled_mul_mem_filtration L ℝ *ᵥ w) = (ad L ℝ u * ad L ℝ w).trace := by
  calc u ⬝ᵥ (scaled_mul_mem_filtration L ℝ *ᵥ w) = ∑ i, ∑ j, u i * w j * (((L.c i * L.c j).trace : ℤ) : ℝ) := by
        simp only [dotProduct, Matrix.mulVec, scaled_mul_mem_filtration, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = (ad L ℝ u * ad L ℝ w).trace := by
        simp only [ad, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_smul, smul_eq_mul, real_trace_structure_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem preserve_cartan_quadratic_form {n : ℕ} (L : IntegralLieBracket n) (y : complex_coordinate_condition n ℝ) (g gi : transform_compatible n ℝ) (h1 : g * gi = 1) (h2 : gi * g = 1)
    (ha : ∀ x, g * ad L ℝ x = ad L ℝ (g *ᵥ x) * g) (hy : g *ᵥ y = y) (z : complex_coordinate_condition n ℝ) :
    (g *ᵥ z) ⬝ᵥ (-(scaled_mul_mem_filtration L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2)) *ᵥ (g *ᵥ z)) =
      z ⬝ᵥ (-(scaled_mul_mem_filtration L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2)) *ᵥ z) := by
  set B := (1 + (2 : ℝ) • ad L ℝ y ^ 2) with h_le_2249
  have hc : Commute g (ad L ℝ y) := by have := ha y; rw [hy] at this; exact this
  have hB : Commute g B := (Commute.one_right g).add_right ((hc.pow_right 2).smul_right 2)
  have eventually_det_norm_controls_sum : ∀ w, ad L ℝ (g *ᵥ w) = g * ad L ℝ w * gi := fun w => by
    rw [ha w, Matrix.mul_assoc, h1, Matrix.mul_one]
  have key : ∀ u w : complex_coordinate_condition n ℝ, (g *ᵥ u) ⬝ᵥ (scaled_mul_mem_filtration L ℝ *ᵥ (g *ᵥ w)) = u ⬝ᵥ (scaled_mul_mem_filtration L ℝ *ᵥ w) := fun u w => by
    rw [dot_killing_mul_vec_eq_trace_1, dot_killing_mul_vec_eq_trace_1, eventually_det_norm_controls_sum, eventually_det_norm_controls_sum]
    calc (g * ad L ℝ u * gi * (g * ad L ℝ w * gi)).trace = (g * (ad L ℝ u * ad L ℝ w) * gi).trace := by
          congr 1
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc gi g, h2, Matrix.one_mul]
      _ = (ad L ℝ u * ad L ℝ w).trace := by rw [Matrix.trace_mul_cycle, h2, Matrix.one_mul]
  simp only [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]
  rw [show B *ᵥ (g *ᵥ z) = g *ᵥ (B *ᵥ z) by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB.eq], key]

theorem eq_one_of_level_three_fixed {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) {γ : matrix_transformation_group D.n} (hγ : γ ∈ D.norm_kronecker_eq_mul 3) (hf : arithmeticAction_1 γ y = y) :
    γ = 1 := by
  have h_mem_1423 : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hy
  have hQ : (-(scaled_mul_mem_filtration D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))).PosDef := h_mem_1423.2
  have hmem : ∀ k : ℕ, (γ ^ k).1 ∈ {A : transform_compatible D.n ℤ | ∀ z : complex_coordinate_condition D.n ℝ, (A.map (Int.castRingHom ℝ) *ᵥ z) ⬝ᵥ
      ((-(scaled_mul_mem_filtration D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))) *ᵥ (A.map (Int.castRingHom ℝ) *ᵥ z)) =
      z ⬝ᵥ ((-(scaled_mul_mem_filtration D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))) *ᵥ z)} := by
    intro k
    have h_inj_122 : arithmeticAction_1 (γ ^ k) y = y := by
      induction k with
      | zero => rw [pow_zero]; exact one_arithmetic_action y
      | succ k ih => rw [pow_succ, arithmetic_action_mul, hf, ih]
    have hk := level_matrix_congruence (pow_mem hγ k)
    intro z
    refine preserve_cartan_quadratic_form D.L y _ (((γ ^ k)⁻¹ : matrix_transformation_group D.n).1.map (Int.castRingHom ℝ)) ?_ ?_ (intertwine_real_ad D.L _ hk.1.1) h_inj_122 z
    · rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have key : ∀ a b : ℕ, a < b → γ ^ a = γ ^ b → IsOfFinOrder γ := fun a b hab e =>
    isOfFinOrder_iff_pow_eq_one.2 ⟨b - a, Nat.sub_pos_of_lt hab, by
      rw [← Nat.add_sub_cancel' hab.le, pow_add] at e
      exact (mul_left_cancel (e.symm.trans (mul_one _).symm))⟩
  have hfin : IsOfFinOrder γ := by
    by_contra hno
    have inj : Function.Injective fun k : ℕ => (γ ^ k).1 := by
      intro a b hab
      have e : γ ^ a = γ ^ b := Units.ext hab
      by_contra eva_108
      rcases Nat.lt_or_gt_of_ne eva_108 with h | h
      · exact hno (key a b h e)
      · exact hno (key b a h e.symm)
    exact Set.infinite_of_injective_forall_mem inj hmem (finite_integral_isometries _ hQ)
  exact eq_one_of_finite_order_congruent γ (level_matrix_congruence hγ).2 hfin

theorem homogeneous_elimination_trans_1 {κ : Type} {a b c : κ → ℂ} (h1 : SiegelGeometry.HomogeneousEliminationData a b) (h2 : SiegelGeometry.HomogeneousEliminationData b c) : SiegelGeometry.HomogeneousEliminationData a c := by
  obtain ⟨s, hs, rfl⟩ := h1
  obtain ⟨t, ht, rfl⟩ := h2
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

theorem div_eq_of_homogeneous_elimination {κ : Type} {a b : κ → ℂ} (h : SiegelGeometry.HomogeneousEliminationData a b) (i j : κ) : b i / b j = a i / a j := by
  obtain ⟨s, hs, rfl⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ hs

theorem homogeneous_elimination_of_fixed_ratios {κ : Type} (x : κ → ℂ) (σ : InvariantTensorStabilizer) (h : ∀ i j, σ (x i / x j) = x i / x j) :
    SiegelGeometry.HomogeneousEliminationData x (fun i => σ (x i)) := by
  by_cases hx : ∃ j, x j ≠ 0
  · obtain ⟨j, hj⟩ := hx
    have h_ne_zero_124 : σ (x j) ≠ 0 := (map_ne_zero σ).2 hj
    refine ⟨σ (x j) / x j, div_ne_zero h_ne_zero_124 hj, funext fun i => ?_⟩
    have e := h i j
    rw [map_div₀, div_eq_div_iff h_ne_zero_124 hj] at e
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination e
  · simp only [not_exists, not_not] at hx
    refine ⟨1, one_ne_zero, funext fun i => ?_⟩
    simp [hx i]

theorem conjugate_period_lattice_of_compatible {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {σ : InvariantTensorStabilizer} {y : complex_coordinate_condition D.n ℝ} {u u' : ℕ → transform_compatible D.n ℤ}
    (hu : C.GaloisLevelCompatibility σ y y u) (hu' : C.GaloisLevelCompatibility σ y y u') {N : ℕ} (hN : 0 < N) : ConjugatePeriodLattice N (u N) (u' N) := by
  have hy := (C.wf σ y y u hu).1
  obtain ⟨u₁, h1, h_loc_21736⟩ := C.inv σ y y u hu
  have hm := C.mul σ.symm σ y y y u₁ u' h1 hu'
  rw [show σ.symm.trans σ = RingEquiv.refl ℂ from RingEquiv.ext fun a => σ.apply_symm_apply a] at hm
  obtain ⟨γ, hγ, h_loc_14829, h_lt_1224⟩ := (C.one y hy y _).1 hm
  have h_loc_14981 := eq_one_of_level_three_fixed hy hγ h_loc_14829.symm
  subst h_loc_14981
  have e1 : ConjugatePeriodLattice N (u' N * u₁ N) 1 := h_lt_1224 N hN
  have e2 : ConjugatePeriodLattice N (u₁ N * u N) 1 := h_loc_21736 N hN
  rw [period_congruent_iff_map_zmod_eq] at e1 e2 ⊢
  calc (Int.castRingHom (ZMod N)).mapMatrix (u N)
      = (Int.castRingHom (ZMod N)).mapMatrix (u' N * u₁ N) * (Int.castRingHom (ZMod N)).mapMatrix (u N) := by
        rw [e1, map_one, one_mul]
    _ = (Int.castRingHom (ZMod N)).mapMatrix (u' N) * (Int.castRingHom (ZMod N)).mapMatrix (u₁ N * u N) := by
        rw [map_mul, map_mul, mul_assoc]
    _ = (Int.castRingHom (ZMod N)).mapMatrix (u' N) := by rw [e2, map_one, mul_one]

theorem exists_galois_level_lift {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {k : BoundedLieFiltration} {y : complex_coordinate_condition D.n ℝ} (combine_arithmetic_bounds : C.GeneratedFunctionAlgebra k y) {M : ℕ} (hM : 0 < M) (h3 : 3 ∣ M)
    {σ : InvariantTensorStabilizer} (hk : bou_100 k σ) (hζ : σ (C.ζ M) = C.ζ M) :
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ u, C.GaloisLevelCompatibility σ y (arithmeticAction_1 γ y) u ∧ ConjugatePeriodLattice M (u M) 1 ∧
      SiegelGeometry.HomogeneousEliminationData (fun i => σ (C.θ M y i)) (C.θ M (arithmeticAction_1 γ y)) := by
  obtain ⟨hy, -, h_mem_2307, hr⟩ := combine_arithmetic_bounds
  obtain ⟨y', u, hm, hc⟩ := (C.ex M σ hM h3 hζ).1 y hy
  have hconj := (C.ex M σ hM h3 hζ).2 y y' u hm hc
  have hc3 : ConjugatePeriodLattice 3 (u 3) 1 := (C.wf σ y y' u hm).2.2.1
  have h_loc_3265 := (C.ex 3 σ (by norm_num) dvd_rfl (hk _ h_mem_2307)).2 y y' u hm hc3
  have hp3 : SiegelGeometry.HomogeneousEliminationData (C.θ 3 y) (C.θ 3 y') :=
    homogeneous_elimination_trans_1 (homogeneous_elimination_of_fixed_ratios (C.θ 3 y) σ fun i j => hk _ (hr i j)) h_loc_3265.2.2
  obtain ⟨γ, hγ, rfl⟩ := ((C.base 3 (by norm_num) dvd_rfl).1.sep y hy y' hconj.2.1).1 hp3
  exact ⟨γ, hγ, u, hm, hc, hconj.2.2⟩

theorem theta_ratio_of_congruent {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {M : ℕ} (hM : 0 < M) (h3 : 3 ∣ M) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X)
    {γ γ₀ : matrix_transformation_group D.n} (hγ : γ ∈ D.norm_kronecker_eq_mul 3) (h_loc_18427 : γ₀ ∈ D.norm_kronecker_eq_mul 3) (he : ConjugatePeriodLattice M γ.1 γ₀.1) (i j : Fin (C.r M)) :
    C.θ M (arithmeticAction_1 γ y) i / C.θ M (arithmeticAction_1 γ y) j = C.θ M (arithmeticAction_1 γ₀ y) i / C.θ M (arithmeticAction_1 γ₀ y) j := by
  have hδ : γ * γ₀⁻¹ ∈ D.norm_kronecker_eq_mul M := mem_level_of_conjugate_period_lattice (level_matrix_congruence (mul_mem hγ (inv_mem h_loc_18427))).1 (period_congruent_iff_map_zmod_eq.2 (by
      rw [Units.val_mul, map_mul, period_congruent_iff_map_zmod_eq.1 he, ← map_mul, Units.mul_inv]))
  have hx₀ : arithmeticAction_1 γ₀ y ∈ D.X := arithmetic_action_mem_3 (level_matrix_congruence h_loc_18427).1 hy
  have hx : arithmeticAction_1 γ y ∈ D.X := arithmetic_action_mem_3 (level_matrix_congruence hγ).1 hy
  have to_homogeneous_elimination_data := ((C.base M hM h3).1.sep _ hx₀ _ hx).2 ⟨γ * γ₀⁻¹, hδ, by rw [← arithmetic_action_mul, inv_mul_cancel_right]⟩
  exact div_eq_of_homogeneous_elimination to_homogeneous_elimination_data i j

theorem theta_ratio_integral {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {k : BoundedLieFiltration} {y : complex_coordinate_condition D.n ℝ} (combine_arithmetic_bounds : C.GeneratedFunctionAlgebra k y) {M : ℕ} (hM : 0 < M) (h3 : 3 ∣ M)
    (i j : Fin (C.r M)) : IsIntegral ℚ (C.θ M y i / C.θ M y j) := by
  have hy := combine_arithmetic_bounds.1
  haveI : FiniteDimensional ℚ k := combine_arithmetic_bounds.2.1
  have hζ : IsIntegral ℚ (C.ζ M) := (C.base M hM h3).2.isIntegral
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {C.ζ M}) := IntermediateField.adjoin.finiteDimensional hζ
  set k' : BoundedLieFiltration := k ⊔ IntermediateField.adjoin ℚ {C.ζ M} with hk'
  haveI : FiniteDimensional ℚ k' := inferInstance
  haveI : NeZero M := ⟨hM.ne'⟩
  classical
  let g : transform_compatible D.n (ZMod M) → ℂ := fun c => if h : ∃ γ ∈ D.norm_kronecker_eq_mul 3, (Int.castRingHom (ZMod M)).mapMatrix γ.1 = c then
      C.θ M (arithmeticAction_1 h.choose y) i / C.θ M (arithmeticAction_1 h.choose y) j else 0
  have h_mem_439 : {z | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ k'.toSubfield, σ e = e) ∧ z = σ (C.θ M y i / C.θ M y j)} ⊆ Set.range g := by
    rintro z ⟨σ, hσ, rfl⟩
    have hk : bou_100 k σ := fun a ha => hσ a (le_sup_left (a := k) ha)
    have h_loc_1946 : σ (C.ζ M) = C.ζ M :=
      hσ _ (le_sup_right (a := k) (IntermediateField.mem_adjoin_simple_self ℚ (C.ζ M)))
    obtain ⟨γ, hγ, u, -, -, to_homogeneous_elimination_data⟩ := exists_galois_level_lift C combine_arithmetic_bounds hM h3 hk h_loc_1946
    have hex : ∃ γ' ∈ D.norm_kronecker_eq_mul 3, (Int.castRingHom (ZMod M)).mapMatrix γ'.1 = (Int.castRingHom (ZMod M)).mapMatrix γ.1 :=
      ⟨γ, hγ, rfl⟩
    refine ⟨(Int.castRingHom (ZMod M)).mapMatrix γ.1, ?_⟩
    simp only [g, dif_pos hex]
    rw [theta_ratio_of_congruent C hM h3 hy hex.choose_spec.1 hγ (period_congruent_iff_map_zmod_eq.2 hex.choose_spec.2) i j, div_eq_of_homogeneous_elimination to_homogeneous_elimination_data i j, map_div₀]
  have h_loc_20465 : Countable k'.toSubfield := (Module.finBasis ℚ k').equivFun.injective.countable
  have halg := (SiegelGeometry.F.height_bound_reduction SiegelGeometry.F.siegel_zilber_pink_height_bound_1 k'.toSubfield h_loc_20465).2.1 _ ((Set.finite_range g).countable.mono h_mem_439)
  have hint : IsIntegral k' (C.θ M y i / C.θ M y j) := IsAlgebraic.isIntegral halg
  exact isIntegral_trans _ hint

theorem level_congruent_of_galois_fixed {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {k : BoundedLieFiltration} {y : complex_coordinate_condition D.n ℝ} (combine_arithmetic_bounds : C.GeneratedFunctionAlgebra k y) {M : ℕ} (hM : 0 < M) :
    ∃ E : BoundedLieFiltration, FiniteDimensional ℚ E ∧ ∀ σ u, bou_100 E σ → C.GaloisLevelCompatibility σ y y u → ConjugatePeriodLattice M (u M) 1 := by
  have hM' : 0 < 3 * M := by omega
  have h3 : 3 ∣ 3 * M := dvd_mul_right 3 M
  have hy := combine_arithmetic_bounds.1
  set S : Set ℂ := insert (C.ζ (3 * M)) (Set.range fun weighted_polynomial_degree : Fin (C.r (3 * M)) × Fin (C.r (3 * M)) =>
    C.θ (3 * M) y weighted_polynomial_degree.1 / C.θ (3 * M) y weighted_polynomial_degree.2) with hS
  haveI : Finite S := ((Set.finite_range _).insert _).to_subtype
  refine ⟨IntermediateField.adjoin ℚ S, IntermediateField.finiteDimensional_adjoin ?_, fun σ u hE hu => ?_⟩
  · rintro x (rfl | ⟨weighted_polynomial_degree, rfl⟩)
    · exact (C.base _ hM' h3).2.isIntegral
    · exact theta_ratio_integral C combine_arithmetic_bounds hM' h3 weighted_polynomial_degree.1 weighted_polynomial_degree.2
  · have hζ : σ (C.ζ (3 * M)) = C.ζ (3 * M) := hE _ (IntermediateField.subset_adjoin ℚ S (Set.mem_insert _ _))
    have hr : ∀ i j, σ (C.θ (3 * M) y i / C.θ (3 * M) y j) = C.θ (3 * M) y i / C.θ (3 * M) y j := fun i j =>
      hE _ (IntermediateField.subset_adjoin ℚ S (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩))
    obtain ⟨y', u', hm, hc⟩ := (C.ex _ σ hM' h3 hζ).1 y hy
    have hconj := (C.ex _ σ hM' h3 hζ).2 y y' u' hm hc
    have hp : SiegelGeometry.HomogeneousEliminationData (C.θ (3 * M) y) (C.θ (3 * M) y') := homogeneous_elimination_trans_1 (homogeneous_elimination_of_fixed_ratios _ σ hr) hconj.2.2
    obtain ⟨γ, hγ, rfl⟩ := ((C.base _ hM' h3).1.sep y hy y' hconj.2.1).1 hp
    have hl := level_matrix_congruence hγ
    have h_mem_1390 : γ ∈ D.norm_kronecker_eq_mul 3 := mem_level_of_conjugate_period_lattice hl.1 (conjugate_lattice_of_dvd h3 hl.2)
    have hb : C.GaloisLevelCompatibility (RingEquiv.refl ℂ) (arithmeticAction_1 γ y) y (fun _ => (γ⁻¹ : matrix_transformation_group D.n).1) :=
      (C.one _ hconj.2.1 y _).2 ⟨γ⁻¹, inv_mem h_mem_1390, by rw [← arithmetic_action_mul, inv_mul_cancel, one_arithmetic_action],
        fun N _ i j => by simp⟩
    have hmm := C.mul σ (RingEquiv.refl ℂ) y (arithmeticAction_1 γ y) y u' _ hm hb
    rw [show σ.trans (RingEquiv.refl ℂ) = σ from RingEquiv.ext fun _ => rfl] at hmm
    have e1 : ConjugatePeriodLattice M (u M) ((γ⁻¹ : matrix_transformation_group D.n).1 * u' M) := conjugate_period_lattice_of_compatible C hu hmm hM
    have e2 : ConjugatePeriodLattice M (γ⁻¹ : matrix_transformation_group D.n).1 1 := conjugate_lattice_of_dvd (dvd_mul_left M 3) (level_matrix_congruence (inv_mem hγ)).2
    have spe_100 : ConjugatePeriodLattice M (u' M) 1 := by
      have w := (C.wf σ y (arithmeticAction_1 γ y) u' hm).2.2.2.1 M (3 * M) hM' (dvd_mul_left M 3)
      rw [period_congruent_iff_map_zmod_eq] at w ⊢
      rw [w]
      exact period_congruent_iff_map_zmod_eq.1 (conjugate_lattice_of_dvd (dvd_mul_left M 3) hc)
    rw [period_congruent_iff_map_zmod_eq] at e1 ⊢
    rw [e1, map_mul, period_congruent_iff_map_zmod_eq.1 e2, period_congruent_iff_map_zmod_eq.1 spe_100, map_one, one_mul]

theorem complex_family_criterion : complex_family_condition := fun _ C _ _ combine_arithmetic_bounds _ hM =>
  ⟨fun _ _ _ hu hu' => conjugate_period_lattice_of_compatible C hu hu' hM, level_congruent_of_galois_fixed C combine_arithmetic_bounds hM⟩

end finite_scale_index.has_prescribed_valuation_exponents
