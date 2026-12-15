module
public import P.TorusApproximationOfLinearMaps_M92482
public import P.MapIntMatrixRightInverse_M38720
public import P.CongruenceBasisApply_M10176
public import P.ExistsSurjectiveResidueMap_M44222

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private theorem cast_matrix_mul_eq_one_1 {R : Type*} [Ring R] {U V : Matrix (Fin g) (Fin g) ℤ} (h : U * V = 1) :
    U.map ((↑) : ℤ → R) * V.map ((↑) : ℤ → R) = 1 := by
  have := congrArg (Int.castRingHom R).mapMatrix h
  rwa [map_mul, map_one] at this

private theorem im_integer_congruence (U : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).map Complex.im =
      (U.map ((↑) : ℤ → ℝ))ᵀ * τ.map Complex.im * U.map ((↑) : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

private theorem siegel_integer_congruence {U V : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    Siegel_1 ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) := by
  refine ⟨?_, ?_⟩
  · have h := hτ.1
    unfold Matrix.IsSymm at h ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h, Matrix.mul_assoc]
  · rw [im_integer_congruence]
    have hinj : Function.Injective (U.map ((↑) : ℤ → ℝ)).mulVec := by
      intro x y hxy
      have h1 := congrArg (V.map ((↑) : ℤ → ℝ)).mulVec hxy
      simp only [Matrix.mulVec_mulVec, cast_matrix_mul_eq_one_1 hVU, Matrix.one_mulVec] at h1
      exact h1
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hτ.2.conjTranspose_mul_mul_same hinj

private def grid_linear_action (U : Matrix (Fin g) (Fin g) ℤ) :
    (polynomial_grid g → ℂ) →ₗ[ℂ] polynomial_grid g → ℂ where
  toFun := weighted_matrix_action (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1
  map_add' x y := by
    funext o
    cases o with
    | none => simp [weighted_matrix_action]
    | some p =>
      simp only [weighted_matrix_action, Option.elim_some, Pi.add_apply, matrix_of_coordinates, symmetric_matrix_of_upper, upper_triangular_entries, add_smul,
        Finset.sum_add_distrib, Matrix.mul_add, Matrix.add_mul]
      split_ifs <;> simp [add_div]
  map_smul' c x := by
    funext o
    cases o with
    | none => simp [weighted_matrix_action]
    | some p =>
      simp only [weighted_matrix_action, Option.elim_some, Pi.smul_apply, matrix_of_coordinates, symmetric_matrix_of_upper, upper_triangular_entries,
        RingHom.id_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_apply]
      split_ifs <;> ring

private theorem complex_matrix_continuous_linear_map (U : Matrix (Fin g) (Fin g) ℤ) (x : polynomial_grid g → ℂ) :
    fderiv ℂ (weighted_matrix_action (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1) x =
      LinearMap.toContinuousLinearMap (grid_linear_action U) :=
  (LinearMap.toContinuousLinearMap (grid_linear_action U)).fderiv

private def int_residue_fin (M : ℕ) [NeZero M] (x : ℤ) : Fin M := ⟨(x : ZMod M).val, ZMod.val_lt _⟩

private theorem finite_residue_cast_mod_eq (M : ℕ) [NeZero M] (x : ℤ) : ((int_residue_fin M x : ℕ) : ℤ) ≡ x [ZMOD M] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simp [int_residue_fin]

private theorem fin_eq_of_congruence {M : ℕ} [NeZero M] {x : Fin M} {y : ℤ} (h : ((x : ℕ) : ℤ) ≡ y [ZMOD M]) :
    x = int_residue_fin M y := by
  rw [← ZMod.intCast_eq_intCast_iff] at h
  refine Fin.ext ?_
  simp only [int_residue_fin, ← h]
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.2]

private def matrix_action_mod (M : ℕ) [NeZero M] (A : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M) : Fin g → Fin M :=
  fun i => int_residue_fin M ((A *ᵥ fun k => ((a k : ℕ) : ℤ)) i)

private theorem matrix_action_mod_congr (M : ℕ) [NeZero M] (A : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M)
    (i : Fin g) : ((matrix_action_mod M A a i : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((a k : ℕ) : ℤ)) i [ZMOD M] :=
  finite_residue_cast_mod_eq M _

private theorem matrix_action_mod_inverse (M : ℕ) [NeZero M] {A B : Matrix (Fin g) (Fin g) ℤ} (h : A * B = 1)
    (a : Fin g → Fin M) : matrix_action_mod M A (matrix_action_mod M B a) = a := by
  funext i
  symm
  refine fin_eq_of_congruence ?_
  have hs : (A *ᵥ fun k => ((matrix_action_mod M B a k : ℕ) : ℤ)) i ≡ (A *ᵥ B *ᵥ fun k => ((a k : ℕ) : ℤ)) i [ZMOD M] :=
    Int.ModEq.sum (s := Finset.univ) (f := fun k => A i k * ((matrix_action_mod M B a k : ℕ) : ℤ))
      (g := fun k => A i k * (B *ᵥ fun k => ((a k : ℕ) : ℤ)) k) fun k _ => (matrix_action_mod_congr M B a k).mul_left _
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at hs
  exact hs.symm

private def matrix_action_perm (M : ℕ) [NeZero M] {A B : Matrix (Fin g) (Fin g) ℤ} (hAB : A * B = 1)
    (hBA : B * A = 1) : Equiv.Perm (Fin g → Fin M) where
  toFun := matrix_action_mod M A
  invFun := matrix_action_mod M B
  left_inv a := matrix_action_mod_inverse M hBA a
  right_inv a := matrix_action_mod_inverse M hAB a

private theorem matrix_action_mod_half {M : ℕ} [NeZero M] (h4 : 4 ∣ M) (A : Matrix (Fin g) (Fin g) ℤ)
    (a : Fin g → Fin M) (s : Fin g → Fin 2) (h : ∀ k, (a k : ℕ) % (M / 2) = (s k : ℕ) * (M / 4)) (j : Fin g) :
    (matrix_action_mod M A a j : ℕ) % (M / 2) = (matrix_action_mod 2 A s j : ℕ) * (M / 4) := by
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by
    have := NeZero.ne (4 * m)
    omega
  have e2 : 4 * m / 2 = 2 * m := by omega
  have finite_prime_condition_of_max_valuation_diff : 4 * m / 4 = m := by omega
  rw [e2, finite_prime_condition_of_max_valuation_diff] at h ⊢
  have eval2_smul_of_is_homogeneous : ∀ k, (s k : ℕ) * m < 2 * m := fun k => by
    have := (s k).2
    nlinarith
  have ha : ∀ k, ((a k : ℕ) : ℤ) ≡ (((s k : ℕ) * m : ℕ) : ℤ) [ZMOD ((2 * m : ℕ) : ℤ)] := fun k =>
    Int.natCast_modEq_iff.2 (by
      unfold Nat.ModEq
      rw [h k, Nat.mod_eq_of_lt (eval2_smul_of_is_homogeneous k)])
  have hx : ((matrix_action_mod (4 * m) A a j : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j [ZMOD ((2 * m : ℕ) : ℤ)] :=
    (matrix_action_mod_congr (4 * m) A a j).of_dvd (Int.natCast_dvd_natCast.2 ⟨2, by ring⟩)
  have hsum : (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j ≡ (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have h1 := Int.ModEq.sum (s := Finset.univ) (f := fun k => A j k * ((a k : ℕ) : ℤ))
      (g := fun k => A j k * (((s k : ℕ) * m : ℕ) : ℤ)) fun k _ => (ha k).mul_left _
    have h2 : ∑ k, A j k * (((s k : ℕ) * m : ℕ) : ℤ) = (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [← h2]
    exact h1
  have hy : (m : ℤ) * ((matrix_action_mod 2 A s j : ℕ) : ℤ) ≡ (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have := (matrix_action_mod_congr 2 A s j).mul_left' (c := (m : ℤ))
    have e : ((2 * m : ℕ) : ℤ) = (m : ℤ) * ((2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e]
    exact this
  have hfin : ((matrix_action_mod (4 * m) A a j : ℕ) : ℤ) ≡ (((matrix_action_mod 2 A s j : ℕ) * m : ℕ) : ℤ)
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have := (hx.trans hsum).trans hy.symm
    push_cast at this ⊢
    rw [mul_comm ((matrix_action_mod 2 A s j : ℕ) : ℤ) (m : ℤ)]
    exact this
  have hlt : (matrix_action_mod 2 A s j : ℕ) * m < 2 * m := by
    have := (matrix_action_mod 2 A s j).2
    nlinarith
  have := Int.natCast_modEq_iff.1 hfin
  unfold Nat.ModEq at this
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem matrix_action_mod_parity {M : ℕ} [NeZero M] (h2 : 2 ∣ M) (A : Matrix (Fin g) (Fin g) ℤ)
    (a b : Fin g → Fin M) (h : ∀ k, (a k : ℕ) % 2 = (b k : ℕ) % 2) (j : Fin g) :
    (matrix_action_mod M A a j : ℕ) % 2 = (matrix_action_mod M A b j : ℕ) % 2 := by
  have key : ∀ c : Fin g → Fin M,
      ((matrix_action_mod M A c j : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((c k : ℕ) : ℤ)) j [ZMOD ((2 : ℕ) : ℤ)] := fun c =>
    (matrix_action_mod_congr M A c j).of_dvd (Int.natCast_dvd_natCast.2 h2)
  have hab : (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j ≡ (A *ᵥ fun k => ((b k : ℕ) : ℤ)) j [ZMOD ((2 : ℕ) : ℤ)] :=
    Int.ModEq.sum (s := Finset.univ) (f := fun k => A j k * ((a k : ℕ) : ℤ))
      (g := fun k => A j k * ((b k : ℕ) : ℤ)) fun k _ => (Int.natCast_modEq_iff.2 (h k)).mul_left _
  exact Int.natCast_modEq_iff.1 (((key a).trans hab).trans (key b).symm)

private theorem residue_character_pow_eq_neg_one {M : ℕ} (hM : 0 < M) : residue_character_component M ^ (4 * M ^ 2) = -1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [residue_character_component, ← Complex.exp_nat_mul]
  have e : ((4 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = Real.pi * I := by
    push_cast
    field_simp
    ring
  rw [e, Complex.exp_pi_mul_I]

private theorem residue_character_pow_eq_exp_1 {M : ℕ} (hM : 0 < M) (k : ℕ) :
    residue_character_component M ^ (8 * M * k) = exp (2 * Real.pi * I / M) ^ k := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [pow_mul, residue_character_component, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  field_simp

private theorem real_mul_vec_div_cast (A : Matrix (Fin g) (Fin g) ℤ) (M : ℕ) (a : Fin g → Fin M) :
    A.map ((↑) : ℤ → ℝ) *ᵥ (fun j => ((a j : ℕ) : ℝ) / M) =
      fun j => ((A *ᵥ fun k => ((a k : ℕ) : ℤ)) j : ℝ) / M := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

private theorem complex_transpose_mul_vec_div_cast (U : Matrix (Fin g) (Fin g) ℤ) (M : ℕ)
    (b : Fin g → Fin M) :
    (U.map ((↑) : ℤ → ℂ))ᵀ *ᵥ (fun j => (0 : Fin g → ℂ) j + ((b j : ℕ) : ℂ) / M) =
      fun j => (0 : Fin g → ℂ) j + ((Uᵀ *ᵥ fun k => ((b k : ℕ) : ℤ)) j : ℂ) / M := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

theorem exists_congruence_action_eq_conjugation {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {U : Matrix (Fin g) (Fin g) ℤ}
    (hU : IsUnit U.det) : ∃ Γ : SmoothDomainSurjection g M, ∀ τ, Γ.act τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ)) := by
  classical
  have : NeZero M := ⟨hM.ne'⟩
  have hUV : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have h_loc_5736 : Uᵀ * (U⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hVU, Matrix.transpose_one]
  have h_loc_18866 : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
  have hsym : ∀ τ : Matrix (Fin g) (Fin g) ℂ, τ.IsSymm →
      ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).IsSymm := fun τ hτ => by
    unfold Matrix.IsSymm at hτ ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hτ, Matrix.mul_assoc]
  have hlo_120 : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      ((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) *
        (U⁻¹).map ((↑) : ℤ → ℂ) = τ := fun τ => by
    have h1 := cast_matrix_mul_eq_one_1 (R := ℂ) hUV
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  have h_loc_11680 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, τ.IsSymm →
      (((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)).IsSymm := fun τ hτ => by
    unfold Matrix.IsSymm at hτ ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hτ, Matrix.mul_assoc]
  have h_loc_543 : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      (U.map ((↑) : ℤ → ℂ))ᵀ * (((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)) *
        U.map ((↑) : ℤ → ℂ) = τ := fun τ => by
    have h1 := cast_matrix_mul_eq_one_1 (R := ℂ) hVU
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  have h_loc_20671 : ∀ c : Der_100 g M, ∃ k : ℕ, ∀ (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ),
      theta_multiderivative_term s τ (fun j => ((U⁻¹ *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j : ℝ) / M)
          (fun j => z j + ((Uᵀ *ᵥ fun k => ((c.2 k : ℕ) : ℤ)) j : ℂ) / M) =
        exp (2 * Real.pi * I / M) ^ k * theta_partial_derivative s M τ z (matrix_action_mod M U⁻¹ c.1, matrix_action_mod M Uᵀ c.2) := by
    intro c
    obtain ⟨d, k, hd, h⟩ := theta_congruence_and_derivatives hM (U⁻¹ *ᵥ fun k => ((c.1 k : ℕ) : ℤ))
      (Uᵀ *ᵥ fun k => ((c.2 k : ℕ) : ℤ))
    have hdc : d = (matrix_action_mod M U⁻¹ c.1, matrix_action_mod M Uᵀ c.2) :=
      Prod.ext (funext fun j => fin_eq_of_congruence (hd j).1) (funext fun j => fin_eq_of_congruence (hd j).2)
    subst hdc
    exact ⟨k, h⟩
  choose kf hkf using h_loc_20671
  have h_loc_19317 : (U.map ((↑) : ℤ → ℂ)).det = residue_character_component M ^ (if U.det = 1 then 0 else 4 * M ^ 2) := by
    have e : (U.map ((↑) : ℤ → ℂ)).det = (U.det : ℂ) := (RingHom.map_det (Int.castRingHom ℂ) U).symm
    rw [e]
    rcases Int.isUnit_iff.1 hU with h | h
    · simp [h]
    · simp [h, residue_character_pow_eq_neg_one hM]
  have hvol : ∀ d : ℂ, d = 1 ∨ d = -1 → d = residue_character_component M ^ (if d = 1 then 0 else 4 * M ^ 2) := by
    intro d hd
    rcases hd with h | h
    · simp [h]
    · have eva_108 : (-1 : ℂ) ≠ 1 := by norm_num
      simp [h, eva_108, residue_character_pow_eq_neg_one          hM]
  have h_loc_2247 := weighted_congruence_derivative hU 0
  rw [complex_matrix_continuous_linear_map] at h_loc_2247
  refine ⟨{
    map := weighted_matrix_action (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1
    contDiffOn := (smooth_weighted_congruence U).contDiffOn
    mapsTo := fun x hx => by
      change Siegel_1 (matrix_of_coordinates _)
      rw [matrix_of_weighted_action hsym]
      exact siegel_integer_congruence hVU hx
    surjOn := fun y hy => by
      change Siegel_1 (matrix_of_coordinates y) at hy
      refine ⟨weighted_matrix_action (fun τ => ((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)) (fun _ => 1) y, ?_, ?_⟩
      · change Siegel_1 (matrix_of_coordinates _)
        rw [matrix_of_weighted_action h_loc_11680]
        exact siegel_integer_congruence hUV hy
      · have hy' : upper_triangular_entries (matrix_of_coordinates y) = fun p => y (some p) :=
          symmetric_matrix_of_upper_injective (symmetric_matrix_of_upper_entries (symmetric_matrix_of_upper_is_symm _))
        funext o
        cases o with
        | none => simp [weighted_matrix_action]
        | some p =>
          change upper_triangular_entries ((U.map ((↑) : ℤ → ℂ))ᵀ * matrix_of_coordinates (weighted_matrix_action _ _ y) * U.map ((↑) : ℤ → ℂ)) p =
            y (some p)
          rw [matrix_of_weighted_action h_loc_11680, h_loc_543, hy']
    act := fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)
    factor := fun _ => 1
    matrix_symmetry := fun x => matrix_of_weighted_action hsym _ x.1
    map_none := fun x => weighted_action_none _ _ x.1
    scalar_ne_zero_of_coord_ne_zero := fun _ _ => one_ne_zero
    perm := Equiv.prodCongr (matrix_action_perm M hVU hUV) (matrix_action_perm M h_loc_5736 h_loc_18866)
    prod_equiv_1 := Equiv.prodCongr (matrix_action_perm 2 hVU hUV) (matrix_action_perm 2 h_loc_5736 h_loc_18866)
    exponent := fun c => 8 * M * kf c
    det_cases_1 := if LinearMap.det ((LinearMap.toContinuousLinearMap (grid_linear_action U) :
        (polynomial_grid g → ℂ) →L[ℂ] polynomial_grid g → ℂ) : (polynomial_grid g → ℂ) →ₗ[ℂ] polynomial_grid g → ℂ) = 1 then 0
      else 4 * M ^ 2
    determinant_correction_eq := if U.det = 1 then 0 else 4 * M ^ 2
    indexed_residue_compatibility := fun a s h j =>
      ⟨matrix_action_mod_half h4 U⁻¹ a.1 s.1 (fun k => (h k).1) j, matrix_action_mod_half h4 Uᵀ a.2 s.2 (fun k => (h k).2) j⟩
    coordinate_compatibility := fun a b h j =>
      ⟨matrix_action_mod_parity (dvd_trans ⟨2, rfl⟩ h4) U⁻¹ a.1 b.1 (fun k => (h k).1) j,
        matrix_action_mod_parity (dvd_trans ⟨2, rfl⟩ h4) Uᵀ a.2 b.2 (fun k => (h k).2) j⟩
    theta_value_eq_phase_mul := fun τ hτ c => by
      have hτ' := siegel_integer_congruence hVU hτ
      have h0 := theta_term_congruence_transform hVU hUV hτ' (fun j => ((c.1 j : ℕ) : ℝ) / M)
        (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
      rw [hlo_120] at h0
      rw [theta_value_at_level, theta_value_at_level, theta_value_eq_zero_shift, theta_value_eq_zero_shift, theta_partial_derivative, h0,
        real_mul_vec_div_cast, complex_transpose_mul_vec_div_cast, hkf, residue_character_pow_eq_exp_1 hM,
        mul_one]
      rfl
    matrix_relation_of_row_factorization := fun τ hτ E => by
      have hτ' := siegel_integer_congruence hVU hτ
      have height_bihomogeneous_le : ∀ i j, theta_partial_derivative {j} M τ 0 (E i) = residue_character_component M ^ (8 * M * kf (E i)) *
          ∑ k, theta_partial_derivative {k} M ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) 0
            (matrix_action_mod M U⁻¹ (E i).1, matrix_action_mod M Uᵀ (E i).2) * (U.map ((↑) : ℤ → ℂ))ᵀ k j := by
        intro i j
        have h1 := theta_derivative_term_congruence_transform hVU hUV hτ' (fun j => (((E i).1 j : ℕ) : ℝ) / M)
          (fun j => (0 : Fin g → ℂ) j + (((E i).2 j : ℕ) : ℂ) / M) j
        rw [hlo_120] at h1
        rw [theta_partial_derivative, h1, real_mul_vec_div_cast, complex_transpose_mul_vec_div_cast,
          residue_character_pow_eq_exp_1 hM, Finset.mul_sum]
        simp only [hkf]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.transpose_apply, Matrix.map_apply]
        ring
      have h_loc_21243 : (Matrix.of fun i j => theta_partial_derivative {j} M τ 0 (E i)) = Matrix.of fun i j =>
          residue_character_component M ^ (8 * M * kf (E i)) *
            ((Matrix.of fun i k => theta_partial_derivative {k} M ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) 0
              (matrix_action_mod M U⁻¹ (E i).1, matrix_action_mod M Uᵀ (E i).2)) * (U.map ((↑) : ℤ → ℂ))ᵀ) i j := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, height_bihomogeneous_le, Matrix.mul_apply]
        rfl
      rw [theta_matrix_value, theta_matrix_value, h_loc_21243, Matrix.det_mul_column, Matrix.det_mul,
        Matrix.det_transpose, h_loc_19317, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, one_pow, mul_one, pow_add]
      ring_nf
      rfl
    pointwise_residue_condition := fun x => by
      rw [complex_matrix_continuous_linear_map, one_pow, mul_one]
      exact hvol _ h_loc_2247 }, fun τ => rfl⟩

end w_arith.AbelianHeights_1
