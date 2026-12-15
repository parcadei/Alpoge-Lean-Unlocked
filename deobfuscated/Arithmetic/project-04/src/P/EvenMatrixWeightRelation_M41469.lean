module
public import P.ComputableIte_M12132

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma sum_matrices_eq_sum_columns (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    ∑ Z, F Z = ∑ a : Fin 2 → ZMod p, ∑ b : Fin 2 → ZMod p, F !![a 0, b 0; a 1, b 1] := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun norm_bound_operator_action : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) =>
    !![norm_bound_operator_action.1 0, norm_bound_operator_action.2 0; norm_bound_operator_action.1 1, norm_bound_operator_action.2 1]) (Function.bijective_iff_has_inverse.2
      ⟨fun Y => (fun i => Y i 0, fun i => Y i 1), fun norm_bound_operator_action => ?_, fun Y => ?_⟩) _ _
        fun _ => rfl).symm
  · ext i <;> fin_cases i <;> rfl
  · exact (Matrix.eta_fin_two Y).symm

private lemma symplectic_character_orthogonality (u : Fin 2 → ZMod p) :
    ∑ v : Fin 2 → ZMod p, ZMod.stdAddChar (v 0 * u 1 - v 1 * u 0) =
      if u = 0 then (p : ℂ) ^ 2 else 0 := by
  have h : ∀ a b : ZMod p, ZMod.stdAddChar (a * u 1 - b * u 0) =
      ZMod.stdAddChar (a * u 1) * ZMod.stdAddChar (b * -u 0) := fun a b => by
    rw [← AddChar.map_add_eq_mul, mul_neg, sub_eq_add_neg]
  rw [← (finTwoArrowEquiv (ZMod p)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h,
    ← Finset.mul_sum, ← Finset.sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
    ZMod.card, funext_iff, Fin.forall_fin_two, Pi.zero_apply, neg_eq_zero]
  by_cases h0 : u 0 = 0 <;> by_cases h1 : u 1 = 0 <;> simp [h0, h1, sq]

private lemma symplectic_fourier_inversion (f : (Fin 2 → ZMod p) → ℂ) (u : Fin 2 → ZMod p) :
    ∑ v : Fin 2 → ZMod p, (∑ w, f w * ZMod.stdAddChar (w 0 * v 1 - w 1 * v 0)) *
      ZMod.stdAddChar (v 0 * u 1 - v 1 * u 0) = (p : ℂ) ^ 2 * f u := by
  have h : ∀ v w : Fin 2 → ZMod p, f w * ZMod.stdAddChar (w 0 * v 1 - w 1 * v 0) *
      ZMod.stdAddChar (v 0 * u 1 - v 1 * u 0) =
        f w * ZMod.stdAddChar (v 0 * (u - w) 1 - v 1 * (u - w) 0) := fun v w => by
    rw [mul_assoc, ← AddChar.map_add_eq_mul, Pi.sub_apply, Pi.sub_apply]
    congr 2
    ring
  simp only [Finset.sum_mul, h]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, symplectic_character_orthogonality, sub_eq_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_comm]

private lemma matrix_fourier_involutive (φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    matrix_fourier_transform (matrix_fourier_transform φ) = φ := by
  funext Y
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := symplectic_fourier_inversion (fun w => φ !![Y 0 0, w 0; Y 1 0, w 1]) fun i => Y i 1
  simp only [← Matrix.eta_fin_two] at h
  simp only [matrix_fourier_transform, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_assoc (p : ℂ)⁻¹, ← Finset.mul_sum, h]
  field_simp

private lemma fourier_transform_matrix_transform (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrix_fourier_transform (matrix_transform f) Y = matrix_fourier_transform f (Y * !![0, -1; 1, 0]) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := symplectic_fourier_inversion (fun a => ∑ b : Fin 2 → ZMod p,
    f !![a 0, b 0; a 1, b 1] * ZMod.stdAddChar (b 0 * -Y 1 0 - b 1 * -Y 0 0)) fun i => Y i 1
  have e : ∀ v : Fin 2 → ZMod p, matrix_transform f !![Y 0 0, v 0; Y 1 0, v 1] =
      ((p : ℂ) ^ 2)⁻¹ * ∑ a : Fin 2 → ZMod p, (∑ b : Fin 2 → ZMod p, f !![a 0, b 0; a 1, b 1] *
        ZMod.stdAddChar (b 0 * -Y 1 0 - b 1 * -Y 0 0)) *
          ZMod.stdAddChar (a 0 * v 1 - a 1 * v 0) := by
    intro v
    simp only [matrix_transform, sum_matrices_eq_sum_columns, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    rw [mul_assoc, ← AddChar.map_add_eq_mul, mul_comm]
    congr 2
    simp [zmod_two_by_two_matrix_pairing, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
    ring
  have hY : Y * !![0, -1; 1, 0] = !![Y 0 1, -Y 0 0; Y 1 1, -Y 1 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [matrix_fourier_transform, e, mul_assoc ((p : ℂ) ^ 2)⁻¹, ← Finset.mul_sum, h, hY,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hp0)]

private lemma mul_I_mem_square_lattice {x : ℂ} (hx : x ∈ (period_pair_of_tau I).lattice) :
    Complex.I * x ∈ (period_pair_of_tau I).lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hx
  refine PeriodPair.mem_lattice.2 ⟨-n, m, ?_⟩
  simp only [period_pair_of_tau, coe_I, Int.cast_neg]
  linear_combination (-(n : ℂ)) * Complex.I_sq

private def square_lattice_rotation : (period_pair_of_tau I).lattice ≃ (period_pair_of_tau I).lattice where
  toFun l := ⟨Complex.I * l, mul_I_mem_square_lattice l.2⟩
  invFun l := ⟨-Complex.I * l, by rw [neg_mul]; exact neg_mem (mul_I_mem_square_lattice l.2)⟩
  left_inv l := Subtype.ext (by
    change -Complex.I * (Complex.I * (l : ℂ)) = l
    linear_combination (-(l : ℂ)) * Complex.I_sq)
  right_inv l := Subtype.ext (by
    change Complex.I * (-Complex.I * (l : ℂ)) = l
    linear_combination (-(l : ℂ)) * Complex.I_sq)

private lemma eisenstein_six_at_i_eq_zero : (period_pair_of_tau I).G 6 = 0 := by
  rw [← CharZero.eq_neg_self_iff, PeriodPair.G, ← tsum_neg, ← square_lattice_rotation.tsum_eq]
  congr 1 with l
  change ((Complex.I * l) ^ 6)⁻¹ = -((l : ℂ) ^ 6)⁻¹
  have abv_100 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Complex.I_sq]
    norm_num
  rw [mul_pow, abv_100, neg_one_mul, inv_neg]

private lemma vanishes_at_i : upper_half_plane_function_1 I = 0 := by
  simp [upper_half_plane_function_1, PeriodPair.g₃, eisenstein_six_at_i_eq_zero]

private lemma upper_half_plane_value_ne_zero_at_i (hS : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant) (hO : valuation_bound_condition_7) :
    upper_half_plane_value I ≠ 0 := by
  let p := 2
  intro h0
  have ha : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 0
  have hb : (![0, 1] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 1
  have hab : (![1, 0] : Fin 2 → ZMod p) ≠ ![0, 1] := fun h => by simpa using congrFun h 0
  have hab' : (![1, 0] : Fin 2 → ZMod p) ≠ -![0, 1] := fun h => by simpa using congrFun h 0
  obtain ⟨eva_108, m, A, β, β', -, h1, h2⟩ := hS p _ _ ha hb hab hab'
  set u := residue_pair_modular_value p ![1, 0] ![0, 1] with hu
  have hc : ContinuousAt (fun τ => ((p : ℂ) ^ m * u τ) * ((p : ℂ) ^ m / u τ)) I :=
    h1.1.continuous.continuousAt.mul h2.1.continuous.continuousAt
  have hu0 : u I = 0 := by simp [hu, residue_pair_modular_value, h0]
  have hpos : (0 : ℝ) < ‖((p : ℂ) ^ m) ^ 2‖ := by
    exact norm_pos_iff.2 (pow_ne_zero _ (pow_ne_zero _
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)))
  have exi_115 : ∀ᶠ τ in nhds I, modular_discriminant τ = 0 := by
    filter_upwards [hc.eventually (Metric.ball_mem_nhds _ hpos)] with τ hτ
    have h_loc_1979 : u τ = 0 := by
      by_contra hne'
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      have : (p : ℂ) ^ m * u τ * ((p : ℂ) ^ m / u τ) = ((p : ℂ) ^ m) ^ 2 := by
        field_simp
      simp only [hu0, mul_zero, div_zero, dist_zero_right, this] at hτ
      exact lt_irrefl _ hτ
    have hd : upper_half_plane_value τ = 0 := by
      simp only [hu, residue_pair_modular_value, div_eq_zero_iff, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, sub_eq_zero] at h_loc_1979
      exact h_loc_1979.resolve_left (eva_108 τ)
    rw [← blo_104, modular_value_1, hd, div_zero]
  have hcont : ContinuousAt ofComplex (I : ℂ) :=
    (mdifferentiableAt_ofComplex (by simp : 0 < (I : ℂ).im)).continuousAt
  rw [ContinuousAt, ofComplex_apply] at hcont
  have hz : ∀ᶠ z in nhds (I : ℂ), modular_discriminant (ofComplex z) - modular_discriminant I = 0 :=
    (hcont.eventually exi_115).mono fun z hz => by rw [hz, exi_115.self_of_nhds, sub_zero]
  have h3 := hO I
  rw [analyticOrderAt_eq_top.2 hz, exi_115.self_of_nhds] at h3
  simp at h3

private lemma upper_half_plane_function_ne_zero_at_i (hS : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant) (hO : valuation_bound_condition_7) :
    upper_half_plane_function I ≠ 0 := by
  intro h
  apply upper_half_plane_value_ne_zero_at_i hS blo_104 hO
  simp [upper_half_plane_value, h, vanishes_at_i]

private lemma modular_discriminant_at_i (hS : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant) (hO : valuation_bound_condition_7) : modular_discriminant I = 1728 := by
  have h4 := upper_half_plane_function_ne_zero_at_i hS blo_104 hO
  rw [← blo_104, modular_value_1, upper_half_plane_value, vanishes_at_i]
  field_simp
  ring

omit [Fact p.Prime] in
private lemma modular_torsion_coordinate_zero_at_i (v : Fin 2 → ZMod p) : modular_torsion_coordinate 0 p v I = 0 := by
  simp [modular_torsion_coordinate, vanishes_at_i]

private lemma eq_or_neg_of_torsion_value_eq (hS : torsion_separation_and_pair_fourier_expansions) {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : modular_torsion_value p a I = modular_torsion_value p b I) : b = a ∨ b = -a := by
  by_contra eva_108
  push Not at eva_108
  exact (hS p a b ha hb (Ne.symm eva_108.1) fun h' => eva_108.2 (by rw [h', neg_neg])).1 I h

private def period_matrix_transform (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 0]

private lemma period_matrix_mul_vec (a : Fin 2 → ZMod p) : (period_matrix_transform p).mulVec a = ![-a 1, a 0] := by
  ext i
  fin_cases i <;> simp [period_matrix_transform, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma period_transform_sq : period_matrix_transform p ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [period_matrix_transform, sq, Matrix.mul_apply, Fin.sum_univ_two]

private lemma quarter_turn_ne_zero_or_self_or_neg (hp : 1000 ≤ p) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ![-a 1, a 0] ≠ 0 ∧ ![-a 1, a 0] ≠ a ∧ ![-a 1, a 0] ≠ -a := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h))
    omega
  have key : a 0 = 0 → a 1 = 0 → False := fun h0 h1 =>
    ha (by ext i; fin_cases i <;> simp [h0, h1])
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have e0 := congrFun h 0 <;> have e1 := congrFun h 1 <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, Pi.zero_apply] at e0 e1
  · exact key e1 (neg_eq_zero.1 e0)
  · have h1 : a 1 = 0 :=
      (mul_eq_zero.1 (by linear_combination -e1 - e0 : (2 : ZMod p) * a 1 = 0)).resolve_left h2
    exact key (by rw [e1, h1]) h1
  · have h0 : a 0 = 0 :=
      (mul_eq_zero.1 (by linear_combination e1 + e0 : (2 : ZMod p) * a 0 = 0)).resolve_left h2
    exact key h0 (by linear_combination h0 - e0)

private lemma torsion_coordinate_smul_S (hW : modular_torsion_coordinate_invariance) (k : Fin 3) (a : Fin 2 → ZMod p) (τ : ℍ) :
    modular_torsion_coordinate k p ((period_matrix_transform p).mulVec a) (ModularGroup.S • τ) = modular_torsion_coordinate k p a τ := by
  rw [← hW k p ModularGroup.S a]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.S, period_matrix_transform]

omit [Fact p.Prime] in
private lemma torsion_value_eq_or_neg (hS : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant) (hO : valuation_bound_condition_7)
    {a b : Fin 2 → ZMod p} (h : modular_torsion_coordinate 1 p b I = modular_torsion_coordinate 1 p a I) :
    modular_torsion_value p b I = modular_torsion_value p a I ∨ modular_torsion_value p b I = -modular_torsion_value p a I := by
  have h4 := upper_half_plane_function_ne_zero_at_i hS blo_104 hO
  have hd := upper_half_plane_value_ne_zero_at_i hS blo_104 hO
  simp only [modular_torsion_coordinate] at h
  field_simp at h
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h

private lemma torsion_value_rotate_and_ne_zero (hW : modular_torsion_coordinate_invariance) (hS : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant) (hO : valuation_bound_condition_7)
    (hp : 1000 ≤ p) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    modular_torsion_value p ![-a 1, a 0] I = -modular_torsion_value p a I ∧ modular_torsion_value p a I ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := quarter_turn_ne_zero_or_self_or_neg hp ha
  have eva_108 : modular_torsion_value p ![-a 1, a 0] I ≠ modular_torsion_value p a I := (hS p _ _ h0 ha h1 h2).1 I
  have h := torsion_coordinate_smul_S hW 1 a I
  rw [show ModularGroup.S • I = I by rw [modular_S_smul]; ext; simp, period_matrix_mul_vec] at h
  have e := (torsion_value_eq_or_neg hS blo_104 hO h).resolve_left eva_108
  exact ⟨e, fun h => eva_108 (by rw [e, h, neg_zero])⟩

private lemma exists_rotation_of_equal_coordinate (hW : modular_torsion_coordinate_invariance) (hS : torsion_separation_and_pair_fourier_expansions)
    (blo_104 : modular_value_eq_discriminant) (hO : valuation_bound_condition_7) (hp : 1000 ≤ p) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : modular_torsion_coordinate 1 p b I = modular_torsion_coordinate 1 p a I) :
    ∃ n : Fin 4, b = (period_matrix_transform p ^ n.val).mulVec a := by
  have h3 : period_matrix_transform p ^ 3 = -period_matrix_transform p := by rw [pow_succ, period_transform_sq, neg_one_mul]
  rcases torsion_value_eq_or_neg hS blo_104 hO h with hx | hx
  · rcases eq_or_neg_of_torsion_value_eq hS ha hb hx.symm with e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨2, by simp [e, period_transform_sq, Matrix.neg_mulVec]⟩
  · rcases eq_or_neg_of_torsion_value_eq hS (quarter_turn_ne_zero_or_self_or_neg hp ha).1 hb
      (by rw [(torsion_value_rotate_and_ne_zero hW hS blo_104 hO hp ha).1, hx]) with e | e
    · exact ⟨1, by rw [e, Fin.val_one, pow_one, period_matrix_mul_vec]⟩
    · exact ⟨3, by
        rw [e, show ((3 : Fin 4) : ℕ) = 3 from rfl, h3, Matrix.neg_mulVec, period_matrix_mul_vec]⟩

private lemma matrix_eq_rotation_pow (hp : 1000 ≤ p) {M : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ a : Fin 2 → ZMod p, a ≠ 0 → ∃ n : Fin 4, M.mulVec a = (period_matrix_transform p ^ n.val).mulVec a) :
    ∃ n : ℕ, M = period_matrix_transform p ^ n := by
  have eva_108 : ∀ t : ZMod p, (![1, t] : Fin 2 → ZMod p) ≠ 0 := fun t e => by
    simpa using congrFun e 0
  choose n hn using fun t => h _ (eva_108 t)
  obtain ⟨s, t, hst, e⟩ := Fintype.exists_ne_map_eq_of_card_lt n
    (by rw [ZMod.card, Fintype.card_fin]; omega)
  refine ⟨n s, ?_⟩
  have hs := hn s
  have ht := hn t
  rw [← e] at ht
  generalize period_matrix_transform p ^ (n s).val = U at hs ht
  have height_bihomogeneous_le : ∀ i, M i 1 = U i 1 ∧ M i 0 = U i 0 := fun i => by
    have e1 := congrFun hs i
    have e2 := congrFun ht i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e1 e2
    have spe_100 : M i 1 = U i 1 :=
      mul_right_cancel₀ (sub_ne_zero.2 hst) (by linear_combination e1 - e2)
    exact ⟨spe_100, by linear_combination e1 - s * spe_100⟩
  ext i j
  fin_cases j
  exacts [(height_bihomogeneous_le i).2, (height_bihomogeneous_le i).1]

private lemma torsion_coordinate_analytic_at_i (hE : torsion_coordinate_fourier_expansion) (k : Fin 3) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : AnalyticAt ℂ (fun z => modular_torsion_coordinate k p a (ofComplex z)) Complex.I := by
  obtain ⟨β, -, hβ, -⟩ := hE k p a ha
  have hm : (valuation_exponent_1 k p : ℂ) ≠ 0 := Nat.cast_ne_zero.2
    (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  have h1 := (UpperHalfPlane.mdifferentiable_iff.1 hβ).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds (show 0 < Complex.I.im by simp))
  have h2 : (fun z => modular_torsion_coordinate k p a (ofComplex z)) = fun z => (valuation_exponent_1 k p : ℂ)⁻¹ *
      ((fun τ => valuation_exponent_1 k p * modular_torsion_coordinate k p a τ) ∘ ofComplex) z := by
    funext z
    simp [hm]
  rw [h2]
  exact analyticAt_const.mul h1

private lemma of_complex_i : ofComplex Complex.I = I := ofComplex_apply I

private noncomputable def residue_pair_value (a : Fin 2 → ZMod p) : ℂ :=
  deriv (fun z => modular_torsion_coordinate 0 p a (ofComplex z)) Complex.I

private lemma residue_pair_value_ne_zero (hW : modular_torsion_coordinate_invariance) (hE : torsion_coordinate_fourier_expansion) (hS : torsion_separation_and_pair_fourier_expansions)
    (blo_104 : modular_value_eq_discriminant) (hR : modular_torsion_square_and_cube) (hO : valuation_bound_condition_7) (hp : 1000 ≤ p) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : residue_pair_value a ≠ 0 := by
  intro h
  have h0 := torsion_coordinate_analytic_at_i hE 0 ha
  have h1 := torsion_coordinate_analytic_at_i hE 1 ha
  have hj : analyticOrderAt (fun z : ℂ => modular_discriminant (ofComplex z) - 1728) Complex.I = 2 := by
    simpa [modular_discriminant_at_i hS blo_104 hO] using hO I
  have h_ne_28 : AnalyticAt ℂ (fun z : ℂ => modular_discriminant (ofComplex z) - 1728) Complex.I :=
    (analyticOrderAt_ne_zero.1 (by rw [hj]; norm_num)).1
  have h_loc_4324 : analyticOrderAt (fun z => modular_torsion_coordinate 1 p a (ofComplex z)) Complex.I = 0 := by
    rw [h1.analyticOrderAt_eq_zero, of_complex_i]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (upper_half_plane_function_ne_zero_at_i hS blo_104 hO))
      (pow_ne_zero _ (torsion_value_rotate_and_ne_zero hW hS blo_104 hO hp ha).2)) (upper_half_plane_value_ne_zero_at_i hS blo_104 hO)
  have h2 : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z => modular_torsion_coordinate 0 p a (ofComplex z)) Complex.I := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h0]
    intro i hi
    interval_cases i
    · rw [iteratedDeriv_zero, of_complex_i, modular_torsion_coordinate_zero_at_i]
    · rw [iteratedDeriv_one]
      exact h
  have e : (fun z => modular_torsion_coordinate 0 p a (ofComplex z)) * (fun z => modular_torsion_coordinate 0 p a (ofComplex z)) =
      (fun z : ℂ => modular_discriminant (ofComplex z) - 1728) * fun z => modular_torsion_coordinate 1 p a (ofComplex z) := by
    funext z
    simpa [sq] using (hR p a (ofComplex z)).1
  have e2 := congrArg (analyticOrderAt · Complex.I) e
  simp only [analyticOrderAt_mul h0 h0, analyticOrderAt_mul h_ne_28 h1, hj, h_loc_4324] at e2
  have h3 := add_le_add h2 h2
  rw [e2] at h3
  exact absurd h3 (by decide)

private lemma residue_pair_value_rotation (hW : modular_torsion_coordinate_invariance) (hE : torsion_coordinate_fourier_expansion) (hp : 1000 ≤ p)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : residue_pair_value ((period_matrix_transform p).mulVec a) = -residue_pair_value a := by
  have hb : (period_matrix_transform p).mulVec a ≠ 0 := by
    rw [period_matrix_mul_vec]
    exact (quarter_turn_ne_zero_or_self_or_neg hp ha).1
  have hI : (-Complex.I)⁻¹ = Complex.I := by simp
  have hinv : HasDerivAt (fun z : ℂ => (-z)⁻¹) (-1) Complex.I := by
    convert (hasDerivAt_neg Complex.I).inv (neg_ne_zero.2 Complex.I_ne_zero) using 1
    simp
  have hd := (torsion_coordinate_analytic_at_i hE 0 hb).differentiableAt.hasDerivAt
  rw [← hI] at hd
  have hc := hd.comp Complex.I hinv
  have exi_115 : (fun z => modular_torsion_coordinate 0 p a (ofComplex z)) =ᶠ[nhds Complex.I]
      (fun z => modular_torsion_coordinate 0 p ((period_matrix_transform p).mulVec a) (ofComplex z)) ∘ fun z : ℂ => (-z)⁻¹ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds (show 0 < Complex.I.im by simp)] with z hz
    rw [← torsion_coordinate_smul_S hW, ofComplex_apply_of_im_pos hz, modular_S_smul,
      Function.comp_apply, ← ofComplex_apply (UpperHalfPlane.mk _ _)]
  rw [residue_pair_value, residue_pair_value, (hc.congr_of_eventuallyEq exi_115).deriv, hI]
  ring

private lemma residue_pair_value_rotation_pow (hW : modular_torsion_coordinate_invariance) (hE : torsion_coordinate_fourier_expansion) (hp : 1000 ≤ p)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) (n : ℕ) : (period_matrix_transform p ^ n).mulVec a ≠ 0 ∧
      residue_pair_value ((period_matrix_transform p ^ n).mulVec a) = (-1) ^ n * residue_pair_value a := by
  induction n with
  | zero => simp [ha]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, residue_pair_value_rotation hW hE hp ih.1, ih.2,
      period_matrix_mul_vec]
    exact ⟨(quarter_turn_ne_zero_or_self_or_neg hp ih.1).1, by ring⟩

private noncomputable def transformed_vector_term (h : GL (Fin 2) (ZMod p)) (τ : ℍ)
    (exists_uniform_adjoint_residual_bound : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) : ℂ :=
  modular_torsion_coordinate exists_uniform_adjoint_residual_bound.1 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate.mulVec exists_uniform_adjoint_residual_bound.2.1) τ

private noncomputable def matrix_weight_translate_1 (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (h : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ :=
  matrix_fourier_transform fun Y => w (Y * (h⁻¹ : GL (Fin 2) (ZMod p)))

private lemma polynomial_value_eq_weighted_sum (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    ∑ Y₀, w Y₀ * modular_polynomial_value f Y₀ 0 X τ =
      ∑ h, matrix_weight_translate_1 w h X * MvPolynomial.aeval (transformed_vector_term h τ) f := by
  have key : ∀ Y, ∑ Y₀, w Y₀ * modular_polynomial_eval f Y₀ 0 Y τ = ∑ h : GL (Fin 2) (ZMod p),
      w (Y * (h⁻¹ : GL (Fin 2) (ZMod p))) * MvPolynomial.aeval (transformed_vector_term h τ) f := by
    intro Y
    simp only [modular_polynomial_eval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [← Units.mul_inv_eq_iff_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, zero_mul, AddChar.map_zero_eq_one, one_mul]
    rfl
  calc ∑ Y₀, w Y₀ * modular_polynomial_value f Y₀ 0 X τ
      = matrix_fourier_transform (fun Y => ∑ Y₀, w Y₀ * modular_polynomial_eval f Y₀ 0 Y τ) X := by
        simp only [modular_polynomial_value, matrix_fourier_transform, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [key, matrix_weight_translate_1, matrix_fourier_transform, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma weighted_polynomial_sum_mem (hW : modular_torsion_coordinate_invariance) (hE : torsion_coordinate_fourier_expansion) (hG : torsion_fourier_coeff_galois_action)
    (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ) :
    (fun X τ => ∑ h, matrix_weight_translate_1 w h X * MvPolynomial.eval (transformed_vector_term h τ) g) ∈
      Submodule.span ℂ {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ | modular_family_condition_3 F} := by
  induction g using MvPolynomial.induction_on' with
  | monomial m a =>
    have e : (fun X τ => ∑ h, matrix_weight_translate_1 w h X *
        MvPolynomial.eval (transformed_vector_term h τ) (MvPolynomial.monomial m a)) =
        a • ∑ Y₀, w Y₀ • modular_polynomial_value (MvPolynomial.monomial m 1) Y₀ 0 := by
      funext X τ
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, polynomial_value_eq_weighted_sum,
        MvPolynomial.eval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun Y₀ _ => Submodule.smul_mem _ _
      (Submodule.subset_span (modular_family_polynomial_value hW hE hG _ _ _)))
  | add f g hf hg =>
    convert Submodule.add_mem _ hf hg using 1
    funext X τ
    simp only [map_add, mul_add, Finset.sum_add_distrib, Pi.add_apply]

open Classical in
private lemma exists_interpolating_indicator {ι σ : Type*} [Fintype ι] (x : ι → σ → ℂ) (x₀ : σ → ℂ) :
    ∃ g : MvPolynomial σ ℂ, ∀ i, MvPolynomial.eval (x i) g = if x i = x₀ then 1 else 0 := by
  have h : ∀ i, ∃ g : MvPolynomial σ ℂ, MvPolynomial.eval x₀ g = 1 ∧
      (x i ≠ x₀ → MvPolynomial.eval (x i) g = 0) := by
    intro i
    by_cases hi : x i = x₀
    · exact ⟨1, map_one _, fun h => absurd hi h⟩
    · obtain ⟨s, hs⟩ := Function.ne_iff.1 hi
      refine ⟨MvPolynomial.C (x₀ s - x i s)⁻¹ * (MvPolynomial.X s - MvPolynomial.C (x i s)),
        ?_, fun _ => by simp⟩
      simp [sub_ne_zero.2 hs.symm]
  choose g hg using h
  refine ⟨∏ i, g i, fun i => ?_⟩
  rw [map_prod]
  split_ifs with hi
  · simp [hi, fun j => (hg j).1]
  · exact Finset.prod_eq_zero (Finset.mem_univ i) ((hg i).2 hi)

private lemma analytic_transformed_polynomial_at_i (hE : torsion_coordinate_fourier_expansion) (h : GL (Fin 2) (ZMod p))
    (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ) :
    DifferentiableAt ℂ (fun z => MvPolynomial.eval (transformed_vector_term h (ofComplex z)) g) Complex.I := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simpa using hf.fun_add hg
  | mul_X f exists_uniform_adjoint_residual_bound hf =>
    simpa [transformed_vector_term] using hf.fun_mul
      (torsion_coordinate_analytic_at_i hE exists_uniform_adjoint_residual_bound.1 (adjugate_mul_vec_ne_zero_1 h exists_uniform_adjoint_residual_bound.2.2)).differentiableAt

private lemma exists_period_transform_power (hW : modular_torsion_coordinate_invariance) (hS : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant)
    (hO : valuation_bound_condition_7) (hp : 1000 ≤ p) {h : GL (Fin 2) (ZMod p)}
    (e : transformed_vector_term h I = transformed_vector_term 1 I) :
    ∃ n : ℕ, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate = period_matrix_transform p ^ n ∧
      ((h⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = period_matrix_transform p ^ n := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate = period_matrix_transform p ^ n :=
    matrix_eq_rotation_pow hp fun a ha =>
      exists_rotation_of_equal_coordinate hW hS blo_104 hO hp ha (adjugate_mul_vec_ne_zero_1 h ha)
        (by simpa [transformed_vector_term] using congrFun e (1, ⟨a, ha⟩))
  refine ⟨n, hn, Units.inv_eq_of_mul_eq_one_right ?_⟩
  have dif_105 := congrArg Matrix.det hn
  rw [Matrix.det_adjugate, Matrix.det_pow] at dif_105
  simp only [Fintype.card_fin, Nat.add_one_sub_one, pow_one, period_matrix_transform, Matrix.det_fin_two_of,
    mul_zero, mul_one, zero_sub, neg_neg, one_pow] at dif_105
  rw [← hn, Matrix.mul_adjugate, dif_105, one_smul]

private lemma period_power_matrix_action {v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} {ε : ℂ}
    (hU : ∀ X, matrix_transform v X = ε * v X) {h : GL (Fin 2) (ZMod p)} {n : ℕ}
    (hn : ((h⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = period_matrix_transform p ^ n)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrix_weight_translate_1 (matrix_fourier_transform v) h X = ε ^ n * v X := by
  have coefficient_linear_map_3 : ∀ (c : ℂ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) Y,
      matrix_fourier_transform (fun Z => c * f Z) Y = c * matrix_fourier_transform f Y := by
    intro c f Y
    simp only [matrix_fourier_transform, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have ten_101 : ∀ (m : ℕ) Y,
      matrix_fourier_transform v (Y * period_matrix_transform p ^ m) = ε ^ m * matrix_fourier_transform v Y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro Y
      rw [pow_succ, ← Matrix.mul_assoc, period_matrix_transform, ← fourier_transform_matrix_transform,
        show matrix_transform v = fun Z => ε * v Z from funext hU, coefficient_linear_map_3, ← period_matrix_transform, ih]
      ring
  rw [matrix_weight_translate_1, hn]
  simp only [ten_101]
  rw [coefficient_linear_map_3, matrix_fourier_involutive]

theorem even_matrix_weight_relation (hW : modular_torsion_coordinate_invariance) (hE : torsion_coordinate_fourier_expansion) (hG : torsion_fourier_coeff_galois_action) (hS : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant)
    (hR : modular_torsion_square_and_cube) (hO : valuation_bound_condition_7) (hp : 1000 ≤ p) (k : ℕ) (hk : k < 2) (v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (wed_100 : ∀ X, v (-X) = v X) (hU : ∀ X, matrix_transform v X = (-1) ^ k * v X) :
    ∃ (n : ℕ) (F : Fin n → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (a : Fin n → ℂ), (∀ i, modular_family_condition_3 (F i)) ∧
      ∀ X, (∀ l < k, iteratedDeriv l (fun z => ∑ i, a i * F i X (ofComplex z)) Complex.I = 0) ∧
        iteratedDeriv k (fun z => ∑ i, a i * F i X (ofComplex z)) Complex.I = v X := by
  classical
  have _ := wed_100
  obtain ⟨g, hg⟩ := exists_interpolating_indicator (fun h : GL (Fin 2) (ZMod p) => transformed_vector_term h I)
    (transformed_vector_term 1 I)
  set T := Finset.univ.filter fun h : GL (Fin 2) (ZMod p) => transformed_vector_term h I = transformed_vector_term 1 I
    with hT
  have hN : (T.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, by simp [hT]⟩)
  have ha : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun e => by simpa using congrFun e 0
  have hD := residue_pair_value_ne_zero hW hE hS blo_104 hR hO hp ha
  obtain ⟨n, a, F, hF⟩ := Submodule.mem_span_set'.1 (weighted_polynomial_sum_mem hW hE hG
    (matrix_fourier_transform v) (MvPolynomial.C ((T.card : ℂ) * residue_pair_value ![(1 : ZMod p), 0] ^ k)⁻¹ *
      MvPolynomial.X (0, ⟨_, ha⟩) ^ k * g))
  refine ⟨n, fun i => (F i).1, a, fun i => (F i).2, fun X => ?_⟩
  have e : (fun z => ∑ i, a i * (F i).1 X (ofComplex z)) = fun z => ∑ h,
      matrix_weight_translate_1 (matrix_fourier_transform v) h X *
        (((T.card : ℂ) * residue_pair_value ![(1 : ZMod p), 0] ^ k)⁻¹ *
          transformed_vector_term h (ofComplex z) (0, ⟨_, ha⟩) ^ k *
            MvPolynomial.eval (transformed_vector_term h (ofComplex z)) g) := by
    funext z
    simpa using congrFun (congrFun hF X) (ofComplex z)
  have hsum : ∀ d : GL (Fin 2) (ZMod p) → ℂ, (∀ h ∈ T, d h = (T.card : ℂ)⁻¹ * v X) →
      ∑ h, d h * MvPolynomial.eval (transformed_vector_term h I) g = v X := by
    intro d hd
    simp only [hg, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_congr rfl hd, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [e]
  interval_cases k
  · refine ⟨fun l hl => absurd hl (Nat.not_lt_zero l), ?_⟩
    simp only [iteratedDeriv_zero, of_complex_i, ← mul_assoc]
    refine hsum _ fun h hh => ?_
    obtain ⟨m, -, hm⟩ := exists_period_transform_power hW hS blo_104 hO hp (Finset.mem_filter.1 hh).2
    rw [period_power_matrix_action hU hm]
    simp [mul_comm]
  · refine ⟨fun l hl => ?_, ?_⟩
    · obtain rfl : l = 0 := by omega
      simp [of_complex_i, transformed_vector_term,   modular_torsion_coordinate_zero_at_i]
    · have has_deriv_at_radial_eval := HasDerivAt.fun_sum (u := Finset.univ) fun (h : GL (Fin 2) (ZMod p)) _ =>
        ((((torsion_coordinate_analytic_at_i hE 0
          (adjugate_mul_vec_ne_zero_1 h ha)).differentiableAt.hasDerivAt.const_mul
            ((T.card : ℂ) * residue_pair_value ![(1 : ZMod p), 0])⁻¹).mul
          (analytic_transformed_polynomial_at_i hE h g).hasDerivAt).const_mul
            (matrix_weight_translate_1 (matrix_fourier_transform v) h X))
      simp only [iteratedDeriv_one, pow_one]
      refine has_deriv_at_radial_eval.deriv.trans ?_
      simp only [of_complex_i, modular_torsion_coordinate_zero_at_i, mul_zero, zero_mul, add_zero, ← mul_assoc]
      refine hsum _ fun h hh => ?_
      obtain ⟨m, hm', hm⟩ :=
        exists_period_transform_power hW hS blo_104 hO hp (Finset.mem_filter.1 hh).2
      rw [period_power_matrix_action hU hm, hm', ← residue_pair_value,
        (residue_pair_value_rotation_pow hW hE hp ha m).2]
      have hsq : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      rw [pow_one]
      field_simp
      rw [hsq]
      ring

end Corollaries_1
