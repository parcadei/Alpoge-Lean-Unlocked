import Mathlib
import P.SquareCornerBounds_M61624

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix
section h_arg_13390
variable {K : Type} [Field K] (v : Val K)

theorem valuation_nat_cast_le_one_12 (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih => push_cast; exact (v.nonarchimedean_sum_le_one_mul _ _).trans (max_le ih (by simp))

theorem valuation_int_le_one (m : ℤ) : v.ν (m : K) ≤ 1 := by
  cases m with
  | ofNat k => simpa using valuation_nat_cast_le_one_12 v k
  | negSucc k => simp only [Int.cast_negSucc, AbsoluteValue.map_neg]; exact_mod_cast valuation_nat_cast_le_one_12 v (k + 1)

variable {n : ℕ} (L : IntegralLieBracket n)

theorem valuation_det_form_le_one : v.ν (scaled_mul_mem_filtration L K).det ≤ 1 := by
  have e : (scaled_mul_mem_filtration L K).det = (((scaled_mul_mem_filtration L ℤ).det : ℤ) : K) := (Int.cast_det (scaled_mul_mem_filtration L ℤ)).symm
  rw [e]; exact valuation_int_le_one v _

theorem factorial_valuation_lower_bound {c : ℕ} {b : ℝ} (ok : AffineRelationSystem L v c b) : 1 ≤ b ∧ ∀ k : ℕ, k ≤ 2 * c → 1 ≤ b * v.ν (k.factorial : K) := by
  have h1 := ok.2
  rw [map_mul] at h1
  have a := valuation_det_form_le_one v L
  have f := valuation_nat_cast_le_one_12 v (2 * c).factorial
  have a0 := v.ν.nonneg (scaled_mul_mem_filtration L K).det
  have pair_eq_code_of_equality := v.ν.nonneg ((2 * c).factorial : K)
  have bp : 0 < b := by
    by_contra hb; push_neg at hb
    nlinarith [mul_nonneg pair_eq_code_of_equality a0]
  refine ⟨?_, fun k hk => ?_⟩
  · nlinarith [mul_le_mul f a a0 zero_le_one]
  · obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hk
    have e : ((2 * c).factorial : K) = (k.factorial : K) * (q : K) := by exact_mod_cast congrArg (Nat.cast : ℕ → K) hq
    have hle : v.ν ((2 * c).factorial : K) ≤ v.ν (k.factorial : K) := by
      rw [e, map_mul]
      exact (mul_le_mul_of_nonneg_left (valuation_nat_cast_le_one_12 v q) (v.ν.nonneg _)).trans (mul_one _).le
    nlinarith [mul_le_mul_of_nonneg_right hle a0, mul_le_mul_of_nonneg_left a (v.ν.nonneg (k.factorial : K))]

theorem ad_separating_coordinates {r : ℝ} {x : complex_coordinate_condition n K} (tendsto_inv_pow_at_top_zero : 0 ≤ r) (hx : Ari_100 v r x) : SeparatingLevelCoordinates v r (ad L K x) := fun p q => by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact log_sum_le_weighted_fibre_sum _ tendsto_inv_pow_at_top_zero fun i _ => by
    rw [map_mul]; exact (mul_le_mul (hx i) (valuation_int_le_one v _) (v.ν.nonneg _) tendsto_inv_pow_at_top_zero).trans (mul_one r).le

variable {v} in
theorem coordinate_bound_mono {r s : ℝ} {A : transform_compatible n K} (a : SeparatingLevelCoordinates v r A) (h : r ≤ s) : SeparatingLevelCoordinates v s A := fun p q => (a p q).trans h

variable {v} in
theorem coordinate_bound_pow {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) {A : transform_compatible n K} (a : SeparatingLevelCoordinates v r A) (k : ℕ) : SeparatingLevelCoordinates v (r ^ k) (A ^ k) := by
  induction k with
  | zero => simpa using (separating_identity : SeparatingLevelCoordinates v 1 (1 : transform_compatible n K))
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul a (pow_nonneg tendsto_inv_pow_at_top_zero _) tendsto_inv_pow_at_top_zero

variable [CharZero K]

variable {v} in
theorem coordinate_bound_smul {s t : ℝ} {q : ℚ} (hq : v.ν (q : K) ≤ s) (s0 : 0 ≤ s) {A : transform_compatible n K} (a : SeparatingLevelCoordinates v t A) :
    SeparatingLevelCoordinates v (s * t) (q • A) := fun p p' => by
  rw [Matrix.smul_apply, Rat.smul_def, map_mul]
  exact mul_le_mul hq (a p p') (v.ν.nonneg _) s0

theorem nilpotent_pow_dim_eq_zero {A : transform_compatible n K} (hA : IsNilpotent A) : A ^ n = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
  have h2 : A.charpoly = Polynomial.X ^ Fintype.card (Fin n) := sub_eq_zero.1 h1.eq_zero
  have := Matrix.aeval_self_charpoly A
  rwa [h2, map_pow, Polynomial.aeval_X, Fintype.card_fin] at this

theorem commute_nilpotent_exp {A w : transform_compatible n K} (hA : IsNilpotent A) (hc : Commute w A) : Commute w (IsNilpotent.exp A) := by
  rw [IsNilpotent.exp_eq_sum (nilpotent_pow_dim_eq_zero hA)]
  exact Commute.sum_right _ _ _ fun i _ => (hc.pow_right i).smul_right _

end h_arg_13390

section h_arg_450
variable {n : ℕ} (L : IntegralLieBracket n) (K : Type) [Field K] [CharZero K]

def lie_algebra_carrier {n : ℕ} (_ : IntegralLieBracket n) (K : Type) : Type := complex_coordinate_condition n K

instance scalar_extension_add_comm_group : AddCommGroup (lie_algebra_carrier L K) := inferInstanceAs (AddCommGroup (complex_coordinate_condition n K))

instance scalar_extension_lie_ring : LieRing (lie_algebra_carrier L K) :=
  { (inferInstance : AddCommGroup (lie_algebra_carrier L K)) with
    bracket := fun x y => (ad L K x *ᵥ y : complex_coordinate_condition n K)
    add_lie := fun x y z => (congrArg (· *ᵥ (id z : complex_coordinate_condition n K)) (finite_scale_index.L.ad_add_3 (L := L) (id x : complex_coordinate_condition n K) (id y))).trans
      (add_mulVec _ _ _)
    lie_add := fun x y z => mulVec_add (ad L K x) (id y : complex_coordinate_condition n K) (id z)
    lie_self := fun x => finite_scale_index.L.ad_mul_vec_self_1 (L := L) x
    leibniz_lie := fun x y z => finite_scale_index.L.exists_section_derivative_matrix (L := L) x y z }

instance scalar_extension_module : Module K (lie_algebra_carrier L K) := inferInstanceAs (Module K (complex_coordinate_condition n K))
instance scalar_extension_lie_algebra : LieAlgebra K (lie_algebra_carrier L K) where
  lie_smul := fun t x y => Matrix.mulVec_smul (ad L K x) t (id y : complex_coordinate_condition n K)
instance scalar_extension_rat_module : Module ℚ (lie_algebra_carrier L K) := inferInstanceAs (Module ℚ (complex_coordinate_condition n K))

variable {L K}

theorem nilpotent_exp_is_parabolic {y : complex_coordinate_condition n K} (hy : IsNilpotent (ad L K y)) : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L (IsNilpotent.exp (ad L K y)) := by
  let D := LieDerivation.ad K (lie_algebra_carrier L K) (y : lie_algebra_carrier L K)
  have e : ∀ z : complex_coordinate_condition n K, (D : Module.End K (lie_algebra_carrier L K)) z = ad L K y *ᵥ z := fun z => by
    first
    | exact (LieDerivation.ad_apply_apply K (lie_algebra_carrier L K) y z).trans rfl
    | (rw [LieDerivation.coeFn_coe]; exact (LieDerivation.ad_apply_apply K (lie_algebra_carrier L K) y z).trans rfl)
    | (simp only [D, LieDerivation.coeFn_coe, LieDerivation.ad_apply_apply]; rfl)
  have hp : ∀ (k : ℕ) (z : complex_coordinate_condition n K), ((D : Module.End K (lie_algebra_carrier L K)) ^ k) z = (ad L K y ^ k) *ᵥ z := by
    intro k
    induction k with
    | zero => intro z; rw [pow_zero, pow_zero, one_mulVec]; rfl
    | succ k ih => intro z; rw [pow_succ', pow_succ', ← mulVec_mulVec, ← ih]; exact e _
  have hD : IsNilpotent (D : Module.End K (lie_algebra_carrier L K)) := by
    obtain ⟨k, hk⟩ := hy
    exact ⟨k, LinearMap.ext fun (z : complex_coordinate_condition n K) => (hp k z).trans (by rw [hk, zero_mulVec]; rfl)⟩
  have hk := nilpotent_pow_dim_eq_zero hy
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ z : complex_coordinate_condition n K, (IsNilpotent.exp (D : Module.End K (lie_algebra_carrier L K))) z = IsNilpotent.exp (ad L K y) *ᵥ z := by
    intro z
    have h_loc_18474 : (D : Module.End K (lie_algebra_carrier L K)) ^ n = 0 := LinearMap.ext fun (w : complex_coordinate_condition n K) => (hp n w).trans (by rw [hk, zero_mulVec]; rfl)
    rw [IsNilpotent.exp_eq_sum hk, IsNilpotent.exp_eq_sum h_loc_18474, Matrix.sum_mulVec]
    refine (show ∀ (s : Finset ℕ) (F : ℕ → Module.End K (lie_algebra_carrier L K)), (∑ i ∈ s, F i) z = ∑ i ∈ s, F i z from
      fun s F => by
        first
        | exact LinearMap.sum_apply s F z
        | simp only [LinearMap.coeFn_sum, Finset.sum_apply]) _ _ |>.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, ← hp i z]
    rfl
  intro x
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have hx : ∀ w : complex_coordinate_condition n K, (D.exp hD) w = IsNilpotent.exp (ad L K y) *ᵥ w := fun w =>
    (LieDerivation.exp_map_apply D hD w).trans (parabolic_lie_automorphism_exp_of_nilpotent_ad w)
  have hl := (D.exp hD).map_lie (@id (lie_algebra_carrier L K) x) (@id (lie_algebra_carrier L K) (Pi.single j 1))
  exact (hx (⁅@id (lie_algebra_carrier L K) x, @id (lie_algebra_carrier L K) (Pi.single j 1)⁆ : lie_algebra_carrier L K)).symm.trans
    (hl.trans (congrArg₂ (fun p q : complex_coordinate_condition n K => ad L K p *ᵥ q) (hx x) (hx (Pi.single j 1))))

end h_arg_450


section h_arg_1041
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K]

def exp_ad_unit {y : complex_coordinate_condition n K} (hy : IsNilpotent (ad L K y)) : GL (Fin n) K :=
  ⟨IsNilpotent.exp (ad L K y), IsNilpotent.exp (-ad L K y), IsNilpotent.exp_mul_exp_neg_self hy,
    IsNilpotent.exp_neg_mul_exp_self hy⟩

theorem exp_ad_mem_group {y : complex_coordinate_condition n K} (hy : IsNilpotent (ad L K y)) {g : GL (Fin n) K}
    (hg : g.1 = IsNilpotent.exp (ad L K y)) : g ∈ G L K := by
  have hy' : IsNilpotent (ad L K (-y)) := by rw [finite_scale_index.L.ad_neg_2]; exact hy.neg
  have hinv : (g⁻¹ : GL (Fin n) K).1 = IsNilpotent.exp (ad L K (-y)) := by
    rw [finite_scale_index.L.ad_neg_2]
    exact Units.inv_eq_of_mul_eq_one_right (by rw [hg]; exact IsNilpotent.exp_mul_exp_neg_self hy)
  refine Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩, (Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩⟩
  · show finite_scale_index.L.SurjectiveParabolicLieEndomorphism L g.1
    rw [hg]; exact nilpotent_exp_is_parabolic hy
  · show finite_scale_index.L.SurjectiveParabolicLieEndomorphism L (g⁻¹ : GL (Fin n) K).1
    rw [hinv]; exact nilpotent_exp_is_parabolic hy'
  · rw [Submonoid.mem_centralizer_iff]
    intro w hw
    rw [hg]; exact commute_nilpotent_exp hy (hw y)
  · rw [Submonoid.mem_centralizer_iff]
    intro w hw
    rw [hinv]; exact commute_nilpotent_exp hy' (hw (-y))

def conjugation_ring_hom (k : GL (Fin n) K) : transform_compatible n K →+* transform_compatible n K where
  toFun M := k.1 * M * (k⁻¹ : GL (Fin n) K).1
  map_one' := by rw [mul_one, Units.mul_inv]
  map_mul' M N := by
    show k.1 * (M * N) * (k⁻¹ : GL (Fin n) K).1 =
      (k.1 * M * (k⁻¹ : GL (Fin n) K).1) * (k.1 * N * (k⁻¹ : GL (Fin n) K).1)
    rw [show (k.1 * M * (k⁻¹ : GL (Fin n) K).1) * (k.1 * N * (k⁻¹ : GL (Fin n) K).1) =
      k.1 * M * ((k⁻¹ : GL (Fin n) K).1 * k.1) * N * (k⁻¹ : GL (Fin n) K).1 by simp only [mul_assoc],
      Units.inv_mul, mul_one]
    simp only [mul_assoc]
  map_zero' := by simp
  map_add' M N := by simp [mul_add, add_mul]

end h_arg_1041

theorem determinant_product_equations_of_nilpotent_ad : polynomial_methods_intermediate_field_condition := by
  intro c
  refine ⟨c, fun n L K _ _ v b ok => ?_⟩
  obtain ⟨evr_100, hf⟩ := factorial_valuation_lower_bound v L ok
  have exi_122 : (0 : ℝ) ≤ b := by linarith
  refine ⟨(Subgroup.closure_le _).2 ?_, ?_, ?_⟩
  · rintro g ⟨y, hn, hg⟩
    exact exp_ad_mem_group hn hg
  · rintro y g k ⟨hn, hg⟩ hk
    have eventually_det_norm_controls_sum : ad L K (k.1 *ᵥ y) = conjugation_ring_hom k (ad L K y) := hk.adjoint_matrix_eq k.mul_inv y
    refine ⟨by rw [eventually_det_norm_controls_sum]; exact hn.map (conjugation_ring_hom k), ?_⟩
    rw [eventually_det_norm_controls_sum, ← IsNilpotent.map_exp hn (conjugation_ring_hom k), ← hg]
    rfl
  · intro y hy
    refine ⟨exp_ad_unit hy, ⟨hy, rfl⟩, ⟨by rw [finite_scale_index.L.ad_neg_2]; exact hy.neg, ?_⟩, ?_⟩
    · show IsNilpotent.exp (-ad L K y) = _
      rw [finite_scale_index.L.ad_neg_2]
    intro r tendsto_inv_pow_at_top_zero norm_leading_coeff_mul_le hr
    have hA := ad_separating_coordinates v L tendsto_inv_pow_at_top_zero hr
    show SeparatingLevelCoordinates v (b ^ c * r) (IsNilpotent.exp (ad L K y) - 1)
    rw [IsNilpotent.exp_eq_sum (nilpotent_pow_dim_eq_zero hy)]
    have hn2 := ok.1
    rcases n with _ | m
    · intro i; exact i.elim0
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
    refine Finset.sum_induction _ (SeparatingLevelCoordinates v (b ^ c * r)) (fun _ _ p q => p.add q)
      (fun _ _ => by simpa using mul_nonneg (pow_nonneg exi_122 c) tendsto_inv_pow_at_top_zero) fun i hi => ?_
    have hi' : i + 1 ≤ c := by have := Finset.mem_range.1 hi; omega
    have hq : v.ν ((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K) ≤ b := by
      rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀]
      have h1 := hf (i + 1) (by omega)
      have hp : 0 < v.ν ((i + 1).factorial : K) := by
        by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg ((i + 1).factorial : K)]
      calc (v.ν ((i + 1).factorial : K))⁻¹ = (v.ν ((i + 1).factorial : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν ((i + 1).factorial : K))⁻¹ * (b * v.ν ((i + 1).factorial : K)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    refine coordinate_bound_mono (coordinate_bound_smul hq exi_122 (coordinate_bound_pow tendsto_inv_pow_at_top_zero hA (i + 1))) ?_
    calc b * r ^ (i + 1) = b * r ^ i * r := by ring
      _ ≤ b * b ^ i * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tendsto_inv_pow_at_top_zero norm_leading_coeff_mul_le i) exi_122) tendsto_inv_pow_at_top_zero
      _ = b ^ (i + 1) * r := by ring
      _ ≤ b ^ c * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ evr_100 hi') tendsto_inv_pow_at_top_zero

end finite_scale_index.finitary_prime_condition
