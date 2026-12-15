import P.SeparatedBasisData_M52151

namespace NumberFieldEmbeddings_1.RelativeForm_1

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField Height Module ComplexTorusAction exponential_integrability_flag_lifting w_arith.AbelianHeights_1.RelativeForm_1
open scoped Polynomial AlgebraicGeometry

namespace ArithmeticGeometry

open MvPolynomial

section DifferentialExactness

variable {σ ν : Type}

theorem eval_smul_of_homogeneous_ternary {H : MvPolynomial σ ℂ} {D : ℕ} (hH : H.IsHomogeneous D)
    (t : ℂ) (y : σ → ℂ) : eval (t • y) H = t ^ D * eval y H := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ i ∈ d.support, d i = D := by
    have := hH (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, e]
  ring

def hypersurface_of_finite_trdeg : Option ν → Option (Option ν) := fun o => o.elim none fun k => some (some k)

theorem coordinate_inclusion_injective : Function.Injective (hypersurface_of_finite_trdeg (ν := ν)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [hypersurface_of_finite_trdeg]

noncomputable def atlas_endomorphism :
    MvPolynomial (Option (Option ν)) ℂ →ₐ[ℂ] MvPolynomial (Option ν) ℂ :=
  aeval fun o => o.elim (X none) fun o' => o'.elim 1 fun k => X (some k)

noncomputable def exists_homogeneous_extension (D : ℕ) (B : MvPolynomial (Option ν) ℂ) :
    MvPolynomial (Option (Option ν)) ℂ :=
  ∑ j ∈ Finset.range (D + 1), homogeneousComponent j (rename hypersurface_of_finite_trdeg B) * X (some none) ^ (D - j)

theorem homogenize_is_homogeneous (D : ℕ) (B : MvPolynomial (Option ν) ℂ) :
    (exists_homogeneous_extension D B).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun j hj => ?_
  have := (homogeneousComponent_isHomogeneous j (rename hypersurface_of_finite_trdeg B)).mul
    ((isHomogeneous_X ℂ (some none : Option (Option ν))).pow (D - j))
  convert this using 1
  rw [Finset.mem_range] at hj
  omega

theorem dehomogenize_rename (B : MvPolynomial (Option ν) ℂ) :
    atlas_endomorphism (rename hypersurface_of_finite_trdeg B) = B := by
  rw [atlas_endomorphism, aeval_rename]
  convert aeval_X_left_apply B
  funext o
  rcases o with _ | _ <;> rfl

theorem dehomogenize_homogeneous_extension {D : ℕ} {B : MvPolynomial (Option ν) ℂ} (hB : B.totalDegree ≤ D) :
    atlas_endomorphism (exists_homogeneous_extension D B) = B := by
  have e : ∑ j ∈ Finset.range (D + 1), homogeneousComponent j (rename hypersurface_of_finite_trdeg B) =
      rename hypersurface_of_finite_trdeg B := by
    conv_rhs => rw [← sum_homogeneousComponent (rename hypersurface_of_finite_trdeg B)]
    refine (Finset.sum_subset (Finset.range_subset_range.2 ?_) fun j _ hj => ?_).symm
    · have := totalDegree_rename_le hypersurface_of_finite_trdeg B
      omega
    · refine homogeneousComponent_eq_zero _ _ ?_
      rw [Finset.mem_range] at hj
      omega
  have one : atlas_endomorphism (X (some none) : MvPolynomial (Option (Option ν)) ℂ) = 1 := by
    simp [atlas_endomorphism]
  simp only [exists_homogeneous_extension, map_sum, map_mul, map_pow, one, one_pow, mul_one]
  rw [← map_sum, e, dehomogenize_rename]

theorem degree_of_homogenization_le (D : ℕ) (B : MvPolynomial (Option ν) ℂ) :
    (exists_homogeneous_extension D B).degreeOf none ≤ B.degreeOf none := by
  classical
  refine (degreeOf_sum_le _ _ _).trans
    (Finset.sup_le fun j _ => (degreeOf_mul_le _ _ _).trans ?_)
  have h1 : (homogeneousComponent j (rename hypersurface_of_finite_trdeg B)).degreeOf none ≤ B.degreeOf none := by
    rw [degreeOf_le_iff]
    intro m hm
    rw [← degreeOf_rename_of_injective coordinate_inclusion_injective none]
    refine monomial_le_degreeOf _ ?_
    rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
    rw [MvPolynomial.mem_support_iff]
    split_ifs at hm
    · exact hm
    · exact absurd rfl hm
  have h2 : (X (some none) ^ (D - j) : MvPolynomial (Option (Option ν)) ℂ).degreeOf none = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans ?_)
    simp [degreeOf_X]
  omega

theorem atlas_endomorphism_evaluation (y : Option (Option ν) → ℂ) (hy : y (some none) = 1)
    (H : MvPolynomial (Option (Option ν)) ℂ) : eval (y ∘ hypersurface_of_finite_trdeg) (atlas_endomorphism H) = eval y H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [atlas_endomorphism]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    rcases o with _ | _ | k <;> simp [atlas_endomorphism, hypersurface_of_finite_trdeg, hy]

theorem normalized_coordinate_action {H : MvPolynomial (Option (Option ν)) ℂ} {D : ℕ}
    (hH : H.IsHomogeneous D) (y : Option (Option ν) → ℂ) (hy : y (some none) ≠ 0) :
    eval y H =
      y (some none) ^ D * eval (fun o => y (hypersurface_of_finite_trdeg o) / y (some none)) (atlas_endomorphism H) := by
  have e : y = y (some none) • fun o => y o / y (some none) := funext fun o => by
    simp [mul_div_cancel₀ _ hy]
  conv_lhs => rw [e]
  rw [eval_smul_of_homogeneous_ternary hH]
  congr 1
  exact (atlas_endomorphism_evaluation _ (div_self hy) H).symm

theorem homogeneous_eq_zero_of_dehomogenization_zero {H : MvPolynomial (Option (Option ν)) ℂ} {D : ℕ}
    (hH : H.IsHomogeneous D) (h : atlas_endomorphism H = 0) : H = 0 := by
  have : H * X (some none) = 0 := MvPolynomial.funext fun y => by
    rw [map_mul, eval_X, map_zero]
    by_cases hy : y (some none) = 0
    · rw [hy, mul_zero]
    · rw [normalized_coordinate_action hH y hy, h, map_zero, mul_zero, zero_mul]
  exact (mul_eq_zero.1 this).resolve_right (X_ne_zero _)

end DifferentialExactness

section dedekind_domain_field_condition_2

variable {ν A : Type} (q : A → Option (Option ν) → ℂ)

noncomputable def extend_coordinates_one (a : A) (o : Option ν) : ℂ := q a (hypersurface_of_finite_trdeg o) / q a (some none)

def flag_vanishing_condition (B : MvPolynomial (Option ν) ℂ) : Prop :=
  ∀ a, q a (some none) ≠ 0 → eval (extend_coordinates_one q a) B = 0

def bounded_geometric_degree (D k : ℕ) : Prop := ∃ Q : MvPolynomial (Option (Option ν)) ℂ,
  Q ≠ 0 ∧ Q.IsHomogeneous D ∧ Q.degreeOf none ≤ k ∧ ∀ a, eval (q a) Q = 0

variable {q}

theorem homogeneous_extension_evaluation {D : ℕ} {B : MvPolynomial (Option ν) ℂ} (hB : B.totalDegree ≤ D) {a : A}
    (ha : q a (some none) ≠ 0) :
    eval (q a) (exists_homogeneous_extension D B) = q a (some none) ^ D * eval (extend_coordinates_one q a) B := by
  rw [normalized_coordinate_action (homogenize_is_homogeneous D B) _ ha, dehomogenize_homogeneous_extension hB]
  rfl

theorem eval_eq_scaled_dehomogenization {H : MvPolynomial (Option (Option ν)) ℂ} {D : ℕ}
    (hH : H.IsHomogeneous D) {a : A} (ha : q a (some none) ≠ 0) :
    eval (q a) H = q a (some none) ^ D * eval (extend_coordinates_one q a) (atlas_endomorphism H) :=
  normalized_coordinate_action hH _ ha

theorem flag_vanishing_mul_or (common : plane_point_data.complex_coordinate_condition_1 q) {B₁ B₂ : MvPolynomial (Option ν) ℂ}
    (h : flag_vanishing_condition q (B₁ * B₂)) : flag_vanishing_condition q B₁ ∨ flag_vanishing_condition q B₂ := by
  by_contra hn
  rw [not_or] at hn
  obtain ⟨n₁, n₂⟩ := hn
  simp only [flag_vanishing_condition, not_forall, exists_prop] at n₁ n₂
  obtain ⟨a₁, h₁, e₁⟩ := n₁
  obtain ⟨a₂, h₂, e₂⟩ := n₂
  let H : Option Bool → MvPolynomial (Option (Option ν)) ℂ := fun t => t.elim (X (some none))
    fun b => cond b (exists_homogeneous_extension B₁.totalDegree B₁) (exists_homogeneous_extension B₂.totalDegree B₂)
  obtain ⟨a, ha⟩ := common (Option Bool) H <| by
    rintro (_ | _ | _)
    · exact ⟨⟨1, isHomogeneous_X _ _⟩, a₁, by simpa [H] using h₁⟩
    · refine ⟨⟨_, homogenize_is_homogeneous _ _⟩, a₂, ?_⟩
      simp only [H, Option.elim, Bool.cond_false]
      rw [homogeneous_extension_evaluation le_rfl h₂]
      exact mul_ne_zero (pow_ne_zero _ h₂) e₂
    · refine ⟨⟨_, homogenize_is_homogeneous _ _⟩, a₁, ?_⟩
      simp only [H, Option.elim, Bool.cond_true]
      rw [homogeneous_extension_evaluation le_rfl h₁]
      exact mul_ne_zero (pow_ne_zero _ h₁) e₁
  have h0 : q a (some none) ≠ 0 := by simpa [H] using ha none
  have n1 := ha (some true)
  have power_growth_estimate_of_le_pow := ha (some false)
  simp only [H, Option.elim, Bool.cond_true, Bool.cond_false] at n1 power_growth_estimate_of_le_pow
  rw [homogeneous_extension_evaluation le_rfl h0] at n1 power_growth_estimate_of_le_pow
  have := h a h0
  rw [map_mul] at this
  exact mul_ne_zero (right_ne_zero_of_mul n1) (right_ne_zero_of_mul power_growth_estimate_of_le_pow) this

variable (free : ∀ (Q : MvPolynomial (Option ν) ℂ) n, Q.IsHomogeneous n →
  (∀ a, eval (q a ∘ some) Q = 0) → Q = 0)
include free

theorem normalized_gap_basis_bound : ∃ a, q a (some none) ≠ 0 := by
  by_contra! h
  exact X_ne_zero (R := ℂ) (none : Option ν)
    (free _ 1 (isHomogeneous_X _ _) fun a => by simpa using h a)

theorem homogenization_vanishes_on_flag (common : plane_point_data.complex_coordinate_condition_1 q) {D : ℕ}
    {B : MvPolynomial (Option ν) ℂ} (hB : B.totalDegree ≤ D) (wed_100 : flag_vanishing_condition q B) (a : A) :
    eval (q a) (exists_homogeneous_extension D B) = 0 := by
  by_contra h
  obtain ⟨a', ha'⟩ := common Bool (fun t => cond t (exists_homogeneous_extension D B) (X (some none))) <| by
    rintro (_ | _)
    · obtain ⟨a₀, h₀⟩ := normalized_gap_basis_bound free
      exact ⟨⟨1, isHomogeneous_X _ _⟩, a₀, by simpa using h₀⟩
    · exact ⟨⟨D, homogenize_is_homogeneous D B⟩, a, h⟩
  have h0 : q a' (some none) ≠ 0 := by simpa using ha' false
  have := ha' true
  simp only [Bool.cond_true] at this
  rw [homogeneous_extension_evaluation hB h0, wed_100 a' h0, mul_zero] at this
  exact this rfl

theorem zero_fails_flag_condition (D : ℕ) : ¬bounded_geometric_degree q D 0 := by
  rintro ⟨Q, entry_condition, hQ, d0, wed_100⟩
  obtain ⟨R, rfl⟩ := exists_rename_eq_of_vars_subset_range Q some (Option.some_injective _)
    fun o ho => by
      rcases o with _ | o
      · exact absurd (Nat.le_zero.1 d0) (mem_vars_iff_degreeOf_ne_zero.1 (Finset.mem_coe.1 ho))
      · exact ⟨o, rfl⟩
  refine entry_condition ?_
  rw [free R D ((IsHomogeneous.rename_isHomogeneous_iff (Option.some_injective _)).1 hQ)
    fun a => by simpa only [eval_rename] using wed_100 a, map_zero]

theorem degree_lower_bound_of_flag_vanishing (common : plane_point_data.complex_coordinate_condition_1 q) {D k : ℕ}
    (hk : ∀ j < k, ¬bounded_geometric_degree q D j) {B : MvPolynomial (Option ν) ℂ} (constantZero_1 : B ≠ 0)
    (hB : B.totalDegree ≤ D) (wed_100 : flag_vanishing_condition q B) : k ≤ B.degreeOf none := by
  by_contra! h
  exact hk _ h ⟨exists_homogeneous_extension D B, fun e => constantZero_1 (by rw [← dehomogenize_homogeneous_extension hB, e, map_zero]),
    homogenize_is_homogeneous D B, degree_of_homogenization_le D B,
    homogenization_vanishes_on_flag free common hB wed_100⟩

end dedekind_domain_field_condition_2

theorem exists_fourier_family {κ : Type} [Fintype κ] (d : ℕ) : ∀ Q : MvPolynomial κ ℂ, Q.IsHomogeneous d →
    ∃ ρ : (Fin d → κ) → ℂ, Q = ∑ m, C (ρ m) * ∏ j, X (m j) ∧
      ∀ m, ρ m ≠ 0 → (∑ j, Finsupp.single (m j) 1) ∈ Q.support := by
  classical
  induction d with
  | zero =>
    intro Q hQ
    obtain ⟨c, rfl⟩ : ∃ c, Q = C c :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hQ)⟩
    refine ⟨fun _ => c, by simp, fun m hm => ?_⟩
    simpa [MvPolynomial.mem_support_iff] using hm
  | succ d ih =>
    intro Q hQ
    choose ρ hρ hs using fun i => ih (pderiv i Q) hQ.pderiv
    refine ⟨fun m => ((d + 1 : ℕ) : ℂ)⁻¹ * ρ (m 0) (Fin.tail m), ?_, fun m hm => ?_⟩
    · have e : Q = C ((d + 1 : ℕ) : ℂ)⁻¹ * ∑ i, X i * pderiv i Q := by
        rw [hQ.sum_X_mul_pderiv, nsmul_eq_mul, ← mul_assoc,
          ← map_natCast (C : ℂ →+* MvPolynomial κ ℂ), ← C_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 d.succ_ne_zero), C_1, one_mul]
      rw [e, ← (Fin.consEquiv fun _ => κ).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hρ i, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, C_mul]
      change _ = C _ * C (ρ i m) * _
      ring
    · have h := hs (m 0) (Fin.tail m) (right_ne_zero_of_mul hm)
      rw [MvPolynomial.mem_support_iff, coeff_pderiv] at h
      rw [MvPolynomial.mem_support_iff]
      convert left_ne_zero_of_mul h using 2
      rw [Fin.sum_univ_succ, add_comm]
      rfl

open Polynomial in
theorem prime_vanishing_degree_estimate {R K : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field K]
    [CharZero K] [Algebra R K] [IsFractionRing R K] (V : R[X] → Prop) (t : R[X] → ℕ) {D k : ℕ}
    (com_109 : 0 < k) (hV : ∀ A B, V (A * B) → V A ∨ V B)
    (ht : ∀ A B, A ≠ 0 → B ≠ 0 → t (A * B) = t A + t B)
    (least : ∀ A, A ≠ 0 → t A ≤ D → V A → k ≤ A.natDegree) {P : R[X]} (P0 : P ≠ 0)
    (eval_annihilator_eq_zero_iff : t P ≤ D) (prime_characteristic_coefficients : V P) (hk : P.natDegree ≤ k) :
    0 < P.natDegree ∧ (P.map (algebraMap R K)).Separable := by
  let _ := Classical.arbitrary (NormalizedGCDMonoid R)
  have e := P.eq_C_content_mul_primPart
  have c0 : P.content ≠ 0 := Polynomial.content_eq_zero_iff.not.2 P0
  have C0 : Polynomial.C P.content ≠ 0 := Polynomial.C_ne_zero.2 c0
  have p0 := P.primPart_ne_zero
  have scaled_matrix_product_expansion := ht _ _ C0 p0
  rw [← e] at scaled_matrix_product_expansion
  have prim := P.isPrimitive_primPart
  have hd := P.natDegree_primPart
  have polynomial_degree_bound_1 := least P P0 eval_annihilator_eq_zero_iff prime_characteristic_coefficients
  have h_loc_22768 : V P.primPart := (hV _ _ (e ▸ prime_characteristic_coefficients)).resolve_left fun h => by
    have := least _ C0 (by omega) h
    rw [Polynomial.natDegree_C] at this
    omega
  have minimal_relation_of_independent_eval : Irreducible P.primPart := by
    refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hu
      omega
    · have exists_preimage_of_mem_degree_zero : A ≠ 0 := by rintro rfl; rw [zero_mul] at hAB; exact p0 hAB
      have constantZero_1 : B ≠ 0 := by rintro rfl; rw [mul_zero] at hAB; exact p0 hAB
      have h_loc_13591 := ht _ _ exists_preimage_of_mem_degree_zero constantZero_1
      have h_loc_9249 := natDegree_mul exists_preimage_of_mem_degree_zero constantZero_1
      rw [← hAB] at h_loc_13591 h_loc_9249
      have unit : ∀ E F : R[X], P.primPart = E * F → F.natDegree = 0 → IsUnit F :=
        fun E F h hF => by
          have upper_half_plane_twist := Polynomial.eq_C_of_natDegree_eq_zero hF
          rw [upper_half_plane_twist]
          refine Polynomial.isUnit_C.2 (prim _ ?_)
          rw [h]
          exact dvd_mul_of_dvd_right ⟨1, by rw [mul_one]; exact upper_half_plane_twist⟩ E
      rcases hV _ _ (hAB ▸ h_loc_22768) with h | h
      · have := least A exists_preimage_of_mem_degree_zero (by omega) h
        exact Or.inr (unit A B hAB (by omega))
      · have := least B constantZero_1 (by omega) h
        exact Or.inl (unit B A (hAB.trans (mul_comm A B)) (by omega))
  refine ⟨com_109.trans_le polynomial_degree_bound_1, ?_⟩
  have sep := ((prim.irreducible_iff_irreducible_map_fraction_map (K := K)).1 minimal_relation_of_independent_eval).separable
  rw [e, Polynomial.map_mul, Polynomial.map_C]
  refine sep.of_dvd ((Polynomial.isUnit_C.2 ?_).mul_left_dvd.2 dvd_rfl)
  exact ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 c0).isUnit

theorem eval_two_option_equiv_left_eq_aeval_1 {ν R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : ν → S)
    (t : S) (B : MvPolynomial (Option ν) R) :
    (optionEquivLeft R ν B).eval₂ (aeval x).toRingHom t = aeval (fun o => o.elim t x) B := by
  induction B using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p r hp hr => simp only [map_add, Polynomial.eval₂_add, hp, hr]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | k <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

end ArithmeticGeometry

open ArithmeticGeometry MvPolynomial in
theorem geometric_polynomial_criterion_1 : arithmetic_scheme_bound_1 := by
  intro _ G M L _ z hz M₀ hM f i hf δ
  classical
  let e : Option (Option (Fin G)) → FiniteRelationWitnesses (Fin G) 4 := fun o => o.elim i f
  let q : V (Fin G) → Option (Option (Fin G)) → ℂ := fun a => exi_109 4 z.Ω a ∘ e
  have even : Even 4 := by decide
  have common : plane_point_data.complex_coordinate_condition_1 q := plane_point_data.coordinate_condition_of_period_support z.exi_130 even e
  have free : ∀ (Q : MvPolynomial (Option (Fin G)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (q a ∘ some) Q = 0) → Q = 0 := hf
  have exists_auxiliary_of_orbit_approximation : ∃ k, bounded_geometric_degree q δ k := by
    obtain ⟨Q, entry_condition, hQ, wed_100⟩ := plane_point_data.exists_auxiliary_of_orbit_approximation z.exi_130 even four_ne_zero e
    exact ⟨δ, Q, entry_condition, hQ, (degreeOf_le_totalDegree _ _).trans hQ.totalDegree_le, wed_100⟩
  set k := Nat.find exists_auxiliary_of_orbit_approximation
  obtain ⟨Q₀, h_arg_8956, h_monic_37, h_arg_7167, h_arg_2984⟩ := Nat.find_spec exists_auxiliary_of_orbit_approximation
  have com_109 : 0 < k := Nat.pos_of_ne_zero fun h =>
    zero_fails_flag_condition free δ (h ▸ Nat.find_spec exists_auxiliary_of_orbit_approximation)
  have least : ∀ B : MvPolynomial (Option (Fin G)) ℂ, B ≠ 0 → B.totalDegree ≤ δ →
      flag_vanishing_condition q B → k ≤ B.degreeOf none := fun B constantZero_1 hB wed_100 =>
    degree_lower_bound_of_flag_vanishing free common (fun j hj => Nat.find_min exists_auxiliary_of_orbit_approximation hj) constantZero_1 hB wed_100
  obtain ⟨ρ, h_loc_24581, h_loc_11158⟩ := exists_fourier_family δ Q₀ h_monic_37
  obtain ⟨y₀, hy₀⟩ : ∃ y, eval y Q₀ ≠ 0 := by
    by_contra! h
    exact h_arg_8956 (MvPolynomial.funext fun y => by simp [h y])
  choose x hx hh using polynomial_specialization_condition_holds_9 G 4 M L z M₀ (dvd_trans (dvd_mul_right 4 _) hM)
  let lie_102 : (Fin δ → Option (Option (Fin G))) → ℕ := fun m => ∑ j, Finsupp.single (m j) 1 none
  let r : ((Fin G → ℤ) × (Fin G → ℤ)) ⊕ {m // k < lie_102 m} → (Fin δ → Option (Option (Fin G))) → L :=
    Sum.elim (fun l m => ∏ j, x l (e (m j))) fun m' m => if m = m'.1 then 1 else 0
  have scale : ∀ l, ∃ c : ℂ, c ≠ 0 ∧ ∀ m : Fin δ → Option (Option (Fin G)),
      ∏ j, q (torsion_card_le_degree_pow M l) (m j) = c ^ δ * z.i (∏ j, x l (e (m j))) := fun l => by
    obtain ⟨c, c0, hc⟩ := hx l
    refine ⟨c, c0, fun m => ?_⟩
    simp only [q, Function.comp_apply, hc, Pi.smul_apply, smul_eq_mul, map_prod,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨v, v1, v2, -, le_mul_pow_succ_of_div_le⟩ := plane_point_data.exists_separator_over_field z.i r (h := δ * logHeight z.y)
    (mul_nonneg δ.cast_nonneg (logHeight_nonneg _))
    (by
      rintro (l | ⟨m', hm'⟩)
      · refine (plane_point_data.log_height_product_le_sum fun _ : Fin δ => x l ∘ e).trans ?_
        refine (Finset.sum_le_sum fun _ _ => (logHeight_comp_le e (x l)).trans (hh l)).trans ?_
        simp
      · have spe_100 : (r (Sum.inr ⟨m', hm'⟩)) ^ 3 = r (Sum.inr ⟨m', hm'⟩) := funext fun m => by
          simp only [r, Sum.elim_inr, Pi.pow_apply]
          split_ifs <;> norm_num
        have := logHeight_pow (r (Sum.inr ⟨m', hm'⟩)) 3
        rw [spe_100, Nat.cast_ofNat] at this
        have : logHeight (r (Sum.inr ⟨m', hm'⟩)) = 0 := by linarith
        rw [this]
        exact mul_nonneg δ.cast_nonneg (logHeight_nonneg _))
    (fun m => ∏ j, y₀ (m j)) ρ
    (by
      rintro (l | ⟨m', hm'⟩)
      · obtain ⟨c, c0, hc⟩ := scale l
        have h := h_arg_2984 (torsion_card_le_degree_pow M l)
        rw [h_loc_24581] at h
        simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at h
        simp_rw [hc] at h
        refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero δ c0)
        rw [Finset.mul_sum, ← h]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [r, Sum.elim_inl]
        ring
      · simp only [r, Sum.elim_inr, apply_ite z.i, map_one, map_zero, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        by_contra hρ
        have := (monomial_le_degreeOf none (h_loc_11158 m' hρ)).trans h_arg_7167
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply] at this
        exact absurd this (not_le.2 hm'))
    (by
      rw [h_loc_24581] at hy₀
      simpa using hy₀)
  have h_lt_747 : ∀ m, k < lie_102 m → v m = 0 := fun m hm => by
    simpa [r] using v1 (Sum.inr ⟨m, hm⟩)
  have hzi : ∀ c : L, z.i c = algebraMap Alg_100 ℂ (c : Alg_100) := fun c => by rw [hz]; rfl
  let indexed_auxiliary_polynomial_1 : MvPolynomial (Option (Option (Fin G))) ℂ := ∑ m, C (z.i (v m)) * ∏ j, X (m j)
  have h_loc_18077 : indexed_auxiliary_polynomial_1.IsHomogeneous δ := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul
    (by simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
      isHomogeneous_X ℂ (m j)) _
  have h_ne_zero_714 : indexed_auxiliary_polynomial_1 ≠ 0 := fun h => v2 (by simpa [indexed_auxiliary_polynomial_1] using congrArg (eval y₀) h)
  have h_loc_13283 : ∀ a, eval (q a) indexed_auxiliary_polynomial_1 = 0 := fun a => by
    have := plane_point_data.normalized_point_product_formula arithmetic_height_condition_holds z.exi_130 even M₀ hM e
      (fun m => z.i (v m)) (fun l => by
        obtain ⟨c, c0, hc⟩ := scale l
        have h := congrArg z.i (v1 (Sum.inl l))
        simp only [r, Sum.elim_inl, map_sum, map_mul, map_zero] at h
        have hc' : ∀ m : Fin δ → Option (Option (Fin G)),
            ∏ j, exi_109 4 z.Ω (torsion_card_le_degree_pow M l) (e (m j)) = c ^ δ * z.i (∏ j, x l (e (m j))) := hc
        change ∑ m, z.i (v m) * ∏ j, exi_109 4 z.Ω (torsion_card_le_degree_pow M l) (e (m j)) = 0
        simp_rw [hc', mul_left_comm _ (c ^ δ), ← Finset.mul_sum, h, mul_zero]) a
    simpa [indexed_auxiliary_polynomial_1, q] using this
  let TorsionActionCompatibility : MvPolynomial (Option (Fin G)) Alg_100 :=
    ∑ m, C (v m : Alg_100) * ∏ j, (m j).elim (X none) fun o => o.elim 1 fun k => X (some k)
  have h_loc_15391 : optionEquivLeft Alg_100 (Fin G) TorsionActionCompatibility = rational_shadow_estimate v := by
    simp only [TorsionActionCompatibility, rational_shadow_estimate, map_sum, map_mul, map_prod, optionEquivLeft_C]
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rcases m j with _ | _ | k <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  have h_loc_9254 : map (algebraMap Alg_100 ℂ) TorsionActionCompatibility = atlas_endomorphism indexed_auxiliary_polynomial_1 := by
    simp only [TorsionActionCompatibility, indexed_auxiliary_polynomial_1, map_sum, map_mul, map_C, map_prod, hzi]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [atlas_endomorphism, aeval_C]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rcases m j with _ | _ | k <;> simp
  have h_loc_3881 : flag_vanishing_condition q (map (algebraMap Alg_100 ℂ) TorsionActionCompatibility) := fun a ha => by
    have := h_loc_13283 a
    rw [eval_eq_scaled_dehomogenization h_loc_18077 ha, ← h_loc_9254] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ ha)
  have h_ne_zero_57 : TorsionActionCompatibility ≠ 0 := fun h =>
    h_ne_zero_714 (homogeneous_eq_zero_of_dehomogenization_zero h_loc_18077 (by rw [← h_loc_9254, h, map_zero]))
  have h_le_3160 : TorsionActionCompatibility.totalDegree ≤ δ := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun j _ => (?_ : _ ≤ 1)).trans (by simp))
    rcases m j with _ | _ | k <;> simp [totalDegree_X]
  have bounded_bilinear_relation_complexity : (rational_shadow_estimate v).natDegree ≤ k := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
    by_cases hm : v m = 0
    · simp [hm]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    refine le_trans (Finset.sum_le_sum fun j _ => (?_ : _ ≤ Finsupp.single (m j) 1 none)) ?_
    · rcases m j with _ | _ | k <;> simp
    · exact not_lt.1 (mt (h_lt_747 m) hm)
  have inj := (algebraMap Alg_100 ℂ).injective
  let back := (optionEquivLeft Alg_100 (Fin G)).symm
  have h_loc_1757 : ∀ A : (MvPolynomial (Fin G) Alg_100)[X], A ≠ 0 → (back A).totalDegree ≤ δ →
      flag_vanishing_condition q (map (algebraMap Alg_100 ℂ) (back A)) → k ≤ A.natDegree := by
    intro A exists_preimage_of_mem_degree_zero is_term_binary_apply wed_100
    have constantZero_1 : map (algebraMap Alg_100 ℂ) (back A) ≠ 0 := by
      rw [Ne, ← map_zero (map (algebraMap Alg_100 ℂ)), (map_injective _ inj).eq_iff]
      simpa [back] using exists_preimage_of_mem_degree_zero
    have t : (map (algebraMap Alg_100 ℂ) (back A)).totalDegree ≤ δ :=
      le_trans (Finset.sup_mono (support_map_subset _ _)) is_term_binary_apply
    have d : (map (algebraMap Alg_100 ℂ) (back A)).degreeOf none ≤ (back A).degreeOf none :=
      degreeOf_le_iff.2 fun m hm => monomial_le_degreeOf _ (support_map_subset _ _ hm)
    have := (least _ constantZero_1 t wed_100).trans d
    rwa [← natDegree_optionEquivLeft, AlgEquiv.apply_symm_apply] at this
  have sep := prime_vanishing_degree_estimate (K := FractionRing (MvPolynomial (Fin G) Alg_100))
    (fun A => flag_vanishing_condition q (map (algebraMap Alg_100 ℂ) (back A))) (fun A => (back A).totalDegree) com_109
    (fun A B h => flag_vanishing_mul_or common (by simpa only [map_mul] using h))
    (fun A B exists_preimage_of_mem_degree_zero constantZero_1 => by
      simp only [map_mul]
      exact totalDegree_mul_of_isDomain (by simpa [back] using exists_preimage_of_mem_degree_zero) (by simpa [back] using constantZero_1))
    h_loc_1757 (P := rational_shadow_estimate v) (by rw [← h_loc_15391]; simpa using h_ne_zero_57)
    (by rw [← h_loc_15391, AlgEquiv.symm_apply_apply]; exact h_le_3160)
    (by rw [← h_loc_15391, AlgEquiv.symm_apply_apply]; exact h_loc_3881) bounded_bilinear_relation_complexity
  refine ⟨v, sep, ?_, fun b hb => ?_⟩
  · refine le_mul_pow_succ_of_div_le.trans (le_of_eq ?_)
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    push_cast
    ring
  · rw [← h_loc_15391, eval_two_option_equiv_left_eq_aeval_1, aeval_def, eval₂_eq_eval_map]
    convert h_loc_3881 (((4 : ℕ) : ℝ) • b) hb using 2
    congr 1
    funext o
    rcases o with _ | k <;> rfl

end NumberFieldEmbeddings_1.RelativeForm_1
