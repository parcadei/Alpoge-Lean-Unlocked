import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_condition_of_abs_val

open Module IntermediateField NumberField Polynomial IsLocalRing
open w_arith.PolynomialLinearAlgebra_1.Field (regular_at_laurent_place valuation_derivation_criterion_1)
open scoped LaurentSeries

section Gauss
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)

def satisfies_hypersurface_equations (q : O[X]) : Prop := q.map (IsLocalRing.residue O) ≠ 0

theorem hypersurface_equations_mul {p q : O[X]} (hp : satisfies_hypersurface_equations O p) (hq : satisfies_hypersurface_equations O q) : satisfies_hypersurface_equations O (p * q) := by
  unfold satisfies_hypersurface_equations at *; rw [Polynomial.map_mul]; exact mul_ne_zero hp hq

theorem identity_satisfies_hypersurface_equations : satisfies_hypersurface_equations O 1 := by unfold satisfies_hypersurface_equations; simp

theorem ne_zero_of_hypersurface_equations {q : O[X]} (hq : satisfies_hypersurface_equations O q) : q ≠ 0 := by
  rintro rfl; exact hq (by simp)

theorem exists_normalized_polynomial_family (r : F[X]) (hr : r ≠ 0) : ∃ c : F, c ≠ 0 ∧ ∃ r' : O[X],
    satisfies_hypersurface_equations O r' ∧ r = C c * r'.map (algebraMap O F) := by
  obtain ⟨n, hn, hmax⟩ := r.support.exists_max_image (fun m => O.valuation (r.coeff m))
    (Polynomial.support_nonempty.mpr hr)
  have hc : r.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
  have hcoeff : ∀ m, (C (r.coeff n)⁻¹ * r).coeff m ∈ O := by
    intro m
    rw [coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀]
    by_cases hm : m ∈ r.support
    · have h0 : (0 : _) < O.valuation (r.coeff n) := by
        rw [zero_lt_iff, Ne, map_eq_zero]; exact hc
      exact (inv_mul_le_one₀ h0).mpr (hmax m hm)
    · rw [Polynomial.notMem_support_iff.mp hm]; simp
  have hl : C (r.coeff n)⁻¹ * r ∈ Polynomial.lifts (algebraMap O F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro m; exact ⟨⟨_, hcoeff m⟩, rfl⟩
  obtain ⟨r', hr'⟩ := Polynomial.mem_lifts _ |>.mp hl
  refine ⟨r.coeff n, hc, r', ?_, ?_⟩
  · intro h
    have h1 : r'.coeff n = 1 := by
      apply Subtype.ext
      have := congrArg (fun p => p.coeff n) hr'
      simp only [Polynomial.coeff_map, coeff_C_mul] at this
      simpa [inv_mul_cancel₀ hc] using this
    have := congrArg (fun p => p.coeff n) h
    simp [h1] at this
  · rw [hr', ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]

end Gauss


section h_arg_11128
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (y : K)

theorem aeval_map_equiv (q : O[X]) : aeval y (q.map (algebraMap O F)) = aeval y q :=
  Polynomial.aeval_map_algebraMap F y q

theorem rational_eval_of_projective_valuation (hy : Transcendental F y) {q : O[X]} (hq : q ≠ 0) : aeval y q ≠ 0 := by
  rw [← aeval_map_equiv]
  intro h
  apply hq
  have h2 := (transcendental_iff.mp hy) _ h
  exact Polynomial.map_injective _ Subtype.val_injective (by simpa using h2)

def integral_elements : Set K := {f | ∃ p q : O[X], satisfies_hypersurface_equations O q ∧ aeval y q * f = aeval y p}

def integral_subring : Subring K where
  carrier := integral_elements O y
  zero_mem' := ⟨0, 1, identity_satisfies_hypersurface_equations O, by simp⟩
  one_mem' := ⟨1, 1, identity_satisfies_hypersurface_equations O, by simp⟩
  add_mem' := by
    rintro a b ⟨p, q, hq, ha⟩ ⟨p', q', hq', hb⟩
    refine ⟨p * q' + p' * q, q * q', hypersurface_equations_mul O hq hq', ?_⟩
    simp only [map_mul, map_add]; rw [← ha, ← hb]; ring
  mul_mem' := by
    rintro a b ⟨p, q, hq, ha⟩ ⟨p', q', hq', hb⟩
    refine ⟨p * p', q * q', hypersurface_equations_mul O hq hq', ?_⟩
    simp only [map_mul]; rw [← ha, ← hb]; ring
  neg_mem' := by
    rintro a ⟨p, q, hq, ha⟩
    exact ⟨-p, q, hq, by simp [← ha]⟩

variable {y}

def pow_dvd_of_mem_sup_span (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤) : ValuationSubring K where
  toSubring := integral_subring O y
  mem_or_inv_mem' := by
    intro f
    have hf : f ∈ F⟮y⟯ := by rw [htop]; trivial
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F _).mp hf
    by_cases hr : r = 0
    · left; exact ⟨0, 1, identity_satisfies_hypersurface_equations O, by simp [hr]⟩
    by_cases hs : s = 0
    · left; exact ⟨0, 1, identity_satisfies_hypersurface_equations O, by simp [hs]⟩
    obtain ⟨c, hc, r', hr', rfl⟩ := exists_normalized_polynomial_family O r hr
    obtain ⟨d, hd, s', hs', rfl⟩ := exists_normalized_polynomial_family O s hs
    have hr0 : aeval y r' ≠ 0 := rational_eval_of_projective_valuation O y hy (ne_zero_of_hypersurface_equations O hr')
    have hs0 : aeval y s' ≠ 0 := rational_eval_of_projective_valuation O y hy (ne_zero_of_hypersurface_equations O hs')
    have has_matrix_derivative_at_ratio : algebraMap F K d ≠ 0 := by simpa using hd
    have hc0 : algebraMap F K c ≠ 0 := by simpa using hc
    simp only [map_mul, aeval_C, aeval_map_equiv]
    rcases O.mem_or_inv_mem (c / d) with h | h
    · left
      refine ⟨C ⟨c / d, h⟩ * r', s', hs', ?_⟩
      simp only [map_mul, aeval_C]
      show _ = algebraMap O K ⟨c / d, h⟩ * _
      rw [IsScalarTower.algebraMap_apply O F K]
      change _ = algebraMap F K (c / d) * _
      rw [map_div₀]
      field_simp
    · right
      rw [inv_div] at h
      refine ⟨C ⟨d / c, h⟩ * s', r', hr', ?_⟩
      simp only [map_mul, aeval_C]
      show _ = algebraMap O K ⟨d / c, h⟩ * _
      rw [IsScalarTower.algebraMap_apply O F K]
      change _ = algebraMap F K (d / c) * _
      rw [map_div₀, inv_div]
      field_simp

end h_arg_11128

section h_arg_13591
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

include hy htop in
theorem aeval_mem_of_integral_coeffs (p : O[X]) : aeval y p ∈ pow_dvd_of_mem_sup_span O hy htop := ⟨p, 1, identity_satisfies_hypersurface_equations O, by simp⟩

include hy htop in
theorem inv_mem_of_residue_ne_zero {p : O[X]} (hp : satisfies_hypersurface_equations O p) : (aeval y p)⁻¹ ∈ pow_dvd_of_mem_sup_span O hy htop :=
  ⟨1, p, hp, by rw [mul_inv_cancel₀ (rational_eval_of_projective_valuation O y hy (ne_zero_of_hypersurface_equations O hp))]; simp⟩

theorem exists_commuting_lattice_unit {q : O[X]} (hq : satisfies_hypersurface_equations O q) : ∃ n, IsUnit (q.coeff n) := by
  by_contra h
  push Not at h
  apply hq
  ext n
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero]
  exact (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr (h n))

include hy in
theorem eq_zero_of_aeval_transcendental {r s : F[X]} (h : aeval y r = aeval y s) : r = s := by
  have := (transcendental_iff.mp hy) (r - s) (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp this

include hy htop in
theorem algebra_map_mem_of_abs_le_one (a : F) : algebraMap F K a ∈ pow_dvd_of_mem_sup_span O hy htop ↔ a ∈ O := by
  constructor
  · rintro ⟨p, q, hq, h⟩
    obtain ⟨n, hn⟩ := exists_commuting_lattice_unit hq
    have h2 : C a * q.map (algebraMap O F) = p.map (algebraMap O F) := by
      apply eq_zero_of_aeval_transcendental hy
      rw [map_mul, aeval_C, aeval_map_equiv, aeval_map_equiv, ← h, mul_comm]
    have h3 := congrArg (fun r => r.coeff n) h2
    simp only [coeff_C_mul, Polynomial.coeff_map] at h3
    have wed_100 : O.valuation ((q.coeff n : O) : F) = 1 := (O.valuation_eq_one_iff _).mp hn
    rw [← O.valuation_le_one_iff]
    have h4 : O.valuation a * O.valuation ((q.coeff n : O) : F) ≤ 1 := by
      rw [← map_mul]; exact (O.valuation_le_one_iff _).mpr (by
        change a * algebraMap O F (q.coeff n) ∈ O
        rw [h3]; exact (p.coeff n).2)
    rwa [wed_100, mul_one] at h4
  · intro ha
    exact ⟨C ⟨a, ha⟩, 1, identity_satisfies_hypersurface_equations O, by
      simp only [map_one, one_mul, aeval_C]; rfl⟩

include hy htop in
theorem mem_lifts_of_aeval_mem {r : F[X]} (hr : aeval y r ∈ pow_dvd_of_mem_sup_span O hy htop) :
    r ∈ Polynomial.lifts (algebraMap O F) := by
  by_cases h0 : r = 0
  · rw [h0]; exact (Polynomial.lifts _).zero_mem
  obtain ⟨c, hc, r', hr', rfl⟩ := exists_normalized_polynomial_family O r h0
  have hc' : c ∈ O := by
    rw [← algebra_map_mem_of_abs_le_one hy htop]
    have := (pow_dvd_of_mem_sup_span O hy htop).mul_mem _ _ hr (inv_mem_of_residue_ne_zero hy htop hr')
    rwa [map_mul, aeval_C, aeval_map_equiv, mul_assoc,
      mul_inv_cancel₀ (rational_eval_of_projective_valuation O y hy (ne_zero_of_hypersurface_equations O hr')), mul_one] at this
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  refine ⟨⟨c, hc'⟩ * r'.coeff n, ?_⟩
  simp [coeff_C_mul]

end h_arg_13591

section h_arg_12214
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {y : K}

def exists_adjoin_lift {A B : Subring K} (h : ∀ a ∈ A, a ∈ B) : A →+* B where
  toFun a := ⟨a.1, h a.1 a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem is_integral_of_subalgebra_inclusion_1 {A B : Subring K} (h : ∀ a ∈ A, a ∈ B) {f : K} (hf : IsIntegral A f) :
    IsIntegral B f :=
  IsIntegral.map_of_comp_eq (exists_adjoin_lift h) (RingHom.id K) (RingHom.ext fun _ => rfl) hf

variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

include hy htop in
theorem regular_subalgebra_eq_adjoin (nonvanishing_on_closed_ball_of_frequently : exists_seq_lift_with_algebraic_extension F y = Algebra.adjoin F {y}) :
    exists_seq_lift_with_algebraic_extension O y = Algebra.adjoin O {y} := by
  apply le_antisymm
  · intro f hf
    have hi : IsIntegral (Algebra.adjoin O {y}).toSubring f := hf
    have h_mem_550 : ∀ a ∈ (Algebra.adjoin O {y}).toSubring, a ∈ (Algebra.adjoin F {y}).toSubring := by
      intro a ha
      change a ∈ Algebra.adjoin O {y} at ha
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨q, rfl⟩ := ha
      change aeval y q ∈ Algebra.adjoin F {y}
      rw [← aeval_map_equiv, Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨_, rfl⟩
    have h_loc_12620 : ∀ a ∈ (Algebra.adjoin O {y}).toSubring, a ∈ (pow_dvd_of_mem_sup_span O hy htop).toSubring := by
      intro a ha
      change a ∈ Algebra.adjoin O {y} at ha
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨q, rfl⟩ := ha
      exact aeval_mem_of_integral_coeffs hy htop q
    have hF : f ∈ exists_seq_lift_with_algebraic_extension F y := is_integral_of_subalgebra_inclusion_1 h_mem_550 hi
    have hV : IsIntegral (pow_dvd_of_mem_sup_span O hy htop) f := is_integral_of_subalgebra_inclusion_1 h_loc_12620 hi
    obtain ⟨v, wed_100⟩ := IsIntegrallyClosed.isIntegral_iff.mp hV
    have h_ne_zero_128 : f ∈ pow_dvd_of_mem_sup_span O hy htop := by rw [← wed_100]; exact v.2
    rw [nonvanishing_on_closed_ball_of_frequently, Algebra.adjoin_singleton_eq_range_aeval] at hF
    obtain ⟨r, rfl⟩ := hF
    obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).mp (mem_lifts_of_aeval_mem hy htop h_ne_zero_128)
    change aeval y (q.map (algebraMap O F)) ∈ _
    rw [aeval_map_equiv, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨q, rfl⟩
  · intro f hf
    show IsIntegral (Algebra.adjoin O {y}) f
    exact isIntegral_algebraMap (x := (⟨f, hf⟩ : Algebra.adjoin O {y}))

end h_arg_12214

section GradedCoefficientSystem
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

def exists_padic_embedding : O →+* pow_dvd_of_mem_sup_span O hy htop where
  toFun a := ⟨algebraMap O K a, by
    rw [IsScalarTower.algebraMap_apply O F K]; exact (algebra_map_mem_of_abs_le_one hy htop _).mpr a.2⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem padic_embedding_apply (a : O) : (exists_padic_embedding O hy htop a).1 = algebraMap F K (a : F) := by
  change algebraMap O K a = _; rw [IsScalarTower.algebraMap_apply O F K]; rfl

theorem padic_embedding_is_local : IsLocalHom (exists_padic_embedding O hy htop) := by
  constructor
  intro a ha
  have eva_108 : (a : F) ≠ 0 := by
    intro h0
    have : exists_padic_embedding O hy htop a = 0 := by
      ext; rw [padic_embedding_apply, h0]; simp
    rw [this] at ha; exact not_isUnit_zero ha
  obtain ⟨u, hu⟩ := ha
  have hinv : algebraMap F K (a : F)⁻¹ ∈ pow_dvd_of_mem_sup_span O hy htop := by
    have h1 : ((u⁻¹ : (pow_dvd_of_mem_sup_span O hy htop)ˣ) : pow_dvd_of_mem_sup_span O hy htop).1 * (exists_padic_embedding O hy htop a).1 = 1 := by
      rw [← hu]; exact congrArg Subtype.val (Units.inv_mul u)
    rw [padic_embedding_apply] at h1
    rw [map_inv₀, inv_eq_of_mul_eq_one_left h1]
    exact ((u⁻¹ : (pow_dvd_of_mem_sup_span O hy htop)ˣ) : pow_dvd_of_mem_sup_span O hy htop).2
  have ha' := (algebra_map_mem_of_abs_le_one hy htop _).mp hinv
  exact IsUnit.of_mul_eq_one (⟨_, ha'⟩ : O) (Subtype.ext (mul_inv_cancel₀ eva_108))

def valuation_model_of_spanning_family : IsLocalRing.ResidueField O →+* IsLocalRing.ResidueField (pow_dvd_of_mem_sup_span O hy htop) :=
  @IsLocalRing.ResidueField.map _ _ _ _ _ _ (exists_padic_embedding O hy htop) (padic_embedding_is_local O hy htop)

theorem residue_embedding_commutes (a : O) : valuation_model_of_spanning_family O hy htop (IsLocalRing.residue O a) =
    IsLocalRing.residue _ (exists_padic_embedding O hy htop a) := by
  have := padic_embedding_is_local O hy htop
  exact IsLocalRing.ResidueField.map_residue _ a

def gen : pow_dvd_of_mem_sup_span O hy htop := ⟨y, by simpa using aeval_mem_of_integral_coeffs hy htop (Polynomial.X : O[X])⟩

def exists_bounded_degree_map : O[X] →+* pow_dvd_of_mem_sup_span O hy htop := Polynomial.eval₂RingHom (exists_padic_embedding O hy htop) (gen O hy htop)

theorem coe_polynomial_map_eq_aeval_2 (p : O[X]) : (exists_bounded_degree_map O hy htop p).1 = aeval y p := by
  have : (pow_dvd_of_mem_sup_span O hy htop).subtype.comp (exists_bounded_degree_map O hy htop) = (aeval y).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, exists_bounded_degree_map, Polynomial.coe_eval₂RingHom, eval₂_C]
      change (exists_padic_embedding O hy htop a).1 = _
      rw [padic_embedding_apply]; simp [IsScalarTower.algebraMap_apply O F K]
    · simp [exists_bounded_degree_map, gen]
  exact congrArg (fun φ => φ p) this

theorem residue_generator_eval (p : O[X]) : IsLocalRing.residue _ (exists_bounded_degree_map O hy htop p) =
    (p.map (IsLocalRing.residue O)).eval₂ (valuation_model_of_spanning_family O hy htop)
      (IsLocalRing.residue _ (gen O hy htop)) := by
  have : (valuation_model_of_spanning_family O hy htop).comp (IsLocalRing.residue O) =
      (IsLocalRing.residue _).comp (exists_padic_embedding O hy htop) := RingHom.ext (residue_embedding_commutes O hy htop)
  rw [Polynomial.eval₂_map, this, exists_bounded_degree_map, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]

theorem residue_ne_zero_of_hypersurface_equations {p : O[X]} (hp : satisfies_hypersurface_equations O p) :
    IsLocalRing.residue _ (exists_bounded_degree_map O hy htop p) ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit]
  refine IsUnit.of_mul_eq_one (⟨_, inv_mem_of_residue_ne_zero hy htop hp⟩ : pow_dvd_of_mem_sup_span O hy htop) (Subtype.ext ?_)
  change (exists_bounded_degree_map O hy htop p).1 * (aeval y p)⁻¹ = 1
  rw [coe_polynomial_map_eq_aeval_2]; exact mul_inv_cancel₀ (rational_eval_of_projective_valuation O y hy (ne_zero_of_hypersurface_equations O hp))

end GradedCoefficientSystem

section weighted_witt_matrix_condition
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

theorem measure_condition_of_perfect_residue (h_loc_10339 : rational_generator_simple_pole) (h_loc_14232 : PerfectField (IsLocalRing.ResidueField O))
    (w : AbsoluteValue F ℝ) (hw : ∀ a, a ∈ O ↔ w a ≤ 1) : local_height_condition_on_valuation_subring 0 w (gen O hy htop) := by
  let _ : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (pow_dvd_of_mem_sup_span O hy htop)) :=
    (valuation_model_of_spanning_family O hy htop).toAlgebra
  have hx : Transcendental (IsLocalRing.ResidueField O)
      (IsLocalRing.residue _ (gen O hy htop)) := by
    rw [transcendental_iff]
    intro p hp
    by_contra h0
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective p
    apply residue_ne_zero_of_hypersurface_equations O hy htop h0
    rw [residue_generator_eval]; rw [Polynomial.aeval_def] at hp; exact hp
  have h_mem_1482 : (IsLocalRing.ResidueField O)⟮IsLocalRing.residue _ (gen O hy htop)⟯ = ⊤ := by
    rw [eq_top_iff]; rintro ℓ -
    obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective ℓ
    obtain ⟨p, q, hq, h⟩ : ∃ p q : O[X], satisfies_hypersurface_equations O q ∧ aeval y q * f.1 = aeval y p := f.2
    have h1 : exists_bounded_degree_map O hy htop q * f = exists_bounded_degree_map O hy htop p := Subtype.ext (by
      change (exists_bounded_degree_map O hy htop q).1 * f.1 = (exists_bounded_degree_map O hy htop p).1
      rw [coe_polynomial_map_eq_aeval_2, coe_polynomial_map_eq_aeval_2, h])
    have h2 := congrArg (IsLocalRing.residue _) h1
    have eva_108 := residue_ne_zero_of_hypersurface_equations O hy htop hq
    rw [map_mul, residue_generator_eval, residue_generator_eval] at h2
    rw [residue_generator_eval] at eva_108
    refine (IntermediateField.mem_adjoin_simple_iff _ _).mpr
      ⟨p.map (IsLocalRing.residue O), q.map (IsLocalRing.residue O), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    exact eq_div_of_mul_eq eva_108 (by rw [mul_comm]; exact h2)
  refine ⟨IsLocalRing.ResidueField O, IsLocalRing.ResidueField (pow_dvd_of_mem_sup_span O hy htop), inferInstance,
    inferInstance, inferInstance, IsLocalRing.residue _, ?_, IsLocalRing.residue_surjective,
    ?_, ?_, ?_, ?_⟩
  · intro a; rw [algebra_map_mem_of_abs_le_one hy htop, hw]
  · ext ℓ; constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have h_mem_745 : a ∈ O := (algebra_map_mem_of_abs_le_one hy htop a).mp (by rw [ha]; exact f.2)
      refine ⟨IsLocalRing.residue O ⟨a, h_mem_745⟩, ?_⟩
      change valuation_model_of_spanning_family O hy htop _ = _
      rw [residue_embedding_commutes]; congr 1; ext; rw [padic_embedding_apply]; exact ha
    · rintro ⟨c, rfl⟩
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
      refine ⟨exists_padic_embedding O hy htop a, ⟨a, (padic_embedding_apply O hy htop a).symm⟩, ?_⟩
      change _ = valuation_model_of_spanning_family O hy htop _; rw [residue_embedding_commutes]
  · have := h_loc_14232
    exact ((h_loc_10339 _ _).1 _ hx h_mem_1482).1
  · rintro ⟨c, hc⟩
    exact hx (hc ▸ isAlgebraic_algebraMap c)
  · rw [IntermediateField.finrank_eq_one_iff_eq_top.mpr h_mem_1482,
      IntermediateField.finrank_eq_one_iff_eq_top.mpr (show F⟮(gen O hy htop).1⟯ = ⊤ from htop)]

end weighted_witt_matrix_condition

section ideal_growth_bound
variable {F : Type} [Field F]

theorem order_coeff_ne_zero {z : F⸨X⸩} (hz : z ≠ 0) : z.coeff z.order ≠ 0 :=
  fun h => hz (HahnSeries.coeff_order_eq_zero.mp h)

theorem laurent_algebra_map_eq_constant (c : F) : algebraMap F F⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C]; rfl

theorem order_nonneg_of_mem_adjoin (z : F⸨X⸩) (h : ∀ m < 0, z.coeff m = 0) : 0 ≤ z.order := by
  by_contra hlt
  push Not at hlt
  have hz : z ≠ 0 := by rintro rfl; simp at hlt
  exact order_coeff_ne_zero hz (h _ hlt)

theorem coeff_monomial_zero_mul_1 (c : F) (z : F⸨X⸩) (m : ℤ) :
    (algebraMap F F⸨X⸩ c * z).coeff m = c * z.coeff m := by
  rw [laurent_algebra_map_eq_constant, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

theorem order_neg_one_of_unit_multiplier {μ : Fˣ} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} (hΦ : Genus_1.has_unit_multiplier μ Φ) {z : F⸨X⸩}
    (h : (Φ z).order = -1) : z.order = -1 := by
  have h_loc_665 : Φ z ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at h; norm_num at h
  have hz : z ≠ 0 := by rintro rfl; exact h_loc_665 (map_zero Φ)
  rcases lt_trichotomy z.order (-1) with hlt | heq | hgt
  · have h1 := (hΦ z.order z (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)).2
    have h2 : (Φ z).coeff z.order ≠ 0 := by
      rw [h1]
      exact mul_ne_zero (Units.ne_zero _) (order_coeff_ne_zero hz)
    have := HahnSeries.order_le_of_coeff_ne_zero h2
    omega
  · exact heq
  · have h1 := (hΦ 0 z (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by omega))).1
    have h3 := order_coeff_ne_zero h_loc_665
    rw [h] at h3
    exact absurd (h1 _ (by omega)) h3

end ideal_growth_bound

section Generate_1
variable {F K : Type} [Field F] [PerfectField F] [Field K] [Algebra F K]

theorem simple_pole_generator_criterion (hPL : Field.AbsoluteValueExtensionLaws) (hPl : MarkedSubalgebraFamily) {j : K →ₐ[F] F⸨X⸩} (hg : rational_bivariate_degree_condition F K 0)
    (ht : ∃ t, (j t).order = 1) {u f : K} (hu : F⟮u⟯ = ⊤) (polynomial_bound_of_arithmetic_point : regular_at_laurent_place j u) (h_loc_21321 : (j u).order = -1)
    (h_loc_9962 : regular_at_laurent_place j f) (differentiable_matrix_germ : (j f).order = -1) : F⟮f⟯ = ⊤ := by
  have h_loc_13787 : j f ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at differentiable_matrix_germ; norm_num at differentiable_matrix_germ
  have h_ne_zero_1127 : j u ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at h_loc_21321; norm_num at h_loc_21321
  have cf : (j f).coeff (-1) ≠ 0 := differentiable_matrix_germ ▸ order_coeff_ne_zero h_loc_13787
  have eventually_one_le_weighted_norm_sq : (j u).coeff (-1) ≠ 0 := h_loc_21321 ▸ order_coeff_ne_zero h_ne_zero_1127
  set a := (j f).coeff (-1) / (j u).coeff (-1) with ha
  have ha0 : a ≠ 0 := div_ne_zero cf eventually_one_le_weighted_norm_sq
  set g := f - algebraMap F K a * u with h_arg_11927
  have h_le_8357 : 0 ≤ (j g).order := by
    apply order_nonneg_of_mem_adjoin
    intro m hm
    rw [h_arg_11927, map_sub, map_mul, AlgHom.commutes, HahnSeries.coeff_sub, coeff_monomial_zero_mul_1]
    rcases lt_or_eq_of_le (show m ≤ -1 by omega) with hm' | rfl
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (differentiable_matrix_germ ▸ hm'),
        HahnSeries.coeff_eq_zero_of_lt_order (h_loc_21321 ▸ hm')]; simp
    · rw [ha]; field_simp; ring
  have szp_100 : ∀ W : ValuationSubring K, (∀ c : F, algebraMap F K c ∈ W) → g ∈ W := by
    intro W hW
    by_cases hp : ∃ y ∈ W, (j y).order < 0
    · exact sub_mem (h_loc_9962 W hW hp) (mul_mem (hW a) (polynomial_bound_of_arithmetic_point W hW hp))
    · push Not at hp
      exact (hPL F K 0 j hg ht).2 W hW hp g h_le_8357
  have h_loc_12620 : sharp_mordell_conjecture F K := by
    obtain ⟨φ, hφ⟩ := hg.1
    exact ⟨φ, (hg.2 φ hφ).1, (hg.2 φ hφ).2.1⟩
  have h_loc_1020 : IsAlgebraic F g := ((hPl F K h_loc_12620).2.1 g).mp szp_100
  obtain ⟨b, hb⟩ : g ∈ (algebraMap F K).range := by
    by_contra hn
    exact (hg.2 g hn).1 h_loc_1020
  have h_loc_5603 : u = (algebraMap F K a)⁻¹ * (f - algebraMap F K b) := by
    have hak : algebraMap F K a ≠ 0 := by simpa using ha0
    rw [hb, h_arg_11927]; field_simp; ring
  rw [eq_top_iff, ← hu, IntermediateField.adjoin_simple_le_iff, h_loc_5603]
  exact mul_mem (IntermediateField.inv_mem _ (IntermediateField.algebraMap_mem _ _))
    (sub_mem (IntermediateField.mem_adjoin_simple_self F f) (IntermediateField.algebraMap_mem _ _))

end Generate_1

section Main
open NumberField

theorem not_mem_range_of_order_neg {F K : Type} [Field F] [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩) {y : K}
    (h : (j y).order < 0) : y ∉ (algebraMap F K).range := by
  rintro ⟨c, rfl⟩
  rw [AlgHom.commutes, laurent_algebra_map_eq_constant, HahnSeries.order_C] at h
  exact lt_irrefl _ h

theorem prime_specialization_of_uniformizer : field_extension_property_1 := by
  intro b h_loc_10339 hA hne_107 F K _ _ _ _ g w O j hO hg ht hg0
  subst hg0
  have h_loc_3782 := (b.prime_condition F K w O ∅ 0 hO).1
  have h_loc_14232 : PerfectField (IsLocalRing.ResidueField O) := by
    have := h_loc_3782.2; exact PerfectField.ofFinite
  have hilbert_function_bounds : ∀ y : K, F⟮y⟯ = ⊤ → (j y).order < 0 → ∃ (V : ValuationSubring K) (φ : V),
      φ.1 = y ∧ laurent_embedding_bound 0 w.1 j φ ∧ exists_seq_lift_with_algebraic_extension O y = Algebra.adjoin O {y} := by
    intro y htop h_loc_11950
    have hy : Transcendental F y := (hg.2 y (not_mem_range_of_order_neg j h_loc_11950)).1
    have nonvanishing_on_closed_ball_of_frequently := ((h_loc_10339 F K).1 y hy htop).2
    have hoff := (((h_loc_10339 F K).2 j hg ht).2 y htop h_loc_11950).1
    exact ⟨pow_dvd_of_mem_sup_span O hy htop, gen O hy htop, rfl,
      ⟨measure_condition_of_perfect_residue O hy htop h_loc_10339 h_loc_14232 w.1 hO, hoff, h_loc_11950⟩, regular_subalgebra_eq_adjoin hy htop nonvanishing_on_closed_ball_of_frequently⟩
  refine ⟨hilbert_function_bounds, ?_⟩
  intro V φ hφ
  obtain ⟨μ, Φ, hΦ, -, hex⟩ := hA F K 0 w O j hO hg ht V φ hφ.1
  obtain ⟨f, hfo, h_mem_2454, -, h_inj_66⟩ := hex 1 (by norm_num)
  have h_inj_66 := h_inj_66 one_pos
  have differentiable_matrix_germ : (j f.1).order = -1 := order_neg_one_of_unit_multiplier hΦ (by rw [h_mem_2454]; rfl)
  obtain ⟨u, hu, h_loc_21321⟩ := ((h_loc_10339 F K).2 j hg ht).1
  obtain ⟨polynomial_bound_of_arithmetic_point, h_arg_8643⟩ := ((h_loc_10339 F K).2 j hg ht).2 u hu h_loc_21321
  have hftop : F⟮f.1⟯ = ⊤ := simple_pole_generator_criterion b.absolute_value_extension_laws b.marked_subalgebras hg ht hu polynomial_bound_of_arithmetic_point h_arg_8643 hfo differentiable_matrix_germ
  have h_lt_40 : (j f.1).order < 0 := by rw [differentiable_matrix_germ]; norm_num
  obtain ⟨-, -, -, -, nonvanishing_on_closed_ball_of_frequently⟩ := hilbert_function_bounds f.1 hftop h_lt_40
  refine ⟨f.1, hftop, h_lt_40, ?_⟩
  have e1 := (hne_107 F K 0 w O j hO hg ht V φ hφ).1
  have e2 := (hne_107 F K 0 w O j hO hg ht V f h_inj_66).1
  have : exists_seq_lift_with_algebraic_extension O φ.1 = exists_seq_lift_with_algebraic_extension O f.1 := by
    ext x; rw [e1, e2]
  rw [this, nonvanishing_on_closed_ball_of_frequently]

end Main

end field_condition_of_abs_val

theorem field_condition_of_abs_val : field_extension_property_1 := by
  exact _root_.w_arith.SmoothCurve_1.field_condition_of_abs_val.prime_specialization_of_uniformizer

end w_arith.SmoothCurve_1
