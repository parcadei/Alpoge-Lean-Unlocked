import P.PadicRowComparison_M17601
import P.ExistsEquivariantFrameLift_M14847
import P.EncardGeOfShortVector_M94952

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace projective_weierstrass_criterion
open WeierstrassCurve.Projective int_106

variable {K : Equ_100}

def algebraic_number_action (g : compatible_group_actions K) : Alg_100 →ₐ[K] Alg_100 :=
  { (g.1 : Alg_100 →+* Alg_100) with commutes' := fun r => g.2 _ r.2 }

theorem weierstrass_field_map_injective (g : compatible_group_actions K) : Function.Injective (algebraic_number_action g) := fun _ _ h => g.1.injective h

theorem power_series_condition_reindex (g : compatible_group_actions K) {v w : Fin 3 → Alg_100} (h : v ≈ w) : algebraic_number_action g ∘ v ≈ algebraic_number_action g ∘ w := by
  obtain ⟨u, hu⟩ := h
  refine ⟨Units.map (algebraic_number_action g : Alg_100 →* Alg_100) u, ?_⟩
  subst hu
  ext i
  simp [Units.smul_def]

theorem eval_smul_of_homogeneous_ternary {p : MvPolynomial (Fin 3) Alg_100} {d : ℕ} (hp : p.IsHomogeneous d) (c : Alg_100)
    (v : Fin 3 → Alg_100) : MvPolynomial.eval (c • v) p = c ^ d * MvPolynomial.eval v p :=
  is_dependent_over_set.eval2_smul_of_is_homogeneous_1 (RingHom.id Alg_100) hp c v

theorem weierstrass_polynomial_homogeneous {R : Type*} [CommRing R] (W : WeierstrassCurve.Projective R) :
    W.polynomial.IsHomogeneous 3 := by
  have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) R).IsHomogeneous 1 :=
    fun i => MvPolynomial.isHomogeneous_X (R := R) (i := i)
  have hC : ∀ a : R, (MvPolynomial.C a : MvPolynomial (Fin 3) R).IsHomogeneous 0 :=
    fun a => MvPolynomial.isHomogeneous_C (σ := Fin 3) (r := a)
  have h3 : ∀ {p : MvPolynomial (Fin 3) R} {n : ℕ}, p.IsHomogeneous n → n = 3 → p.IsHomogeneous 3 :=
    fun h e => e ▸ h
  rw [WeierstrassCurve.Projective.polynomial]
  refine ((((h3 (((hX 1).pow 2).mul (hX 2)) rfl).add (h3 ((((hC _).mul (hX 0)).mul (hX 1)).mul (hX 2)) rfl)).add
    (h3 (((hC _).mul (hX 1)).mul ((hX 2).pow 2)) rfl)).sub ?_)
  exact (((h3 ((hX 0).pow 3) rfl).add (h3 (((hC _).mul ((hX 0).pow 2)).mul (hX 2)) rfl)).add
    (h3 (((hC _).mul (hX 0)).mul ((hX 2).pow 2)) rfl)).add (h3 ((hC _).mul ((hX 2).pow 3)) rfl)

variable {W : WeierstrassCurve.Projective K}

theorem base_change_point_nonsingular (P : (W.baseChange Alg_100).Point) : (W.baseChange Alg_100).Nonsingular P.point.out := by
  have h := P.nonsingular
  rw [← Quotient.out_eq P.point, nonsingularLift_iff] at h
  exact h

theorem point_representative_ne_zero (P : (W.baseChange Alg_100).Point) : P.point.out ≠ 0 := by
  intro h
  have hn := (base_change_point_nonsingular P).2
  rw [h, eval_polynomialX, eval_polynomialY, eval_polynomialZ] at hn
  simp at hn

theorem nonsingular_map_point (g : compatible_group_actions K) (P : (W.baseChange Alg_100).Point) :
    (W.baseChange Alg_100).Nonsingular (algebraic_number_action g ∘ P.point.out) :=
  (baseChange_nonsingular W (weierstrass_field_map_injective g) _).2 (base_change_point_nonsingular P)

instance : SMul (compatible_group_actions K) (W.baseChange Alg_100).Point where
  smul g P := ⟨(nonsingularLift_iff _).2 (nonsingular_map_point g P)⟩

theorem smul_point_eq_mk_comp (g : compatible_group_actions K) (P : (W.baseChange Alg_100).Point) :
    (g • P).point = ⟦algebraic_number_action g ∘ P.point.out⟧ := rfl

theorem smul_point_eq_of_representative (g : compatible_group_actions K) (P : (W.baseChange Alg_100).Point) {v : Fin 3 → Alg_100} (wed_100 : P.point = ⟦v⟧) :
    (g • P).point = ⟦algebraic_number_action g ∘ v⟧ := by
  rw [smul_point_eq_mk_comp]
  refine Quotient.sound (power_series_condition_reindex g ?_)
  have h := Quotient.mk_out (s := MulAction.orbitRel Alg_100ˣ (Fin 3 → Alg_100)) v
  rw [← wed_100] at h
  exact h

theorem smul_point_out_equiv (g : compatible_group_actions K) (P : (W.baseChange Alg_100).Point) :
    (g • P).point.out ≈ algebraic_number_action g ∘ P.point.out :=
  Quotient.mk_out (s := MulAction.orbitRel Alg_100ˣ (Fin 3 → Alg_100)) _

theorem point_add_eq_mk_add (P Q : (W.baseChange Alg_100).Point) :
    (P + Q).point = ⟦(W.baseChange Alg_100).add P.point.out Q.point.out⟧ := by
  rw [WeierstrassCurve.Projective.Point.add_point, ← addMap_eq, Quotient.out_eq, Quotient.out_eq]

instance : DistribMulAction (compatible_group_actions K) (W.baseChange Alg_100).Point where
  one_smul P := by
    ext1
    exact Quotient.out_eq P.point
  mul_smul g h P := by
    ext1
    rw [smul_point_eq_mk_comp, smul_point_eq_of_representative g (h • P) (smul_point_eq_mk_comp h P)]
    rfl
  smul_zero g := by
    ext1
    rw [smul_point_eq_of_representative g 0 WeierstrassCurve.Projective.Point.zero_point,
      WeierstrassCurve.Projective.Point.zero_point]
    congr 1
    ext i
    fin_cases i <;> simp
  smul_add g P Q := by
    ext1
    rw [smul_point_eq_of_representative g (P + Q) (point_add_eq_mk_add P Q),
      ← baseChange_add (algebraic_number_action g) (base_change_point_nonsingular P) (base_change_point_nonsingular Q), point_add_eq_mk_add]
    exact Quotient.sound (add_equiv (Setoid.symm (smul_point_out_equiv g P)) (Setoid.symm (smul_point_out_equiv g Q)))

theorem dvd_of_map_dvd_map {σ : Type} {f p : MvPolynomial σ K} (hf : f ≠ 0)
    (h : MvPolynomial.map (algebraMap K Alg_100) f ∣ MvPolynomial.map (algebraMap K Alg_100) p) : f ∣ p := by
  obtain ⟨Q, hQ⟩ := h
  have hinj : Function.Injective (MvPolynomial.map (σ := σ) (algebraMap K Alg_100)) :=
    MvPolynomial.map_injective (f := algebraMap K Alg_100) (algebraMap K Alg_100).injective
  have hf' : MvPolynomial.map (algebraMap K Alg_100) f ≠ 0 := fun h0 => hf (hinj (h0.trans (map_zero _).symm))
  have hfix : ∀ m, Q.coeff m ∈ K := by
    intro m
    have := PairedCoreHypotheses.card_common_zeros_le_of_not_dvd.exists_galois_extension_of_solution ℚ
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    let g : compatible_group_actions K := ⟨γ.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ⟩
    have hc : (algebraic_number_action g : Alg_100 →+* Alg_100).comp (algebraMap K Alg_100) = algebraMap K Alg_100 :=
      RingHom.ext fun r => (algebraic_number_action g).commutes r
    have e := congrArg (MvPolynomial.map (algebraic_number_action g : Alg_100 →+* Alg_100)) hQ
    rw [map_mul, MvPolynomial.map_map, MvPolynomial.map_map, hc] at e
    have hQ' : MvPolynomial.map (algebraic_number_action g : Alg_100 →+* Alg_100) Q = Q := mul_left_cancel₀ hf' (e.symm.trans hQ)
    have := congrArg (fun P => P.coeff m) hQ'
    simp only [MvPolynomial.coeff_map] at this
    exact this
  refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial m ⟨Q.coeff m, hfix m⟩, hinj ?_⟩
  rw [hQ, map_mul, map_sum]
  simp only [MvPolynomial.map_monomial]
  congr 1
  exact (MvPolynomial.support_sum_monomial_coeff Q).symm

theorem exists_point_of_projective_equation (hsmooth : ∀ y : Fin 3 → Alg_100, y ≠ 0 → (W.baseChange Alg_100).Equation y →
    (W.baseChange Alg_100).Nonsingular y) (y : Fin 3 → Alg_100) (hy : (W.baseChange Alg_100).Equation y) :
    ∃ (a : (W.baseChange Alg_100).Point) (c : Alg_100), y = c • a.point.out := by
  by_cases frame_residual : y = 0
  · exact ⟨0, 0, by rw [frame_residual, zero_smul]⟩
  obtain ⟨u, hu⟩ := Quotient.mk_out (s := MulAction.orbitRel Alg_100ˣ (Fin 3 → Alg_100)) y
  change u • y = _ at hu
  refine ⟨⟨(nonsingularLift_iff y).2 (hsmooth y frame_residual hy)⟩, ((u⁻¹ : Alg_100ˣ) : Alg_100), ?_⟩
  show y = ((u⁻¹ : Alg_100ˣ) : Alg_100) • (⟦y⟧ : PointClass Alg_100).out
  rw [← hu, Units.smul_def, smul_smul, Units.inv_mul, one_smul]

theorem eval_smul_point_out_eq_zero (P : (W.baseChange Alg_100).Point) (c : Alg_100) :
    MvPolynomial.eval (c • P.point.out) (W.baseChange Alg_100).polynomial = 0 := by
  rw [eval_smul_of_homogeneous_ternary (weierstrass_polynomial_homogeneous _), (base_change_point_nonsingular P).1, mul_zero]

theorem weierstrass_criterion_of_smoothness (hprime : Prime (W.baseChange Alg_100).polynomial)
    (h_mem_816 : ∀ p : MvPolynomial (Fin 3) Alg_100, (∀ y, (W.baseChange Alg_100).Equation y → MvPolynomial.eval y p = 0) →
      (W.baseChange Alg_100).polynomial ∣ p)
    (hsmooth : ∀ y : Fin 3 → Alg_100, y ≠ 0 → (W.baseChange Alg_100).Equation y → (W.baseChange Alg_100).Nonsingular y) :
    is_dependent_over_set.EquivariantProjectiveCoordinates K fun P : (W.baseChange Alg_100).Point => P.point.out where
  nonempty := ⟨0⟩
  ne a := point_representative_ne_zero a
  inj a b c h := by
    have h' : a.point.out = c • b.point.out := h
    have c0 : c ≠ 0 := by
      rintro rfl
      exact point_representative_ne_zero a (by rw [h', zero_smul])
    ext1
    rw [← Quotient.out_eq a.point, ← Quotient.out_eq b.point]
    refine Quotient.sound ⟨Units.mk0 c c0, ?_⟩
    show Units.mk0 c c0 • b.point.out = a.point.out
    rw [Units.smul_def, Units.val_mk0, ← h']
  smul g a := by
    obtain ⟨u, hu⟩ := smul_point_out_equiv g a
    change u • _ = _ at hu
    refine ⟨((u⁻¹ : Alg_100ˣ) : Alg_100), ?_⟩
    show algebraic_number_action g ∘ a.point.out = ((u⁻¹ : Alg_100ˣ) : Alg_100) • (g • a).point.out
    rw [← hu, Units.smul_def, smul_smul, Units.inv_mul, one_smul]
  closed y _ h := exists_point_of_projective_equation hsmooth y (h _ fun a c => eval_smul_point_out_eq_zero a c)
  minimal_relation_of_independent_eval p q h := by
    have hd : (W.baseChange Alg_100).polynomial ∣ p * q := h_mem_816 _ fun y hy => by
      obtain ⟨a, c, rfl⟩ := exists_point_of_projective_equation hsmooth y hy
      exact h a c
    refine (hprime.dvd_or_dvd hd).imp (fun ⟨r, hr⟩ a c => ?_) fun ⟨r, hr⟩ a c => ?_
    · rw [hr, map_mul, eval_smul_point_out_eq_zero, zero_mul]
    · rw [hr, map_mul, eval_smul_point_out_eq_zero, zero_mul]

theorem dimension_one_of_four_two_torsion_points (A : Abe_100 K) (θ : PairedCoreHypotheses.TranslatedThresholdFamily A ≃+ (W.baseChange Alg_100).Point)
    (h_loc_2432 : Nat.card {P : (W.baseChange Alg_100).Point // 2 • P = 0} = 4) : PairedCoreHypotheses.dim A = 1 := by
  have h2 := (is_dependent_over_set.encard_ge_of_short_vector K A 2 two_ne_zero).2
  have hcard : Nat.card (nsmulAddMonoidHom (α := PairedCoreHypotheses.TranslatedThresholdFamily A) 2).ker =
      Nat.card {P : (W.baseChange Alg_100).Point // 2 • P = 0} := by
    refine Nat.card_congr (θ.toEquiv.subtypeEquiv fun P => ?_)
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
    change 2 • P = 0 ↔ 2 • θ P = 0
    rw [← map_nsmul, AddEquiv.map_eq_zero_iff]
  rw [h2, h_loc_2432] at hcard
  have h_loc_5346 : 2 ^ (2 * PairedCoreHypotheses.dim A) = 2 ^ 2 := by rw [hcard]; norm_num
  have := Nat.pow_right_injective (le_refl 2) h_loc_5346
  omega

theorem weierstrass_consequence_of_primality (hprime : Prime (W.baseChange Alg_100).polynomial)
    (h_mem_816 : ∀ p : MvPolynomial (Fin 3) Alg_100, (∀ y, (W.baseChange Alg_100).Equation y → MvPolynomial.eval y p = 0) →
      (W.baseChange Alg_100).polynomial ∣ p)
    (hsmooth : ∀ y : Fin 3 → Alg_100, y ≠ 0 → (W.baseChange Alg_100).Equation y → (W.baseChange Alg_100).Nonsingular y)
    {R : Type} [CommRing R] (e : K →+* R) (y : Fin 3 → R) :
    (∀ (p : MvPolynomial (Fin 3) K) d, p.IsHomogeneous d →
      (∀ a : (W.baseChange Alg_100).Point, MvPolynomial.eval₂ (algebraMap K Alg_100) a.point.out p = 0) →
        MvPolynomial.eval₂ e y p = 0) ↔ MvPolynomial.eval₂ e y W.polynomial = 0 := by
  have exists_mvpolynomial_of_bivariate : (W.baseChange Alg_100).polynomial = MvPolynomial.map (algebraMap K Alg_100) W.polynomial :=
    map_polynomial W (algebraMap K Alg_100)
  constructor
  · intro h
    refine h _ 3 (weierstrass_polynomial_homogeneous W) fun a => ?_
    rw [← MvPolynomial.eval_map, ← exists_mvpolynomial_of_bivariate]
    exact (base_change_point_nonsingular a).1
  · intro h p d hp hp0
    have is_unit_of_matrix_base_change : (W.baseChange Alg_100).polynomial ∣ MvPolynomial.map (algebraMap K Alg_100) p :=
      h_mem_816 _ fun y' hy' => by
        obtain ⟨a, c', rfl⟩ := exists_point_of_projective_equation hsmooth y' hy'
        rw [MvPolynomial.eval_map, is_dependent_over_set.eval2_smul_of_is_homogeneous_1 _ hp, hp0, mul_zero]
    have h_ne_zero_699 : W.polynomial ≠ 0 := fun h0 => hprime.ne_zero (by rw [exists_mvpolynomial_of_bivariate, h0, map_zero])
    rw [exists_mvpolynomial_of_bivariate] at is_unit_of_matrix_base_change
    obtain ⟨q, rfl⟩ := dvd_of_map_dvd_map h_ne_zero_699 is_unit_of_matrix_base_change
    rw [MvPolynomial.eval₂_mul, h, zero_mul]

end projective_weierstrass_criterion

open projective_weierstrass_criterion int_106 in
theorem projective_weierstrass_criterion_holds : projective_weierstrass_criterion := by
  intro h_loc_23921 h_loc_13933 K _ W _
  haveI : (W.baseChange Alg_100).IsElliptic :=
    inferInstanceAs (WeierstrassCurve.map W (algebraMap K Alg_100)).IsElliptic
  obtain ⟨hprime, h_mem_816, hsmooth, h_loc_2432⟩ := h_loc_13933 (W.baseChange Alg_100)
  obtain ⟨A, c, θ, -, -, hA⟩ :=
    (weierstrass_criterion_of_smoothness hprime h_mem_816 hsmooth).equivariant_addition_criterion
      (h_loc_23921 (W.baseChange Alg_100) (fun P => P.point.out) fun P => (Quotient.out_eq P.point).symm)
  exact ⟨A, c, dimension_one_of_four_two_torsion_points A θ h_loc_2432, fun R _ e y hy =>
    (hA R e y hy).trans (weierstrass_consequence_of_primality hprime h_mem_816 hsmooth e y)⟩

end w_arith.AbelianHeights_1.Dual
