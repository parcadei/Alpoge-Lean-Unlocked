import P.ModelLiftingPrinciples_M83199

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.NumberFieldPolynomialMap_1
open Genus_1 Genus_1.OppositeUnipotentFactorization

theorem aeval_scaled_algebra_map_of_homogeneous {σ R S : Type} [CommRing R] [CommRing S] [Algebra R S] {G : MvPolynomial σ R}
    {n : ℕ} (hG : G.IsHomogeneous n) (r : S) (f : σ → S) :
    aeval (fun i => r * f i) G = r ^ n * aeval f G := by
  classical
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ s.support, s i = n := by
    have := hG.degree_eq_sum_deg_support hs
    simpa [Finsupp.degree] using this.symm
  rw [Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [exists_weighted_homogeneous_monic_relation]
  ring

theorem pointed_extension_power_series_relation {σ τ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (f : σ → MvPolynomial τ R)
    (p : MvPolynomial σ R) : map φ (aeval f p) = aeval (fun i => map φ (f i)) (map φ p) := by
  rw [MvPolynomial.map_aeval, aeval_def, eval₂_map, coe_eval₂Hom]
  congr 1
  ext r : 1
  simp [algebraMap_eq]

theorem value_map_of_derivation_compatibility {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ)
    (G : CommonFormallyEtaleHypersurfaceChart R) : value_1 Δ (map φ G) = φ (value_1 Δ G) := by
  simp only [value_1, coeff_map]
  exact (MvPolynomial.comp_aeval_apply (f := fun m => G.coeff m) φ.toIntAlgHom Δ).symm


def finite_place_subring {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    change w (a * b) ≤ 1
    rw [map_mul]
    nlinarith [apply_nonneg w a, apply_nonneg w b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (w.add_le a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

section Place_1
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)

theorem mem_finite_place_subring_iff {a : F} : a ∈ finite_place_subring w ↔ w a ≤ 1 := Iff.rfl

theorem is_unit_iff_place_eq_one {a : finite_place_subring w} : IsUnit a ↔ w (a : F) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : w ((u : finite_place_subring w) : F) ≤ 1 := (u : finite_place_subring w).2
    have h2 : w (((u⁻¹ : (finite_place_subring w)ˣ) : finite_place_subring w) : F) ≤ 1 := ((u⁻¹ : (finite_place_subring w)ˣ) : finite_place_subring w).2
    have h3 : w ((u : finite_place_subring w) : F) * w (((u⁻¹ : (finite_place_subring w)ˣ) : finite_place_subring w) : F) = 1 := by
      rw [← map_mul, ← Subring.coe_mul, Units.mul_inv]
      simp
    nlinarith [apply_nonneg w ((u : finite_place_subring w) : F), apply_nonneg w (((u⁻¹ : (finite_place_subring w)ˣ) : finite_place_subring w) : F)]
  · intro h
    have ha : (a : F) ≠ 0 := fun h0 => by simp [h0] at h
    let b : finite_place_subring w := ⟨(a : F)⁻¹, by
      show w (a : F)⁻¹ ≤ 1
      rw [map_inv₀, h]
      simp⟩
    have hab : a * b = 1 := Subtype.ext (by simp [b, ha])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩

theorem finite_place_subring_is_local : IsLocalRing (finite_place_subring w) := IsLocalRing.of_nonunits_add fun a b ha hb => by
  simp only [mem_nonunits_iff, is_unit_iff_place_eq_one] at ha hb ⊢
  have ha' : w (a : F) < 1 := lt_of_le_of_ne a.2 ha
  have hb' : w (b : F) < 1 := lt_of_le_of_ne b.2 hb
  have := (w.add_le a b).trans_lt (max_lt ha' hb')
  push_cast
  exact this.ne

theorem finite_place_nat_cast_le_one (n : ℕ) : w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.add_le _ _).trans (max_le ih (by simp))

end Place_1

theorem factorial_dvd_small_bound {δ : ℕ} (hδ : 3 ≤ δ) : (δ + 2).factorial ∣ small (prime_matrix_condition_of_siegel_geometry δ) := by
  unfold small
  apply Nat.factorial_dvd_factorial
  obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
  have h1 : k + 1 ≤ prime_matrix_condition_of_siegel_geometry (k + 3) := by
    simp only [prime_matrix_condition_of_siegel_geometry, show k + 3 - 1 = k + 2 by omega, Nat.choose_two_right]
    apply (Nat.le_div_iff_mul_le (by norm_num)).2
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith
  calc k + 3 + 2 ≤ 4 * prime_matrix_condition_of_siegel_geometry (k + 3) + 2 := by omega
    _ ≤ (4 * prime_matrix_condition_of_siegel_geometry (k + 3) + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

theorem smooth_of_unit_discriminant {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hΔ : ternary_form_condition δ Δ) {O : Type}
    [CommRing O] {G : CommonFormallyEtaleHypersurfaceChart O} (hG : G.IsHomogeneous δ) (hu : IsUnit (value_1 Δ G)) : IsSmoothForm_1 G := by
  intro L _ ρ y _ h_loc_14348
  by_contra hy
  let ρ' : O →+* AlgebraicClosure L := (algebraMap L (AlgebraicClosure L)).comp ρ
  have hz : ∃ z ≠ (0 : Fin 3 → AlgebraicClosure L), prime_factors_at_chart (map ρ' G) z = 0 := by
    refine ⟨fun i => algebraMap L (AlgebraicClosure L) (y i), ?_, ?_⟩
    · intro h
      apply hy
      funext i
      have := congrFun h i
      simpa using this
    · funext i
      simp only [prime_factors_at_chart, pderiv_map, aeval_def, eval₂_map, Pi.zero_apply]
      rw [show (algebraMap (AlgebraicClosure L) (AlgebraicClosure L)).comp ρ' =
        (algebraMap L (AlgebraicClosure L)).comp ρ from rfl]
      have := MvPolynomial.eval₂_comp_left (algebraMap L (AlgebraicClosure L)) ρ y (pderiv i G)
      rw [h_loc_14348 i, map_zero] at this
      exact this.symm
  have := (hΔ.2.2 (AlgebraicClosure L) (map ρ' G) (hG.map ρ')).2 hz
  rw [value_map_of_derivation_compatibility] at this
  exact (hu.map ρ').ne_zero this

theorem sum_derivation_det_eq_zero {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : ternary_form_condition δ Δ) {R : Type}
    [CommRing R] : value_1 Δ (0 : CommonFormallyEtaleHypersurfaceChart R) = 0 := by
  have h0 : Δ.coeff 0 = 0 := hΔ.1.coeff_eq_zero (by
    have : 0 < (δ - 1) ^ 2 := pow_pos (by omega) 2
    simp [Finsupp.degree]
    omega)
  have hc : (fun m => (0 : CommonFormallyEtaleHypersurfaceChart R).coeff m) = (0 : (Fin 3 →₀ ℕ) → R) := by
    funext m
    simp
  rw [value_1, hc, aeval_zero, constantCoeff_eq, h0,
    map_zero]

theorem exists_fixed_pair_decomposition (discriminant_identity_1 : number_field_absolute_value_comparison_2) (position : valued_extension_bound) (iterated_derivative_bound_of_abelian_condition : finite_place_subring_valuation_extension) {δ : ℕ}
    (has_100 : ∀ {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {G₀ : CommonFormallyEtaleHypersurfaceChart O} {X₀ : Fin 3 → O⸨X⸩},
      chart_series_condition δ G₀ X₀ → ∃ D : FixedPairDecomposition O (prime_matrix_condition_of_siegel_geometry δ), D.theta_value_entry_nonvanishing ∧ D.pair_decomposition_condition (fun _ : Unit => 1) ∧
        ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'), (D.map φ).ring = exists_lift_of_reduction fun i => (X₀ i).map φ)
    {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : ternary_form_condition δ Δ) {F : Type} [Field F]
    [NumberField F] {G : CommonFormallyEtaleHypersurfaceChart F} {x : Fin 3 → F} (hG : G.IsHomogeneous δ) (eval2_smul_of_is_homogeneous : IsSmoothForm_1 G) (hx : eval x G = 0)
    (hx0 : x ≠ 0) {X : Fin 3 → F⸨X⸩} {ρ : F⸨X⸩} (hX : etale_chart_series_condition G x X ρ) (w : FinitePlace F) (a : F)
    (hw : w (small (prime_matrix_condition_of_siegel_geometry δ)) = 1) (ha : ∀ m, w (a * G.coeff m) ≤ 1) (h_arg_11520 : w (value_1 Δ (C a * G)) = 1) :
    GoodReduction_1 (prime_matrix_condition_of_siegel_geometry δ) (exists_lift_of_reduction X) w.1 := by
  classical
  have : IsLocalRing (finite_place_subring w) := finite_place_subring_is_local w
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, sum_derivation_det_eq_zero hδ hΔ, map_zero] at h_arg_11520
    exact zero_ne_one h_arg_11520
  obtain ⟨G₁, hG₁⟩ : C a * G ∈ Set.range (MvPolynomial.map (finite_place_subring w).subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro b hb
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hb
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [mem_finite_place_subring_iff]
    change w ((C a * G).coeff m) ≤ 1
    rw [coeff_C_mul]
    exact ha m
  have h_loc_21395 : G₁.IsHomogeneous δ := by
    refine IsHomogeneous.of_map (f := (finite_place_subring w).subtype) Subtype.val_injective ?_
    rw [show (MvPolynomial.map (finite_place_subring w).subtype G₁) = C a * G from hG₁]
    simpa using hG.C_mul a
  have hu : IsUnit (value_1 Δ G₁) := by
    rw [is_unit_iff_place_eq_one]
    have := value_map_of_derivation_compatibility (finite_place_subring w).subtype Δ G₁
    rw [hG₁] at this
    rw [show ((value_1 Δ G₁ : finite_place_subring w) : F) = (finite_place_subring w).subtype (value_1 Δ G₁) from rfl, ← this, h_arg_11520]
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => w (x j)) Finset.univ_nonempty
  have hxi : x i ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
    intro h0
    have := hi j (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact hj (by simpa using le_antisymm this (apply_nonneg w _))
  have hpos : 0 < w (x i) := FinitePlace.pos_iff.2 hxi
  let x₁ : Fin 3 → finite_place_subring w := fun j => ⟨(x i)⁻¹ * x j, by
    rw [mem_finite_place_subring_iff, map_mul, map_inv₀, inv_mul_le_iff₀ hpos, mul_one]
    exact hi j (Finset.mem_univ _)⟩
  have hx₁ : ∀ j, ((x₁ j : finite_place_subring w) : F) = (x i)⁻¹ * x j := fun j => rfl
  have heval : eval x₁ G₁ = 0 := by
    apply Subtype.val_injective
    change (finite_place_subring w).subtype (eval x₁ G₁) = 0
    rw [show eval x₁ G₁ = eval₂ (RingHom.id _) x₁ G₁ from rfl, hom_eval₂, RingHom.comp_id, ← eval_map, hG₁,
      eval_mul, eval_C]
    have := aeval_scaled_algebra_map_of_homogeneous hG (x i)⁻¹ x
    have h2 : eval (fun j => (x i)⁻¹ * x j) G = 0 := by
      have h3 : eval x G = aeval x G := rfl
      change aeval (fun j => (x i)⁻¹ * x j) G = 0
      rw [this, ← h3, hx, mul_zero]
    rw [show (fun j => (finite_place_subring w).subtype (x₁ j)) = fun j => (x i)⁻¹ * x j from rfl, h2, mul_zero]
  have hunit : IsUnit (x₁ i) := by
    rw [is_unit_iff_place_eq_one, hx₁, inv_mul_cancel₀ hxi, map_one]
  have hfac : IsUnit (((δ + 2).factorial : ℕ) : finite_place_subring w) := by
    rw [is_unit_iff_place_eq_one]
    obtain ⟨k, hk⟩ := factorial_dvd_small_bound hδ
    rw [hk, Nat.cast_mul, map_mul] at hw
    have h1 := finite_place_nat_cast_le_one w (δ + 2).factorial
    have h2 := finite_place_nat_cast_le_one w k
    push_cast
    nlinarith [apply_nonneg w (((δ + 2).factorial : ℕ) : F), apply_nonneg w (k : F)]
  obtain ⟨M, c, X₁, h_le_69, h_arg_5900⟩ := position δ (finite_place_subring w) G₁ x₁ h_loc_21395 (smooth_of_unit_discriminant hΔ h_loc_21395 hu)
    heval ⟨i, hunit⟩ hfac
  obtain ⟨D, h_loc_17076, h_le_2598, h_loc_9630⟩ := has_100 h_arg_5900
  obtain ⟨ρ₁, hb₁⟩ := h_arg_5900.2.2.2.2.2
  have hbF := ((discriminant_identity_1 δ (finite_place_subring w) _ h_arg_5900.1).2 _ X₁ ρ₁ hb₁).2.1 F (finite_place_subring w).subtype
  let M' : GL (Fin 3) F := Matrix.GeneralLinearGroup.map (finite_place_subring w).subtype M
  have dif_105 : ((x i) • M'.1).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hxi) (Matrix.GeneralLinearGroup.det_ne_zero M')
  let N : GL (Fin 3) F := Matrix.GeneralLinearGroup.mkOfDetNeZero ((x i) • M'.1) dif_105
  have hc₂ : (c : F) * a * ((x i) ^ δ)⁻¹ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ha0) (inv_ne_zero (pow_ne_zero _ hxi))
    intro h0
    exact c.ne_zero (Subtype.val_injective h0)
  have h_loc_24996 : (fun k => MvPolynomial.map (finite_place_subring w).subtype
      (((M : Matrix (Fin 3) (Fin 3) (finite_place_subring w)).map C *ᵥ MvPolynomial.X) k)) =
      (M'.1.map C *ᵥ MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) F) := by
    funext k
    simp [M', mulVec, dotProduct]
  have hNX : (N.1.map C *ᵥ MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) F) =
      fun k => C (x i) * (M'.1.map C *ᵥ MvPolynomial.X) k := by
    funext k
    simp [N, Matrix.GeneralLinearGroup.mkOfDetNeZero, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have heq : MvPolynomial.map (finite_place_subring w).subtype
      (C (c : finite_place_subring w) * aeval ((M : Matrix (Fin 3) (Fin 3) (finite_place_subring w)).map C *ᵥ MvPolynomial.X) G₁) =
      C ((Units.mk0 _ hc₂ : Fˣ) : F) * aeval (N.1.map C *ᵥ MvPolynomial.X) G := by
    rw [map_mul, map_C, pointed_extension_power_series_relation, h_loc_24996, hG₁, hNX, aeval_scaled_algebra_map_of_homogeneous hG, map_mul, aeval_C,
      algebraMap_eq, Units.val_mk0]
    simp only [← mul_assoc, ← C_pow, ← C_mul]
    congr 2
    field_simp
    rfl
  obtain ⟨hreg, ρ', hb'⟩ := ((discriminant_identity_1 δ F _ (h_arg_5900.1.map (finite_place_subring w).subtype)).2 _ _ _ hbF).2.2.2.1 N
    (Units.mk0 _ hc₂) G heq
  have h_le_3333 : N.1 *ᵥ ((finite_place_subring w).subtype ∘ ![0, 1, 0]) = x := by
    funext k
    have h1 := RingHom.map_mulVec (finite_place_subring w).subtype (M : Matrix (Fin 3) (Fin 3) (finite_place_subring w)) ![0, 1, 0] k
    rw [h_le_69] at h1
    have h2 : N.1 = (x i) • M'.1 := rfl
    rw [h2, smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have h3 : M'.1 = (M : Matrix (Fin 3) (Fin 3) (finite_place_subring w)).map (finite_place_subring w).subtype := rfl
    rw [h3, ← h1]
    change x i * ((x i)⁻¹ * x k) = x k
    field_simp
  rw [h_le_3333] at hb'
  have h_loc_14348 : prime_factors_at_chart G x ≠ 0 := by
    intro h
    apply hx0
    refine eval2_smul_of_is_homogeneous F (RingHom.id F) x hx fun k => ?_
    exact congrFun h k
  obtain ⟨μ, Φ, hΦ, is_unit_of_matrix_base_change⟩ := ((discriminant_identity_1 δ F G hG).2 x X ρ hX).2.2.2.2 (Field.toIsField F) hx0 h_loc_14348 _ ρ' hb'
  have hg : 0 < prime_matrix_condition_of_siegel_geometry δ := Nat.choose_pos (by omega)
  exact iterated_derivative_bound_of_abelian_condition F (prime_matrix_condition_of_siegel_geometry δ) (exists_lift_of_reduction X) w (finite_place_subring w) D μ Φ hg (fun _ => Iff.rfl) hw h_loc_17076 h_le_2598 hΦ
    (is_unit_of_matrix_base_change.trans (hreg.trans (h_loc_9630 F (finite_place_subring w).subtype).symm))

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.NumberFieldPolynomialMap_1
