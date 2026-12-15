import P.IntegerInvariantNonneg_M95934
import P.ResidueCongrMul_M38342

noncomputable section

namespace ExplicitBounds_1.height_bound_with_error.is_adapted_family

open MvPolynomial NumberField Module _root_.AbcStatement_1

theorem height_zero {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

theorem ht_add_le {F : Type} [Field F] [NumberField F] (x y : F) :
    ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := mod_cast finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [div_le_iff₀ hd]
  calc _ ≤ _ := h
    _ = _ := by field_simp

theorem height_mul_le_2 {F : Type} [Field F] [NumberField F] (x y : F) :
    ht (x * y) ≤ ht x + ht y := by
  simp only [ht, ← add_div]
  gcongr
  exact Height.logHeight₁_mul_le x y

theorem height_div_le_2 {F : Type} [Field F] [NumberField F] (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  refine (height_mul_le_2 x y⁻¹).trans_eq ?_
  simp [ht, Height.logHeight₁_inv]

theorem nested_polynomial_height_bound {γ ι : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (L : ℝ), 0 ≤ L →
      (∀ g, ht (c g) ≤ L) → (∀ l, ht (x l) ≤ L) → ht (eval_sum_vars c x P) ≤ A * (L + 1) := by
  have exh_100 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs * Real.log 2, by positivity, fun F _ _ c x L hL _ _ => ?_⟩
    rw [show eval_sum_vars c x (C a) = a by simp [eval_sum_vars]]
    exact (height_int_cast_le_log a).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  | add p q hp hq =>
    obtain ⟨EventuallyRingHom, h_loc_15843, hp⟩ := hp
    obtain ⟨local_transform_compatibility, h_le_5948, hq⟩ := hq
    refine ⟨EventuallyRingHom + local_transform_compatibility + Real.log 2, by positivity, fun F _ _ c x L hL hc hx => ?_⟩
    have := ht_add_le (eval_sum_vars c x p) (eval_sum_vars c x q)
    have := hp F c x L hL hc hx
    have := hq F c x L hL hc hx
    rw [map_add]
    nlinarith [mul_nonneg exh_100 hL]
  | mul_X p v hp =>
    obtain ⟨A, hA, hp⟩ := hp
    refine ⟨A + 1, by positivity, fun F _ _ c x L hL hc hx => ?_⟩
    have wed_100 : ht (Sum.elim c x v) ≤ L := by cases v <;> simp [hc, hx]
    have := height_mul_le_2 (eval_sum_vars c x p) (Sum.elim c x v)
    have := hp F c x L hL hc hx
    rw [map_mul, show eval_sum_vars c x (X v) = Sum.elim c x v by simp [eval_sum_vars]]
    linarith

theorem height_eval_le_1 {γ ι : Type} (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (ϑ : F) (L : ℝ),
      0 ≤ L → (∀ g, ht (c g) ≤ L) → (∀ l, ht (x l) ≤ L) → ht ϑ ≤ L →
        ht (eval_parameter_polynomial c x ϑ P) ≤ A * (L + 1) := by
  have exh_100 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  induction P using Polynomial.induction_on with
  | C a =>
    obtain ⟨A, hA, ha⟩ := nested_polynomial_height_bound a
    exact ⟨A, hA, fun F _ _ c x ϑ L hL hc hx _ => by
      simpa [eval_parameter_polynomial] using ha F c x L hL hc hx⟩
  | add p q hp hq =>
    obtain ⟨EventuallyRingHom, h_loc_15843, hp⟩ := hp
    obtain ⟨local_transform_compatibility, h_le_5948, hq⟩ := hq
    refine ⟨EventuallyRingHom + local_transform_compatibility + Real.log 2, by positivity, fun F _ _ c x ϑ L hL hc hx theta_pos_1 => ?_⟩
    have := ht_add_le (eval_parameter_polynomial c x ϑ p) (eval_parameter_polynomial c x ϑ q)
    have := hp F c x ϑ L hL hc hx theta_pos_1
    have := hq F c x ϑ L hL hc hx theta_pos_1
    simp only [eval_parameter_polynomial, Polynomial.eval₂_add] at *
    nlinarith [mul_nonneg exh_100 hL]
  | monomial n a hp =>
    obtain ⟨A, hA, hp⟩ := hp
    refine ⟨A + 1, by positivity, fun F _ _ c x ϑ L hL hc hx theta_pos_1 => ?_⟩
    have := hp F c x ϑ L hL hc hx theta_pos_1
    have := height_mul_le_2 (eval_parameter_polynomial c x ϑ (Polynomial.C a * Polynomial.X ^ n)) ϑ
    simp only [eval_parameter_polynomial, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X, pow_succ, ← mul_assoc] at *
    linarith

theorem algebra_map_eval_nested_mv_polynomial {F γ ι : Type} [Field F] [NumberField F] (c : γ → 𝓞 F) (x : ι → 𝓞 F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (𝓞 F) F (eval_sum_vars c x P) =
      eval_sum_vars (fun g => algebraMap (𝓞 F) F (c g)) (fun l => algebraMap (𝓞 F) F (x l)) P := by
  rw [eval_sum_vars, eval_sum_vars, coe_eval₂Hom, coe_eval₂Hom, hom_eval₂,
    RingHom.ext_int ((algebraMap (𝓞 F) F).comp (Int.castRingHom (𝓞 F))) (Int.castRingHom F)]
  congr 1
  ext (g | l) <;> rfl

private theorem scaled_eval_eq_support_sum {γ S R : Type} [Fintype γ] [CommSemiring S] [CommRing R]
    (f : S →+* R) (g : MvPolynomial γ S) {D : ℕ} (hD : g.totalDegree ≤ D) (N : R) (x : γ → R) :
    N ^ D * eval₂ f x g =
      ∑ a ∈ g.support, f (g.coeff a) * N ^ (D - a.degree) * ∏ i, (N * x i) ^ a i := by
  rw [eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have exists_weighted_homogeneous_monic_relation : a.degree ≤ D := (le_totalDegree ha).trans hD
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  rw [← Nat.sub_add_cancel exists_weighted_homogeneous_monic_relation, pow_add, Nat.add_sub_cancel]
  ring

theorem specialization_of_cleared_denominators {γ F R : Type} [Fintype γ] [Field F] [NumberField F]
    [CommRing R] {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : vanishes_on_ideal I c) (N : ℕ)
    (y : γ → 𝓞 F) (hy : ∀ g, algebraMap (𝓞 F) F (y g) = N * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s N * u = 1) : vanishes_on_ideal I fun g => u * s (y g) := by
  intro P hP
  obtain ⟨D, hD⟩ : ∃ D, P.totalDegree = D := ⟨_, rfl⟩
  let Q : 𝓞 F := ∑ a ∈ P.support, (P.coeff a : 𝓞 F) * (N : 𝓞 F) ^ (D - a.degree) * ∏ g, y g ^ a g
  have hQ : Q = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    have h0 := hc P hP
    rw [aeval_def, algebraMap_int_eq] at h0
    have h := scaled_eval_eq_support_sum (Int.castRingHom F) P hD.le (N : F) c
    rw [h0, mul_zero] at h
    rw [map_zero, h]
    simp only [Q, map_sum, map_mul, map_pow, map_prod, map_intCast, map_natCast, eq_intCast, hy]
  have h_le_313 : s Q = 0 := by rw [hQ, map_zero]
  simp only [Q, map_sum, map_mul, map_pow, map_prod, map_intCast] at h_le_313
  have hR := scaled_eval_eq_support_sum (Int.castRingHom R) P hD.le (s N) fun g => u * s (y g)
  simp only [eq_intCast, ← mul_assoc, hu, one_mul] at hR
  rw [h_le_313] at hR
  rw [aeval_def, algebraMap_int_eq]
  exact ((isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D).mul_right_eq_zero.mp hR

theorem integral_coordinates_map {σ F : Type} [Fintype σ] [Field F] [NumberField F] {κ : ℕ}
    {r : ℝ} (P : Option σ → 𝓞 F) (N : 𝓞 F) (hN : N ≠ 0) (y : σ → 𝓞 F) (t : σ → F)
    (hP0 : P none = N) (hPs : ∀ l, P (some l) = y l)
    (hy : ∀ l, algebraMap (𝓞 F) F (y l) = algebraMap (𝓞 F) F N * t l)
    (h : bounded_integral_coordinates_1 κ r P) : tuple_height_bound_1 κ r t := by
  classical
  obtain ⟨H, h_ne_zero_173, h_loc_18302, h_loc_1738, h_arg_2766⟩ := h
  have exists_weighted_homogeneous_monic_relation : ∀ a ∈ H.support, a.degree = κ := fun a ha =>
    by_contra fun eva_108 => mem_support_iff.mp ha (h_loc_18302.coeff_eq_zero eva_108)
  have hsplit (a : Option σ →₀ ℕ) : a.degree = a none + ∑ l, a.some l := by
    simp [Finsupp.degree_eq_sum, Fintype.sum_option]
  have hinj : ∀ a ∈ H.support, ∀ b ∈ H.support, a.some = b.some → a = b := by
    intro a ha b hb hab
    ext (_ | l)
    · have h1 := hsplit a
      have h2 := hsplit b
      rw [exists_weighted_homogeneous_monic_relation a ha, hab] at h1
      rw [exists_weighted_homogeneous_monic_relation b hb] at h2
      omega
    · rw [← Finsupp.some_apply, hab, Finsupp.some_apply]
  set H' : MvPolynomial σ F :=
    ∑ a ∈ H.support, monomial a.some (algebraMap (𝓞 F) F (H.coeff a)) with h_le_7456
  have hcoeff (a) (ha : a ∈ H.support) : H'.coeff a.some = algebraMap (𝓞 F) F (H.coeff a) := by
    rw [h_le_7456, coeff_sum, Finset.sum_eq_single_of_mem a ha fun b hb eva_108 => ?_, coeff_monomial,
      ite_eq_left rfl]
    rw [coeff_monomial, ite_eq_right fun h => eva_108 (hinj b hb a ha h)]
  have h_loc_5654 (b) (hb : ∀ a ∈ H.support, a.some ≠ b) : H'.coeff b = 0 := by
    rw [h_le_7456, coeff_sum]
    exact Finset.sum_eq_zero fun a ha => by rw [coeff_monomial, ite_eq_right (hb a ha)]
  obtain ⟨a0, ha0⟩ := support_nonempty.mpr h_ne_zero_173
  refine ⟨H', fun h0 => ?_, ?_, fun b => ?_, ?_⟩
  · have hc := hcoeff a0 ha0
    rw [h0] at hc
    exact mem_support_iff.mp ha0 (IsFractionRing.injective (𝓞 F) F (by simpa using hc.symm))
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha =>
      (totalDegree_monomial_le _ _).trans ?_)
    have := hsplit a
    rw [exists_weighted_homogeneous_monic_relation a ha] at this
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp only [Finsupp.some_apply, id_eq] at this ⊢
    omega
  · by_cases hb : ∃ a ∈ H.support, a.some = b
    · obtain ⟨a, ha, rfl⟩ := hb
      rw [hcoeff a ha]
      exact (ht_coe_le _).trans (h_loc_1738 a)
    · rw [h_loc_5654 b fun a ha h => hb ⟨a, ha, h⟩, height_zero]
      exact (integer_invariant_nonneg _).trans (h_loc_1738 a0)
  · have key : algebraMap (𝓞 F) F (eval P H) = algebraMap (𝓞 F) F N ^ κ * eval t H' := by
      rw [eval_eq', map_sum, h_le_7456, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, map_prod,
        Fintype.prod_option]
      simp only [map_pow, hP0, hPs, hy, Finsupp.some_apply, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      have hk : a none + ∑ l, a (some l) = κ := by simpa [hsplit a] using exists_weighted_homogeneous_monic_relation a ha
      rw [← hk, pow_add]
      ring
    rw [h_arg_2766, map_zero, eq_comm, mul_eq_zero] at key
    have hN' : algebraMap (𝓞 F) F N ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ F)).mpr hN
    exact key.resolve_left (pow_ne_zero _ hN')

theorem triple_coordinate_term_eq_sum {ι φ F : Type} [Fintype φ] [Field F] (A : ℕ) (x : polynomial_index_family ι φ → F) (D : F)
    (B : φ → F) (hD : D ≠ 0) (hB : ∀ f, B f ≠ 0) (j : Fin 4) (s : Bool) :
    triple_coordinate_term A x D B j s =
      (∏ f, B f) * ∑ f, x (.inr (.inl (f, j))) * x (polynomial_index_family.exists_denominator_of_polynomial_relation f s) ^ A / (B f / D) := by
  classical
  unfold triple_coordinate_term
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ f)]
  field_simp [hB f, hD]

end ExplicitBounds_1.height_bound_with_error.is_adapted_family
