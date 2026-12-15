module
public import P.LocalRepresentationCondition_M94832

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

namespace weierstrass_good_reduction_condition_1

open Corollaries_1 AbcStatement_1 IsDedekindDomain NumberField WeierstrassCurve Matrix
open scoped Classical

section ideal_growth_bound

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem finite_place_order_one_1 : finite_place_order v (1 : K) = 0 := by
  simp [finite_place_order]

theorem one_point_order_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : finite_place_order v (a * b) = finite_place_order v a + finite_place_order v b := by
  rw [finite_place_order, finite_place_order, finite_place_order, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha)
    ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem finite_place_order_prod {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    finite_place_order v (∏ i ∈ s, f i) = ∑ i ∈ s, finite_place_order v (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [finite_place_order_one_1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      one_point_order_mul v (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem finite_order_pow_of_unit {x : K} (hx : v.valuation K x = 1) (n : ℕ) :
    finite_place_order v (x ^ n) = 0 := by
  simp [finite_place_order, map_pow, hx]

end ideal_growth_bound

theorem exists_extension_of_finite_place {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    [IsGalois F K] (w : HeightOneSpectrum (𝓞 F)) :
    ∃ (w' : HeightOneSpectrum (𝓞 K)) (e : ℕ), e ∣ Module.finrank F K ∧
      ∀ x : F, finite_place_order w' (algebraMap F K x) = e * finite_place_order w x := by
  obtain ⟨⟨P, hPp, hPl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 K)))
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot P
  let w' : HeightOneSpectrum (𝓞 K) := ⟨P, hPp, hP0⟩
  have : w'.asIdeal.LiesOver w.asIdeal := hPl
  refine ⟨w', w.asIdeal.ramificationIdx' w'.asIdeal, ?_, fun x => ?_⟩
  · let : MulSemiringAction Gal(K/F) (𝓞 K) := IsIntegralClosure.MulSemiringAction (𝓞 F) F K (𝓞 K)
    have := IsGaloisGroup.of_isFractionRing Gal(K/F) (𝓞 F) (𝓞 K) F K
    have is_unit_of_matrix_base_change : Ideal.map (algebraMap (𝓞 F) (𝓞 K)) w.asIdeal ≠ ⊥ := by
      rw [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
      exact w.ne_bot
    rw [Ideal.ramificationIdx'_eq_ramificationIdx' _ _ is_unit_of_matrix_base_change,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx w.asIdeal w'.asIdeal Gal(K/F),
      ← IsGalois.card_aut_eq_finrank,
      ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn w.asIdeal (𝓞 K) Gal(K/F)]
    exact (dvd_mul_right _ _).mul_left _
  · rw [finite_place_order, finite_place_order, ← HeightOneSpectrum.valuation_liesOver K w w' x, WithZero.log_pow]
    simp

section Action

variable {F : Type} [Field F]

theorem galois_action_mul_2 (W : WeierstrassCurve F) (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : weierstrass_representation_space W) : galois_action_on_points W (σ * τ) T = galois_action_on_points W σ (galois_action_on_points W τ T) := by
  simp only [galois_action_on_points]
  rw [Affine.Point.map_map]
  rfl

theorem galois_action_one (W : WeierstrassCurve F) (T : weierstrass_representation_space W) : galois_action_on_points W 1 T = T := by
  cases T <;> rfl

theorem prime_smul_representation_image {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve F}
    (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) (a : Fin 2 → ZMod p) : p • e a = 0 := by
  rw [← map_nsmul]
  have : p • a = 0 := by ext i; simp
  rw [this, map_zero]

theorem galois_power_fixes_torsion (h_loc_86 : matrix_eq_one_of_pow_eq_one_and_signed_commute) {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hN : weierstrass_reduction_condition_at_nat W p) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hσ : ∀ T : weierstrass_representation_space W, p • T = 0 → galois_action_on_points W (σ ^ p) T = T) :
    ∀ T : weierstrass_representation_space W, p • T = 0 → galois_action_on_points W σ T = T := by
  obtain ⟨e, J, ⟨hinj, hsurj⟩, blo_104, hact⟩ := hN
  have hex : ∀ a, ∃ b, e b = galois_action_on_points W σ (e a) := fun a => by
    obtain ⟨b, hb⟩ := hsurj (galois_action_on_points W σ (e a))
      (by rw [← map_nsmul, prime_smul_representation_image, map_zero])
    exact ⟨b, hb⟩
  choose φ hφ using hex
  have log_height_add_le_of_finrank_le : ∀ a b, φ (a + b) = φ a + φ b := fun a b =>
    hinj (by rw [hφ, map_add, map_add, map_add, hφ, hφ])
  let h_loc_21634 := (AddMonoidHom.mk' φ log_height_add_le_of_finrank_le).toZModLinearMap p
  let g : Matrix (Fin 2) (Fin 2) (ZMod p) := (LinearMap.toMatrix' h_loc_21634)ᵀ
  have hg : ∀ a, a ᵥ* g = φ a := fun a => by
    simp only [g, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]; rfl
  have weierstrass_root_parameters : ∀ M N : Matrix (Fin 2) (Fin 2) (ZMod p), (∀ a, a ᵥ* M = a ᵥ* N) → M = N := by
    intro M N h
    have : Mᵀ = Nᵀ := Matrix.toLin'.injective (LinearMap.ext fun a => by
      simp only [Matrix.toLin'_apply, ← Matrix.vecMul_transpose, Matrix.transpose_transpose, h])
    simpa using congrArg Matrix.transpose this
  obtain ⟨s, hs⟩ := hact σ
  have hcomm : g * J = J * g ∨ g * J = -(J * g) := by
    have key : ∀ a, a ᵥ* (J * g) = (s : ℤ) • (a ᵥ* (g * J)) := fun a => by
      apply hinj
      rw [← Matrix.vecMul_vecMul, hg, hφ, hs a (φ a) (hφ a).symm, ← Matrix.vecMul_vecMul, hg,
        map_zsmul]
    rcases Int.units_eq_one_or s with rfl | rfl
    · left; exact (weierstrass_root_parameters _ _ fun a => by simpa using key a).symm
    · right
      have : J * g = -(g * J) := weierstrass_root_parameters _ _ fun a => by simpa [Matrix.vecMul_neg] using key a
      rw [this, neg_neg]
  have h_loc_11490 : ∀ k a, e (φ^[k] a) = galois_action_on_points W (σ ^ k) (e a) ∧ a ᵥ* g ^ k = φ^[k] a := by
    intro k
    induction k with
    | zero => intro a; simp [galois_action_one]
    | succ k ih =>
      intro a
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply', hφ, (ih a).1, ← galois_action_mul_2, ← pow_succ']
      · rw [pow_succ, ← Matrix.vecMul_vecMul, (ih a).2, hg, Function.iterate_succ_apply']
  have hgp : g ^ p = 1 := weierstrass_root_parameters _ _ fun a => by
    rw [(h_loc_11490 p a).2, Matrix.vecMul_one]
    exact hinj (by rw [(h_loc_11490 p a).1, hσ _ (prime_smul_representation_image e a)])
  have hg1 := h_loc_86 p hp2 J g blo_104 hcomm hgp
  intro T hT
  obtain ⟨a, rfl⟩ := hsurj T hT
  rw [← hφ, ← hg, hg1, Matrix.vecMul_one]

theorem torsion_galois_descent (h_loc_86 : matrix_eq_one_of_pow_eq_one_and_signed_commute) {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hN : weierstrass_reduction_condition_at_nat W p) (L : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F L] [IsGalois F L]
    (hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ ∈ L.fixingSubgroup ↔ ∀ T : weierstrass_representation_space W, p • T = 0 → galois_action_on_points W σ T = T) :
    ¬ p ∣ Module.finrank F L := by
  intro hdvd
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨τ, hτ⟩ := exists_prime_orderOf_dvd_card p hdvd
  let σ := τ.liftNormal (AlgebraicClosure F)
  have h_loc_12867 : ∀ x : L, σ (x : AlgebraicClosure F) = ((τ x : L) : AlgebraicClosure F) :=
    fun x => AlgEquiv.liftNormal_commutes τ (AlgebraicClosure F) x
  have ten_101 : ∀ k (x : L), (σ ^ k) (x : AlgebraicClosure F) = ((τ ^ k) x : AlgebraicClosure F) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ, AlgEquiv.mul_apply, h_loc_12867, ih, pow_succ, AlgEquiv.mul_apply]
  have h_le_1770 : σ ^ p ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [ten_101 p ⟨x, hx⟩, ← hτ, pow_orderOf_eq_one]
    rfl
  have hσ : σ ∈ L.fixingSubgroup := (hfix σ).2 (galois_power_fixes_torsion h_loc_86 hp2 hN σ ((hfix _).1 h_le_1770))
  have hτ1 : τ = 1 := AlgEquiv.ext fun x => Subtype.ext <| by
    rw [← h_loc_12867]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x x.2
  rw [hτ1, orderOf_one] at hτ
  exact (Fact.out : p.Prime).one_lt.ne hτ

end Action

section Transfer

variable {F K M : Type} [Field F] [Field K] [Field M] [Algebra F K] [Algebra F M] [Algebra K M]
  [IsScalarTower F K M] (W : WeierstrassCurve F)

theorem map_base_change_eq_base_change : (W.baseChange K).map (algebraMap K M) = W.baseChange M :=
  WeierstrassCurve.map_baseChange W (IsScalarTower.toAlgHom F K M)

theorem map_point_ne_zero (Q : (W.baseChange K).toAffine.Point) :
    (Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F K M) Q).xRep 0 =
      algebraMap K M (Q.xRep 0) := by
  cases Q with
  | zero => exact (map_one (algebraMap K M)).symm
  | some x y h => simp [Affine.Point.map_some]

theorem torsion_invariant_base_change_1 (p : ℕ) (P : (W.baseChange K).toAffine.Point) :
    algebraMap K M (torsion_point_invariant (W.baseChange K) p P) =
      torsion_point_invariant (W.baseChange M) p
        (Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F K M) P) := by
  have hb₂ : (W.baseChange M).b₂ = algebraMap K M (W.baseChange K).b₂ := by
    rw [← map_base_change_eq_base_change (K := K), map_b₂]
  have h_ne_zero_235 : (W.baseChange M).b₄ = algebraMap K M (W.baseChange K).b₄ := by
    rw [← map_base_change_eq_base_change (K := K), map_b₄]
  have h_loc_19943 : (W.baseChange M).b₆ = algebraMap K M (W.baseChange K).b₆ := by
    rw [← map_base_change_eq_base_change (K := K), map_b₆]
  have hΔ : (W.baseChange M).Δ = algebraMap K M (W.baseChange K).Δ := by
    rw [← map_base_change_eq_base_change (K := K), map_Δ]
  simp only [torsion_point_invariant, twoCubic_1, map_div₀, map_pow, map_prod, map_add, map_mul, map_ofNat,
    ← map_nsmul, map_point_ne_zero, hb₂, h_ne_zero_235, h_loc_19943, hΔ]

end Transfer

theorem torsion_point_of_galois_fixed {F : Type} [Field F] [CharZero F] {W : WeierstrassCurve F} {p : ℕ}
    (L : IntermediateField F (AlgebraicClosure F))
    (hfix : ∀ σ ∈ L.fixingSubgroup, ∀ T : weierstrass_representation_space W, p • T = 0 → galois_action_on_points W σ T = T)
    (T : weierstrass_representation_space W) (hT : p • T = 0) : ∃ P : (W.baseChange L).toAffine.Point,
      Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F L (AlgebraicClosure F)) P = T := by
  cases T with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    have hmem : ∀ z, (∀ σ ∈ L.fixingSubgroup, σ z = z) → z ∈ L := fun z hz => by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
      exact hz
    have hxy : ∀ σ ∈ L.fixingSubgroup, σ x = x ∧ σ y = y := fun σ hσ => by
      have := hfix σ hσ _ hT
      simp only [galois_action_on_points, Affine.Point.map_some, Affine.Point.some.injEq] at this
      exact this
    let x' : L := ⟨x, hmem x fun σ hσ => (hxy σ hσ).1⟩
    let y' : L := ⟨y, hmem y fun σ hσ => (hxy σ hσ).2⟩
    have hns : (W.baseChange L).toAffine.Nonsingular x' y' :=
      (W.toAffine.baseChange_nonsingular (IsScalarTower.toAlgHom F L (AlgebraicClosure F)).injective
        x' y').mp h
    exact ⟨.some x' y' hns, rfl⟩

end weierstrass_good_reduction_condition_1

open Corollaries_1 AbcStatement_1 IsDedekindDomain NumberField WeierstrassCurve weierstrass_good_reduction_condition_1
open scoped Classical

theorem good_reduction_condition_holds : weierstrass_good_reduction_condition_1 := by
  intro h_loc_16342 h_loc_17789 h_mem_1883 h_loc_86 F _ _ W p hΔ hp h_le_7115 hN w hwp hj
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by omega
  obtain ⟨e, he, height_bound_prod⟩ := h_loc_17789 F W p hΔ hp3
  obtain ⟨L, _, _, hfix⟩ := h_mem_1883 F W p hΔ hp3
  have : NumberField L := NumberField.of_module_finite F L
  have h_loc_9963 := torsion_galois_descent h_loc_86 (by omega) hN L hfix
  obtain ⟨w', E, hE, h_loc_11950⟩ := exists_extension_of_finite_place (K := L) w
  have h_loc_1940 : E ≠ 0 := by
    rintro rfl
    exact Module.finrank_pos.ne' (zero_dvd_iff.1 hE)
  have h_loc_19534 : ¬ p ∣ E := fun h => h_loc_9963 (h.trans hE)
  choose P hP using fun v : Fin 2 → ZMod p =>
    torsion_point_of_galois_fixed L (fun σ hσ => (hfix σ).1 hσ) (e v) (prime_smul_representation_image e v)
  have h_loc_17728 : (W.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero _).2 hΔ
  have h_loc_132 : jInv_1 (W.baseChange L) = algebraMap F L (jInv_1 W) := by
    simp only [jInv_1, WeierstrassCurve.baseChange, map_c₄, map_Δ, map_div₀, map_pow]
  have h_ne_zero_1066 : ∀ v, v ≠ 0 → addOrderOf (P v) = p := by
    intro v wed_100
    rw [← addOrderOf_injective _ (Affine.Point.map_injective
      (W' := W) (IsScalarTower.toAlgHom F L (AlgebraicClosure F))) (P v), hP v]
    refine addOrderOf_eq_prime (prime_smul_representation_image e v) fun h0 => wed_100 (he.1 ?_)
    rw [h0, map_zero]
  set S := Finset.univ.erase (0 : Fin 2 → ZMod p) with h_loc_17124
  have hr0 : ∀ v ∈ S, torsion_point_invariant (W.baseChange L) p (P v) ≠ 0 := fun v wed_100 =>
    (h_loc_16342 L (W.baseChange L) p (P v) h_loc_17728 hp hp3
      (by convert h_ne_zero_1066 v (Finset.ne_of_mem_erase wed_100))).1
  have h_loc_22795 : algebraMap F L ((p : F) ^ (12 * (p - 1))) *
      ∏ v ∈ S, torsion_point_invariant (W.baseChange L) p (P v) = 1 := by
    apply (algebraMap L (AlgebraicClosure F)).injective
    rw [map_mul, map_prod, map_one, ← IsScalarTower.algebraMap_apply, map_pow, map_natCast, ← height_bound_prod]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [torsion_invariant_base_change_1 W p (P v), ← hP v]
    congr!
  have hsum : ∑ v ∈ S, finite_place_order w' (torsion_point_invariant (W.baseChange L) p (P v)) = 0 := by
    have h := congrArg (finite_place_order w') h_loc_22795
    rw [one_point_order_mul _ ((map_ne_zero _).2 (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)))
      (Finset.prod_ne_zero_iff.2 hr0), finite_place_order_prod _ _ _ hr0, h_loc_11950,
      finite_order_pow_of_unit w hwp, mul_zero, zero_add, finite_place_order_one_1] at h
    exact h
  have h_le_2640 : finite_place_order w' (jInv_1 (W.baseChange L)) = E * finite_place_order w (jInv_1 W) := by rw [h_loc_132, h_loc_11950]
  have hneg : E * finite_place_order w (jInv_1 W) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast Nat.pos_of_ne_zero h_loc_1940) hj
  by_contra h_arg_9832
  have szp_100 : ∀ v ∈ S, finite_place_order w' (torsion_point_invariant (W.baseChange L) p (P v)) ≤
      ((p : ℤ) - 1) * (E * finite_place_order w (jInv_1 W)) := by
    intro v wed_100
    have hloc := ((h_loc_16342 L (W.baseChange L) p (P v) h_loc_17728 hp hp3
      (by convert h_ne_zero_1066 v (Finset.ne_of_mem_erase wed_100))).2 w').2 (by rw [h_le_2640]; exact hneg)
    rw [h_le_2640] at hloc
    rcases hloc with h | h
    · exact h
    · exfalso
      apply h_arg_9832
      have hdvd : (p : ℤ) ∣ ((p : ℤ) - 1) * ((E : ℤ) * finite_place_order w (jInv_1 W)) :=
        ⟨-finite_place_order w' (torsion_point_invariant (W.baseChange L) p (P v)), by linarith⟩
      have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpr.dvd_or_dvd hdvd with h1 | h1
      · have h2 : (p : ℤ) ∣ 1 := by simpa using dvd_sub (dvd_refl (p : ℤ)) h1
        have := Int.eq_one_of_dvd_one (by positivity) h2
        omega
      · rcases hpr.dvd_or_dvd h1 with h2 | h2
        · exact absurd (Int.natCast_dvd_natCast.mp h2) h_loc_19534
        · exact h2
  have hle := Finset.sum_le_sum szp_100
  rw [hsum, Finset.sum_const, nsmul_eq_mul] at hle
  have hS : (0 : ℤ) < S.card := by
    have : Pi.single 0 1 ∈ S := by simp [h_loc_17124]
    exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
  have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by
    have : (20 : ℤ) ≤ p := by exact_mod_cast h_le_7115
    linarith
  nlinarith [mul_neg_of_pos_of_neg hp1 hneg]

end w_arith.Variants_1.is_surjective_mod_prime
