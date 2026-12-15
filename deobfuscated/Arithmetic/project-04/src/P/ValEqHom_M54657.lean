module
public import P.ExistsPlaceOverSpecialization_M33301

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Polynomial IntermediateField w_arith.V Corollaries_1.Curves_1

namespace exists_place_over_specialization

section Field
variable {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}

theorem adjoin_eq_top_of_integral_projective (hM : IntegralProjectiveFamily G t y) : adjoin (↥k⟮t⟯) {y} = ⊤ := by
  have h := adjoin_simple_adjoin_simple k t y
  rw [hM.adjoin_eq] at h
  ext x
  simp only [IntermediateField.mem_top, iff_true]
  have hx : x ∈ (⊤ : IntermediateField k K) := IntermediateField.mem_top
  rw [← h] at hx
  exact hx

theorem finite_dimensional_of_algebraic_subextension (hM : IntegralProjectiveFamily G t y) : FiniteDimensional k⟮t⟯ K :=
  Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)

theorem minimal_polynomial_degree_over_adjoin (hM : IntegralProjectiveFamily G t y) : (minpoly k⟮t⟯ y).natDegree = G.natDegree := by
  have := finite_dimensional_of_algebraic_subextension hM
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite _ y), adjoin_eq_top_of_integral_projective hM,
    IntermediateField.finrank_top', hM.natDegree_eq]

def toGeneralPosition_1 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) : k[X] →+* k⟮t⟯ :=
  (aeval (AdjoinSimple.gen k t)).toRingHom

theorem adjoin_gen_comp_eq_aeval : (algebraMap k⟮t⟯ K).comp (toGeneralPosition_1 k t) = (aeval t).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [toGeneralPosition_1]
  · simp [toGeneralPosition_1]

theorem eq_zero_of_small_degree_eval (hM : IntegralProjectiveFamily G t y) {r : k[X][X]} (hr : r.natDegree < G.natDegree)
    (h : r.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0) : r = 0 := by
  by_contra eva_108
  have hinj : Function.Injective (toGeneralPosition_1 k t) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    apply (transcendental_iff.mp hM.transcendental) p
    have := congrArg (algebraMap k⟮t⟯ K) hp
    rw [map_zero, ← RingHom.comp_apply, adjoin_gen_comp_eq_aeval] at this
    exact this
  have hq : r.map (toGeneralPosition_1 k t) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hy : aeval y (r.map (toGeneralPosition_1 k t)) = 0 := by
    rw [aeval_def, eval₂_map, adjoin_gen_comp_eq_aeval]
    exact h
  have := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hq hy)
  rw [minimal_polynomial_degree_over_adjoin hM, natDegree_map_eq_of_injective hinj] at this
  omega

theorem exists_bivariate_fraction (hM : IntegralProjectiveFamily G t y) (g : K) : ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
    aeval t Q * g = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y := by
  have := finite_dimensional_of_algebraic_subextension hM
  let S : Subalgebra k⟮t⟯ K :=
    { carrier := {g | ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
        aeval t Q * g = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y}
      mul_mem' := by
        rintro a b ⟨Q₁, hQ₁, P₁, h₁⟩ ⟨Q₂, hQ₂, P₂, h₂⟩
        refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, P₁ * P₂, ?_⟩
        rw [eval₂_mul, ← h₁, ← h₂, map_mul]
        ring
      one_mem' := ⟨1, one_ne_zero, 1, by simp⟩
      add_mem' := by
        rintro a b ⟨Q₁, hQ₁, P₁, h₁⟩ ⟨Q₂, hQ₂, P₂, h₂⟩
        refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, C Q₂ * P₁ + C Q₁ * P₂, ?_⟩
        rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, ← h₁, ← h₂, map_mul]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        ring
      zero_mem' := ⟨1, one_ne_zero, 0, by simp⟩
      algebraMap_mem' := by
        intro c
        obtain ⟨r, s, hc⟩ := (mem_adjoin_simple_iff k (c : K)).mp c.2
        show ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
          aeval t Q * (c : K) = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y
        by_cases hs : aeval t s = 0
        · exact ⟨1, one_ne_zero, 0, by simp [hc, hs]⟩
        · refine ⟨s, fun h => hs (by simp [h]), C r, ?_⟩
          rw [hc, eval₂_C]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          field_simp }
  have hy : y ∈ S := ⟨1, one_ne_zero, X, by simp⟩
  have htop : Algebra.adjoin k⟮t⟯ {y} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite _ y).isAlgebraic,
      adjoin_eq_top_of_integral_projective hM, top_toSubalgebra]
  have hg : g ∈ Algebra.adjoin k⟮t⟯ {y} := htop ▸ Algebra.mem_top
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hy) hg

end Field

section Pseudo
variable {R : Type} [CommRing R]

theorem exists_pseudo_remainder (G : R[X]) (hG : 0 < G.natDegree) (n : ℕ) : ∀ p : R[X], p.natDegree ≤ n →
    ∃ (e : ℕ) (q : R[X]), (C G.leadingCoeff ^ e * p - q * G).natDegree < G.natDegree := by
  induction n with
  | zero => exact fun p hp => ⟨0, 0, by simpa using hp.trans_lt hG⟩
  | succ n ih =>
    intro p hp
    by_cases hlt : p.natDegree < G.natDegree
    · exact ⟨0, 0, by simpa using hlt⟩
    rw [not_lt] at hlt
    set d := p.natDegree with hd
    set p' := C G.leadingCoeff * p - C p.leadingCoeff * (G * X ^ (d - G.natDegree)) with hp'
    have hle : p'.natDegree ≤ d := by
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
      refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
      have := natDegree_X_pow_le (R := R) (d - G.natDegree)
      omega
    have hcoeff : p'.coeff d = 0 := by
      rw [hp', coeff_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow']
      split_ifs with h
      · rw [show d - (d - G.natDegree) = G.natDegree by omega, coeff_natDegree]
        exact sub_eq_zero.mpr (mul_comm _ _)
      · omega
    obtain ⟨e, q, h⟩ := ih p' ((natDegree_le_pred hle hcoeff).trans (by omega))
    refine ⟨e + 1, q + C G.leadingCoeff ^ e * C p.leadingCoeff * X ^ (d - G.natDegree), ?_⟩
    convert h using 2
    rw [hp']
    ring

end Pseudo

section Coeffs
variable {k F : Type} [Field k] [Field F]

def binary_coeff_set [DecidableEq k] (p : k[X][X]) : Finset k := p.support.biUnion fun i => (p.coeff i).coeffs

theorem etale_eval_mem_minimal_prime {A : Subring k} {p : k[X]} (h : ∀ c ∈ p.coeffs, c ∈ A) (j : ℕ) : p.coeff j ∈ A := by
  by_cases hj : p.coeff j = 0
  · rw [hj]
    exact A.zero_mem
  · exact h _ (coeff_mem_coeffs hj)

theorem coeff_coeff_mem [DecidableEq k] {A : Subring k} {p : k[X][X]} (h : ∀ c ∈ binary_coeff_set p, c ∈ A) (i j : ℕ) :
    (p.coeff i).coeff j ∈ A := by
  by_cases hi : p.coeff i = 0
  · rw [hi, coeff_zero]
    exact A.zero_mem
  · exact etale_eval_mem_minimal_prime (fun c hc => h c (Finset.mem_biUnion.mpr ⟨i, mem_support_iff.mpr hi, hc⟩)) j

theorem frobenius_substitution_bound (A : Subring k) (p : k[X]) (h : ∀ j, p.coeff j ∈ A) : ∃ q : A[X], q.map A.subtype = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr fun n => ⟨⟨_, h n⟩, rfl⟩)

theorem exists_bivariate_polynomial_lift (A : Subring k) (p : k[X][X]) (h : ∀ i j, (p.coeff i).coeff j ∈ A) :
    ∃ q : A[X][X], q.map (mapRingHom A.subtype) = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr fun n => frobenius_substitution_bound A _ (h n))

theorem sum_monomials_eq_of_coeff {R : Type} [Semiring R] (s : Finset ℕ) (f : ℕ → R) (q : R[X]) (hs : ∀ i ∉ s, f i = 0)
    (hq : ∀ i, q.coeff i = f i) : ∑ i ∈ s, monomial i (f i) = q := by
  ext n
  rw [finsetSum_coeff, hq]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hs n h).symm

theorem val_eq_hom (z : FieldValuedPoint k F) (a : z.A) : z.val (a : k) = z.φ a := by
  simp [FieldValuedPoint.val]

theorem map_polynomial_at_point_subtype (z : FieldValuedPoint k F) (p : z.A[X]) : map_polynomial_at_point z (p.map z.A.subtype) = p.map z.φ := by
  unfold map_polynomial_at_point
  simp only [coeff_map, Subring.coe_subtype, val_eq_hom]
  apply sum_monomials_eq_of_coeff
  · intro i hi
    rw [mem_support_iff, not_not, coeff_map, Subring.coe_subtype, ZeroMemClass.coe_eq_zero] at hi
    rw [hi, map_zero]
  · intro i
    rw [coeff_map]

theorem annihilator_le_of_evaluation (z : FieldValuedPoint k F) (p : z.A[X][X]) :
    spec z (p.map (mapRingHom z.A.subtype)) = p.map (mapRingHom z.φ) := by
  unfold spec
  simp only [coeff_map, coe_mapRingHom, map_polynomial_at_point_subtype]
  apply sum_monomials_eq_of_coeff
  · intro i hi
    rw [mem_support_iff, not_not, coeff_map, coe_mapRingHom,
      Polynomial.map_eq_zero_iff (Subring.subtype_injective _)] at hi
    rw [hi, Polynomial.map_zero]
  · intro i
    rw [coeff_map, coe_mapRingHom]

theorem eval_map_eq_eval_ring_hom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x y : S) (p : R[X][X]) :
    (p.map (mapRingHom f)).evalEval x y = p.eval₂ (eval₂RingHom f x) y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, evalEval_add]
  | monomial n a => simp [evalEval, eval_map]

end Coeffs

section Kernel
variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F] {G : k[X][X]} {t y : K}

theorem hom_103 (hM : IntegralProjectiveFamily G t y) {A : Type} [CommRing A] {ι : A →+* k} (hι : Function.Injective ι)
    (φ : A →+* F) {G₁ : A[X][X]} (hG₁ : G₁.map (mapRingHom ι) = G) {t' y' : F}
    (h_loc_2815 : G₁.eval₂ (eval₂RingHom φ t') y' = 0) (hℓ : G₁.leadingCoeff.eval₂ φ t' ≠ 0) (p : A[X][X])
    (hp : p.eval₂ ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom ι)) y = 0) :
    p.eval₂ (eval₂RingHom φ t') y' = 0 := by
  have hinj : Function.Injective (mapRingHom ι) := map_injective ι hι
  have exists_weighted_homogeneous_monic_relation : G₁.natDegree = G.natDegree := by rw [← hG₁, natDegree_map_eq_of_injective hinj]
  have hne_106 : G₁.eval₂ ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom ι)) y = 0 := by
    rw [← eval₂_map, hG₁]
    exact hM.root
  obtain ⟨e, q, hr⟩ := exists_pseudo_remainder G₁ (exists_weighted_homogeneous_monic_relation ▸ hM.natDegree_pos) p.natDegree p le_rfl
  set r := C G₁.leadingCoeff ^ e * p - q * G₁ with h_arg_5195
  have hr0 : r.map (mapRingHom ι) = 0 := by
    apply eq_zero_of_small_degree_eval hM
    · rw [natDegree_map_eq_of_injective hinj, ← exists_weighted_homogeneous_monic_relation]
      exact hr
    · rw [eval₂_map, h_arg_5195, eval₂_sub, eval₂_mul, eval₂_mul, hp, hne_106, mul_zero, mul_zero, sub_zero]
  rw [Polynomial.map_eq_zero_iff hinj, h_arg_5195, sub_eq_zero] at hr0
  have h := congrArg (eval₂ (eval₂RingHom φ t') y') hr0
  rw [eval₂_mul, eval₂_mul, h_loc_2815, mul_zero, eval₂_pow, eval₂_C, coe_eval₂RingHom] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hℓ)

end Kernel

section Loc
variable {D K F : Type} [CommRing D] [Field K] [Field F] (eval_polynomial_tower_2 : D →+* K) (eval_bind_1 : D →+* F) (b : D)

def localization_away_evaluation (hb : eval_polynomial_tower_2 b ≠ 0) : Localization.Away b →+* K :=
  IsLocalization.lift (M := Submonoid.powers b) (g := eval_polynomial_tower_2) fun s => by
    obtain ⟨n, hn⟩ := s.2
    rw [← hn, map_pow]
    exact (pow_ne_zero n hb).isUnit

variable {eval_polynomial_tower_2 eval_bind_1 b}

theorem eval_adjoin_algebra_map (hb : eval_polynomial_tower_2 b ≠ 0) (p : D) : localization_away_evaluation eval_polynomial_tower_2 b hb (algebraMap D _ p) = eval_polynomial_tower_2 p :=
  IsLocalization.lift_eq _ _

theorem tower_evaluation_zero_of_zero (hK : eval_polynomial_tower_2 b ≠ 0) (hF : eval_bind_1 b ≠ 0) (exists_det_difference_representation : ∀ p, eval_polynomial_tower_2 p = 0 → eval_bind_1 p = 0)
    (x : Localization.Away b) (hx : localization_away_evaluation eval_polynomial_tower_2 b hK x = 0) : localization_away_evaluation eval_bind_1 b hF x = 0 := by
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers b) x
  have h1 := congrArg (localization_away_evaluation eval_polynomial_tower_2 b hK) hs
  have h2 := congrArg (localization_away_evaluation eval_bind_1 b hF) hs
  rw [map_mul, eval_adjoin_algebra_map, eval_adjoin_algebra_map] at h1 h2
  rw [hx, zero_mul] at h1
  rw [exists_det_difference_representation p h1.symm] at h2
  obtain ⟨n, hn⟩ := s.2
  rw [← hn, map_pow] at h2
  exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hF)

def field_point_of_evaluation (hK : eval_polynomial_tower_2 b ≠ 0) (hF : eval_bind_1 b ≠ 0) (exists_det_difference_representation : ∀ p, eval_polynomial_tower_2 p = 0 → eval_bind_1 p = 0) : FieldValuedPoint K F where
  A := (localization_away_evaluation eval_polynomial_tower_2 b hK).range
  φ := (Ideal.Quotient.lift _ (localization_away_evaluation eval_bind_1 b hF) fun x hx => tower_evaluation_zero_of_zero hK hF exists_det_difference_representation x hx).comp
    (RingHom.quotientKerEquivRange (localization_away_evaluation eval_polynomial_tower_2 b hK)).symm.toRingHom

variable (hK : eval_polynomial_tower_2 b ≠ 0) (hF : eval_bind_1 b ≠ 0) (exists_det_difference_representation : ∀ p, eval_polynomial_tower_2 p = 0 → eval_bind_1 p = 0)

theorem value_eval_tower (p : D) : (field_point_of_evaluation hK hF exists_det_difference_representation).val (eval_polynomial_tower_2 p) = eval_bind_1 p := by
  have hx := eval_adjoin_algebra_map hK p
  have hmem : eval_polynomial_tower_2 p ∈ (field_point_of_evaluation hK hF exists_det_difference_representation).A := ⟨_, hx⟩
  have hsymm : (RingHom.quotientKerEquivRange (localization_away_evaluation eval_polynomial_tower_2 b hK)).symm ⟨eval_polynomial_tower_2 p, hmem⟩ =
      Ideal.Quotient.mk _ (algebraMap D _ p) := by
    rw [RingEquiv.symm_apply_eq]
    exact Subtype.ext hx.symm
  rw [FieldValuedPoint.val]
  split_ifs
  change Ideal.Quotient.lift _ (localization_away_evaluation eval_bind_1 b hF) (fun x hx => tower_evaluation_zero_of_zero hK hF exists_det_difference_representation x hx)
    ((RingHom.quotientKerEquivRange (localization_away_evaluation eval_polynomial_tower_2 b hK)).symm ⟨eval_polynomial_tower_2 p, hmem⟩) = eval_bind_1 p
  rw [hsymm, Ideal.Quotient.lift_mk]
  exact eval_adjoin_algebra_map hF p

theorem tower_polynomial_mem (p : D) : eval_polynomial_tower_2 p ∈ (field_point_of_evaluation hK hF exists_det_difference_representation).A :=
  ⟨algebraMap D _ p, IsLocalization.lift_eq _ _⟩

theorem mem_of_tower_mul {g : K} {p : D} (h : eval_polynomial_tower_2 p = eval_polynomial_tower_2 b * g) : g ∈ (field_point_of_evaluation hK hF exists_det_difference_representation).A :=
  ⟨IsLocalization.mk' _ p (⟨b, Submonoid.mem_powers b⟩ : Submonoid.powers b),
    (IsLocalization.lift_mk'_spec _ _ _ _).mpr h⟩

end Loc

end exists_place_over_specialization

open exists_place_over_specialization in
theorem place_over_specialization_exists : exists_place_over_specialization := by
  intro k K _ _ _ _ G t y hM Γ h_loc_18173
  classical
  choose Q hQ P hP using exists_bivariate_fraction hM
  have hne_106 : G ≠ 0 := by
    rintro rfl
    exact absurd hM.natDegree_pos (by simp)
  set ℓ := G.leadingCoeff with h_arg_12439
  have hℓ : ℓ ≠ 0 := leadingCoeff_ne_zero.mpr hne_106
  set H := ℓ * ∏ g ∈ Γ, Q g with h_arg_11003
  have hH : H ≠ 0 := mul_ne_zero hℓ (Finset.prod_ne_zero_iff.mpr fun g _ => hQ g)
  set W := (∏ g ∈ Γ, Q g) * C H.leadingCoeff⁻¹ with h_loc_14994
  set B := ℓ * W with h_arg_4920
  have weight_le : B.Monic := by
    have : B = H * C H.leadingCoeff⁻¹ := by rw [h_arg_4920, h_loc_14994, h_arg_11003]; ring
    rw [this]
    exact monic_mul_leadingCoeff_inv hH
  set N : K → k[X][X] := fun g => C (ℓ * (∏ h ∈ Γ.erase g, Q h) * C H.leadingCoeff⁻¹) * P g with h_loc_22791
  have hN : ∀ g ∈ Γ, (N g).eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = aeval t B * g := by
    intro g hg
    have hB' : B = Q g * (ℓ * (∏ h ∈ Γ.erase g, Q h) * C H.leadingCoeff⁻¹) := by
      rw [h_arg_4920, h_loc_14994, ← Finset.mul_prod_erase Γ Q hg]
      ring
    rw [h_loc_22791, eval₂_mul, eval₂_C, ← hP g, hB']
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    ring
  set Γ₀ : Finset k := insert 0 (h_loc_18173 ∪ binary_coeff_set G ∪ B.coeffs ∪ W.coeffs ∪ Γ.biUnion fun g => binary_coeff_set (N g)) with h_arg_8977
  refine ⟨Γ₀, B, fun c hc => by simp [h_arg_8977, hc], weight_le, fun i => ?_, ?_⟩
  · by_cases hi : B.coeff i = 0
    · simp [h_arg_8977, hi]
    · simp [h_arg_8977, coeff_mem_coeffs hi]
  intro F _ z₀ hz₀ t' y' h_loc_2815 hBt
  have hmem : ∀ c ∈ Γ₀, c ∈ z₀.A := hz₀.1
  obtain ⟨G₁, hG₁⟩ := exists_bivariate_polynomial_lift z₀.A G (coeff_coeff_mem fun c hc => hmem c (by simp [h_arg_8977, hc]))
  obtain ⟨W₁, hW₁⟩ := frobenius_substitution_bound z₀.A W (etale_eval_mem_minimal_prime fun c hc => hmem c (by simp [h_arg_8977, hc]))
  have hN₁ : ∀ g ∈ Γ, ∃ N₁ : z₀.A[X][X], N₁.map (mapRingHom z₀.A.subtype) = N g := fun g hg =>
    exists_bivariate_polynomial_lift z₀.A _ (coeff_coeff_mem fun c hc => hmem c (by
      simp only [h_arg_8977, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr (Or.inr ⟨g, hg, hc⟩)))
  set eval_polynomial_tower_2 : z₀.A[X][X] →+* K :=
    eval₂RingHom ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom z₀.A.subtype)) y with h_loc_9898
  set eval_bind_1 : z₀.A[X][X] →+* F := eval₂RingHom (eval₂RingHom z₀.φ t') y' with h_loc_19682
  have h_loc_14032 : ∀ p : z₀.A[X][X], eval_polynomial_tower_2 p = (p.map (mapRingHom z₀.A.subtype)).eval₂ (aeval t).toRingHom y :=
    fun p => (eval₂_map _ _ _).symm
  set b₁ := G₁.leadingCoeff * W₁ with hb₁
  have h_loc_14199 : b₁.map z₀.A.subtype = B := by
    rw [hb₁, Polynomial.map_mul, hW₁, h_arg_4920, h_arg_12439, ← hG₁, leadingCoeff_map_of_injective
      (map_injective _ (Subring.subtype_injective _)), coe_mapRingHom]
  have hK : eval_polynomial_tower_2 (C b₁) ≠ 0 := by
    rw [h_loc_9898, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_mapRingHom, h_loc_14199]
    intro h
    exact weight_le.ne_zero ((transcendental_iff.mp hM.transcendental) B h)
  have hF : eval_bind_1 (C b₁) ≠ 0 := by
    rw [h_loc_19682, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, ← eval_map, ← map_polynomial_at_point_subtype, h_loc_14199]
    exact hBt
  have exists_det_difference_representation : ∀ p, eval_polynomial_tower_2 p = 0 → eval_bind_1 p = 0 := fun p hp =>
    hom_103 hM (Subring.subtype_injective _) z₀.φ hG₁
      (by rw [← eval_map_eq_eval_ring_hom, ← annihilator_le_of_evaluation, hG₁]; exact h_loc_2815)
      (fun h => hF (by rw [h_loc_19682, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, hb₁, eval₂_mul, h, zero_mul]))
      p hp
  have hconst : ∀ c (hc : c ∈ z₀.A), eval_polynomial_tower_2 (C (C ⟨c, hc⟩)) = algebraMap k K c ∧ eval_bind_1 (C (C ⟨c, hc⟩)) = z₀.val c := by
    intro c hc
    refine ⟨by simp [h_loc_9898], ?_⟩
    rw [h_loc_19682, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, eval₂_C, ← val_eq_hom]
  have over_object : Over (field_point_of_evaluation hK hF exists_det_difference_representation) z₀ := fun c hc => by
    rw [← (hconst c hc).1, ← (hconst c hc).2]
    exact ⟨tower_polynomial_mem hK hF exists_det_difference_representation _, value_eval_tower hK hF exists_det_difference_representation _⟩
  refine ⟨field_point_of_evaluation hK hF exists_det_difference_representation, ⟨fun g hg => ?_, fun q => ?_⟩, over_object, ?_, ?_⟩
  · obtain ⟨N₁, h_arg_4710⟩ := hN₁ g hg
    apply mem_of_tower_mul hK hF exists_det_difference_representation (p := N₁)
    rw [h_loc_14032, h_arg_4710, hN g hg, h_loc_9898, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_mapRingHom, h_loc_14199]
    rfl
  · rw [← map_ratCast (algebraMap k K)]
    exact (over_object _ (hz₀.2 q)).1
  · have h := value_eval_tower hK hF exists_det_difference_representation (C X)
    rwa [show eval_polynomial_tower_2 (C X) = t by simp [h_loc_9898], show eval_bind_1 (C X) = t' by simp [h_loc_19682]] at h
  · have h := value_eval_tower hK hF exists_det_difference_representation X
    rwa [show eval_polynomial_tower_2 X = y by simp [h_loc_9898], show eval_bind_1 X = y' by simp [h_loc_19682]] at h

end w_arith.tower_pairing_criterion
