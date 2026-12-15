import Mathlib
import P.AffineRelationSystem_M94191

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring
open Matrix MvPolynomial
open integral_matrix_polynomial_bound (ValuativeRankOneBounds)

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : ValuativeRankOneBounds} {n N : ℕ}

theorem map_ad_eq_ad_comp (P : BoundedMatrixComparison A s.N n) (φ : A →+* B) (ψ : B →+* B') (x : complex_coordinate_condition s.N B) :
    (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := by
  ext i j; simp [BoundedMatrixComparison.ad, matrix_relation_combine, Matrix.sum_apply, map_sum]

theorem map_ad_coordinates (L : IntegralLieBracket N) (ψ : B →+* B') (x : complex_coordinate_condition N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem map_parabolic_matrix (ψ : B →+* B') : (parabolic_conjugation_integrality s B).map ψ = parabolic_conjugation_integrality s B' := by
  ext i j; by_cases h : i = j <;> simp [parabolic_conjugation_integrality, diagonal_apply, h]

theorem map_mul_vec_4 (g : transform_compatible N B) (x : complex_coordinate_condition N B) (ψ : B →+* B') : ψ ∘ (g *ᵥ x) = g.map ψ *ᵥ (ψ ∘ x) := by
  funext i; simp [mulVec, dotProduct, map_sum]

theorem ad_mul_vec_eq_sum_columns_1 (L : IntegralLieBracket N) (g : transform_compatible N B) (x : complex_coordinate_condition N B) :
    ad L B (g *ᵥ x) = ∑ i, x i • ad L B (fun a => g a i) := by
  simp only [ad, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem integral_extension_condition_map_1 {P : BoundedMatrixComparison A s.N n} {φ : A →+* B} {g : transform_compatible s.N B} (h : rational_matrix_algebra_extension_condition P φ g) (ψ : B →+* B') :
    rational_matrix_algebra_extension_condition P (ψ.comp φ) (g.map ψ) := by
  obtain ⟨hu, hl, hd⟩ := h
  refine ⟨hu.map (RingHom.mapMatrix ψ), ?_, ?_⟩
  · have key : ∀ i, g.map ψ * (P.c i).map (ψ.comp φ) = ad s.L B' (fun a => g.map ψ a i) * g.map ψ := by
      intro i
      have e := congrArg (fun M => M.map ψ) (hl (Pi.single i 1))
      simp only [Matrix.map_mul, map_ad_coordinates] at e
      have h1 : P.ad φ (Pi.single i 1) = (P.c i).map φ := by
        simp [BoundedMatrixComparison.ad, matrix_relation_combine, Pi.single_apply]
      have h2 : (ψ ∘ (g *ᵥ Pi.single i 1)) = fun a => g.map ψ a i := by
        funext a; simp [mulVec_single]
      rw [h1, h2, Matrix.map_map] at e
      exact e
    intro x
    calc g.map ψ * P.ad (ψ.comp φ) x = ∑ i, x i • (g.map ψ * (P.c i).map (ψ.comp φ)) := by
          simp [BoundedMatrixComparison.ad, matrix_relation_combine, Matrix.mul_sum, Matrix.mul_smul]
      _ = ∑ i, x i • (ad s.L B' (fun a => g.map ψ a i) * g.map ψ) := by simp only [key]
      _ = ad s.L B' (g.map ψ *ᵥ x) * g.map ψ := by
          rw [ad_mul_vec_eq_sum_columns_1, Finset.sum_mul]; simp [Matrix.smul_mul]
  · have e := congrArg (fun M => M.map ψ) hd
    simp only [Matrix.map_mul, map_ad_eq_ad_comp, map_parabolic_matrix] at e
    simpa [Function.comp_def] using e

theorem map_linear_substitution (g : transform_compatible N B) (Q : MvPolynomial (Fin N) ℤ) (ψ : B →+* B') :
    MvPolynomial.map ψ (exists_subst_hom_preserving_constant (Int.castRingHom B) g Q) = exists_subst_hom_preserving_constant (Int.castRingHom B') (g.map ψ) Q := by
  unfold exists_subst_hom_preserving_constant
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp [mulVec, dotProduct, map_sum]

theorem ordered_family_iso_map_1 {P : BoundedMatrixComparison A s.N n} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {φ : A →+* B} {g : transform_compatible s.N B}
    (h : OrderedFamilyIso P 𝒬 φ g) (ψ : B →+* B') : OrderedFamilyIso P 𝒬 (ψ.comp φ) (g.map ψ) := by
  refine ⟨integral_extension_condition_map_1 h.1 ψ, fun Q hQ => ?_⟩
  rw [← map_linear_substitution, h.2 Q hQ, MvPolynomial.map_map]

theorem eval_substitution_linear_change (a b : transform_compatible N B) (Q : MvPolynomial (Fin N) ℤ) :
    exists_subst_hom_preserving_constant (Int.castRingHom B) (a * b) Q = eval₂Hom C (b.map C *ᵥ X) (exists_subst_hom_preserving_constant (Int.castRingHom B) a Q) := by
  unfold exists_subst_hom_preserving_constant
  rw [MvPolynomial.eval₂_comp_left (eval₂Hom C (b.map C *ᵥ X))]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply, Function.comp_apply, map_sum, map_mul,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, mulVec,
      dotProduct, Matrix.map_apply, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

theorem linear_substitution_one (Q : MvPolynomial (Fin N) ℤ) :
    exists_subst_hom_preserving_constant (Int.castRingHom B) (1 : transform_compatible N B) Q = MvPolynomial.map (Int.castRingHom B) Q := by
  unfold exists_subst_hom_preserving_constant
  rw [Matrix.map_one _ (map_zero C) (map_one C), one_mulVec]
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval₂_C, MvPolynomial.map_C, RingHom.coe_comp, Function.comp_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem linear_substitution_eq_eval (g : transform_compatible N B) (Q : MvPolynomial (Fin N) ℤ) :
    exists_subst_hom_preserving_constant (Int.castRingHom B) g Q = eval₂Hom C (g.map C *ᵥ X) (MvPolynomial.map (Int.castRingHom B) Q) := by
  unfold exists_subst_hom_preserving_constant
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]

theorem quotient_preserves_ad_and_parabolic {P : BoundedMatrixComparison A s.N n} {φ : A →+* B} {g g' : transform_compatible s.N B} (hg : rational_matrix_algebra_extension_condition P φ g) (hg' : rational_matrix_algebra_extension_condition P φ g') :
    IsUnit (g * g'⁻¹) ∧ (∀ y, g * g'⁻¹ * ad s.L B y = ad s.L B ((g * g'⁻¹) *ᵥ y) * (g * g'⁻¹)) ∧
      g * g'⁻¹ * parabolic_conjugation_integrality s B = parabolic_conjugation_integrality s B * (g * g'⁻¹) := by
  have hd' : IsUnit g'.det := (isUnit_iff_isUnit_det _).mp hg'.1
  have e1 : g'⁻¹ * g' = 1 := nonsing_inv_mul _ hd'
  have e2 : g' * g'⁻¹ = 1 := mul_nonsing_inv _ hd'
  refine ⟨hg.1.mul (isUnit_nonsing_inv_iff.2 hg'.1), fun y => ?_, ?_⟩
  · set v := g'⁻¹ *ᵥ y with wed_100
    have hy : y = g' *ᵥ v := by rw [wed_100, mulVec_mulVec, e2, one_mulVec]
    have k' : ad s.L B y = g' * P.ad φ v * g'⁻¹ := by
      rw [hg'.2.1 v, ← hy, Matrix.mul_assoc, e2, Matrix.mul_one]
    rw [k', ← mulVec_mulVec, ← wed_100]
    calc g * g'⁻¹ * (g' * P.ad φ v * g'⁻¹) = (g * P.ad φ v) * g'⁻¹ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
      _ = ad s.L B (g *ᵥ v) * (g * g'⁻¹) := by rw [hg.2.1 v, Matrix.mul_assoc]
  · have k' : parabolic_conjugation_integrality s B = g' * P.ad φ (φ ∘ P.h) * g'⁻¹ := by
      rw [hg'.2.2, Matrix.mul_assoc, e2, Matrix.mul_one]
    calc g * g'⁻¹ * parabolic_conjugation_integrality s B = g * g'⁻¹ * (g' * P.ad φ (φ ∘ P.h) * g'⁻¹) := by rw [← k']
      _ = (g * P.ad φ (φ ∘ P.h)) * g'⁻¹ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
      _ = parabolic_conjugation_integrality s B * (g * g'⁻¹) := by rw [hg.2.2, Matrix.mul_assoc]

theorem integral_extension_mul {P : BoundedMatrixComparison A s.N n} {φ : A →+* B} {g h : transform_compatible s.N B} (hg : rational_matrix_algebra_extension_condition P φ g)
    (hh : IsUnit h ∧ (∀ y, h * ad s.L B y = ad s.L B (h *ᵥ y) * h) ∧ h * parabolic_conjugation_integrality s B = parabolic_conjugation_integrality s B * h) :
    rational_matrix_algebra_extension_condition P φ (h * g) := by
  refine ⟨hh.1.mul hg.1, fun x => ?_, ?_⟩
  · rw [Matrix.mul_assoc, hg.2.1 x, ← Matrix.mul_assoc, hh.2.1, mulVec_mulVec, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hg.2.2, ← Matrix.mul_assoc, hh.2.2, Matrix.mul_assoc]

theorem fin_three_cast_injective {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (a b : Fin 3) (h : ((a : ℕ) : k) = ((b : ℕ) : k)) :
    (a : ℕ) = b := by
  have h1 : (1 : k) ≠ 0 := one_ne_zero
  have h12 : (1 : k) ≠ 2 := fun e => h1 (by linear_combination -e)
  fin_cases a <;> fin_cases b <;> simp at h ⊢
  all_goals first
    | exact h1 h.symm
    | exact h1 h
    | exact h2 h.symm
    | exact h2 h
    | exact h12 h
    | exact h12 h.symm

theorem commute_iff_equal_weights_of_ne_zero {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (u : transform_compatible s.N k) :
    u * parabolic_conjugation_integrality s k = parabolic_conjugation_integrality s k * u ↔ ∀ i j, u i j ≠ 0 → (s.w i : ℕ) = (s.w j : ℕ) := by
  constructor
  · intro hc i j hij
    have e := congrFun (congrFun hc i) j
    simp only [parabolic_conjugation_integrality, mul_diagonal, diagonal_mul] at e
    have : ((s.w i : ℕ) : k) = ((s.w j : ℕ) : k) := by
      have e' : u i j * (((s.w j : ℕ) : k) - ((s.w i : ℕ) : k)) = 0 := by linear_combination e
      rcases mul_eq_zero.mp e' with h | h
      · exact absurd h hij
      · linear_combination -h
    exact fin_three_cast_injective h2 _ _ this
  · intro hc
    ext i j
    simp only [parabolic_conjugation_integrality, mul_diagonal, diagonal_mul]
    by_cases hij : u i j = 0
    · simp [hij]
    · rw [hc i j hij]; ring

end

theorem finite_matrix_bound_of_analytic_differential_data : analytic_differential_condition_31 := by
  intro h_arg_6702 h_arg_11563 h_arg_4789 s l H μ 𝒬 A _ _ _ _ P sh ok hC
  obtain ⟨N₁, R, _, ι, g₀, hN₁, eval2_smul_of_is_homogeneous, h_arg_6193, hk⟩ := h_arg_11563 s l H μ 𝒬 A P sh ok hC
  obtain ⟨hL, h_loc_15005, hw⟩ := sh.exists_uniformization_lattice
  obtain ⟨⟨pre_100, hI⟩, -, -⟩ := sh.inv
  obtain ⟨extension_set_of_finset, -, h_loc_21703⟩ := h_arg_6702 s.N l H h_loc_15005
  refine ⟨N₁ * 2 * pre_100.factorial * extension_set_of_finset.factorial, by positivity, ?_⟩
  intro p e hp h_loc_6042 he k _ _ _ x hx
  have eva_108 : ∀ m : ℕ, m ∣ N₁ * 2 * pre_100.factorial * extension_set_of_finset.factorial → (m : k) ≠ 0 := by
    intro m hm h0
    rw [CharP.cast_eq_zero_iff k p] at h0
    exact h_loc_6042 (h0.trans hm)
  have h_loc_4893 : (N₁ : k) ≠ 0 := eva_108 _ ⟨2 * pre_100.factorial * extension_set_of_finset.factorial, by ring⟩
  have h2 : (2 : k) ≠ 0 := by exact_mod_cast eva_108 2 ⟨N₁ * pre_100.factorial * extension_set_of_finset.factorial, by ring⟩
  have h_mem_2316 : (pre_100.factorial : k) ≠ 0 := eva_108 _ ⟨N₁ * 2 * extension_set_of_finset.factorial, by ring⟩
  have extension_size_le : (extension_set_of_finset.factorial : k) ≠ 0 := eva_108 _ ⟨N₁ * 2 * pre_100.factorial, by ring⟩
  have h_loc_21467 : growth_subalgebra.AffineRelationSystem pre_100 (⊤ : Subring k) := ⟨(pre_100.factorial : k)⁻¹, trivial, inv_mul_cancel₀ h_mem_2316⟩
  have h_loc_7934 : growth_subalgebra.AffineRelationSystem extension_set_of_finset (⊤ : Subring k) := ⟨(extension_set_of_finset.factorial : k)⁻¹, trivial, inv_mul_cancel₀ extension_size_le⟩
  obtain ⟨hex, huniq⟩ := hk k x h_loc_4893
  obtain ⟨g, hg⟩ := hex inferInstance
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : ExpChar k p := ExpChar.prime hp
  set DifferentialGeneratingSystem : k →+* k := iterateFrobenius k p e with h_arg_6796
  have h_le_5518 : ∀ a, DifferentialGeneratingSystem a = a ^ p ^ e := fun a => by simp [DifferentialGeneratingSystem, iterateFrobenius_def]
  have h_ne_zero_818 : DifferentialGeneratingSystem.comp x = x := RingHom.ext fun a => by rw [RingHom.comp_apply, h_le_5518, hx]
  have constantH_1 : OrderedFamilyIso P 𝒬 x (g.map DifferentialGeneratingSystem) := by
    have := ordered_family_iso_map_1 hg DifferentialGeneratingSystem
    rwa [h_ne_zero_818] at this
  obtain ⟨h_loc_11646, h_le_5357, huG⟩ := quotient_preserves_ad_and_parabolic hg.1 constantH_1.1
  have h_loc_10630 : IsUnit (g.map DifferentialGeneratingSystem).det := (isUnit_iff_isUnit_det _).mp constantH_1.1.1
  have h_loc_14360 : ∀ Q ∈ 𝒬, exists_subst_hom_preserving_constant (Int.castRingHom k) (g * (g.map DifferentialGeneratingSystem)⁻¹) Q = MvPolynomial.map (Int.castRingHom k) Q := by
    intro Q hQ
    rw [eval_substitution_linear_change, hg.2 Q hQ, ← constantH_1.2 Q hQ, ← eval_substitution_linear_change, mul_nonsing_inv _ h_loc_10630, linear_substitution_one]
  have h_loc_15040 := hI k h_loc_21467 (g * (g.map DifferentialGeneratingSystem)⁻¹)
  have h_mem_1334 : g * (g.map DifferentialGeneratingSystem)⁻¹ ∈ growth_subalgebra.G H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) ⊤ := by
    rw [h_loc_15040.2 μ]
    refine ⟨h_loc_15040.1.2 ⟨⟨h_loc_11646, by rw [← hL]; exact h_le_5357⟩, h_loc_14360⟩, fun i j hij => ?_⟩
    have e1 := (commute_iff_equal_weights_of_ne_zero h2 _).1 huG i j hij
    have hi := hw i
    have hj := hw j
    rw [e1] at hi
    linarith
  have hmax : IsLocalRing.maximalIdeal k = ⊥ := IsLocalRing.maximalIdeal_eq_bot
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal k) k := by rw [hmax]; infer_instance
  haveI : IsAlgClosed (IsLocalRing.ResidueField k) := IsAlgClosed.of_ringEquiv k _
    (RingEquiv.ofBijective (IsLocalRing.residue k) ⟨(IsLocalRing.residue k).injective, Ideal.Quotient.mk_surjective⟩)
  have hq : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow he.ne' p)
  obtain ⟨t, h_loc_5312, ht⟩ := h_loc_21703 (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) k DifferentialGeneratingSystem (p ^ e) 1 hq h_loc_7934 (fun a => by simp [h_le_5518])
    ⟨isUnit_one, fun y => by simp⟩ (fun i j hij => by
      rw [Matrix.one_apply] at hij
      split_ifs at hij with hij'
      · subst hij'; exact Iff.rfl
      · exact absurd rfl hij) _ h_mem_1334
  have h_loc_24784 := hI k h_loc_21467 t
  obtain ⟨h_le_4013, hlo_166⟩ := (h_loc_24784.2 μ).1 h_loc_5312
  obtain ⟨⟨htU, htA⟩, h_loc_8926⟩ := h_loc_24784.1.1 h_le_4013
  have h_loc_17244 : t * parabolic_conjugation_integrality s k = parabolic_conjugation_integrality s k * t := (commute_iff_equal_weights_of_ne_zero h2 t).2 fun i j hij => by
    have e1 := hlo_166 i j hij
    have hi := hw i
    have hj := hw j
    have e2 : ((s.w i : ℕ) : ℤ) = ((s.w j : ℕ) : ℤ) := by rw [hi, hj, e1]
    exact_mod_cast e2
  have hg' : OrderedFamilyIso P 𝒬 x (t * g) := by
    refine ⟨integral_extension_mul hg.1 ⟨htU, by rw [hL]; exact htA, h_loc_17244⟩, fun Q hQ => ?_⟩
    rw [eval_substitution_linear_change, h_loc_8926 Q hQ, ← linear_substitution_eq_eval, hg.2 Q hQ]
  have hfix : (t * g).map DifferentialGeneratingSystem = t * g := by
    rw [Matrix.map_mul]
    have e1 : t.map DifferentialGeneratingSystem = t * (g * (g.map DifferentialGeneratingSystem)⁻¹) := by simpa using ht.symm
    rw [e1, Matrix.mul_assoc t, Matrix.mul_assoc g, nonsing_inv_mul _ h_loc_10630, Matrix.mul_one]
  obtain ⟨y, ⟨hy1, hy2⟩, h_loc_99⟩ := huniq (t * g) hg'
  have definable_irreducible_chart_criterion : DifferentialGeneratingSystem.comp y = y := h_loc_99 _ ⟨by rw [RingHom.comp_assoc, hy1, h_ne_zero_818], by
    rw [RingHom.coe_comp, ← Matrix.map_map, hy2, hfix]⟩
  have polynomial_descent_of_dehomogenization : ∀ r, y r ^ p ^ e = y r := fun r => by
    have e1 := congrArg (fun f : R →+* k => f r) definable_irreducible_chart_criterion
    simpa [h_le_5518] using e1
  obtain ⟨R', _, ψ, y', het, hy', h_arg_4333⟩ := h_arg_4789 A R k ι y p e hp he eval2_smul_of_is_homogeneous polynomial_descent_of_dehomogenization
  exact ⟨R', inferInstance, ψ.comp ι, g₀.map ψ, y', het, ordered_family_iso_map_1 h_arg_6193 ψ,
    by rw [← RingHom.comp_assoc, hy', hy1], h_arg_4333⟩

end finite_scale_index.valuation_matrix_subring
