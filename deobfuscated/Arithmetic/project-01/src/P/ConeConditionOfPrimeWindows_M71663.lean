import Mathlib
import P.ValuativeRankOneBounds_M62595
import P.ExistsExtremaOfBoundedZpow_M54936
import P.VanishingOfManyCurvePoints_M04592
import P.EllipticFunctionFieldProperty_M03001
import P.IntegralOfMemAlgebraicClosure_M90652
import P.DetDenNeZero_M11879
import P.ExistsSIntegerToValuationSubring_M56658
import P.ScaledCorrectionsMemValuationSubringHo_M58626
import P.DifferentialCoverTransform_M60410
import P.ExistsStripExpPower_M14833
import P.EvalZeroOrEventuallyNeZero_M97975
import P.DerivEqSubBaseValue_M40863
import P.IsOpenMatrixCompatibility_M54433

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.Z.AnalyticExtensions

open EllipticFunctionArithmetic (complex_polynomial_relation IsCM_1 complex_zero_locus_of_ideal Alg_100)

noncomputable section

def transform_nested_polynomial_1 {n : ℕ} (i k : Fin n) (Ψ : Polynomial (Polynomial Alg_100)) : MvPolynomial (Fin n) Alg_100 :=
  MvPolynomial.rename (Sum.elim Fin.elim0 ![i, k]) (EllipticFunctionArithmetic.C.IntegralAdjunction.lift_bivariate_polynomial_1 (r := 0) Ψ)

theorem complexified_bivariate_relation {n : ℕ} (i k : Fin n) (Ψ : Polynomial (Polynomial Alg_100)) (v : Fin n → ℂ) :
    MvPolynomial.aeval v (transform_nested_polynomial_1 i k Ψ) =
      Polynomial.evalEval (v i) (v k) (EllipticFunctionArithmetic.C.complexify_bivariate_polynomial Alg_100 Ψ) := by
  unfold transform_nested_polynomial_1
  rw [MvPolynomial.aeval_rename, EllipticFunctionArithmetic.C.IntegralAdjunction.eval_complexified_bivariate_polynomial]
  rfl

theorem polynomial_relation_in_ideal {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) (x : Fin n → ℂ)
    (hgen : ∀ F : MvPolynomial (Fin n) Alg_100, MvPolynomial.aeval x F = 0 →
      MvPolynomial.map (algebraMap Alg_100 ℂ) F ∈ q)
    (N : ℕ) (i k : Fin n) (hN : complex_polynomial_relation N (x i) (x k)) (y : Fin n → ℂ) (hy : y ∈ complex_zero_locus_of_ideal q) :
    complex_polynomial_relation N (y i) (y k) := by
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; exact absurd hN (EllipticFunctionArithmetic.not_complex_relation_zero _ _)
    · exact h
  obtain ⟨m, Ψ, hΨ⟩ := EllipticFunctionArithmetic.C.vanishing_of_many_curve_points N hN1
  rw [hΨ] at hN ⊢
  intro j
  have h1 := hgen (transform_nested_polynomial_1 i k (Ψ j)) (by rw [complexified_bivariate_relation]; exact hN j)
  have h2 := hy _ h1
  rw [MvPolynomial.aeval_map_algebraMap, complexified_bivariate_relation] at h2
  exact h2

theorem analytic_descent : AnalyticFieldExtensions_1.Z.analytic_descent_1 := by
  intro n q _ x hx hgen
  have hilbert_function_bounds : ∀ (N : ℕ) (i k : Fin n), complex_polynomial_relation N (x i) (x k) → ∀ y ∈ complex_zero_locus_of_ideal q, complex_polynomial_relation N (y i) (y k) :=
    fun N i k hN y hy => polynomial_relation_in_ideal q x hgen N i k hN y hy
  refine ⟨hilbert_function_bounds, fun r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨T, hT, hi⟩ := h
    refine ⟨T, hT, fun i => ?_⟩
    rcases hi i with ⟨c, hc, h_le_1258⟩ | ⟨a, ha, N, hN⟩
    · exact Or.inl ⟨c, hc, fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact h_le_1258 x hx⟩
    · exact Or.inr ⟨a, ha, N, fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hN x hx⟩
  · obtain ⟨T, hT, hi⟩ := h
    refine ⟨T, hT, fun i => ?_⟩
    rcases hi i with ⟨c, hc, h_le_1258⟩ | ⟨a, ha, N, hN⟩
    · left
      refine ⟨c, hc, fun y hy => ?_⟩
      have hxc : x i = c := h_le_1258 x (Set.mem_singleton x)
      obtain ⟨N, hN2, h_le_2560⟩ := (EllipticFunctionArithmetic.J.polynomial_matrix_of_modular_independence c).1 hc
      have h_loc_16318 : c ∈ algebraicClosure ℚ ℂ := EllipticFunctionArithmetic.C.elliptic_function_field_property N hN2 c h_le_2560
      have h1 := hgen (MvPolynomial.X i - MvPolynomial.C (⟨c, h_loc_16318⟩ : Alg_100)) (by
        rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hxc]
        exact sub_eq_zero.2 rfl)
      have h2 := hy _ h1
      rw [MvPolynomial.aeval_map_algebraMap, map_sub, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C] at h2
      exact sub_eq_zero.1 h2
    · right
      exact ⟨a, ha, N, fun y hy => hilbert_function_bounds N a i (hN x (Set.mem_singleton x)) y hy⟩

end

end AnalyticFieldExtensions_1.Z.AnalyticExtensions

namespace AnalyticFieldExtensions_1.Z.AnalyticExtensions

open EllipticFunctionArithmetic (complex_polynomial_relation IsCM_1 complex_zero_locus_of_ideal Alg_100)

noncomputable section

theorem aeval_map_inclusion {σ : Type} {K0 shifted_commutator_sandwich_eq_zero : IntermediateField ℚ ℂ} (h : K0 ≤ shifted_commutator_sandwich_eq_zero) (y : σ → ℂ)
    (P : MvPolynomial σ K0) :
    MvPolynomial.aeval y (MvPolynomial.map (IntermediateField.inclusion h : K0 →+* shifted_commutator_sandwich_eq_zero) P) =
      MvPolynomial.aeval y P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  rfl

theorem map_inclusion_eq_map {σ : Type} {K0 shifted_commutator_sandwich_eq_zero : IntermediateField ℚ ℂ} (h : K0 ≤ shifted_commutator_sandwich_eq_zero)
    (P : MvPolynomial σ K0) :
    MvPolynomial.map (algebraMap shifted_commutator_sandwich_eq_zero ℂ)
        (MvPolynomial.map (IntermediateField.inclusion h : K0 →+* shifted_commutator_sandwich_eq_zero) P) =
      MvPolynomial.map (algebraMap K0 ℂ) P := by
  rw [MvPolynomial.map_map]
  rfl

theorem algebraic_independent_restrict_scalars {ι : Type} {K0 shifted_commutator_sandwich_eq_zero : IntermediateField ℚ ℂ} (h : K0 ≤ shifted_commutator_sandwich_eq_zero) {y : ι → ℂ}
    (hy : AlgebraicIndependent shifted_commutator_sandwich_eq_zero y) : AlgebraicIndependent K0 y := by
  rw [algebraicIndependent_iff] at hy ⊢
  intro P hP
  have h1 := hy _ (by rw [aeval_map_inclusion h]; exact hP)
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [h1, map_zero])

theorem aeval_quotient_variables {R : Type} [CommRing R] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) R))
    (F : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) F =
      Ideal.Quotient.mk p F := by
  have h : (MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) :
      MvPolynomial (Fin n) R →ₐ[R] _) = Ideal.Quotient.mkₐ R p := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
  rw [h, Ideal.Quotient.mkₐ_eq_mk]

theorem exists_independent_quotient_coordinates {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) [q.IsPrime] :
    ∃ (scalar_extension_condition_1 : Type) (_ : Finite scalar_extension_condition_1) (g : scalar_extension_condition_1 → Fin n), Nat.card scalar_extension_condition_1 = AnalyticFieldExtensions_1.polynomial_ideal_complexity q ∧
      AlgebraicIndependent ℂ (fun s => Ideal.Quotient.mk q (MvPolynomial.X (g s))) := by
  classical
  let xC : Fin n → MvPolynomial (Fin n) ℂ ⧸ q := fun i => Ideal.Quotient.mk q (MvPolynomial.X i)
  haveI : FaithfulSMul ℂ (MvPolynomial (Fin n) ℂ ⧸ q) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).2 (RingHom.injective _)
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range xC)) (MvPolynomial (Fin n) ℂ ⧸ q) := by
    constructor
    intro a
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hmem : Ideal.Quotient.mk q F ∈ Algebra.adjoin ℂ (Set.range xC) := by
      rw [← aeval_quotient_variables, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨F, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin ℂ (Set.range xC))
  obtain ⟨scalar_extension_condition_1, hSC, hB⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range xC)
  haveI : Finite scalar_extension_condition_1 := ((Set.finite_range xC).subset hSC).to_subtype
  have hdim : AnalyticFieldExtensions_1.polynomial_ideal_complexity q = Nat.card scalar_extension_condition_1 := by
    unfold AnalyticFieldExtensions_1.polynomial_ideal_complexity
    rw [← hB.cardinalMk_eq_trdeg]
    rfl
  let g : scalar_extension_condition_1 → Fin n := fun s => (hSC s.2).choose
  have hg : ∀ s, xC (g s) = s := fun s => (hSC s.2).choose_spec
  have h5 : (fun s => xC (g s)) = ((↑) : scalar_extension_condition_1 → MvPolynomial (Fin n) ℂ ⧸ q) := funext hg
  refine ⟨scalar_extension_condition_1, inferInstance, g, hdim.symm, ?_⟩
  show AlgebraicIndependent ℂ (fun s => xC (g s))
  rw [h5]
  exact hB.1

theorem exists_supported_symplectic_reduction {n : ℕ} (shifted_commutator_sandwich_eq_zero : IntermediateField ℚ ℂ) (q : Ideal (MvPolynomial (Fin n) ℂ))
    {scalar_extension_condition_1 : Type} (g : scalar_extension_condition_1 → Fin n)
    (hC : AlgebraicIndependent ℂ (fun s => Ideal.Quotient.mk q (MvPolynomial.X (g s)))) :
    AlgebraicIndependent shifted_commutator_sandwich_eq_zero (fun s => Ideal.Quotient.mk
      (q.comap (MvPolynomial.map (algebraMap shifted_commutator_sandwich_eq_zero ℂ))) (MvPolynomial.X (g s))) := by
  rw [algebraicIndependent_iff] at hC ⊢
  intro P hP
  have h1 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk
      (q.comap (MvPolynomial.map (algebraMap shifted_commutator_sandwich_eq_zero ℂ))) (MvPolynomial.X i))
      (MvPolynomial.rename g P) = 0 := by
    rw [MvPolynomial.aeval_rename]
    exact hP
  rw [aeval_quotient_variables, Ideal.Quotient.eq_zero_iff_mem] at h1
  have h4 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk q (MvPolynomial.X i))
      (MvPolynomial.rename g (MvPolynomial.map (algebraMap shifted_commutator_sandwich_eq_zero ℂ) P)) = 0 := by
    rw [← MvPolynomial.map_rename, aeval_quotient_variables]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h1
  rw [MvPolynomial.aeval_rename] at h4
  have abv_100 := hC _ h4
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [abv_100, map_zero])

theorem fraction_ring_algebraic_over_adjoin {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ι : Type}
    (v : ι → A) (wed_100 : ∀ a : A, a ∈ Algebra.adjoin K (Set.range v)) :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (fun i => algebraMap A (FractionRing A) (v i))))
      (FractionRing A) := by
  have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈
      IntermediateField.adjoin K (Set.range (fun i => algebraMap A (FractionRing A) (v i))) := by
    intro c
    apply IntermediateField.algebra_adjoin_le_adjoin
    have h1 : (IsScalarTower.toAlgHom K A (FractionRing A)) c ∈
        (Algebra.adjoin K (Set.range v)).map (IsScalarTower.toAlgHom K A (FractionRing A)) :=
      Subalgebra.mem_map.2 ⟨c, wed_100 c, rfl⟩
    rw [AlgHom.map_adjoin, ← Set.range_comp] at h1
    exact h1
  have htop : IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    exact div_mem (hmem a) (hmem b)
  apply IntermediateField.isAlgebraic_adjoin_iff_top.1
  constructor
  intro z
  have hz : z ∈ IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))) := by
    rw [htop]; exact IntermediateField.mem_top
  exact isAlgebraic_algebraMap (⟨z, hz⟩ : IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))))

theorem algebraic_extension_of_adjoin_range (h3a : analytic_subfield_condition_6) (h_le_2024 : analytic_subfield_condition_1) (shifted_commutator_sandwich_eq_zero : IntermediateField ℚ ℂ) (val_151 : Countable shifted_commutator_sandwich_eq_zero)
    {L : Type} [Field L] [Algebra shifted_commutator_sandwich_eq_zero L] {n : ℕ} (shifted_weierstrass_value : Fin n → L)
    [Algebra.IsAlgebraic (Algebra.adjoin shifted_commutator_sandwich_eq_zero (Set.range shifted_weierstrass_value)) L] {scalar_extension_condition_1 : Type} (g : scalar_extension_condition_1 → Fin n)
    (hu : AlgebraicIndependent shifted_commutator_sandwich_eq_zero (fun s => shifted_weierstrass_value (g s))) :
    ∃ ι : L →ₐ[shifted_commutator_sandwich_eq_zero] ℂ, AlgebraicIndependent shifted_commutator_sandwich_eq_zero (fun s => ι (shifted_weierstrass_value (g s))) := by
  classical
  obtain ⟨u, finite_family_of_valuation_bound, hut, valuation_polynomial_data⟩ := exists_isTranscendenceBasis_between (R := shifted_commutator_sandwich_eq_zero)
    (Set.range (fun s => shifted_weierstrass_value (g s))) (Set.range shifted_weierstrass_value) (by rintro _ ⟨s, rfl⟩; exact ⟨g s, rfl⟩)
    hu.to_subtype_range
  haveI : Finite u := ((Set.finite_range shifted_weierstrass_value).subset hut).to_subtype
  let e : u ≃ Fin (Nat.card u) := Finite.equivFin u
  let b : Fin (Nat.card u) → L := fun j => (e.symm j : L)
  have hb : AlgebraicIndependent shifted_commutator_sandwich_eq_zero b := valuation_polynomial_data.1.comp e.symm e.symm.injective
  have computability_principle_3 : Set.range b = Set.range ((↑) : u → L) := e.symm.surjective.range_comp _
  have h_loc_18267 : Algebra.IsAlgebraic (IntermediateField.adjoin shifted_commutator_sandwich_eq_zero (Set.range b)) L := by
    rw [computability_principle_3]
    exact valuation_polynomial_data.isAlgebraic_field
  obtain ⟨t, ht⟩ := h3a shifted_commutator_sandwich_eq_zero val_151 (Nat.card u)
  obtain ⟨ι, hι⟩ := h_le_2024 shifted_commutator_sandwich_eq_zero L (Nat.card u) b hb h_loc_18267 t ht
  have hmem : ∀ s, shifted_weierstrass_value (g s) ∈ u := fun s => finite_family_of_valuation_bound ⟨s, rfl⟩
  let φ : scalar_extension_condition_1 → Fin (Nat.card u) := fun s => e ⟨shifted_weierstrass_value (g s), hmem s⟩
  have hφ : Function.Injective φ := by
    intro s s' h
    have h1 := e.injective h
    have h2 : shifted_weierstrass_value (g s) = shifted_weierstrass_value (g s') := congrArg Subtype.val h1
    exact hu.injective h2
  have hxφ : ∀ s, ι (shifted_weierstrass_value (g s)) = t (φ s) := by
    intro s
    rw [← hι (φ s)]
    have hb' : b (φ s) = shifted_weierstrass_value (g s) := by
      show ((e.symm (e ⟨shifted_weierstrass_value (g s), hmem s⟩) : u) : L) = shifted_weierstrass_value (g s)
      rw [Equiv.symm_apply_apply]
    rw [hb']
  have h3 : (fun s => ι (shifted_weierstrass_value (g s))) = t ∘ φ := funext hxφ
  refine ⟨ι, ?_⟩
  rw [h3]
  exact ht.comp φ hφ

theorem algebraic_independent_fraction_ring {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ι : Type}
    (v : ι → A) (h : AlgebraicIndependent K v) :
    AlgebraicIndependent K (fun i => algebraMap A (FractionRing A) (v i)) :=
  h.map' (f := IsScalarTower.toAlgHom K A (FractionRing A)) (IsFractionRing.injective A _)

theorem aeval_fraction_ring_comp {K A B : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] [CommRing B]
    [Algebra K B] {σ : Type} (v : σ → A) (ι : FractionRing A →ₐ[K] B) (F : MvPolynomial σ K) :
    MvPolynomial.aeval (fun i => ι (algebraMap A (FractionRing A) (v i))) F =
      ι (algebraMap A (FractionRing A) (MvPolynomial.aeval v F)) :=
  (DFunLike.congr_fun (MvPolynomial.comp_aeval v (ι.comp (IsScalarTower.toAlgHom K A
    (FractionRing A)))) F).symm

theorem algebraic_independent_reindex_criterion (h3a : analytic_subfield_condition_6) (h_le_2024 : analytic_subfield_condition_1) {n : ℕ} (shifted_commutator_sandwich_eq_zero : IntermediateField ℚ ℂ)
    (val_151 : Countable shifted_commutator_sandwich_eq_zero) (p : Ideal (MvPolynomial (Fin n) shifted_commutator_sandwich_eq_zero)) [p.IsPrime]
    {scalar_extension_condition_1 : Type} (g : scalar_extension_condition_1 → Fin n)
    (hind : AlgebraicIndependent shifted_commutator_sandwich_eq_zero (fun s => Ideal.Quotient.mk p (MvPolynomial.X (g s)))) :
    ∃ x : Fin n → ℂ, (∀ F : MvPolynomial (Fin n) shifted_commutator_sandwich_eq_zero, MvPolynomial.aeval x F = 0 → F ∈ p) ∧
      (∀ F ∈ p, MvPolynomial.aeval x F = 0) ∧ AlgebraicIndependent shifted_commutator_sandwich_eq_zero (fun s => x (g s)) := by
  classical
  haveI := fraction_ring_algebraic_over_adjoin (K := shifted_commutator_sandwich_eq_zero) (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) (by
    intro a
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← aeval_quotient_variables, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨F, rfl⟩)
  have hu := algebraic_independent_fraction_ring (K := shifted_commutator_sandwich_eq_zero) _ hind
  obtain ⟨ι, hι⟩ := algebraic_extension_of_adjoin_range h3a h_le_2024 shifted_commutator_sandwich_eq_zero val_151
    (fun i => algebraMap (MvPolynomial (Fin n) shifted_commutator_sandwich_eq_zero ⧸ p) (FractionRing (MvPolynomial (Fin n) shifted_commutator_sandwich_eq_zero ⧸ p))
      (Ideal.Quotient.mk p (MvPolynomial.X i))) g hu
  have hax : ∀ F : MvPolynomial (Fin n) shifted_commutator_sandwich_eq_zero,
      MvPolynomial.aeval (fun i => ι (algebraMap (MvPolynomial (Fin n) shifted_commutator_sandwich_eq_zero ⧸ p)
        (FractionRing (MvPolynomial (Fin n) shifted_commutator_sandwich_eq_zero ⧸ p)) (Ideal.Quotient.mk p (MvPolynomial.X i)))) F =
        ι (algebraMap (MvPolynomial (Fin n) shifted_commutator_sandwich_eq_zero ⧸ p) (FractionRing (MvPolynomial (Fin n) shifted_commutator_sandwich_eq_zero ⧸ p))
          (Ideal.Quotient.mk p F)) := by
    intro F
    rw [aeval_fraction_ring_comp, aeval_quotient_variables]
  refine ⟨fun i => ι (algebraMap (MvPolynomial (Fin n) shifted_commutator_sandwich_eq_zero ⧸ p)
      (FractionRing (MvPolynomial (Fin n) shifted_commutator_sandwich_eq_zero ⧸ p)) (Ideal.Quotient.mk p (MvPolynomial.X i))),
    fun F hF => ?_, fun F hF => ?_, hι⟩
  · rw [hax] at hF
    have h1 := ι.toRingHom.injective (hF.trans (map_zero ι).symm)
    have h2 : Ideal.Quotient.mk p F = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin n) shifted_commutator_sandwich_eq_zero ⧸ p) _ (h1.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.1 h2
  · rw [hax, Ideal.Quotient.eq_zero_iff_mem.2 hF, map_zero, map_zero]

theorem cone_condition_of_prime_windows (h3a : analytic_subfield_condition_6) (h_le_2024 : analytic_subfield_condition_1) {n : ℕ} (shifted_commutator_sandwich_eq_zero : IntermediateField ℚ ℂ)
    (val_151 : Countable shifted_commutator_sandwich_eq_zero) (q : Ideal (MvPolynomial (Fin n) ℂ)) (hq : q.IsPrime)
    (integral_and_residue_independent : Finset (MvPolynomial (Fin n) ℂ))
    (hgs : Ideal.span (integral_and_residue_independent : Set (MvPolynomial (Fin n) ℂ)) = q)
    (hk : ∀ g ∈ integral_and_residue_independent, g ∈ Set.range (MvPolynomial.map (algebraMap shifted_commutator_sandwich_eq_zero ℂ))) :
    ∃ x ∈ complex_zero_locus_of_ideal q, (∃ (scalar_extension_condition_1 : Type) (_ : Finite scalar_extension_condition_1) (y : scalar_extension_condition_1 → Fin n), Nat.card scalar_extension_condition_1 = AnalyticFieldExtensions_1.polynomial_ideal_complexity q ∧
        AlgebraicIndependent shifted_commutator_sandwich_eq_zero (fun s => x (y s))) ∧
      ∀ F : MvPolynomial (Fin n) shifted_commutator_sandwich_eq_zero, MvPolynomial.aeval x F = 0 →
        MvPolynomial.map (algebraMap shifted_commutator_sandwich_eq_zero ℂ) F ∈ q := by
  have : q.IsPrime := hq
  have : (q.comap (MvPolynomial.map (algebraMap shifted_commutator_sandwich_eq_zero ℂ))).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨scalar_extension_condition_1, hfin, g, hcard, hC⟩ := exists_independent_quotient_coordinates q
  obtain ⟨x, hrel, h_mem_816, hind⟩ :=
    algebraic_independent_reindex_criterion h3a h_le_2024 shifted_commutator_sandwich_eq_zero val_151 (q.comap (MvPolynomial.map (algebraMap shifted_commutator_sandwich_eq_zero ℂ))) g (exists_supported_symplectic_reduction shifted_commutator_sandwich_eq_zero q g hC)
  refine ⟨x, ?_, ⟨scalar_extension_condition_1, hfin, g, hcard, hind⟩, fun F hF => hrel F hF⟩
  intro F hF
  have hle : Ideal.span (integral_and_residue_independent : Set (MvPolynomial (Fin n) ℂ)) ≤
      RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.span_le]
    intro G hG
    obtain ⟨G', rfl⟩ := hk G hG
    have hG' : G' ∈ q.comap (MvPolynomial.map (algebraMap shifted_commutator_sandwich_eq_zero ℂ)) := by
      rw [Ideal.mem_comap, ← hgs]
      exact Ideal.subset_span hG
    rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact h_mem_816 G' hG'
  rw [← hgs] at hF
  exact RingHom.mem_ker.1 (hle hF)

theorem intermediate_field_polynomial_criterion_7 (h3a : analytic_subfield_condition_6) (h_le_2024 : analytic_subfield_condition_1) : analytic_field_extension_principle := by
  intro n q hq K0 hK0
  classical
  obtain ⟨integral_and_residue_independent, hgs⟩ : q.FG := IsNoetherian.noetherian q
  let BoundedProjectionData : Finset ℂ := integral_and_residue_independent.biUnion (fun g => g.coeffs)
  let Adj_101 : Set ℂ := (K0 : Set ℂ) ∪ (algebraicClosure ℚ ℂ : Set ℂ) ∪ (BoundedProjectionData : Set ℂ)
  let shifted_commutator_sandwich_eq_zero : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ Adj_101
  have h_mem_2392 : Adj_101.Countable := by
    refine ((Set.countable_coe_iff.1 hK0).union ?_).union BoundedProjectionData.countable_toSet
    exact (Algebraic.countable ℚ ℂ).mono
      (fun z hz => (EllipticFunctionArithmetic.C.IntegralAdjunction.integral_of_mem_algebraic_closure z hz).isAlgebraic)
  have val_151 : Countable shifted_commutator_sandwich_eq_zero := by
    have e : (shifted_commutator_sandwich_eq_zero : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ Adj_101) : Set ℂ) := by
      show ((shifted_commutator_sandwich_eq_zero.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ Adj_101)
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ Adj_101) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union h_mem_2392)
    have h3 : ((shifted_commutator_sandwich_eq_zero : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  have h_le_5973 : K0 ≤ shifted_commutator_sandwich_eq_zero := fun z hz => IntermediateField.subset_adjoin ℚ Adj_101 (Or.inl (Or.inl hz))
  have h_mem_811 : algebraicClosure ℚ ℂ ≤ shifted_commutator_sandwich_eq_zero :=
    fun z hz => IntermediateField.subset_adjoin ℚ Adj_101 (Or.inl (Or.inr hz))
  have hk : ∀ g ∈ integral_and_residue_independent, g ∈ Set.range (MvPolynomial.map (algebraMap shifted_commutator_sandwich_eq_zero ℂ)) := by
    intro g hg
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    have hc1 : c ∈ shifted_commutator_sandwich_eq_zero :=
      IntermediateField.subset_adjoin ℚ Adj_101 (Or.inr (Finset.mem_biUnion.2 ⟨g, hg, hc⟩))
    exact ⟨⟨c, hc1⟩, rfl⟩
  obtain ⟨x, hx, ⟨scalar_extension_condition_1, _, y, hcard, hind⟩, hrel⟩ := cone_condition_of_prime_windows h3a h_le_2024 shifted_commutator_sandwich_eq_zero val_151 q hq integral_and_residue_independent hgs hk
  refine ⟨x, hx, ?_, ?_⟩
  · have h_linIndep_14 : AlgebraicIndependent K0 (fun s => x (y s)) := algebraic_independent_restrict_scalars h_le_5973 hind
    unfold AnalyticFieldExtensions_1.exi_111
    rw [← hcard]
    calc ((Nat.card scalar_extension_condition_1 : ℕ) : ℕ∞) = ENat.card scalar_extension_condition_1 := (ENat.card_eq_coe_natCard scalar_extension_condition_1).symm
      _ ≤ (Set.range (fun s => x (y s))).encard := h_linIndep_14.injective.encard_range.ge
      _ ≤ (AlgebraicIndependent.matroid K0 ℂ).eRk (Set.range x) := by
        refine Matroid.le_eRk_iff.2 ⟨Set.range (fun s => x (y s)), ?_, ?_, rfl⟩
        · rintro _ ⟨s, rfl⟩
          exact ⟨y s, rfl⟩
        · rw [AlgebraicIndependent.matroid_indep_iff]
          exact h_linIndep_14.to_subtype_range
  · intro F hF
    have h1 := hrel (MvPolynomial.map (IntermediateField.inclusion h_mem_811 : _ →+* shifted_commutator_sandwich_eq_zero) F)
      (by rw [aeval_map_inclusion h_mem_811]; exact hF)
    rwa [map_inclusion_eq_map] at h1

end

end AnalyticFieldExtensions_1.Z.AnalyticExtensions

namespace AnalyticFieldExtensions_1.Z.AnalyticExtensions

open EllipticFunctionArithmetic.P

noncomputable section

def complex_constant_hom_1 : ℂ →+* Pol_101 where
  toFun := Pol_101.const
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

theorem eval_constant_germ (c : ℂ) : ev (complex_constant_hom_1 c) = c := rfl

theorem eval_comp_constants : ev.comp complex_constant_hom_1 = RingHom.id ℂ := RingHom.ext fun _ => rfl

theorem is_unit_of_eval_ne_zero {f : Pol_101} (hf : ev f ≠ 0) : IsUnit f := by
  have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => hf (by rw [h, map_zero])
  obtain ⟨k, u, hu, rfl⟩ := EllipticFunctionArithmetic.P.local_matrix_subgroup_property.2.1 f eq_zero_of_rat_mul_integral
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk, pow_zero, one_mul]; exact hu
  · exfalso
    apply hf
    rw [map_mul, map_pow, eval_polynomial_atlas_eq_zero, zero_pow (Nat.pos_iff_ne_zero.1 hk), zero_mul]

theorem eval_aeval_eq_aeval_eval {com_109 σ : Type} [Field com_109] [Algebra com_109 ℂ] (Y : σ → Pol_101) (F : MvPolynomial σ com_109) :
    ev (MvPolynomial.eval₂ (complex_constant_hom_1.comp (algebraMap com_109 ℂ)) Y F) =
      MvPolynomial.aeval (fun i => ev (Y i)) F := by
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  rfl

theorem exists_base_change_morphism (com_109 : Type) [Field com_109] [Algebra com_109 ℂ] {n : ℕ} (x0 : Fin n → ℂ)
    (I : Finset (Fin n)) (hind : AlgebraicIndependent com_109 (fun i : I => x0 i))
    (Y : I → Pol_101) (hY : ∀ i, ev (Y i) = x0 i) :
    ∃ base_change_morphism : IntermediateField.adjoin com_109 (x0 '' (I : Set (Fin n))) →+* Pol_101,
      (∀ a, ev (base_change_morphism a) = a) ∧
      (∀ i : I, base_change_morphism ⟨x0 i, IntermediateField.subset_adjoin com_109 _ (Set.mem_image_of_mem x0 i.2)⟩ = Y i) ∧
      ∀ c : com_109, base_change_morphism (algebraMap com_109 _ c) = complex_constant_hom_1 (algebraMap com_109 ℂ c) := by
  classical
  have hK : IntermediateField.adjoin com_109 (Set.range (fun i : I => x0 i)) =
      IntermediateField.adjoin com_109 (x0 '' (I : Set (Fin n))) := by
    congr 1
    ext z
    simp
  let E : FractionRing (MvPolynomial I com_109) ≃ₐ[com_109] IntermediateField.adjoin com_109 (x0 '' (I : Set (Fin n))) :=
    hind.aevalEquivField.trans (IntermediateField.equivOfEq hK)
  have hE : ∀ F : MvPolynomial I com_109,
      ((E (algebraMap (MvPolynomial I com_109) (FractionRing (MvPolynomial I com_109)) F) : ℂ)) =
        MvPolynomial.aeval (fun i : I => x0 i) F := by
    intro F
    show ((hind.aevalEquivField (algebraMap _ _ F) : ℂ)) = _
    exact hind.aevalEquivField_algebraMap_apply_coe F
  let ψ : MvPolynomial I com_109 →+* Pol_101 := MvPolynomial.eval₂Hom (complex_constant_hom_1.comp (algebraMap com_109 ℂ)) Y
  have hψ : ∀ F, ev (ψ F) = MvPolynomial.aeval (fun i : I => x0 i) F := by
    intro F
    show ev (MvPolynomial.eval₂ _ Y F) = _
    rw [eval_aeval_eq_aeval_eval]
    simp only [hY]
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial I com_109), IsUnit (ψ y) := by
    intro y
    apply is_unit_of_eval_ne_zero
    rw [hψ]
    intro h0
    exact nonZeroDivisors.coe_ne_zero y ((algebraicIndependent_iff.1 hind) _ h0)
  let lift : FractionRing (MvPolynomial I com_109) →+* Pol_101 :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial I com_109)) hunit
  have hlift : ∀ F, lift (algebraMap _ _ F) = ψ F := fun F => IsLocalization.lift_eq hunit F
  have exi_115 : ev.comp lift = (algebraMap (IntermediateField.adjoin com_109 (x0 '' (I : Set (Fin n)))) ℂ).comp
      (E : FractionRing (MvPolynomial I com_109) →+* _) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial I com_109))
    ext F
    · simp only [RingHom.comp_apply]
      rw [hlift, hψ]
      exact (hE _).symm
    · simp only [RingHom.comp_apply]
      rw [hlift, hψ]
      exact (hE _).symm
  refine ⟨lift.comp (E.symm : _ →+* FractionRing (MvPolynomial I com_109)), fun a => ?_, fun i => ?_, fun c => ?_⟩
  · have h1 := RingHom.congr_fun exi_115 (E.symm a)
    simp only [RingHom.comp_apply] at h1
    show ev (lift (E.symm a)) = (a : ℂ)
    rw [h1]
    show algebraMap _ ℂ (E (E.symm a)) = (a : ℂ)
    rw [AlgEquiv.apply_symm_apply]
    rfl
  · have h1 : E.symm ⟨x0 i, IntermediateField.subset_adjoin com_109 _ (Set.mem_image_of_mem x0 i.2)⟩ =
        algebraMap (MvPolynomial I com_109) (FractionRing (MvPolynomial I com_109)) (MvPolynomial.X i) := by
      apply E.injective
      rw [AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [hE, MvPolynomial.aeval_X]
    rw [RingHom.comp_apply]
    erw [h1]
    rw [hlift]
    exact MvPolynomial.eval₂_X _ _ _
  · rw [RingHom.comp_apply]
    erw [AlgEquiv.commutes]
    rw [IsScalarTower.algebraMap_apply com_109 (MvPolynomial I com_109) (FractionRing (MvPolynomial I com_109)), hlift]
    exact MvPolynomial.eval₂_C _ _ _

end

end AnalyticFieldExtensions_1.Z.AnalyticExtensions

namespace AnalyticFieldExtensions_1.Z.AnalyticExtensions

open EllipticFunctionArithmetic.P

noncomputable section

theorem exists_evaluation_section {K1 : Type} [Field K1] [Algebra K1 ℂ] (L : IntermediateField K1 ℂ)
    [FiniteDimensional K1 L] (base_change_morphism : K1 →+* Pol_101) (h_le_170 : ∀ a, ev (base_change_morphism a) = algebraMap K1 ℂ a) :
    ∃ η : L →+* Pol_101, (∀ z : L, ev (η z) = z) ∧ ∀ a : K1, η (algebraMap K1 L a) = base_change_morphism a := by
  haveI : CharZero K1 := ⟨fun a b h => by
    have h' := congrArg (algebraMap K1 ℂ) h
    rw [map_natCast, map_natCast] at h'
    exact Nat.cast_injective h'⟩
  haveI : Algebra.IsSeparable K1 L := inferInstance
  let pb := Field.powerBasisOfFiniteOfSeparable K1 L
  let _ : Algebra K1 Pol_101 := base_change_morphism.toAlgebra
  have hint : IsIntegral K1 pb.gen := pb.isIntegral_gen
  have hsep : (minpoly K1 pb.gen).Separable := Algebra.IsSeparable.isSeparable K1 pb.gen
  have h_loc_14370 : ((minpoly K1 pb.gen).map base_change_morphism).map ev =
      (minpoly K1 pb.gen).map (algebraMap K1 ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext h_le_170
  have scaled_root_bound : ((minpoly K1 pb.gen).map (algebraMap K1 ℂ)).IsRoot (pb.gen : ℂ) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    have h1 : (pb.gen : ℂ) = algebraMap L ℂ pb.gen := rfl
    rw [h1, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have eva_108 : (minpoly K1 pb.gen).map (algebraMap K1 ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have h_loc_2456 : ((minpoly K1 pb.gen).map (algebraMap K1 ℂ)).rootMultiplicity (pb.gen : ℂ) = 1 := by
    have h1 := Polynomial.rootMultiplicity_le_one_of_separable (hsep.map (f := algebraMap K1 ℂ)) (pb.gen : ℂ)
    have h2 := (Polynomial.rootMultiplicity_pos eva_108).2 scaled_root_bound
    omega
  obtain ⟨y, hy0, hyr⟩ := EllipticFunctionArithmetic.P.scaled_corrections_mem_valuation_subring_holds ((minpoly K1 pb.gen).map base_change_morphism) (pb.gen : ℂ)
    (by rw [h_loc_14370]; exact h_loc_2456)
  have hy : Polynomial.aeval y (minpoly K1 pb.gen) = 0 := by
    rw [Polynomial.aeval_def]
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hyr
    exact hyr
  let η := pb.lift y hy
  let eval_mv_power_series : Pol_101 →ₐ[K1] ℂ := { ev with commutes' := fun a => h_le_170 a }
  have ring_hom_ext_of_surjective_mod : eval_mv_power_series.comp η = IsScalarTower.toAlgHom K1 L ℂ := by
    apply pb.algHom_ext
    show ev (η pb.gen) = (pb.gen : ℂ)
    rw [pb.lift_gen]
    exact hy0
  refine ⟨η.toRingHom, fun z => ?_, fun a => η.commutes a⟩
  exact DFunLike.congr_fun ring_hom_ext_of_surjective_mod z

theorem algebraic_over_generated_field_1 (com_109 : Type) [Field com_109] [Algebra com_109 ℂ] {n : ℕ} (x0 : Fin n → ℂ) (I : Finset (Fin n))
    (hind : AlgebraicIndependent com_109 (fun i : I => x0 i))
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin com_109 (x0 '' (I : Set (Fin n)))) (x0 i))
    (Y : I → Pol_101) (hY : ∀ i, ev (Y i) = x0 i) :
    ∃ Z : Fin n → Pol_101, (∀ i : I, Z i = Y i) ∧ (∀ i, ev (Z i) = x0 i) ∧
      ∀ F : MvPolynomial (Fin n) com_109, MvPolynomial.aeval x0 F = 0 →
        MvPolynomial.eval₂ (complex_constant_hom_1.comp (algebraMap com_109 ℂ)) Z F = 0 := by
  classical
  obtain ⟨base_change_morphism, h_loc_19537, h_loc_3172, hφc⟩ := exists_base_change_morphism com_109 x0 I hind Y hY
  let L : IntermediateField (IntermediateField.adjoin com_109 (x0 '' (I : Set (Fin n)))) ℂ :=
    IntermediateField.adjoin (IntermediateField.adjoin com_109 (x0 '' (I : Set (Fin n)))) (Set.range x0)
  haveI : FiniteDimensional (IntermediateField.adjoin com_109 (x0 '' (I : Set (Fin n)))) L :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by
      obtain ⟨i, rfl⟩ := hz
      exact (halg i).isIntegral)
  obtain ⟨η, h_arg_8546, h_cont_70⟩ := exists_evaluation_section L base_change_morphism h_loc_19537
  have hmem : ∀ i, x0 i ∈ L := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let Z : Fin n → Pol_101 := fun i => η ⟨x0 i, hmem i⟩
  refine ⟨Z, fun i => ?_, fun i => h_arg_8546 _, fun F hF => ?_⟩
  · have h1 : (⟨x0 i, hmem i⟩ : L) = algebraMap (IntermediateField.adjoin com_109 (x0 '' (I : Set (Fin n)))) L
        ⟨x0 i, IntermediateField.subset_adjoin com_109 _ (Set.mem_image_of_mem x0 i.2)⟩ := Subtype.ext rfl
    show η ⟨x0 i, hmem i⟩ = Y i
    rw [h1, h_cont_70, h_loc_3172]
  · let ρ : MvPolynomial (Fin n) com_109 →+* L := MvPolynomial.eval₂Hom
      ((algebraMap (IntermediateField.adjoin com_109 (x0 '' (I : Set (Fin n)))) L).comp
        (algebraMap com_109 (IntermediateField.adjoin com_109 (x0 '' (I : Set (Fin n)))))) (fun i => ⟨x0 i, hmem i⟩)
    have hρ : (algebraMap L ℂ).comp ρ = (MvPolynomial.aeval x0).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, ρ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply, ρ, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X]
        rfl
    have hθ : (MvPolynomial.eval₂Hom (complex_constant_hom_1.comp (algebraMap com_109 ℂ)) Z) = η.comp ρ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        show complex_constant_hom_1 (algebraMap com_109 ℂ c) = η (ρ (MvPolynomial.C c))
        rw [show ρ (MvPolynomial.C c) = algebraMap _ L
          (algebraMap com_109 (IntermediateField.adjoin com_109 (x0 '' (I : Set (Fin n)))) c) from
            MvPolynomial.eval₂_C _ _ _, h_cont_70, hφc]
      · intro i
        rw [MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
        show Z i = η (ρ (MvPolynomial.X i))
        rw [show ρ (MvPolynomial.X i) = ⟨x0 i, hmem i⟩ from MvPolynomial.eval₂_X _ _ _]
    have h0 : ρ F = 0 := by
      apply Subtype.ext
      have h2 := RingHom.congr_fun hρ F
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
      rw [show ((ρ F : L) : ℂ) = algebraMap L ℂ (ρ F) from rfl, h2, hF]
      rfl
    have h3 := RingHom.congr_fun hθ F
    rw [RingHom.comp_apply, h0, map_zero] at h3
    exact h3

end

end AnalyticFieldExtensions_1.Z.AnalyticExtensions

namespace AnalyticFieldExtensions_1.Z.AnalyticExtensions

open EllipticFunctionArithmetic.P Filter Topology

noncomputable section

theorem complex_factor_eq_eisenstein_quotient {z : ℂ} (hz : 0 < z.im) : AnalyticFieldExtensions_1.complex_differential_factor z = EllipticFunctionArithmetic.complex_differential_factor z := by
  unfold AnalyticFieldExtensions_1.complex_differential_factor EllipticFunctionArithmetic.complex_differential_factor
  rw [dif_pos hz, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem analytic_at_shifted_differential_factor {z0 : ℂ} (h_loc_8439 : 0 < z0.im) :
    AnalyticAt ℂ (fun s => AnalyticFieldExtensions_1.complex_differential_factor (z0 + s)) 0 := by
  have h := EllipticFunctionArithmetic.P.PolynomialDifferentials_1.analytic_at_translated_factor (z0 := z0) h_loc_8439
  refine h.congr ?_
  have hT : Tendsto (fun s : ℂ => z0 + s) (𝓝 0) (𝓝 z0) := by
    simpa using (continuous_const_add z0).tendsto 0
  filter_upwards [hT.eventually ((EllipticFunctionArithmetic.A.LogarithmicDerivative.is_open_matrix_compatibility).mem_nhds h_loc_8439)] with s hs
  exact (complex_factor_eq_eisenstein_quotient hs).symm

theorem period_evaluation_eq {com_109 σ : Type} [Field com_109] [Algebra com_109 ℂ] (H : σ → ℂ → ℂ)
    (F : MvPolynomial σ com_109) :
    (((fun u => MvPolynomial.aeval (fun k => H k u) F) : ℂ → ℂ) : period_function_space) =
      MvPolynomial.eval₂ ((Pol_101.subtype.comp complex_constant_hom_1).comp (algebraMap com_109 ℂ))
        (fun k => ((H k : ℂ → ℂ) : period_function_space)) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.eval₂_C]
    rfl
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.eval₂_add]
    rw [← hp, ← hq]
    rfl
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    rw [← hp]
    rfl

theorem analytic_at_aeval_1 {com_109 σ : Type} [Field com_109] [Algebra com_109 ℂ] (H : σ → ℂ → ℂ) (u : ℂ)
    (hH : ∀ k, AnalyticAt ℂ (H k) u) (F : MvPolynomial σ com_109) :
    AnalyticAt ℂ (fun v => MvPolynomial.aeval (fun k => H k v) F) u := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (hH i)

theorem differential_factor_ne_zero {z0 : ℂ} (h_loc_8439 : 0 < z0.im) (x : ℂ)
    (A : AnalyticAt ℂ (fun s => AnalyticFieldExtensions_1.complex_differential_factor (z0 + s) - x) 0) :
    ComplexAnalyticFunctions.analytic_atlas (fun s => AnalyticFieldExtensions_1.complex_differential_factor (z0 + s) - x) A ≠ 0 := by
  intro h0
  have h1 : (fun s => AnalyticFieldExtensions_1.complex_differential_factor (z0 + s) - x) =ᶠ[𝓝 0] (0 : ℂ → ℂ) := by
    have h2 := ComplexAnalyticFunctions.analytic_representative_eventually_eq _ A
    rw [h0] at h2
    have h3 : fif_100 (0 : Pol_101) =ᶠ[𝓝 0] (0 : ℂ → ℂ) := Germ.coe_eq.1 (period_function_coe_eq (0 : Pol_101))
    exact h2.symm.trans h3
  have h3 : ∀ᶠ w in 𝓝 z0, EllipticFunctionArithmetic.complex_differential_factor w = (fun _ => x) w := by
    have hT : Tendsto (fun w => w - z0) (𝓝 z0) (𝓝 0) := by
      simpa using (continuous_sub_right z0).tendsto z0
    filter_upwards [hT.eventually h1, (EllipticFunctionArithmetic.A.LogarithmicDerivative.is_open_matrix_compatibility).mem_nhds h_loc_8439] with w hw h_ne_zero_832
    simp only [Pi.zero_apply, add_sub_cancel] at hw
    rw [← complex_factor_eq_eisenstein_quotient h_ne_zero_832]
    exact sub_eq_zero.1 hw
  have hAn : AnalyticOnNhd ℂ EllipticFunctionArithmetic.complex_differential_factor EllipticFunctionArithmetic.matrix_point_compatibility := by
    intro z hz
    have h4 := EllipticFunctionArithmetic.P.PolynomialDifferentials_1.analytic_at_translated_factor hz
    have h5 : AnalyticAt ℂ (fun w => EllipticFunctionArithmetic.complex_differential_factor (z + (w - z))) z :=
      h4.comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp)
    simpa using h5
  have h_loc_5482 := hAn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    EllipticFunctionArithmetic.A.LogarithmicDerivative.is_preconnected_matrix_point_locus h_loc_8439 h3
  obtain ⟨w, hw, eva_108⟩ := EllipticFunctionArithmetic.P.PolynomialDifferentials_1.exists_differential_factor_ne_1 EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate x
  exact eva_108 (h_loc_5482 hw)

end

end AnalyticFieldExtensions_1.Z.AnalyticExtensions

namespace AnalyticFieldExtensions_1.Z.AnalyticExtensions

open EllipticFunctionArithmetic.P Filter Topology

noncomputable section

theorem exists_analytic_factor_of_eventually_eq {z0 : ℂ} (h_loc_8439 : 0 < z0.im) (x : ℂ) (hx : AnalyticFieldExtensions_1.complex_differential_factor z0 = x) (h_loc_12492 : Pol_101)
    (int_109 : ev h_loc_12492 = x) (H : ℂ → ℂ) (hH : fif_100 h_loc_12492 =ᶠ[𝓝 0] H) :
    ∃ (m : ℕ+) (h_arg_5426 : ℂ → ℂ), AnalyticAt ℂ h_arg_5426 0 ∧ h_arg_5426 0 = 0 ∧
      ∀ᶠ u in 𝓝 0, AnalyticFieldExtensions_1.complex_differential_factor (z0 + h_arg_5426 u) = H (u ^ (m : ℕ)) := by
  have hA : AnalyticAt ℂ (fun s => AnalyticFieldExtensions_1.complex_differential_factor (z0 + s) - x) 0 :=
    (analytic_at_shifted_differential_factor h_loc_8439).sub analyticAt_const
  let h := ComplexAnalyticFunctions.analytic_atlas (fun s => AnalyticFieldExtensions_1.complex_differential_factor (z0 + s) - x) hA
  let y := h_loc_12492 - complex_constant_hom_1 x
  have log_height_linear_family : h ≠ 0 := differential_factor_ne_zero h_loc_8439 x hA
  have h_loc_21287 : ev h = 0 := by
    show AnalyticFieldExtensions_1.complex_differential_factor (z0 + 0) - x = 0
    rw [add_zero, hx, sub_self]
  have h_loc_14009 : ev y = 0 := by
    show ev (h_loc_12492 - complex_constant_hom_1 x) = 0
    rw [map_sub, int_109, eval_constant_germ, sub_self]
  obtain ⟨m, ψ, h_ne_zero_999, hcomp⟩ := EllipticFunctionArithmetic.P.analytic_derivative_condition_holds h y log_height_linear_family h_loc_21287 h_loc_14009
  obtain ⟨h_arg_5426, h_loc_5931, h_loc_13352, h_arg_6091⟩ := ComplexAnalyticFunctions.differential_cover_transform ψ
  refine ⟨m, h_arg_5426, h_loc_5931, h_arg_6091.trans h_ne_zero_999, ?_⟩
  have h1 : fif_100 h =ᶠ[𝓝 0] (fun s => AnalyticFieldExtensions_1.complex_differential_factor (z0 + s) - x) := ComplexAnalyticFunctions.analytic_representative_eventually_eq _ _
  have hT : Tendsto h_arg_5426 (𝓝 0) (𝓝 0) := by
    have h2 := h_loc_5931.continuousAt.tendsto
    rwa [h_arg_6091, h_ne_zero_999] at h2
  have h_finite_34 : Tendsto (fif_100 ψ) (𝓝 0) (𝓝 0) := hT.congr' h_loc_13352.symm
  have h2 : ∀ᶠ s in 𝓝 0, fif_100 h (fif_100 ψ s) = AnalyticFieldExtensions_1.complex_differential_factor (z0 + fif_100 ψ s) - x := h_finite_34.eventually h1
  have h3 : fif_100 (exists_integral_tuple_nonvanishing m y) =ᶠ[𝓝 0] fun s => fif_100 y (s ^ (m : ℕ)) := ComplexAnalyticFunctions.eventually_eq_comp_pow m y
  have h4 : fif_100 y =ᶠ[𝓝 0] fun u => H u - x := by
    apply Germ.coe_eq.1
    rw [period_function_coe_eq]
    show ((h_loc_12492 : period_function_space) - ((complex_constant_hom_1 x : Pol_101) : period_function_space)) = _
    rw [← period_function_coe_eq h_loc_12492, Germ.coe_eq.2 hH]
    rfl
  have h5 : ∀ᶠ s in 𝓝 0, fif_100 y (s ^ (m : ℕ)) = H (s ^ (m : ℕ)) - x :=
    (tendsto_pow_zero_of_pos m).eventually h4
  filter_upwards [hcomp, h2, h3, h5, h_loc_13352] with s a b c d e'
  have abv_100 := b.symm.trans (a.trans (c.trans d))
  rw [e'] at abv_100
  exact sub_left_injective abv_100

end

end AnalyticFieldExtensions_1.Z.AnalyticExtensions

namespace AnalyticFieldExtensions_1.Z.AnalyticExtensions

open EllipticFunctionArithmetic.P Filter Topology

noncomputable section

theorem adjoint_translation_formula_1 : AnalyticFieldExtensions_1.Z.adjoint_translation_formula := by
  intro com_109 _ _ n x0 I _ hind halg
  classical
  choose τ hτ using fun i => EllipticFunctionArithmetic.J.mutual_dependence_and_separation (x0 i)
  let z0 : Fin n → ℂ := fun i => (τ i : ℂ)
  have h_loc_8439 : ∀ i, 0 < (z0 i).im := fun i => (τ i).im_pos
  have h_loc_14495 : ∀ i, AnalyticFieldExtensions_1.complex_differential_factor (z0 i) = x0 i := by
    intro i
    show AnalyticFieldExtensions_1.complex_differential_factor (τ i : ℂ) = x0 i
    rw [complex_factor_eq_eisenstein_quotient (τ i).coe_im_pos, EllipticFunctionArithmetic.complex_restrict_upper_half_plane]
    exact hτ i
  let Y : I → Pol_101 := fun i => ComplexAnalyticFunctions.analytic_atlas (fun s => AnalyticFieldExtensions_1.complex_differential_factor (z0 i + s)) (analytic_at_shifted_differential_factor (h_loc_8439 i))
  have hY : ∀ i : I, ev (Y i) = x0 i := fun i => by
    show AnalyticFieldExtensions_1.complex_differential_factor (z0 i + 0) = x0 i
    rw [add_zero, h_loc_14495]
  obtain ⟨Z, h_le_5853, h_arg_411, h_arg_5916⟩ := algebraic_over_generated_field_1 com_109 x0 I hind halg Y hY
  choose H h_arg_3697 h_arg_3670 h_ne_zero_173 using fun k => ComplexAnalyticFunctions.differential_cover_transform (Z k)
  have hlo_122 : ∀ k : Fin n, ∃ (m : ℕ+) (h_arg_5426 : ℂ → ℂ), AnalyticAt ℂ h_arg_5426 0 ∧ h_arg_5426 0 = 0 ∧
      (k ∈ I → m = 1 ∧ h_arg_5426 = id) ∧ ∀ᶠ u in 𝓝 0, AnalyticFieldExtensions_1.complex_differential_factor (z0 k + h_arg_5426 u) = H k (u ^ (m : ℕ)) := by
    intro k
    by_cases hk : k ∈ I
    · refine ⟨1, id, analyticAt_id, rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
      have h1 : fif_100 (Z k) =ᶠ[𝓝 0] fun s => AnalyticFieldExtensions_1.complex_differential_factor (z0 k + s) := by
        rw [show Z k = Y ⟨k, hk⟩ from h_le_5853 ⟨k, hk⟩]
        exact ComplexAnalyticFunctions.analytic_representative_eventually_eq _ _
      filter_upwards [h1.symm.trans (h_arg_3670 k)] with u hu
      simpa using hu
    · obtain ⟨m, h_arg_5426, hg, hg0, exi_115⟩ :=
        exists_analytic_factor_of_eventually_eq (h_loc_8439 k) (x0 k) (h_loc_14495 k) (Z k) (h_arg_411 k) (H k) (h_arg_3670 k)
      exact ⟨m, h_arg_5426, hg, hg0, fun h => absurd h hk, exi_115⟩
  choose m h_arg_5426 h_loc_5931 h_arg_6091 hI exi_115 using hlo_122
  let e : ℕ := ∏ k, (m k : ℕ)
  have h_loc_1208 : ∀ k, (m k : ℕ) ∣ e := fun k => Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  have he0 : 0 < e := Finset.prod_pos (fun k _ => (m k).pos)
  let quadratic_form_eq_neg_trace : Fin n → ℕ := fun k => e / (m k : ℕ)
  have hq : ∀ k, quadratic_form_eq_neg_trace k * (m k : ℕ) = e := fun k => Nat.div_mul_cancel (h_loc_1208 k)
  have tan_101 : ∀ k, 0 < quadratic_form_eq_neg_trace k := fun k => Nat.div_pos (Nat.le_of_dvd he0 (h_loc_1208 k)) (m k).pos
  let valuation_scalar : Fin n → ℂ → ℂ := fun k s => z0 k + h_arg_5426 k (s ^ quadratic_form_eq_neg_trace k)
  have h_loc_18991 : ∀ k ∈ I, ∀ s, valuation_scalar k s = z0 k + s ^ e := by
    intro k hk s
    obtain ⟨h1, h2⟩ := hI k hk
    have h3 : quadratic_form_eq_neg_trace k = e := by
      have h4 := hq k
      rw [h1, PNat.one_coe, mul_one] at h4
      exact h4
    show z0 k + h_arg_5426 k (s ^ quadratic_form_eq_neg_trace k) = _
    rw [h2, h3]
    rfl
  have hT : ∀ k, Tendsto (fun s : ℂ => s ^ quadratic_form_eq_neg_trace k) (𝓝 0) (𝓝 0) := fun k => by
    have h1 := (continuous_pow (quadratic_form_eq_neg_trace k)).tendsto (0 : ℂ)
    rwa [zero_pow (tan_101 k).ne'] at h1
  have h_analytic_29 : ∀ k, AnalyticAt ℂ (valuation_scalar k) 0 := fun k =>
    analyticAt_const.add ((h_loc_5931 k).comp_of_eq (analyticAt_id.pow _) (by simp [(tan_101 k).ne']))
  have h_diff : ∀ k, valuation_scalar k 0 = z0 k := fun k => by simp [valuation_scalar, zero_pow (tan_101 k).ne', h_arg_6091 k]
  have h_loc_4759 : ∀ k, ∀ᶠ s in 𝓝 (0 : ℂ), AnalyticFieldExtensions_1.complex_differential_factor (valuation_scalar k s) = H k (s ^ e) := by
    intro k
    filter_upwards [(hT k).eventually (exi_115 k)] with s hs
    rw [← pow_mul, hq k] at hs
    exact hs
  have hIm : ∀ k, ∀ᶠ s in 𝓝 (0 : ℂ), 0 < (valuation_scalar k s).im := by
    intro k
    have h1 : ∀ᶠ w in 𝓝 (valuation_scalar k 0), 0 < w.im :=
      (EllipticFunctionArithmetic.A.LogarithmicDerivative.is_open_matrix_compatibility).mem_nhds (by rw [h_diff]; exact h_loc_8439 k)
    exact (h_analytic_29 k).continuousAt.tendsto.eventually h1
  obtain ⟨r, hr, h_loc_25084⟩ : ∃ r > 0, ∀ u ∈ Metric.ball (0 : ℂ) r, ∀ k, AnalyticAt ℂ (H k) u :=
    Metric.eventually_nhds_iff_ball.1
      (Filter.eventually_all.2 (fun k => (h_arg_3697 k).eventually_analyticAt))
  have h_loc_17561 : ∀ᶠ s in 𝓝 (0 : ℂ), s ^ e ∈ Metric.ball (0 : ℂ) r := by
    have h_loc_17865 : Tendsto (fun s : ℂ => s ^ e) (𝓝 0) (𝓝 0) := by
      have h1 := (continuous_pow e).tendsto (0 : ℂ)
      rwa [zero_pow he0.ne'] at h1
    exact h_loc_17865.eventually (Metric.ball_mem_nhds 0 hr)
  have szp_100 : ∀ᶠ s in 𝓝 (0 : ℂ), s ^ e ∈ Metric.ball (0 : ℂ) r ∧
      ∀ k, (AnalyticFieldExtensions_1.complex_differential_factor (valuation_scalar k s) = H k (s ^ e) ∧ 0 < (valuation_scalar k s).im ∧ AnalyticAt ℂ (valuation_scalar k) s) :=
    h_loc_17561.and (Filter.eventually_all.2 fun k =>
      (h_loc_4759 k).and ((hIm k).and (h_analytic_29 k).eventually_analyticAt))
  obtain ⟨δ, hδ, h_arg_6408⟩ := Metric.eventually_nhds_iff_ball.1 szp_100
  let ρ : ℝ := δ / 2
  have hρ : 0 < ρ := half_pos hδ
  have hball : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → ((ρ * t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hρ ht.1)]
    calc ρ * t < ρ * 1 := mul_lt_mul_of_pos_left ht.2 hρ
      _ = ρ := mul_one ρ
      _ < δ := half_lt_self hδ
  let z : Fin n → analytic_parameter_space → ℂ := fun k t => valuation_scalar k ((ρ * (t : ℝ) : ℝ) : ℂ)
  have hQ : ∀ (F : MvPolynomial (Fin n) com_109) (t : analytic_parameter_space),
      MvPolynomial.aeval (fun i => AnalyticFieldExtensions_1.complex_differential_factor (z i t)) F =
        MvPolynomial.aeval (fun k => H k (((ρ * (t : ℝ) : ℝ) : ℂ) ^ e)) F := by
    intro F t
    have h1 := h_arg_6408 _ (hball t t.2)
    have h2 : (fun i => AnalyticFieldExtensions_1.complex_differential_factor (z i t)) = fun k => H k (((ρ * (t : ℝ) : ℝ) : ℂ) ^ e) :=
      funext fun k => (h1.2 k).1
    rw [h2]
  refine ⟨z, fun k => ?_, fun k t => ((h_arg_6408 _ (hball t t.2)).2 k).2.1,
    fun F => ⟨fun hF => ?_, fun hF => ?_⟩, fun i hi => ?_, fun i hi i' hi' => ?_⟩
  · refine ⟨fun t : ℝ => valuation_scalar k ((ρ * t : ℝ) : ℂ), fun t ht => ?_, fun t => rfl⟩
    have h1 : AnalyticAt ℂ (valuation_scalar k) ((ρ * t : ℝ) : ℂ) := ((h_arg_6408 _ (hball t ht)).2 k).2.2
    have h2 : AnalyticAt ℝ (fun t : ℝ => ((ρ * t : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
    exact AnalyticAt.comp (g := valuation_scalar k) (f := fun t : ℝ => ((ρ * t : ℝ) : ℂ)) h1.restrictScalars h2
  · have hcont : ContinuousAt (fun u => MvPolynomial.aeval (fun k => H k u) F) 0 :=
      (analytic_at_aeval_1 H 0 (fun k => h_arg_3697 k) F).continuousAt
    let G : ℝ → ℂ := fun t => MvPolynomial.aeval (fun k => H k (((ρ * t : ℝ) : ℂ) ^ e)) F
    have combine_arithmetic_bounds : ContinuousAt (fun t : ℝ => ((ρ * t : ℝ) : ℂ) ^ e) 0 :=
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).pow e).continuousAt
    have h_loc_2407 : ((ρ * (0 : ℝ) : ℝ) : ℂ) ^ e = 0 := by simp [zero_pow he0.ne']
    have hco_100 : ContinuousAt G 0 := ContinuousAt.comp_of_eq (g := fun u => MvPolynomial.aeval (fun k => H k u) F)
      (f := fun t : ℝ => ((ρ * t : ℝ) : ℂ) ^ e) hcont combine_arithmetic_bounds h_loc_2407
    have hne_106 : G 0 = 0 := by
      have h1 : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := hco_100.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
        exact ((hQ F ⟨t, ht⟩).symm.trans (hF ⟨t, ht⟩)).symm
      exact tendsto_nhds_unique h1 h2
    have h3 : G 0 = MvPolynomial.aeval x0 F := by
      show MvPolynomial.aeval (fun k => H k (((ρ * (0 : ℝ) : ℝ) : ℂ) ^ e)) F = _
      rw [h_loc_2407]
      have h4 : (fun k => H k 0) = x0 := funext fun k => by rw [h_ne_zero_173 k, h_arg_411 k]
      rw [h4]
    rw [← h3]
    exact hne_106
  · have h_loc_18476 : (((fun u => MvPolynomial.aeval (fun k => H k u) F) : ℂ → ℂ) : period_function_space) =
        ((0 : ℂ → ℂ) : period_function_space) := by
      rw [period_evaluation_eq]
      have h1 : (fun k => ((H k : ℂ → ℂ) : period_function_space)) = fun k => ((Z k : Pol_101) : period_function_space) := by
        funext k
        rw [← period_function_coe_eq (Z k)]
        exact (Germ.coe_eq.2 (h_arg_3670 k)).symm
      rw [h1]
      have h2 := MvPolynomial.eval₂_comp_left Pol_101.subtype (complex_constant_hom_1.comp (algebraMap com_109 ℂ)) Z F
      rw [h_arg_5916 F hF, map_zero] at h2
      exact h2.symm
    have house_zero_2 : (fun u => MvPolynomial.aeval (fun k => H k u) F) =ᶠ[𝓝 0] (0 : ℂ → ℂ) :=
      Germ.coe_eq.1 h_loc_18476
    have han : AnalyticOnNhd ℂ (fun u => MvPolynomial.aeval (fun k => H k u) F)
        (Metric.ball 0 r) := fun u hu => analytic_at_aeval_1 H u (fun k => h_loc_25084 u hu k) F
    have h_loc_5482 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) r).isPreconnected (Metric.mem_ball_self hr) house_zero_2
    intro t
    rw [hQ F t]
    exact h_loc_5482 (h_arg_6408 _ (hball t t.2)).1
  · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩, ?_⟩
    show valuation_scalar i ((ρ * (1 / 2 : ℝ) : ℝ) : ℂ) ≠ valuation_scalar i ((ρ * (1 / 4 : ℝ) : ℝ) : ℂ)
    rw [h_loc_18991 i hi, h_loc_18991 i hi]
    intro h
    have h1 := add_left_cancel h
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at h1
    have h2 : (ρ * (1 / 4 : ℝ)) ^ e < (ρ * (1 / 2 : ℝ)) ^ e :=
      pow_lt_pow_left₀ (by nlinarith) (by positivity) he0.ne'
    linarith
  · refine ⟨z0 i - z0 i', fun t => ?_⟩
    show valuation_scalar i _ - valuation_scalar i' _ = _
    rw [h_loc_18991 i hi, h_loc_18991 i' hi']
    ring

end

end AnalyticFieldExtensions_1.Z.AnalyticExtensions

namespace AnalyticFieldExtensions_1.Z.AnalyticExtensions

theorem analytic_field_extension_bound : AnalyticFieldExtensions_1.Z.analytic_field_extension_principle := intermediate_field_polynomial_criterion_7 AnalyticFieldExtensions_1.Z.IntermediateFieldPolynomials_2.analytic_field_extension_criterion_1 AnalyticFieldExtensions_1.Z.IntermediateFieldPolynomials_2.analytic_field_extension_criterion

end AnalyticFieldExtensions_1.Z.AnalyticExtensions
