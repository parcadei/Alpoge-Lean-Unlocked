import P.EtaleCoordinateChart_M09024
import P.DerivationVanishesOnBaseField_M11986

namespace w_arith.V.SchemeSetting_1

open MvPolynomial Module

def hypersurface_field_bound : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : HomogeneousPrimeIdeal k) (n : ℕ), IsGeneralType_1 k V.coordinate_field_of_two_families n →
    ∃ (θ : k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (m : ℕ) (T : Fin n → Fin (V.M + 1))
      (f : Fin (n + 1) → V.coordinate_field_of_two_families) (g₀ : ℕ), ∀ g, g₀ ≤ g →
      let w := derivation_minor_term V θ hb
      let t := fun l => w (some (T l))
      IntermediateField.adjoin ℚ {θ} = ⊤ ∧ V.M + m ≤ g ∧ AlgebraicIndependent ℚ t ∧ (∀ o, EffectiveForm_1.Alg_102 g t (w o)) ∧
        (∀ i, EffectiveForm_1.Quo_100 g w (f i)) ∧ BigDivisorial_1 k m t f

private theorem effective_form_bounded_mono_1 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : EffectiveForm_1.Bounded_1 g P) : EffectiveForm_1.Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem alg_of_size_mono_2 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : EffectiveForm_1.Alg_102 g y x) : EffectiveForm_1.Alg_102 g' y x := by
  obtain ⟨H, hH, hB, he⟩ := hx
  exact ⟨H, hH, effective_form_bounded_mono_1 h hB, he⟩

private theorem quot_of_size_mono_1 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : g ≤ g') (hx : EffectiveForm_1.Quo_100 g w x) : EffectiveForm_1.Quo_100 g' w x := by
  obtain ⟨a, c, ha, hc, eva_108, he⟩ := hx
  exact ⟨a, c, effective_form_bounded_mono_1 h ha, effective_form_bounded_mono_1 h hc, eva_108, he⟩

private theorem exists_bounded_coordinate_polynomial {σ : Type} (P : MvPolynomial σ ℤ) : ∃ g, EffectiveForm_1.Bounded_1 g P := by
  refine ⟨P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs, le_self_add, ?_⟩
  exact (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self).le

private theorem geometric_bound_ne_zero_of_var_not_mem {k : Type} [Field k] (V : HomogeneousPrimeIdeal k) {j : Fin (V.M + 1)}
    (hj : X j ∉ V.ideal) : V.exists_geometric_bound_of_generators j ≠ 0 := by
  rw [HomogeneousPrimeIdeal.exists_geometric_bound_of_generators, Ne, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  exact hj

private theorem adjoin_affine_minors_eq_top {k : Type} [Field k] (V : HomogeneousPrimeIdeal k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    IntermediateField.adjoin k (Set.range fun i => derivation_minor_term V θ hb (some i)) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  set L := IntermediateField.adjoin k (Set.range fun i => derivation_minor_term V θ hb (some i))
  have hS : V.coordinate_field_of_two_families ≤ L.map V.coordinate_field_of_two_families.val := by
    change IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.exists_geometric_bound_of_generators i / V.exists_geometric_bound_of_generators j} ≤ _
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, j, hj, rfl⟩
    have h1 : derivation_minor_term V θ hb (some i) ∈ L := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    have h2 : derivation_minor_term V θ hb (some j) ∈ L := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
    refine ⟨derivation_minor_term V θ hb (some i) / derivation_minor_term V θ hb (some j), L.div_mem h1 h2, ?_⟩
    have analytic_polynomial_condition_of_special_linear := geometric_bound_ne_zero_of_var_not_mem V hb
    have hj0 := geometric_bound_ne_zero_of_var_not_mem V hj
    simp only [map_div₀]
    change (V.exists_geometric_bound_of_generators i / V.exists_geometric_bound_of_generators b) / (V.exists_geometric_bound_of_generators j / V.exists_geometric_bound_of_generators b) = V.exists_geometric_bound_of_generators i / V.exists_geometric_bound_of_generators j
    field_simp
  obtain ⟨z, hz, hzy⟩ := hS y.2
  rwa [show z = y from Subtype.ext hzy] at hz

private theorem exists_minor_transcendence_basis {k : Type} [Field k] (V : HomogeneousPrimeIdeal k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) {n : ℕ} (hn : HasTrdeg_1 k V.coordinate_field_of_two_families n) :
    ∃ T : Fin n → Fin (V.M + 1),
      IsTranscendenceBasis k fun l => derivation_minor_term V θ hb (some (T l)) := by
  obtain ⟨s, hs⟩ := hn
  set r : Fin (V.M + 1) → V.coordinate_field_of_two_families := fun i => derivation_minor_term V θ hb (some i)
  have hadj := adjoin_affine_minors_eq_top V θ hb
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range r)) V.coordinate_field_of_two_families :=
    ⟨fun x => by
      have hx : x ∈ IntermediateField.adjoin k (Set.range r) := by
        rw [hadj]; exact IntermediateField.mem_top
      exact isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range r))⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range r)) V.coordinate_field_of_two_families :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp halg
  have : FaithfulSMul k V.coordinate_field_of_two_families :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k _).injective
  obtain ⟨u, nonvanishing_on_closed_ball_of_preconnected, hu⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range r)
  have hcard : Cardinal.mk u = Cardinal.mk (Fin n) := hu.cardinalMk_eq hs
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  have hmem : ∀ l, ∃ i, r i = (e.symm l : V.coordinate_field_of_two_families) := fun l => nonvanishing_on_closed_ball_of_preconnected (e.symm l).2
  choose T hT using hmem
  refine ⟨T, ?_⟩
  have heq : (fun l => derivation_minor_term V θ hb (some (T l))) =
      (Subtype.val : u → V.coordinate_field_of_two_families) ∘ e.symm :=
    funext fun l => hT l
  rw [heq]
  exact (isTranscendenceBasis_equiv e.symm).mpr hu

private theorem algebra_map_mem_of_primitive_element {k K : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Algebra k K] {θ : k} (h : IntermediateField.adjoin ℚ {θ} = ⊤)
    (T : Subalgebra ℚ K) (hθ : algebraMap k K θ ∈ T) (a : k) : algebraMap k K a ∈ T := by
  have ha : a ∈ Algebra.adjoin ℚ {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral θ).isAlgebraic, h]
    exact IntermediateField.mem_top
  have hm : algebraMap k K a ∈ (Algebra.adjoin ℚ {θ}).map (algebraMap k K).toRatAlgHom :=
    ⟨a, ha, rfl⟩
  rw [AlgHom.map_adjoin, Set.image_singleton] at hm
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hθ) hm

private theorem adjoin_minors_rat_eq_top {k : Type} [Field k] [NumberField k] (V : HomogeneousPrimeIdeal k) {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    IntermediateField.adjoin ℚ (Set.range (derivation_minor_term V θ hb)) = ⊤ := by
  set L := IntermediateField.adjoin ℚ (Set.range (derivation_minor_term V θ hb))
  have h_mem_679 : algebraMap k V.coordinate_field_of_two_families θ ∈ L.toSubalgebra :=
    IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have hk : ∀ a : k, algebraMap k V.coordinate_field_of_two_families a ∈ L := fun a =>
    algebra_map_mem_of_primitive_element hθ L.toSubalgebra h_mem_679 a
  let L' : IntermediateField k V.coordinate_field_of_two_families := L.toSubfield.toIntermediateField hk
  have hle : IntermediateField.adjoin k (Set.range fun i => derivation_minor_term V θ hb (some i)) ≤ L' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.subset_adjoin _ _ ⟨some i, rfl⟩ : derivation_minor_term V θ hb (some i) ∈ L)
  rw [adjoin_affine_minors_eq_top] at hle
  rw [eq_top_iff]
  intro y _
  exact hle (IntermediateField.mem_top (x := y))

private theorem exists_quotient_of_adjoin_eq_top {K τ : Type} [Field K] [CharZero K] (w : τ → K)
    (hw : IntermediateField.adjoin ℚ (Set.range w) = ⊤) (y : K) : ∃ g, EffectiveForm_1.Quo_100 g w y := by
  let S : IntermediateField ℚ K :=
    { carrier := {y | ∃ a c : MvPolynomial τ ℤ, aeval w c ≠ 0 ∧ aeval w c * y = aeval w a}
      mul_mem' := by
        rintro x z ⟨a, c, hc, hx⟩ ⟨a', c', hc', hz⟩
        refine ⟨a * a', c * c', by rw [map_mul]; exact mul_ne_zero hc hc', ?_⟩
        rw [map_mul, map_mul, ← hx, ← hz]
        ring
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro x z ⟨a, c, hc, hx⟩ ⟨a', c', hc', hz⟩
        refine ⟨a * c' + a' * c, c * c', by rw [map_mul]; exact mul_ne_zero hc hc', ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hz]
        ring
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      algebraMap_mem' := by
        intro q
        have hd : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        refine ⟨C q.num, C (q.den : ℤ), by simp [hd], ?_⟩
        rw [eq_ratCast, Rat.cast_def]
        have hC : aeval w (C (q.den : ℤ)) = (q.den : K) := by simp
        have hN : aeval w (C q.num) = (q.num : K) := by simp
        rw [hC, hN]
        field_simp
      inv_mem' := by
        rintro x ⟨a, c, hc, hx⟩
        by_cases h0 : x = 0
        · exact ⟨0, 1, by simp, by simp [h0]⟩
        · refine ⟨c, a, ?_, ?_⟩
          · rw [← hx]; exact mul_ne_zero hc h0
          · rw [← hx]; field_simp }
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤ S :=
    IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨i, rfl⟩
      exact ⟨X i, 1, by simp, by simp⟩)
  rw [hw] at hle
  obtain ⟨a, c, hc, hy⟩ := hle (IntermediateField.mem_top (x := y))
  obtain ⟨ga, hga⟩ := exists_bounded_coordinate_polynomial a
  obtain ⟨gc, mem_bot_of_is_algebraic⟩ := exists_bounded_coordinate_polynomial c
  exact ⟨ga + gc, a, c, effective_form_bounded_mono_1 (Nat.le_add_right _ _) hga,
    effective_form_bounded_mono_1 (Nat.le_add_left _ _) mem_bot_of_is_algebraic, hc, hy⟩

private theorem exists_alg_of_size_of_basis {K : Type} [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) (y : K) : ∃ g, EffectiveForm_1.Alg_102 g t y := by
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim y t := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, trace_bound_of_entry_bounds⟩
    exact trace_bound_of_entry_bounds (ht.isAlgebraic.isAlgebraic _)
  have int_109 : ¬ AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim y t := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact hQ (h.extendScalars ℚ)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at int_109
  push Not at int_109
  obtain ⟨H, hH, h_ne_zero_173⟩ := int_109
  obtain ⟨g, hg⟩ := exists_bounded_coordinate_polynomial H
  exact ⟨g, H, h_ne_zero_173, hg, hH⟩

private theorem transcendence_basis_polynomial_algebra (K : Type) [Field K] [CharZero K] {n : ℕ}
    (T : Fin n → K) (hT : IsTranscendenceBasis ℚ T) :
    letI : Algebra (MvPolynomial (Fin n) ℚ) K :=
      (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
    Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) K := by
  let _ : Algebra (MvPolynomial (Fin n) ℚ) K :=
    (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
  refine ⟨fun x => ?_⟩
  have hS := hT.isAlgebraic
  rw [Algebra.adjoin_range_eq_range_aeval] at hS
  obtain ⟨p, hp0, hpx⟩ := hS.isAlgebraic x
  have hsurj : Function.Surjective (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).rangeRestrict :=
    AlgHom.rangeRestrict_surjective _
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).1
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun k => hsurj (p.coeff k))
  refine ⟨q, fun h => hp0 (by rw [← hq, h, Polynomial.map_zero]), ?_⟩
  have hcomp : (algebraMap (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).range K).comp
      ((aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).rangeRestrict : MvPolynomial (Fin n) ℚ →+* _) =
      algebraMap (MvPolynomial (Fin n) ℚ) K := rfl
  rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.eval₂_map]
  erw [hq]
  rw [← Polynomial.aeval_def, hpx]

private theorem differential_basis_of_unit_det (K : Type) [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) : ∃ aev_100 : Basis (Fin n) K (Derivation ℚ K K),
      (Matrix.of fun i j => aev_100 j (t i)) = 1 := by
  let _ : Algebra (MvPolynomial (Fin n) ℚ) K :=
    (aeval t : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
  have is_unit_of_matrix_base_change : ∀ p, algebraMap (MvPolynomial (Fin n) ℚ) K p = aeval t p := fun _ => rfl
  have _ : IsScalarTower ℚ (MvPolynomial (Fin n) ℚ) K := IsScalarTower.of_algebraMap_eq fun r => by
    rw [is_unit_of_matrix_base_change, MvPolynomial.algebraMap_eq, aeval_C]
  have _ : FaithfulSMul (MvPolynomial (Fin n) ℚ) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 ht.1
  have _ : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) K :=
    transcendence_basis_polynomial_algebra K t ht
  let _ : Algebra (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    FractionRing.liftAlgebra (MvPolynomial (Fin n) ℚ) K
  have _ : IsScalarTower (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    FractionRing.isScalarTower_liftAlgebra (MvPolynomial (Fin n) ℚ) K
  have _ : CharZero (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    (algebraMap (FractionRing (MvPolynomial (Fin n) ℚ)) K).charZero
  have _ : Algebra.IsAlgebraic (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    Algebra.IsAlgebraic.extendScalars
      (IsFractionRing.injective (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)))
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial (Fin n) ℚ))
  have _ : Algebra.FormallyEtale (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) ℚ) K :=
    Algebra.FormallyEtale.comp (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) K
  let hbc := KaehlerDifferential.isBaseChange_of_formallyEtale ℚ (MvPolynomial (Fin n) ℚ) K
  let b := hbc.basis (KaehlerDifferential.mvPolynomialBasis ℚ (Fin n))
  have h_le_7290 : ∀ i, KaehlerDifferential.mvPolynomialBasis ℚ (Fin n) i =
      KaehlerDifferential.D ℚ (MvPolynomial (Fin n) ℚ) (X i) := fun i =>
    Basis.apply_eq_iff.2 (KaehlerDifferential.mvPolynomialBasis_repr_D_X ℚ (Fin n) i)
  have hb : ∀ i, b i = KaehlerDifferential.D ℚ K (t i) := by
    intro i
    rw [IsBaseChange.basis_apply, h_le_7290, KaehlerDifferential.map_D, is_unit_of_matrix_base_change, aeval_X]
  refine ⟨b.dualBasis.map (KaehlerDifferential.linearMapEquivDerivation ℚ K), ?_⟩
  ext i j
  rw [Matrix.of_apply, Basis.map_apply, KaehlerDifferential.linearMapEquivDerivation_apply_apply,
    ← hb, Basis.dualBasis_apply_self, Matrix.one_apply]

private theorem regular_independent_pluriform_bound {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] {n m : ℕ} (t : Fin n → K) (ht : IsTranscendenceBasis ℚ t)
    (ω : Fin (n + 1) → PluriForm_1 k K n m) (hω : IndependentRatios_1 k n m ω)
    (hreg : ∀ i (O : ValuationSubring K), IsDivisorial_1 k n O →
      IsRegularOn_1 k n m (O : Set K) (ω i)) :
    ∃ f : Fin (n + 1) → K, BigDivisorial_1 k m t f := by
  obtain ⟨aev_100, has_deriv_at_radial_eval⟩ := differential_basis_of_unit_det K t ht
  obtain ⟨ev, hinj, exi_115⟩ := bombieri_lang_conjecture_holds_2 k K n m aev_100
  have hε : ev (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_1 k n t : PluriForm_1 k K n m) = 1 := by
    rw [exi_115 (fun _ => t), has_deriv_at_radial_eval]
    simp
  refine ⟨fun i => ev (ω i), ?_⟩
  have h_loc_10146 : (fun i => ev (ω i) •
      (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_1 k n t : PluriForm_1 k K n m)) = ω :=
    funext fun i => hinj (by rw [map_smul, hε, smul_eq_mul, mul_one])
  change IndependentRatios_1 k n m (fun i => ev (ω i) •
      (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_1 k n t : PluriForm_1 k K n m)) ∧ _
  rw [h_loc_10146]
  exact ⟨hω, hreg⟩

theorem hypersurface_field_bound_holds : hypersurface_field_bound := by
  intro k _ _ V n hgt
  obtain ⟨h_loc_10579, m, ω, hω, hreg⟩ := hgt
  obtain ⟨b, hb⟩ := V.relevant
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ k
  obtain ⟨T, hT⟩ := exists_minor_transcendence_basis V θ hb h_loc_10579
  have : IsScalarTower ℚ k V.coordinate_field_of_two_families :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h_mem_229 : IsTranscendenceBasis ℚ fun l => derivation_minor_term V θ hb (some (T l)) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 hT
  obtain ⟨f, hf⟩ := regular_independent_pluriform_bound _ h_mem_229 ω hω hreg
  have hgen := adjoin_minors_rat_eq_top V hθ hb
  choose ga hga using fun o => exists_alg_of_size_of_basis _ h_mem_229 (derivation_minor_term V θ hb o)
  choose invariant_eq_prod_one_sub_sq hgf using fun i => exists_quotient_of_adjoin_eq_top (derivation_minor_term V θ hb) hgen (f i)
  have h_loc_21574 : ∀ o, ga o ≤ ∑ o, ga o := fun o =>
    Finset.single_le_sum (f := ga) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
  have h_le_7744 : ∀ i, invariant_eq_prod_one_sub_sq i ≤ ∑ i, invariant_eq_prod_one_sub_sq i := fun i =>
    Finset.single_le_sum (f := invariant_eq_prod_one_sub_sq) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact ⟨θ, b, hb, m, T, f, V.M + m + ∑ o, ga o + ∑ i, invariant_eq_prod_one_sub_sq i, fun g hg => ⟨hθ, by omega, h_mem_229.1,
    fun o => alg_of_size_mono_2 (by have := h_loc_21574 o; omega) (hga o),
    fun i => quot_of_size_mono_1 (by have := h_le_7744 i; omega) (hgf i), hf⟩⟩

end w_arith.V.SchemeSetting_1
