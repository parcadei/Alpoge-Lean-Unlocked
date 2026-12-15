module
public import P.LocalParameterSubring_M43865
public import P.FinitePlaceExtensionEstimate_M19255
public import P.ExistsUnitEvalOfUnitCoeff_M72765
public import P.AlgebraicSizeBound_M18711
public import P.ValuationEvalLeOneOfCoeffLeOne_M63029

public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_bound

open IsDedekindDomain NumberField

section arithmetic_dedekind_polynomial_condition
variable {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']

private lemma exists_dual_derivations_of_algebraic_independent [CharZero L'] {n : ℕ} (u : Fin n → K')
    (hu : AlgebraicIndependent L' u)
    (hfin : FiniteDimensional (IntermediateField.adjoin L' (Set.range u)) K') :
    ∃ D : Fin n → Derivation L' K' K', ∀ i k, D i (u k) = if i = k then 1 else 0 := by
  classical
  let P := MvPolynomial (Fin n) L'
  let Q := FractionRing P
  let F := IntermediateField.adjoin L' (Set.range u)
  let : Algebra Q F := (hu.aevalEquivField : Q →+* F).toAlgebra
  let : Algebra Q K' := ((algebraMap F K').comp (hu.aevalEquivField : Q →+* F)).toAlgebra
  let : Algebra P K' := ((algebraMap Q K').comp (algebraMap P Q)).toAlgebra
  have : IsScalarTower P Q K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Q F K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hPK (p : P) : algebraMap P K' p = MvPolynomial.aeval u p :=
    hu.aevalEquivField_algebraMap_apply_coe p
  have : IsScalarTower L' P K' := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hPK, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  have : Module.Finite Q F :=
    Module.Finite.of_surjective (Algebra.linearMap Q F) hu.aevalEquivField.surjective
  have : Module.Finite Q K' := Module.Finite.trans F K'
  have : CharZero Q := charZero_of_injective_algebraMap (algebraMap L' Q).injective
  have : Algebra.IsSeparable Q K' := inferInstance
  have : Algebra.FormallyEtale Q K' := Algebra.FormallyEtale.of_isSeparable Q K'
  have : Algebra.FormallyEtale P Q :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale P K' := Algebra.FormallyEtale.comp P Q K'
  let f : Fin n → TensorProduct P K' Ω[P⁄L'] →ₗ[K'] K' := fun i =>
    LinearMap.liftBaseChange K'
      ((Algebra.linearMap P K') ∘ₗ (KaehlerDifferential.mvPolynomialBasis L' (Fin n)).coord i)
  refine ⟨fun i => ((f i) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale L' P K').symm.toLinearMap).compDer
      (KaehlerDifferential.D L' K'), fun i k => ?_⟩
  have hu' : u k = algebraMap P K' (MvPolynomial.X k) := by rw [hPK, MvPolynomial.aeval_X]
  change f i ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale L' P K').symm
    (KaehlerDifferential.D L' K' (u k))) = _
  rw [hu', KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp only [f, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
    Module.Basis.coord_apply, Algebra.linearMap_apply]
  erw [KaehlerDifferential.mvPolynomialBasis_repr_D_X]
  rw [Finsupp.single_apply]
  by_cases h : i = k
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma derivation_extension_tower [CharZero L'] {n : ℕ} (u : Fin n → K')
    (hu : AlgebraicIndependent L' u)
    (hfin : FiniteDimensional (IntermediateField.adjoin L' (Set.range u)) K')
    {M : Type} [AddCommGroup M] [Module K' M] [Module L' M] [IsScalarTower L' K' M]
    (D₁ D₂ : Derivation L' K' M) (h : ∀ i, D₁ (u i) = D₂ (u i)) : D₁ = D₂ := by
  classical
  let P := MvPolynomial (Fin n) L'
  let Q := FractionRing P
  let F := IntermediateField.adjoin L' (Set.range u)
  let : Algebra Q F := (hu.aevalEquivField : Q →+* F).toAlgebra
  let : Algebra Q K' := ((algebraMap F K').comp (hu.aevalEquivField : Q →+* F)).toAlgebra
  let : Algebra P K' := ((algebraMap Q K').comp (algebraMap P Q)).toAlgebra
  have : IsScalarTower P Q K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Q F K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hPK (p : P) : algebraMap P K' p = MvPolynomial.aeval u p :=
    hu.aevalEquivField_algebraMap_apply_coe p
  have : Module.Finite Q F :=
    Module.Finite.of_surjective (Algebra.linearMap Q F) hu.aevalEquivField.surjective
  have : Module.Finite Q K' := Module.Finite.trans F K'
  have : CharZero Q := charZero_of_injective_algebraMap (algebraMap L' Q).injective
  have : Algebra.IsSeparable Q K' := inferInstance
  have : Algebra.FormallyEtale Q K' := Algebra.FormallyEtale.of_isSeparable Q K'
  have : Algebra.FormallyEtale P Q :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale P K' := Algebra.FormallyEtale.comp P Q K'
  set D := D₁ - D₂ with hD
  have hP : ∀ p : P, D (algebraMap P K' p) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [hPK, MvPolynomial.aeval_C]
      exact D.map_algebraMap a
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, Derivation.leibniz, hp, smul_zero, add_zero, hPK (MvPolynomial.X i),
        MvPolynomial.aeval_X]
      rw [hD, Derivation.sub_apply, h, sub_self, smul_zero]
  letI : Module P M := Module.compHom M (algebraMap P K')
  haveI : IsScalarTower P K' M := ⟨fun p x m => mul_smul (algebraMap P K' p) x m⟩
  let D' : Derivation P K' M :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun p x => by
        change D (algebraMap P K' p * x) = algebraMap P K' p • D x
        rw [Derivation.leibniz, hP, smul_zero, add_zero]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  ext x
  have hx : D x = 0 := by
    change D' x = 0
    rw [← Derivation.liftKaehlerDifferential_comp_D D',
      Subsingleton.elim (KaehlerDifferential.D P K' x) 0, map_zero]
  rw [hD, Derivation.sub_apply, sub_eq_zero] at hx
  exact hx

end arithmetic_dedekind_polynomial_condition

section ValuationRingParametrization
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

private lemma derivation_mem_of_mem_closure {R₀ : Type} [CommRing R₀] [Algebra R₀ K]
    (D : Derivation R₀ K K) {S : Set K} {T : Subring K} (hST : Subring.closure S ≤ T)
    (hS : ∀ s ∈ S, D s ∈ T) : ∀ x ∈ Subring.closure S, D x ∈ T := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS x hx
  | zero => rw [map_zero]; exact T.zero_mem
  | one => rw [Derivation.map_one_eq_zero]; exact T.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact T.neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact T.add_mem (T.mul_mem (hST hx') hy) (T.mul_mem (hST hy') hx)

private lemma aeval_mem_of_integral_coeffs (w : HeightOneSpectrum (𝓞 L)) {g : ℕ} (u : Fin g → K) (T : Subring K)
    (hc : local_prime_subset w ⊆ (T : Set K)) (hu : ∀ i, u i ∈ T) (p : MvPolynomial (Fin g) L)
    (hp : ∀ d, w.valuation L (p.coeff d) ≤ 1) : MvPolynomial.aeval u p ∈ T := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun d _ => mul_mem (hc ⟨_, hp d, rfl⟩) (prod_mem fun i _ => pow_mem (hu i) _)

private lemma is_fraction_ring_of_ratios (T : Subring K)
    (h : ∀ x : K, ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ x * s = r) : IsFractionRing T K := by
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, by rw [Subtype.ext hxy]⟩⟩
  · have hy : ((y : T) : K) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero y.2 (Subtype.ext h0)
    exact isUnit_iff_ne_zero.2 hy
  · obtain ⟨r, hr, s, hs, hs0, hrs⟩ := h z
    exact ⟨(⟨r, hr⟩, ⟨⟨s, hs⟩, mem_nonZeroDivisors_of_ne_zero fun h0 => hs0 (congrArg Subtype.val h0)⟩),
      hrs⟩

private lemma exists_fraction_add {T : Subring K} {x y : K} (hx : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ x * s = r)
    (hy : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ y * s = r) : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ (x + y) * s = r := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', h_ne_zero_1215, uniform_points_of_torsion_orbit_sum⟩ := hy
  refine ⟨r * s' + r' * s, T.add_mem (T.mul_mem hr hs') (T.mul_mem hr' hs), s * s', T.mul_mem hs hs',
    mul_ne_zero hs0 h_ne_zero_1215, ?_⟩
  rw [← hxs, ← uniform_points_of_torsion_orbit_sum]; ring

private lemma fraction_representation_mul {T : Subring K} {x y : K} (hx : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ x * s = r)
    (hy : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ y * s = r) : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ (x * y) * s = r := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', h_ne_zero_1215, uniform_points_of_torsion_orbit_sum⟩ := hy
  refine ⟨r * r', T.mul_mem hr hr', s * s', T.mul_mem hs hs', mul_ne_zero hs0 h_ne_zero_1215, ?_⟩
  rw [← hxs, ← uniform_points_of_torsion_orbit_sum]; ring

end ValuationRingParametrization

private lemma valuation_algebra_map_le_of_place_above {L E : Type} [Field L] [NumberField L] [Field E]
    [NumberField E] [Algebra L E] {w : HeightOneSpectrum (𝓞 L)} {h_mem_747 : HeightOneSpectrum (𝓞 E)}
    (h : IsAbovePlace_1 w h_mem_747) (c : L) :
    h_mem_747.valuation E (algebraMap L E c) ≤ 1 ↔ w.valuation L c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc' : algebraMap L E c ≠ 0 := (map_ne_zero _).2 hc
  have h' := h c⁻¹
  rw [map_inv₀, map_inv₀, map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 hc'),
    inv_lt_one₀ ((Valuation.pos_iff _).2 hc)] at h'
  rw [← not_lt, ← not_lt, h']

set_option maxHeartbeats 1000000 in
theorem dedekind_bound_of_factorization (hS : finite_place_extension_bound) (hU : dedekind_arithmetic_condition_81) (hC : dedekind_number_field_property_11)
    (hP : local_parameter_dedekind_factorization_condition) : dedekind_ideal_bound := by
  intro hLog h_arg_2418 L K _ _ _ _ g δ l w u hl h_loc_20566 _ halg hu hfin hδ szp_100
  classical
  set e := 2 * padicValNat l δ.factorial + 2 with he
  obtain ⟨D, hD⟩ := exists_dual_derivations_of_algebraic_independent u hu hfin
  obtain ⟨h, m, b, P, hh, h_le_3732, log_height_linear_family, h_loc_6280, hfr, hst⟩ := hS hLog L K g δ l w u D hl h_loc_20566 hu hfin hδ
    (fun i j => by rw [hD]; exact if_congr eq_comm rfl rfl)
  obtain ⟨E, _, h_mem_747, u₀, h_loc_11385, h_mem_1062, h_arg_13144, hsplit⟩ :=
    hU L g m w h P (AlgebraicClosure K) hh h_le_3732 fun k => (h_loc_6280 k).1
  haveI : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite ℚ L E
  obtain ⟨hcomp, hlo_136, h_mem_758, h_loc_16865, -⟩ := hC L K (AlgebraicClosure K) E g δ u halg hu hfin hδ
  set h_loc_23616 := IntermediateField.adjoin E (Set.range (algebraMap K (AlgebraicClosure K))) with h_loc_1907
  set φ : K →+* h_loc_23616 := (algebraMap K (AlgebraicClosure K)).codRestrict h_loc_23616
    (fun y => IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩) with hφ
  letI : Algebra K h_loc_23616 := φ.toAlgebra
  have h_loc_8339 : ∀ c : L, φ (algebraMap L K c) = algebraMap E h_loc_23616 (algebraMap L E c) :=
    fun c => RingHom.congr_fun hcomp.1 c
  have h_inj_167 : Function.Injective φ := φ.injective
  set h' := h.map (algebraMap L E) with h_arg_5729
  set P' := fun k => (P k).map (MvPolynomial.map (algebraMap L E)) with h_arg_1076
  have h_surj_15 : φ (MvPolynomial.aeval u h) = MvPolynomial.aeval (φ ∘ u) h' := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, hcomp.1, ← MvPolynomial.eval₂_map,
      ← MvPolynomial.aeval_def]
  have h_loc_16034 : (MvPolynomial.aeval (φ ∘ u)).toRingHom.comp (MvPolynomial.map (algebraMap L E)) =
      φ.comp (MvPolynomial.aeval u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C]
      exact (h_loc_8339 c).symm
    · intro i
      simp
  have h_loc_15554 : ∀ k, ((P' k).map (MvPolynomial.aeval (φ ∘ u)).toRingHom).eval (φ (b k)) = 0 := by
    intro k
    rw [h_arg_1076, Polynomial.map_map, h_loc_16034, Polynomial.eval_map, ← Polynomial.hom_eval₂,
      ← Polynomial.eval_map, (h_loc_6280 k).2.2, map_zero]
  have h_loc_4725 : ∀ d, h_mem_747.valuation E (h'.coeff d) ≤ 1 := fun d => by
    rw [h_arg_5729, MvPolynomial.coeff_map, valuation_algebra_map_le_of_place_above h_loc_11385]; exact hh d
  set R := local_parameter_subring h_mem_747 (φ ∘ u) (MvPolynomial.aeval (φ ∘ u) h') (φ ∘ b) with hR
  obtain ⟨ev, h_arg_11847, h_arg_6052, h_arg_8564⟩ := hP E h_loc_23616 g m h_mem_747 (φ ∘ u) h' (φ ∘ b) P' u₀ h_mem_758 h_loc_4725 h_mem_1062 h_arg_13144
    fun k => ⟨(h_loc_6280 k).1.map _, fun i d => by
      rw [h_arg_1076]
      simp only [Polynomial.coeff_map, MvPolynomial.coeff_map]
      rw [valuation_algebra_map_le_of_place_above h_loc_11385]; exact (h_loc_6280 k).2.1 i d, h_loc_15554 k, hsplit k⟩
  have constant_weight_filtration_membership : ∀ c : E, h_mem_747.valuation E c ≤ 1 → algebraMap E h_loc_23616 c ∈ R := fun c hc =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨c, hc, rfl⟩)))
  have polarized_comparison_mem_subgroup : ∀ i, φ (u i) ∈ R := fun i =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have mem_inv : (MvPolynomial.aeval (φ ∘ u) h')⁻¹ ∈ R :=
    Subring.subset_closure (Or.inl (Or.inr rfl))
  have permuted_entry_mem_differential_terms : ∀ k, φ (b k) ∈ R := fun k => Subring.subset_closure (Or.inr ⟨k, rfl⟩)
  have is_unit_of_matrix_base_change : local_parameter_subring w u (MvPolynomial.aeval u h) b ≤ R.comap φ := by
    refine Subring.closure_le.2 ?_
    rintro x (((⟨c, hc, rfl⟩ | ⟨i, rfl⟩) | hx) | ⟨k, rfl⟩)
    · change φ (algebraMap L K c) ∈ R
      rw [h_loc_8339]
      exact constant_weight_filtration_membership _ ((valuation_algebra_map_le_of_place_above h_loc_11385 c).2 hc)
    · exact polarized_comparison_mem_subgroup i
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      change φ (MvPolynomial.aeval u h)⁻¹ ∈ R
      rw [map_inv₀, h_surj_15]; exact mem_inv
    · exact permuted_entry_mem_differential_terms k
  obtain ⟨D₀, h_loc_8654⟩ := exists_dual_derivations_of_algebraic_independent (L' := E) (φ ∘ u) h_mem_758 h_loc_16865
  haveI : IsScalarTower L K h_loc_23616 := IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply L K (AlgebraicClosure K) c
  have h_loc_2985 : ∀ j x, D₀ j (φ x) = φ (D j x) := by
    intro j x
    have := derivation_extension_tower u hu hfin
      (((D₀ j).restrictScalars L).compAlgebraMap K) ((Algebra.linearMap K h_loc_23616).compDer (D j))
      (fun i => by
        change D₀ j (φ (u i)) = φ (D j (u i))
        rw [show φ (u i) = (φ ∘ u) i from rfl, h_loc_8654, hD]
        split_ifs <;> simp)
    exact congrArg (fun d : Derivation L K h_loc_23616 => d x) this
  set D' : Fin g → Derivation E h_loc_23616 h_loc_23616 := fun j => ((l : h_loc_23616) ^ e) • D₀ j with hD'
  have h_loc_23085 : ∀ i j, D' j (φ (u i)) = if i = j then (l : h_loc_23616) ^ e else 0 := by
    intro i j
    rw [hD', Derivation.smul_apply, show φ (u i) = (φ ∘ u) i from rfl, h_loc_8654, smul_eq_mul]
    split_ifs with h1 h2 h2
    · rw [mul_one]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [mul_zero]
  have h_mem_1057 : ∀ j i, D' j (φ (u i)) ∈ R := by
    intro j i
    rw [h_loc_23085]
    split_ifs
    · exact pow_mem (natCast_mem R l) e
    · exact R.zero_mem
  have h_loc_16414 : ∀ j (c : E), D' j (algebraMap E h_loc_23616 c) = 0 := fun j c => (D' j).map_algebraMap c
  have h_loc_5334 : Subring.closure (local_prime_subset h_mem_747 ∪ Set.range (φ ∘ u)) ≤ R := by
    refine Subring.closure_le.2 ?_
    rintro x (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · exact constant_weight_filtration_membership c hc
    · exact polarized_comparison_mem_subgroup i
  have h_mem_2222 : MvPolynomial.aeval (φ ∘ u) h' ∈
      Subring.closure (local_prime_subset h_mem_747 ∪ Set.range (φ ∘ u)) :=
    aeval_mem_of_integral_coeffs h_mem_747 (φ ∘ u) _ (fun x hx => Subring.subset_closure (Or.inl hx))
      (fun i => Subring.subset_closure (Or.inr ⟨i, rfl⟩)) h' h_loc_4725
  have h_loc_9197 : ∀ j, ∀ r ∈ R, D' j r ∈ R := by
    intro j
    refine derivation_mem_of_mem_closure (D' j) le_rfl ?_
    rintro x (((⟨c, hc, rfl⟩ | ⟨i, rfl⟩) | hx) | ⟨k, rfl⟩)
    · rw [h_loc_16414]; exact R.zero_mem
    · exact h_mem_1057 j i
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [Derivation.leibniz_inv, smul_eq_mul]
      refine R.mul_mem (R.neg_mem (pow_mem mem_inv 2)) ?_
      refine derivation_mem_of_mem_closure (D' j) h_loc_5334 ?_ _ h_mem_2222
      rintro y (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
      · rw [h_loc_16414]; exact R.zero_mem
      · exact h_mem_1057 j i
    · change D' j (φ (b k)) ∈ R
      rw [hD', Derivation.smul_apply, h_loc_2985, smul_eq_mul,
        show ((l : h_loc_23616) ^ e) = φ ((l : K) ^ e) by rw [map_pow, map_natCast], ← map_mul]
      exact is_unit_of_matrix_base_change (hst j k)
  have h_loc_19293 : ∀ x : h_loc_23616, ∃ r ∈ R, ∃ s ∈ R, s ≠ 0 ∧ x * s = r := by
    intro x
    obtain ⟨n, c, y, rfl⟩ := hlo_136 x
    refine Finset.sum_induction _ (fun x : h_loc_23616 => ∃ r ∈ R, ∃ s ∈ R, s ≠ 0 ∧ x * s = r)
      (fun _ _ => exists_fraction_add) ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, by rw [zero_mul]⟩ ?_
    intro i _
    refine fraction_representation_mul ?_ ?_
    · obtain ⟨a, d, hd, h_arg_11224⟩ := IsFractionRing.div_surjective (A := 𝓞 E) (c i)
      have has_matrix_derivative_at_ratio : algebraMap (𝓞 E) E d ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).2 (nonZeroDivisors.ne_zero hd)
      refine ⟨algebraMap E h_loc_23616 (algebraMap (𝓞 E) E a), constant_weight_filtration_membership _ (h_mem_747.valuation_le_one a),
        algebraMap E h_loc_23616 (algebraMap (𝓞 E) E d), constant_weight_filtration_membership _ (h_mem_747.valuation_le_one d),
        (map_ne_zero _).2 has_matrix_derivative_at_ratio, ?_⟩
      rw [← h_arg_11224, ← map_mul, div_mul_cancel₀ _ has_matrix_derivative_at_ratio]
    · obtain ⟨r, hr, s, hs, hs0, hrs⟩ := hfr (y i)
      exact ⟨φ r, is_unit_of_matrix_base_change hr, φ s, is_unit_of_matrix_base_change hs, (map_ne_zero _).2 hs0, by rw [← map_mul, hrs]⟩
  have h_loc_1640 : (l : 𝓞 E) ∈ h_mem_747.asIdeal := by
    have h1 : w.valuation L (l : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 h_loc_20566
    have h2 := (h_loc_11385 (l : L)).2 h1
    rw [map_natCast] at h2
    exact (h_mem_747.valuation_lt_one_iff_mem (K := E) (l : 𝓞 E)).1 (by simpa using h2)
  let u' : Fin g → R := fun i => ⟨φ (u i), polarized_comparison_mem_subgroup i⟩
  obtain ⟨O, hO⟩ := h_arg_2418 E h_loc_23616 g l e h_mem_747 R u' D' ev hl h_loc_1640 h_mem_758 (is_fraction_ring_of_ratios R h_loc_19293)
    h_loc_16865 (fun c hc => ⟨constant_weight_filtration_membership c hc, h_arg_11847 c hc _⟩) h_arg_8564 (fun i j => h_loc_23085 i j) h_loc_9197
  refine szp_100 E h_loc_23616 h_mem_747 hcomp h_loc_11385 ⟨fun i => ev (u' i), O, fun i => h_arg_8564 _, ?_⟩
  convert hO using 3
  rw [he]
  push_cast
  ring

end w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_bound

namespace w_arith.AbelianHeights_1.Neron_1

public theorem dedekind_ideal_bound_holds : dedekind_ideal_bound :=
  dedekind_ideal_bound.dedekind_bound_of_factorization dedekind_ideal_bound.finite_place_extension_estimate_1 dedekind_ideal_bound.height_one_place_bound_1
    dedekind_ideal_bound.linear_disjoint_extension_criterion dedekind_ideal_bound.dedekind_factorization_criterion

end w_arith.AbelianHeights_1.Neron_1
