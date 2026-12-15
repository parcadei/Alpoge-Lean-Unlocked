module
public import P.SpecializedSeriesCoefficients_M63656

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

private lemma point_val_eq_map {L F : Type} [Field L] [Field F] (z : FieldValuedPoint L F) (a : z.A) :
    z.val a = z.φ a := by
  unfold FieldValuedPoint.val
  split_ifs with h
  · rfl
  · exact absurd a.2 h

private lemma eval_map_subtype_eq {F L E σ : Type} [Field F] [Field L] [Field E]
    [Algebra F E] (z : FieldValuedPoint L F) (v : σ → E) (p : MvPolynomial σ z.A) :
    MvPolynomial.aeval v (projective_functional z (MvPolynomial.map z.A.subtype p)) =
      MvPolynomial.eval₂ ((algebraMap F E).comp z.φ) v p := by
  rw [projective_functional, MvPolynomial.support_map_of_injective _ Subtype.val_injective, map_sum,
    MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.coeff_map]
  erw [point_val_eq_map z]
  rfl

private lemma map_power_series_derivative {R R' : Type} [CommSemiring R] [CommSemiring R'] (φ : R →+* R')
    (g : PowerSeries R) :
    PowerSeries.map φ (PowerSeries.derivative (R := R) g) =
      PowerSeries.derivative (R := R') (PowerSeries.map φ g) := by
  ext n
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]

private lemma finite_derivation_apply {k L ι : Type} [Field k] [Field L] [Algebra k L]
    (d : ι → Derivation k L L) (s : Finset ι) (f : L) :
    (∑ j ∈ s, d j) f = ∑ j ∈ s, d j f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, ih]

section Flow
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : Med_100 F K}
  {y : K} {H : ℝ} {q : 𝓑.sta_100 → poi_100 F K} {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ Empty)}
  {z : FieldValuedPoint P.L F}

private lemma standard_monomial_mem_1 {j : 𝓑.sta_100} (hq : Int_103 𝓑 y H (q j)) (b : 𝓑.sta_100) :
    𝓑.s b ∈ (q j).1 := by
  have ht := (hq.2.2 𝓑.t (Or.inl rfl)).1
  have hd := (hq.2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  exact mul_mem (pow_mem ht _) hd

private lemma integral_curve_mem (hq : ∀ j, Int_103 𝓑 y H (q j)) (hn : Moc_102 𝓑 q)
    (hz : CompatiblePointEvaluation P z (Sum.elim q Empty.elim)) (a : 𝓑.sta_100) {f : P.L} (hf : f ∈ z.A) :
    exists_integral_curve_on_compact P a f ∈ z.A := by
  have hmem : ∀ j b, P.x (.inl j) (𝓑.s b) ∈ z.A ∧
      z.val (P.x (.inl j) (𝓑.s b)) = value_1 (q j) (𝓑.s b) :=
    fun j b => hz.mem (.inl j) _ (standard_monomial_mem_1 (hq j) b)
  let tensor_action_measure_and_linearity : Matrix 𝓑.sta_100 𝓑.sta_100 z.A := Matrix.of fun j b => ⟨_, (hmem j b).1⟩
  have hM : (Matrix.of fun j b => exi_110 P (.inl j) b) = z.A.subtype.mapMatrix tensor_action_measure_and_linearity := by
    ext j b
    rfl
  have dif_105 : (Matrix.of fun j b => exi_110 P (.inl j) b).det = (tensor_action_measure_and_linearity.det : P.L) := by
    rw [hM, ← RingHom.map_det]
    rfl
  have com_102 : z.val (tensor_action_measure_and_linearity.det : P.L) ≠ 0 := by
    rw [point_val_eq_map, RingHom.map_det]
    convert hn.2.2 using 2
    ext j b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, tensor_action_measure_and_linearity]
    rw [← point_val_eq_map z]
    exact (hmem j b).2
  have hinv : ((tensor_action_measure_and_linearity.det : P.L))⁻¹ ∈ z.A := hz.inv _ tensor_action_measure_and_linearity.det.2 com_102
  have hentry : ∀ a' j, (Matrix.of fun j b => exi_110 P (.inl j) b)⁻¹ a' j ∈ z.A := by
    intro a' j
    rw [Matrix.inv_def, dif_105, Ring.inverse_eq_inv', hM, ← RingHom.map_adjugate]
    exact mul_mem hinv (tensor_action_measure_and_linearity.adjugate a' j).2
  rw [exists_integral_curve_on_compact, finite_derivation_apply]
  refine sum_mem fun j _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  exact mul_mem (hentry a j) (hz.der_100 _ f hf)

private abbrev point_polynomial_subring (z : FieldValuedPoint P.L F) : Subring (MvPolynomial 𝓑.sta_100 P.L) :=
  (MvPolynomial.map (σ := 𝓑.sta_100) z.A.subtype).range

omit [NumberField F] in
private lemma coeff_mem_point_ring {p : MvPolynomial 𝓑.sta_100 P.L} (hp : p ∈ point_polynomial_subring z)
    (β : 𝓑.sta_100 →₀ ℕ) : p.coeff β ∈ z.A := by
  obtain ⟨r, rfl⟩ := hp
  rw [MvPolynomial.coeff_map]
  exact (r.coeff β).2

omit [NumberField F] in
private lemma constant_mem_polynomial_subalgebra {c : P.L} (hc : c ∈ z.A) :
    (MvPolynomial.C c : MvPolynomial 𝓑.sta_100 P.L) ∈ point_polynomial_subring z :=
  ⟨MvPolynomial.C ⟨c, hc⟩, by rw [MvPolynomial.map_C]; rfl⟩

private lemma transform_mem_map_range (hq : ∀ j, Int_103 𝓑 y H (q j)) (hn : Moc_102 𝓑 q)
    (hz : CompatiblePointEvaluation P z (Sum.elim q Empty.elim)) {p : MvPolynomial 𝓑.sta_100 P.L}
    (hp : p ∈ point_polynomial_subring z) : standard_monomial_polynomial P p ∈ point_polynomial_subring z := by
  rw [standard_monomial_polynomial]
  refine sum_mem fun a _ => mul_mem ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩ ?_
  refine sum_mem fun β _ => ?_
  have hc := integral_curve_mem hq hn hz a (coeff_mem_point_ring hp β)
  exact ⟨MvPolynomial.monomial β ⟨_, hc⟩, by rw [MvPolynomial.map_monomial]; rfl⟩

private lemma elimination_bound_of_support (hq : ∀ j, Int_103 𝓑 y H (q j)) (hn : Moc_102 𝓑 q)
    (hz : CompatiblePointEvaluation P z (Sum.elim q Empty.elim)) {f : P.L} (hf : f ∈ z.A) (m : ℕ) :
    transform_polynomial_atlas P f m ∈ point_polynomial_subring z := by
  have h_loc_11490 : ∀ n, (standard_monomial_polynomial P)^[n] (MvPolynomial.C f) ∈ point_polynomial_subring z := by
    intro n
    induction n with
    | zero => exact constant_mem_polynomial_subalgebra hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact transform_mem_map_range hq hn hz ih
  have hfac : ((m.factorial : P.L))⁻¹ ∈ z.A := by
    have h := (hz.const ((m.factorial : F))⁻¹).1
    rwa [map_inv₀, map_natCast] at h
  rw [transform_polynomial_atlas, MvPolynomial.smul_eq_C_mul]
  exact mul_mem (constant_mem_polynomial_subalgebra hfac) (h_loc_11490 m)

private lemma exists_descended_action (hq : ∀ j, Int_103 𝓑 y H (q j)) (hn : Moc_102 𝓑 q)
    (hz : CompatiblePointEvaluation P z (Sum.elim q Empty.elim))
    (T : P.L →+* PowerSeries (MvPolynomial 𝓑.sta_100 P.L))
    (hT : ∀ f m, PowerSeries.coeff m (T f) = transform_polynomial_atlas P f m) :
    ∃ T' : z.A →+* PowerSeries (MvPolynomial 𝓑.sta_100 z.A), ∀ f : z.A,
      PowerSeries.map (MvPolynomial.map z.A.subtype) (T' f) = T f := by
  classical
  set Φ : PowerSeries (MvPolynomial 𝓑.sta_100 z.A) →+* PowerSeries (MvPolynomial 𝓑.sta_100 P.L) :=
    PowerSeries.map (MvPolynomial.map z.A.subtype)
  have hinj : Function.Injective Φ :=
    PowerSeries.map_injective _ (MvPolynomial.map_injective _ Subtype.val_injective)
  have hrange : ∀ f : z.A, (T.comp z.A.subtype) f ∈ Φ.range := by
    intro f
    have hm : ∀ m, transform_polynomial_atlas P f m ∈ point_polynomial_subring z := elimination_bound_of_support hq hn hz f.2
    refine ⟨PowerSeries.mk fun m => (hm m).choose, ?_⟩
    ext m : 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, (hm m).choose_spec]
    exact (hT f m).symm
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hinj)
  refine ⟨e.symm.toRingHom.comp ((T.comp z.A.subtype).codRestrict Φ.range hrange), fun f => ?_⟩
  have h := congrArg Subtype.val (e.apply_symm_apply ⟨_, hrange f⟩)
  rw [RingEquiv.ofLeftInverse_apply] at h
  exact h

end Flow

theorem number_field_polynomial_condition_179 : number_field_valuation_condition_51 := by
  intro hT F K _ _ _ _ 𝓑 y H q P z hq hn hz v
  obtain ⟨⟨T, hme_102, h_loc_10579⟩, -⟩ := hT F K 𝓑 Empty P
  obtain ⟨T', hT'⟩ := exists_descended_action hq hn hz T hme_102
  set ev : MvPolynomial 𝓑.sta_100 z.A →+* AlgebraicClosure F :=
    MvPolynomial.eval₂Hom ((algebraMap F (AlgebraicClosure F)).comp z.φ) v
  refine ⟨(PowerSeries.map ev).comp T', fun f m => ?_, fun f => ?_⟩
  · rw [RingHom.comp_apply, PowerSeries.coeff_map, ← hme_102, ← hT', PowerSeries.coeff_map,
      eval_map_subtype_eq]
    rfl
  · have hfl : ∀ a, exists_integral_curve_on_compact P a (f : P.L) ∈ z.A := fun a => integral_curve_mem hq hn hz a f.2
    refine ⟨hfl, ?_⟩
    have h_loc_22592 : ∀ g, PowerSeries.derivative (R := MvPolynomial 𝓑.sta_100 P.L) (T g) =
        ∑ a, PowerSeries.C (MvPolynomial.X a) * T (exists_integral_curve_on_compact P a g) := h_loc_10579
    have hinj : Function.Injective (PowerSeries.map
        (MvPolynomial.map (σ := 𝓑.sta_100) z.A.subtype)) :=
      PowerSeries.map_injective _ (MvPolynomial.map_injective _ Subtype.val_injective)
    have hpre : PowerSeries.derivative (R := MvPolynomial 𝓑.sta_100 z.A) (T' f) =
        ∑ a, PowerSeries.C (MvPolynomial.X a) * T' ⟨_, hfl a⟩ := by
      apply hinj
      rw [map_power_series_derivative, hT', h_loc_22592, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, PowerSeries.map_C, MvPolynomial.map_X, hT']
    rw [RingHom.comp_apply, ← map_power_series_derivative, hpre, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, PowerSeries.map_C, RingHom.comp_apply]
    simp [ev]

end Corollaries_1.Curves_1
