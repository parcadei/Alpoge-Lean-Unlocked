module
public import P.CurveOfJ_M57101

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField Polynomial WithZeroMulInt

section Construction

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

private theorem to_nnreal_exp {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    toNNReal he (WithZero.exp n) = e ^ n := by
  rw [toNNReal_neg_apply _ WithZero.exp_ne_zero]
  rfl

private theorem norm_completion_eq_valuation (x : F) :
    ‖(x : w.adicCompletion F)‖ =
      (toNNReal (HeightOneSpectrum.absNorm_ne_zero w) (w.valuation F x) : ℝ) := by
  rw [FinitePlace.norm_def, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

@[instance_reducible]
private noncomputable def adic_completion_normed_field :
    NontriviallyNormedField (w.adicCompletion F) :=
  { (inferInstance : NormedField (w.adicCompletion F)) with
    non_trivial := by
      obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F w
      refine ⟨((π⁻¹ : F) : w.adicCompletion F), ?_⟩
      rw [norm_completion_eq_valuation, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg, to_nnreal_exp,
        zpow_one]
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm_nnreal w }

attribute [local instance] adic_completion_normed_field

private theorem adic_completion_char_zero : CharZero (w.adicCompletion F) :=
  charZero_of_injective_algebraMap (algebraMap F (w.adicCompletion F)).injective

attribute [local instance] adic_completion_char_zero

private theorem exists_base_element_same_norm (k : w.adicCompletion F) :
    ∃ c : F, ‖algebraMap F (w.adicCompletion F) c‖ = ‖k‖ := by
  by_cases hk : k = 0
  · exact ⟨0, by simp [hk]⟩
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F w
  have wed_100 : Valued.v k ≠ 0 := by simpa using hk
  refine ⟨π ^ (-WithZero.log (Valued.v k)), ?_⟩
  rw [show algebraMap F (w.adicCompletion F) (π ^ (-WithZero.log (Valued.v k))) =
    ((π ^ (-WithZero.log (Valued.v k)) : F) : w.adicCompletion F) from rfl,
    norm_completion_eq_valuation, FinitePlace.norm_def w k, map_zpow₀, hπ, ← WithZero.exp_zsmul]
  simp [WithZero.exp_log wed_100]

private abbrev number_field_data_1 := AlgebraicClosure (w.adicCompletion F)

private noncomputable def adic_closure_embedding :
    AlgebraicClosure F →ₐ[F] number_field_data_1 w :=
  IsAlgClosed.lift

private theorem adic_embedding_injective : Function.Injective (adic_closure_embedding w) :=
  (adic_closure_embedding w).toRingHom.injective

private theorem root_mem_algebraic_embedding_range {q : F[X]} (hq : q ≠ 0) {z : number_field_data_1 w}
    (hz : aeval z q = 0) : z ∈ Set.range (adic_closure_embedding w) := by
  have hs : (q.map (algebraMap F (AlgebraicClosure F))).Splits := IsAlgClosed.splits _
  have scaled_root_bound : ((q.map (algebraMap F (AlgebraicClosure F))).map
      (adic_closure_embedding w).toRingHom).IsRoot z := by
    rw [Polynomial.map_map]
    erw [AlgHom.comp_algebraMap]
    rw [IsRoot.def, eval_map_algebraMap, hz]
  obtain ⟨y, hy⟩ := hs.mem_range_of_isRoot (Polynomial.map_ne_zero hq) scaled_root_bound
  exact ⟨y, hy⟩

private theorem exists_descended_action (τ : number_field_data_1 w ≃ₐ[w.adicCompletion F]
    number_field_data_1 w) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      ∀ a, adic_closure_embedding w (σ a) = τ (adic_closure_embedding w a) := by
  let ι := adic_closure_embedding w
  let g : AlgebraicClosure F →ₐ[F] number_field_data_1 w :=
    ((τ.restrictScalars F : number_field_data_1 w ≃ₐ[F] _) : _ →ₐ[F] _).comp ι
  have hg : ∀ a, g a ∈ ι.range := by
    intro a
    have hq : minpoly F a ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
    obtain ⟨y, hy⟩ := root_mem_algebraic_embedding_range w hq (z := g a) (by
      simp only [g, AlgHom.comp_apply, aeval_algHom_apply, minpoly.aeval, map_zero])
    exact ⟨y, hy⟩
  let e := AlgEquiv.ofInjective ι (adic_embedding_injective w)
  let σ₀ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F :=
    (e.symm : ι.range →ₐ[F] AlgebraicClosure F).comp (g.codRestrict ι.range hg)
  refine ⟨AlgEquiv.ofBijective σ₀ (Algebra.IsAlgebraic.algHom_bijective σ₀), fun a => ?_⟩
  have h := AlgEquiv.ofInjective_apply ι (adic_embedding_injective w) (e.symm ⟨g a, hg a⟩)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

private noncomputable def algebraic_closure_absolute_value : AbsoluteValue (AlgebraicClosure F) ℝ where
  toFun a := spectralNorm (w.adicCompletion F) (number_field_data_1 w) (adic_closure_embedding w a)
  map_mul' a b := by
    simp only [map_mul]
    exact map_mul (spectralMulAlgNorm (w.adicCompletion F) (number_field_data_1 w)) _ _
  nonneg' a := spectralNorm_nonneg _
  eq_zero' a := by
    change spectralMulAlgNorm (w.adicCompletion F) (number_field_data_1 w) _ = 0 ↔ _
    rw [map_eq_zero_iff_eq_zero, map_eq_zero_iff _ (adic_embedding_injective w)]
  add_le' a b := by
    simp only [map_add]
    exact (isNonarchimedean_spectralNorm _ _).trans (max_le_add_of_nonneg
      (spectralNorm_nonneg _) (spectralNorm_nonneg _))

private theorem extended_norm_eq_of_conjugate {a b : AlgebraicClosure F}
    (h : minpoly (w.adicCompletion F) (adic_closure_embedding w a) =
      minpoly (w.adicCompletion F) (adic_closure_embedding w b)) :
    algebraic_closure_absolute_value w a = algebraic_closure_absolute_value w b := by
  change spectralNorm _ _ _ = spectralNorm _ _ _
  unfold spectralNorm
  rw [h]

private def distinguished_galois_set : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
  {σ | ∀ a, minpoly (w.adicCompletion F) (adic_closure_embedding w (σ a)) =
    minpoly (w.adicCompletion F) (adic_closure_embedding w a)}

private theorem extended_norm_algebra_map (x : F) :
    algebraic_closure_absolute_value w (algebraMap F (AlgebraicClosure F) x) =
      ‖algebraMap F (w.adicCompletion F) x‖ := by
  change spectralNorm _ _ _ = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply F (w.adicCompletion F)
    (number_field_data_1 w), spectralNorm_extends]

private theorem step_measure_bound (x : AlgebraicClosure F) :
    ∃ (s : Finset (AlgebraicClosure F)) (c : F),
      (∀ y, y ∈ s ↔ ∃ σ ∈ distinguished_galois_set w, σ x = y) ∧
        algebraic_closure_absolute_value w (∏ y ∈ s, y) = algebraic_closure_absolute_value w (algebraMap F _ c) := by
  classical
  set K := w.adicCompletion F
  set ι := adic_closure_embedding w
  set P := minpoly K (ι x) with hP
  set q := minpoly F x
  have hq : q ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have h_loc_12157 : IsIntegral K (ι x) := Algebra.IsIntegral.isIntegral _
  let s := (q.aroots (AlgebraicClosure F)).toFinset.filter (fun y => minpoly K (ι y) = P)
  have hmem : ∀ y, y ∈ s ↔ ∃ σ ∈ distinguished_galois_set w, σ x = y := by
    intro y
    simp only [s, Finset.mem_filter, Multiset.mem_toFinset, mem_aroots]
    constructor
    · rintro ⟨-, hy⟩
      obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (number_field_data_1 w)).mp hy
      obtain ⟨σ, hσ⟩ := exists_descended_action w τ
      refine ⟨σ, fun a => by rw [hσ, minpoly.algEquiv_eq], adic_embedding_injective w ?_⟩
      rw [hσ]
      exact hτ
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨⟨hq, ?_⟩, hσ x⟩
      rw [aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]
  have hroots : s.map ⟨ι, adic_embedding_injective w⟩ =
      (P.aroots (number_field_data_1 w)).toFinset := by
    ext z
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Multiset.mem_toFinset, mem_aroots]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h_loc_22316 := (Finset.mem_filter.mp hy).2
      exact ⟨minpoly.ne_zero h_loc_12157, by rw [← h_loc_22316]; exact minpoly.aeval _ _⟩
    · rintro ⟨-, hz⟩
      have hdvd : P ∣ q.map (algebraMap F K) := minpoly.dvd K (ι x) (by
        rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero])
      have h_loc_22856 : aeval z q = 0 := by
        rw [← aeval_map_algebraMap K]
        exact aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hz
      obtain ⟨y, rfl⟩ := root_mem_algebraic_embedding_range w hq h_loc_22856
      refine ⟨y, ?_, rfl⟩
      simp only [s, Finset.mem_filter, Multiset.mem_toFinset, mem_aroots]
      refine ⟨⟨hq, adic_embedding_injective w ?_⟩, ?_⟩
      · rw [← aeval_algHom_apply, h_loc_22856, map_zero]
      · exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible h_loc_12157) hz
          (minpoly.monic h_loc_12157)).symm
  have hcard : s.card = P.natDegree := by
    rw [← Finset.card_map ⟨ι, adic_embedding_injective w⟩, hroots,
      ← card_rootSet_eq_natDegree (K := number_field_data_1 w)
        (minpoly.irreducible h_loc_12157).separable (IsAlgClosed.splits _)]
    simp [rootSet_def, hP]
  obtain ⟨c, hc⟩ := exists_base_element_same_norm w (P.coeff 0)
  refine ⟨s, c, hmem, ?_⟩
  have szp_100 : ∀ y ∈ s, algebraic_closure_absolute_value w y = algebraic_closure_absolute_value w x := fun y hy =>
    extended_norm_eq_of_conjugate w (Finset.mem_filter.mp hy).2
  rw [extended_norm_algebra_map, hc, map_prod, Finset.prod_congr rfl szp_100, Finset.prod_const, hcard]
  change spectralNorm K (number_field_data_1 w) (ι x) ^ _ = _
  rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
    Real.rpow_inv_natCast_pow (norm_nonneg _) (minpoly.natDegree_pos h_loc_12157).ne']

theorem completion_place_property : elliptic_place_condition := by
  intro F _ _ w
  refine ⟨algebraic_closure_absolute_value w, distinguished_galois_set w, ?_, fun a => rfl, ?_, ?_, step_measure_bound w⟩
  · intro a b
    change spectralNorm _ _ _ ≤ max (spectralNorm _ _ _) (spectralNorm _ _ _)
    rw [map_add]
    exact isNonarchimedean_spectralNorm _ _
  · intro x hx
    have wed_100 : w.valuation F x ≠ 0 := by simpa using hx
    rw [extended_norm_algebra_map, show algebraMap F (w.adicCompletion F) x = (x : w.adicCompletion F)
      from rfl, norm_completion_eq_valuation, ← WithZero.exp_log wed_100, to_nnreal_exp, finite_place_order, neg_neg,
      NNReal.coe_zpow, NNReal.coe_natCast]
  · intro σ hσ a
    exact extended_norm_eq_of_conjugate w (hσ a)

end Construction

end Corollaries_1
