import P.RankedValueSpaceOfPolynomialRelations_M49435
import P.ValuationLeOneOfMem_M80201
import P.ExistsPrimeDivisorMemPrimeIdeal_M37175
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open NumberField Height Module E291425 ENNReal
noncomputable section

structure translated_modular_norm where
  F : IntermediateField ℚ base_field
  fin : FiniteDimensional ℚ F
instance (K : translated_modular_norm) : NumberField K.F := { to_finiteDimensional := K.fin }
def translated_modular_norm.gen {ι : Type} [Fintype ι] (x : ι → base_field) : translated_modular_norm := ⟨IntermediateField.adjoin ℚ (Set.range x),
  IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral⟩
theorem translated_modular_norm.coordinate_mem_generated_field {ι : Type} [Fintype ι] (x : ι → base_field) (i : ι) : x i ∈ (translated_modular_norm.gen x).F :=
  IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
def translated_modular_norm.ana_100 (K K' : translated_modular_norm) : translated_modular_norm := ⟨K.F ⊔ K'.F, by have := K.fin; have := K'.fin; infer_instance⟩

def affineHeight_1 {ι : Type} [Fintype ι] (x : ι → base_field) : ℝ :=
  logHeight (fun i => (⟨x i, translated_modular_norm.coordinate_mem_generated_field x i⟩ : (translated_modular_norm.gen x).F)) / finrank ℚ (translated_modular_norm.gen x).F

section
variable {ι ι' : Type} [Fintype ι] [Fintype ι']
theorem prod_isup_pow_mult_eq_prod_isup_norm_embeddings {α K : Type*} [Field K] [NumberField K] (a : α → K) :
    ∏ w : InfinitePlace K, (⨆ i, w (a i)) ^ w.mult = ∏ φ : K →+* ℂ, ⨆ i, ‖φ (a i)‖ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => ⨆ i, ‖φ (a i)‖)]
  refine Finset.prod_congr rfl fun w _ => ?_
  have h : ∀ φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (K →+* ℂ)),
      ⨆ i, ‖φ (a i)‖ = ⨆ i, w (a i) := by
    intro φ hφ
    rw [← (Finset.mem_filter.mp hφ).2]
    rfl
  rw [Finset.prod_congr rfl h, Finset.prod_const, InfinitePlace.card_filter_mk_eq]

theorem prod_embeddings_restrict {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (f : (K →+* ℂ) → ℝ) :
    ∏ ψ : L →+* ℂ, f (ψ.comp (algebraMap K L)) = (∏ φ : K →+* ℂ, f φ) ^ finrank K L := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun ψ : L →+* ℂ => ψ.comp (algebraMap K L)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun φ _ => ?_
  rw [Finset.prod_congr rfl (fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2]), Finset.prod_const]
  congr 1
  let _ : Algebra K ℂ := φ.toAlgebra
  rw [← AlgHom.card K L ℂ, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun ψ => { ψ.1 with commutes' := fun r => DFunLike.congr_fun ψ.2 r }
      invFun := fun g => ⟨g.toRingHom, g.comp_algebraMap⟩
      left_inv := fun ψ => rfl
      right_inv := fun g => rfl }

theorem mul_height_algebra_map_3 {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (a : ι → K) :
    mulHeight (fun i => algebraMap K L (a i)) = mulHeight a ^ finrank K L := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp [mulHeight_zero]
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) a
  choose b hb using hc
  have hc0 : ((c : 𝓞 K) : K) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero c.2
  set d : K := ((c : 𝓞 K) : K)
  have h_le_7069 : (fun i => ((b i : 𝓞 K) : K)) = d • a := by
    funext i
    simpa [Algebra.smul_def] using hb i
  have hbL : (fun i => algebraMap K L (b i)) =
      algebraMap K L d • fun i => algebraMap K L (a i) := by
    funext i
    have hi := congr_fun h_le_7069 i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi, map_mul]
  have hK0 : (fun i => ((b i : 𝓞 K) : K)) ≠ 0 := by
    rw [h_le_7069]
    exact smul_ne_zero hc0 ha
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := fun h => hK0 (by simp [h]; rfl)
  let b' : ι → 𝓞 L := fun i => algebraMap (𝓞 K) (𝓞 L) (b i)
  have h_lt_325 : (fun i => ((b' i : 𝓞 L) : L)) ≠ 0 := by
    intro h
    refine hK0 (funext fun i => (algebraMap K L).injective ?_)
    have hi : ((b' i : 𝓞 L) : L) = 0 := congr_fun h i
    rw [Pi.zero_apply, map_zero]
    exact hi
  have h_ne_zero_1146 : b' ≠ 0 := fun h => h_lt_325 (by simp [h]; rfl)
  have hlo_136 : Ideal.span (Set.range b') =
      (Ideal.span (Set.range b)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have eK := absNorm_mul_finprod_finitePlace_eq_one analytic_polynomial_condition_of_special_linear
  have eL := absNorm_mul_finprod_finitePlace_eq_one h_ne_zero_1146
  rw [hlo_136, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L] at eL
  rw [← mulHeight_smul_eq_mulHeight a hc0, ← h_le_7069,
    ← mulHeight_smul_eq_mulHeight _ ((map_ne_zero (algebraMap K L)).mpr hc0), ← hbL]
  change mulHeight (fun i => ((b' i : 𝓞 L) : L)) = _
  rw [NumberField.mulHeight_eq h_lt_325, NumberField.mulHeight_eq hK0,
    eq_inv_of_mul_eq_one_right eK, eq_inv_of_mul_eq_one_right eL,
    prod_isup_pow_mult_eq_prod_isup_norm_embeddings, prod_isup_pow_mult_eq_prod_isup_norm_embeddings]
  have h_loc_1904 := prod_embeddings_restrict (L := L) (fun φ : K →+* ℂ => ⨆ i, ‖φ (b i)‖)
  change ∏ ψ : L →+* ℂ, ⨆ i, ‖ψ (algebraMap K L (b i))‖ = _ at h_loc_1904
  change (∏ ψ : L →+* ℂ, ⨆ i, ‖ψ (algebraMap K L (b i))‖) * _ = _
  rw [h_loc_1904]
  push_cast
  rw [mul_pow, inv_pow]

theorem log_height_algebra_map_eq_finrank_mul_2 {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (a : ι → K) :
    logHeight (fun i => algebraMap K L (a i)) = finrank K L * logHeight a := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mul_height_algebra_map_3,
    Real.log_pow]

theorem affine_height_embedding_1 (K : translated_modular_norm) (x : ι → K.F) :
    affineHeight_1 (fun i => (x i : base_field)) = logHeight x / finrank ℚ K.F := by
  set K₀ := translated_modular_norm.gen (fun i => (x i : base_field))
  have hle : K₀.F ≤ K.F :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact (x i).2)
  let _ : Algebra K₀.F K.F := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower ℚ K₀.F K.F := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hx : (fun i => algebraMap K₀.F K.F ⟨x i, translated_modular_norm.coordinate_mem_generated_field _ i⟩) = x :=
    funext fun i => Subtype.ext rfl
  have h1 := log_height_algebra_map_eq_finrank_mul_2 (K := K₀.F) (L := K.F)
    (fun i => (⟨x i, translated_modular_norm.coordinate_mem_generated_field _ i⟩ : K₀.F))
  rw [hx] at h1
  have hpos : (0 : ℝ) < finrank K₀.F K.F := Nat.cast_pos.mpr Module.finrank_pos
  have h_lt_1150 : (0 : ℝ) < finrank ℚ K₀.F := Nat.cast_pos.mpr Module.finrank_pos
  have : Module.Free K₀.F K.F := Module.Free.of_divisionRing _ _
  change logHeight (fun i => (⟨x i, translated_modular_norm.coordinate_mem_generated_field _ i⟩ : K₀.F)) / (finrank ℚ K₀.F : ℝ) = _
  rw [h1, ← Module.finrank_mul_finrank ℚ K₀.F K.F]
  push_cast
  field_simp
theorem affine_height_nonneg_2 (x : ι → base_field) : 0 ≤ affineHeight_1 x :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
theorem affine_height_smul (x : ι → base_field) {c : base_field} (hc : c ≠ 0) : affineHeight_1 (c • x) = affineHeight_1 x := by
  let y : Option ι → base_field := fun o => o.elim c x
  let K := translated_modular_norm.gen y
  let x' : ι → K.F := fun i => ⟨x i, translated_modular_norm.coordinate_mem_generated_field y (some i)⟩
  let c' : K.F := ⟨c, translated_modular_norm.coordinate_mem_generated_field y none⟩
  have hc' : c' ≠ 0 := fun h => hc (congrArg Subtype.val h)
  have h1 := affine_height_embedding_1 K (c' • x')
  have h2 := affine_height_embedding_1 K x'
  rw [Height.logHeight_smul_eq_logHeight x' hc'] at h1
  exact h1.trans h2.symm
theorem affine_height_pow (x : ι → base_field) (n : ℕ) : affineHeight_1 (fun i => x i ^ n) = n * affineHeight_1 x := by
  let y : ι → (translated_modular_norm.gen x).F := fun i => ⟨x i, translated_modular_norm.coordinate_mem_generated_field x i⟩
  have h := affine_height_embedding_1 (translated_modular_norm.gen x) (y ^ n)
  simp only [Pi.pow_apply, IntermediateField.coe_pow, logHeight_pow] at h
  rw [h, mul_div_assoc]
  rfl
theorem affine_height_const (c : base_field) : affineHeight_1 (fun _ : ι => c) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [affineHeight_1, logHeight_eq_zero_of_subsingleton, zero_div]
  · set y : (translated_modular_norm.gen fun _ : ι => c).F := ⟨c, translated_modular_norm.coordinate_mem_generated_field _ i₀⟩
    have hy : (fun i => (⟨c, translated_modular_norm.coordinate_mem_generated_field (fun _ : ι => c) i⟩ : (translated_modular_norm.gen fun _ : ι => c).F)) = y • 1 :=
      funext fun i => Subtype.ext (by simp [y])
    rw [affineHeight_1, hy]
    rcases eq_or_ne y 0 with hc | hc
    · rw [hc, zero_smul, logHeight_zero, zero_div]
    · rw [logHeight_smul_eq_logHeight _ hc, logHeight_one, zero_div]
theorem affine_height_tensor {x : ι → base_field} {y : ι' → base_field} (hx : x ≠ 0) (hy : y ≠ 0) :
    affineHeight_1 (fun p : ι × ι' => x p.1 * y p.2) = affineHeight_1 x + affineHeight_1 y := by
  set K : translated_modular_norm := (translated_modular_norm.gen x).ana_100 (translated_modular_norm.gen y)
  have homogeneous_relation_matrix : ∀ i, x i ∈ K.F := fun i => (le_sup_left : (translated_modular_norm.gen x).F ≤ _) (translated_modular_norm.coordinate_mem_generated_field x i)
  have my : ∀ j, y j ∈ K.F := fun j => (le_sup_right : (translated_modular_norm.gen y).F ≤ _) (translated_modular_norm.coordinate_mem_generated_field y j)
  set x' : ι → K.F := fun i => ⟨x i, homogeneous_relation_matrix i⟩
  set y' : ι' → K.F := fun j => ⟨y j, my j⟩
  have hx' : x' ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨i, fun h => hi (congrArg Subtype.val h)⟩
  have hy' : y' ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨j, fun h => hj (congrArg Subtype.val h)⟩
  have e1 : affineHeight_1 x = logHeight x' / finrank ℚ K.F := affine_height_embedding_1 K x'
  have e2 : affineHeight_1 y = logHeight y' / finrank ℚ K.F := affine_height_embedding_1 K y'
  have spe_100 : affineHeight_1 (fun p : ι × ι' => x p.1 * y p.2) =
      logHeight (fun p : ι × ι' => x' p.1 * y' p.2) / finrank ℚ K.F :=
    affine_height_embedding_1 K (fun p : ι × ι' => x' p.1 * y' p.2)
  rw [e1, e2, spe_100, logHeight_fun_mul_eq hx' hy', add_div]
end

def local_approximation_bound : Type := {O : ValuationSubring base_field // O ≠ ⊤}
abbrev local_approximation_bound.v (O : local_approximation_bound) := O.1.valuation
def local_approximation_bound.exi_103 (O : local_approximation_bound) : ℕ := sInf {n : ℕ | 0 < n ∧ O.v (n : base_field) < 1}
theorem valuation_le_one_of_is_integral_int (O : ValuationSubring base_field) {x : base_field}
    (hx : IsIntegral ℤ x) : O.valuation x ≤ 1 := by
  have h : IsIntegral O x := hx.tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact O.valuation_le_one y

theorem exists_height_one_prime_of_valuation (K : translated_modular_norm) (O : local_approximation_bound) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F),
      ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : base_field) < 1 := by
  have hle (a : 𝓞 K.F) : O.v ((a : K.F) : base_field) ≤ 1 :=
    valuation_le_one_of_is_integral_int O.1
      ((a.isIntegral_coe).map (IsScalarTower.toAlgHom ℤ K.F base_field))
  let φ : 𝓞 K.F →+* O.1 :=
    ((algebraMap K.F base_field).comp (algebraMap (𝓞 K.F) K.F)).codRestrict O.1.toSubring
      fun a => (O.1.valuation_le_one_iff _).mp (hle a)
  let P : Ideal (𝓞 K.F) := (IsLocalRing.maximalIdeal O.1).comap φ
  have hP (a : 𝓞 K.F) : a ∈ P ↔ O.v ((a : K.F) : base_field) < 1 := O.1.valuation_lt_one_iff (φ a)
  obtain ⟨x, hx⟩ : ∃ x : base_field, x ∉ O.1 := by
    by_contra! h
    exact O.2 (top_unique fun x _ => h x)
  obtain ⟨n, form_nonneg_of_mem, hn⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ base_field).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  have hlt : O.v (n : base_field) < 1 := by
    have h1 := valuation_le_one_of_is_integral_int O.1 hn
    have h2 : 1 < O.v x := by
      rw [← not_le, O.1.valuation_le_one_iff]; exact hx
    rw [zsmul_eq_mul, map_mul] at h1
    by_contra! h3
    exact absurd (h1.trans_lt' (h2.trans_le (le_mul_of_one_le_left' h3))) (lt_irrefl _)
  refine ⟨⟨P, Ideal.comap_isPrime φ _, fun h => ?_⟩, hP⟩
  have : (n : 𝓞 K.F) ∈ P := (hP _).mpr (by simpa using hlt)
  rw [h, Ideal.mem_bot] at this
  exact form_nonneg_of_mem (by exact_mod_cast this)

theorem valuation_le_iff_prime_valuation_le (K : translated_modular_norm) (O : local_approximation_bound) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F))
    (wed_100 : ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : base_field) < 1) (x y : K.F) :
    O.v (x : base_field) ≤ O.v (y : base_field) ↔ v.valuation K.F x ≤ v.valuation K.F y := by
  let w := O.1.valuation.comap (algebraMap K.F base_field)
  have hw (z : K.F) : w z = O.v (z : base_field) := rfl
  have hle (a : 𝓞 K.F) : w (algebraMap (𝓞 K.F) K.F a) ≤ 1 :=
    valuation_le_one_of_is_integral_int O.1
      ((a.isIntegral_coe).map (IsScalarTower.toAlgHom ℤ K.F base_field))
  have hsub : (v.valuation K.F).valuationSubring ≤ w.valuationSubring := by
    intro z hz
    obtain ⟨n, ⟨d, hd⟩, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (K := K.F) z hz
    have exists_normalized_moment_derivative : w (algebraMap (𝓞 K.F) K.F d) = 1 :=
      le_antisymm (hle d) (not_lt.mp fun h => hd ((wed_100 d).mpr h))
    have h := congrArg w hnd
    rw [map_mul, exists_normalized_moment_derivative, mul_one] at h
    show w z ≤ 1
    rw [h]
    exact hle n
  have htop : w.valuationSubring ≠ ⊤ := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    intro h
    refine (w.valuationSubring_eq_top_iff.mp h) ⟨⟨algebraMap (𝓞 K.F) K.F a, ?_, ((wed_100 a).mp ha).ne⟩⟩
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K.F) K.F)).mpr ha0
  have : Ring.KrullDimLE 1 (v.valuation K.F).valuationSubring :=
    inferInstanceAs (Ring.KrullDimLE 1 (v.valuation K.F).integer)
  have heq := ValuationSubring.eq_of_le_of_ne_top _ hsub htop
  exact (((v.valuation K.F).isEquiv_iff_valuationSubring w).mpr heq x y).symm

theorem finite_place_le_iff_valuation_le_2 (K : translated_modular_norm) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F)) (x y : K.F) :
    FinitePlace.mk v x ≤ FinitePlace.mk v y ↔ v.valuation K.F x ≤ v.valuation K.F y := by
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def, HeightOneSpectrum.adicAbv_def,
    NNReal.coe_le_coe, (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le]

theorem exists_valuation_over_height_one_prime (K : translated_modular_norm) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F)) :
    ∃ O : local_approximation_bound, ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : base_field) < 1 := by
  let f : (v.valuation K.F).integer →+* base_field :=
    (algebraMap K.F base_field).comp (v.valuation K.F).integer.subtype
  obtain ⟨B, hB, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have key (a : 𝓞 K.F) : a ∈ v.asIdeal ↔ B.valuation ((a : K.F) : base_field) < 1 := by
    have ha : v.valuation K.F (algebraMap (𝓞 K.F) K.F a) ≤ 1 := v.valuation_le_one a
    let b : (v.valuation K.F).integer := ⟨_, ha⟩
    rw [← v.valuation_lt_one_iff_mem (K := K.F) a]
    have h1 : v.valuation K.F (algebraMap (𝓞 K.F) K.F a) < 1 ↔ ¬ IsUnit b := by
      rw [(Valuation.integer.integers _).isUnit_iff_valuation_eq_one, lt_iff_le_and_ne]
      exact and_iff_right ha
    have h2 : B.valuation ((a : K.F) : base_field) < 1 ↔ ¬ IsUnit (f.codRestrict B.toSubring hB b) := by
      change B.valuation ((f.codRestrict B.toSubring hB b : B) : base_field) < 1 ↔ _
      rw [← B.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [h1, h2, isUnit_map_iff]
  refine ⟨⟨B, fun h => ?_⟩, key⟩
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  refine (B.eq_top_iff.mp h) ⟨⟨((a : K.F) : base_field), ?_, ((key a).mp ha).ne⟩⟩
  rw [Valuation.ne_zero_iff]
  exact_mod_cast ha0

theorem exists_subquotient_order_hom (K : translated_modular_norm) : ∃ ρ : local_approximation_bound → FinitePlace K.F, Function.Surjective ρ ∧
    ∀ O (x y : K.F), ρ O x ≤ ρ O y ↔ O.v x ≤ O.v y := by
  choose v wed_100 using exists_height_one_prime_of_valuation K
  refine ⟨fun O => FinitePlace.mk (v O), fun w => ?_, fun O x y => ?_⟩
  · obtain ⟨O, hO⟩ := exists_valuation_over_height_one_prime K (FinitePlace.maximalIdeal w)
    refine ⟨O, (congrArg FinitePlace.mk ?_).trans (FinitePlace.mk_maximalIdeal w)⟩
    exact IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun a => (wed_100 O a).trans (hO a).symm)
  · exact (finite_place_le_iff_valuation_le_2 K (v O) x y).trans (valuation_le_iff_prime_valuation_le K O (v O) (wed_100 O) x y).symm
def translated_modular_norm.exists_residue_specialization (K : translated_modular_norm) : local_approximation_bound → FinitePlace K.F := (exists_subquotient_order_hom K).choose
theorem translated_modular_norm.residue_specialization_surjective_2 (K : translated_modular_norm) : Function.Surjective K.exists_residue_specialization := (exists_subquotient_order_hom K).choose_spec.1
theorem translated_modular_norm.nat_abs_resultant_derivative_le (K : translated_modular_norm) (O : local_approximation_bound) (x y : K.F) : K.exists_residue_specialization O x ≤ K.exists_residue_specialization O y ↔ O.v x ≤ O.v y := (exists_subquotient_order_hom K).choose_spec.2 O x y
theorem translated_modular_norm.finite_place_nat_lt_one_iff (K : translated_modular_norm) (O : local_approximation_bound) (n : ℕ) :
    K.exists_residue_specialization O (n : K.F) < 1 ↔ O.v (n : base_field) < 1 := by
  have h := K.nat_abs_resultant_derivative_le O 1 (n : K.F)
  rw [map_one] at h
  have hc : (((n : K.F) : base_field)) = (n : base_field) := by simp
  have h1 : (((1 : K.F) : base_field)) = 1 := by simp
  rw [hc, h1, map_one] at h
  rw [← not_le, ← not_le, h]

theorem translated_modular_norm.residue_specialization_kernel (K : translated_modular_norm) (O : local_approximation_bound) : finite_place_norm (K.exists_residue_specialization O) = O.exi_103 := by
  unfold finite_place_norm local_approximation_bound.exi_103
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, translated_modular_norm.finite_place_nat_lt_one_iff]
theorem local_approximation_bound.exists_pos_nat_valuation_lt_one (O : local_approximation_bound) : ∃ n : ℕ, 0 < n ∧ O.v (n : base_field) < 1 := by
  by_contra h
  push Not at h
  apply O.2
  rw [eq_top_iff]
  intro x _
  have wed_100 : ∀ n : ℕ, 0 < n → O.v (n : base_field) = 1 := fun n hn =>
    le_antisymm ((O.1.valuation_le_one_iff _).2 (natCast_mem O.1 n)) (h n hn)
  have hx : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ base_field).2 (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨m, hm, hint⟩ := hx.exists_integral_multiple
  have hO : IsIntegral O.1 (m • x) := hint.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hO
  have h_le_8669 : O.v (m • x) ≤ 1 := by
    rw [← hy]
    exact O.1.valuation_le_one y
  have hvm : O.v (m : base_field) = 1 := by
    rcases Int.natAbs_eq m with h' | h'
    · rw [h', Int.cast_natCast]
      exact wed_100 _ (Int.natAbs_pos.2 hm)
    · rw [h', Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
      exact wed_100 _ (Int.natAbs_pos.2 hm)
  rw [zsmul_eq_mul, map_mul, hvm, one_mul] at h_le_8669
  exact (O.1.valuation_le_one_iff x).1 h_le_8669

theorem local_approximation_bound.galois_action_on_roots_of_unity (O : local_approximation_bound) : O.exi_103.Prime ∧ ∀ n : ℕ, O.v (n : base_field) < 1 ↔ O.exi_103 ∣ n := by
  have hle : ∀ n : ℕ, O.v (n : base_field) ≤ 1 := fun n =>
    (O.1.valuation_le_one_iff _).2 (natCast_mem O.1 n)
  have hmem : O.exi_103 ∈ {n : ℕ | 0 < n ∧ O.v (n : base_field) < 1} :=
    Nat.sInf_mem (local_approximation_bound.exists_pos_nat_valuation_lt_one O)
  have hdvd : ∀ n : ℕ, O.v (n : base_field) < 1 ↔ O.exi_103 ∣ n := by
    intro n
    constructor
    · intro hn
      rw [Nat.dvd_iff_mod_eq_zero]
      by_contra h0
      have hlt : n % O.exi_103 < O.exi_103 := Nat.mod_lt _ hmem.1
      have wed_100 : O.v ((n % O.exi_103 : ℕ) : base_field) < 1 := by
        have hsub : ((n % O.exi_103 : ℕ) : base_field) = n - O.exi_103 * (n / O.exi_103 : ℕ) := by
          rw [eq_sub_iff_add_eq]
          exact_mod_cast Nat.mod_add_div n O.exi_103
        rw [hsub]
        refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hn ?_)
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hmem.2
      exact (not_le.2 hlt) (Nat.sInf_le ⟨Nat.pos_of_ne_zero h0, wed_100⟩)
    · rintro ⟨k, rfl⟩
      rw [Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle k)) hmem.2
  refine ⟨Nat.prime_iff.2 ⟨hmem.1.ne', ?_, ?_⟩, hdvd⟩
  · rw [Nat.isUnit_iff]
    intro h1
    have h2 := hmem.2
    rw [h1, Nat.cast_one, map_one] at h2
    exact lt_irrefl _ h2
  · intro a b hab
    rw [← hdvd, Nat.cast_mul, map_mul] at hab
    rw [← hdvd, ← hdvd]
    by_contra hc
    push Not at hc
    rw [le_antisymm (hle a) hc.1, le_antisymm (hle b) hc.2, one_mul] at hab
    exact lt_irrefl _ hab
instance : Nonempty local_approximation_bound := by
  let K : translated_modular_norm := translated_modular_norm.gen fun _ : Unit => (0 : base_field)
  obtain ⟨ρ, hρ, -⟩ := exists_subquotient_order_hom K
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 K.F)
  obtain ⟨O, -⟩ := hρ (FinitePlace.mk ⟨M, hM.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField _)⟩)
  exact ⟨O⟩
theorem exists_local_integral_of_valuation_mem (c : base_field) : ∃ N : ℕ, 0 < N ∧ ∀ O : ValuationSubring base_field, (N : base_field) * c ∈ O := by
  have hc : IsAlgebraic ℤ c :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ base_field).mpr (Algebra.IsAlgebraic.isAlgebraic c)
  obtain ⟨y, hy, hint⟩ := hc.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy, fun O => ?_⟩
  have habs : IsIntegral ℤ (|y| • c) := by
    rcases abs_choice y with h | h <;> rw [h]
    · exact hint
    · simpa [neg_smul] using hint.neg
  have hN : IsIntegral ℤ ((y.natAbs : base_field) * c) := by
    rwa [zsmul_eq_mul, ← Int.natCast_natAbs, Int.cast_natCast] at habs
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hN.tower_top (A := O))
  rw [← hx]
  exact x.2

def translated_modular_norm.wt (K : translated_modular_norm) (W : Finset (FinitePlace K.F)) : ℝ := (∑ w ∈ W, ranked_value_space_of_polynomial_relations w) / finrank ℚ K.F
def continuous_at_gram_of_coordinates (T : Set local_approximation_bound) : ℝ≥0∞ :=
  ⨅ (K : translated_modular_norm) (W : Finset (FinitePlace K.F)) (_ : ∀ O ∈ T, K.exists_residue_specialization O ∈ W), ENNReal.ofReal (K.wt W)
theorem translated_modular_norm.finite_place_ext_of_le_iff {F : Type} [Field F] [NumberField F] {w₁ w₂ : FinitePlace F}
    (h : ∀ x y : F, w₁ x ≤ w₁ y ↔ w₂ x ≤ w₂ y) : w₁ = w₂ := by
  have hlt : ∀ x : F, w₁ x < 1 ↔ w₂ x < 1 := fun x => by
    have := h 1 x
    rw [map_one, map_one] at this
    rw [← not_le, ← not_le, this]
  have hmem : ∀ (w : FinitePlace F) (r : 𝓞 F), r ∈ w.maximalIdeal.asIdeal ↔ w (algebraMap (𝓞 F) F r) < 1 :=
    fun w r => by
      rw [← FinitePlace.norm_lt_one_iff_mem (K := F) w.maximalIdeal r, FinitePlace.norm_embedding_eq]
  rw [← FinitePlace.maximalIdeal_inj]
  ext r
  rw [hmem, hmem, hlt]

theorem translated_modular_norm.exists_matching_residue_weight {K K' : translated_modular_norm} (h : K.F ≤ K'.F) (W : Finset (FinitePlace K.F)) :
    ∃ W' : Finset (FinitePlace K'.F), (∀ O, K'.exists_residue_specialization O ∈ W' ↔ K.exists_residue_specialization O ∈ W) ∧ K'.wt W' = K.wt W := by
  classical
  let _ : Algebra K.F K'.F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have hcoe : ∀ x : K.F, ((algebraMap K.F K'.F x : K'.F) : base_field) = x := fun _ => rfl
  obtain ⟨ρ, m, hm, hs⟩ := exists_place_fibers_sum_eq_finrank (F := K.F) (F' := K'.F)
  choose s hs1 det_eq_weight_two_minor using hs
  have hρ : ∀ O : local_approximation_bound, ρ (K'.exists_residue_specialization O) = K.exists_residue_specialization O := fun O => by
    apply translated_modular_norm.finite_place_ext_of_le_iff
    intro x y
    rw [translated_modular_norm.nat_abs_resultant_derivative_le, ← hcoe x, ← hcoe y, ← translated_modular_norm.nat_abs_resultant_derivative_le, (hm _).2, (hm _).2]
    exact (pow_le_pow_iff_left₀ (apply_nonneg (ρ (K'.exists_residue_specialization O)) x) (apply_nonneg (ρ (K'.exists_residue_specialization O)) y)
      (hm _).1.ne').symm
  have h_loc_20566 : ∀ w', ranked_value_space_of_polynomial_relations w' = m w' * ranked_value_space_of_polynomial_relations (ρ w') := fun w' => by
    have hn : ∀ n : ℕ, w' (n : K'.F) = ρ w' (n : K.F) ^ m w' := fun n => by
      rw [← map_natCast (algebraMap K.F K'.F) n, (hm w').2]
    have hch : finite_place_norm w' = finite_place_norm (ρ w') := by
      unfold finite_place_norm
      congr 1
      exact Set.ext fun n => and_congr_right fun _ => by
        rw [hn, pow_lt_one_iff_of_nonneg (apply_nonneg _ _) (hm w').1.ne']
    unfold ranked_value_space_of_polynomial_relations
    rw [hch, hn, Real.log_pow]
    ring
  refine ⟨W.biUnion s, fun O => ?_, ?_⟩
  · simp only [Finset.mem_biUnion, hs1]
    rw [hρ]
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun hw => ⟨_, hw, rfl⟩⟩
  · have hdisj : (W : Set (FinitePlace K.F)).PairwiseDisjoint s := fun w _ w₂ _ eva_108 =>
      Finset.disjoint_left.2 fun w' h1 h2 => eva_108 (((hs1 w w').1 h1).symm.trans ((hs1 w₂ w').1 h2))
    have hsum : ∑ w' ∈ W.biUnion s, ranked_value_space_of_polynomial_relations w' = finrank K.F K'.F * ∑ w ∈ W, ranked_value_space_of_polynomial_relations w := by
      rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← det_eq_weight_two_minor w, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w' hw' => ?_
      rw [h_loc_20566, (hs1 w w').1 hw']
    have h_le_893 : finrank ℚ K.F * finrank K.F K'.F = finrank ℚ K'.F := Module.finrank_mul_finrank ℚ K.F K'.F
    have hpos : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast Module.finrank_pos
    have h_lt_1150 : (0 : ℝ) < finrank K.F K'.F := by exact_mod_cast Module.finrank_pos
    unfold translated_modular_norm.wt
    rw [hsum, ← h_le_893, Nat.cast_mul]
    field_simp
theorem measure_specialization_preimage (K : translated_modular_norm) (W : Finset (FinitePlace K.F)) : continuous_at_gram_of_coordinates {O | K.exists_residue_specialization O ∈ W} = ENNReal.ofReal (K.wt W) := by
  apply le_antisymm
  · exact iInf₂_le_of_le K W (iInf_le_of_le (fun O hO => hO) le_rfl)
  · refine le_iInf fun K' => le_iInf fun W' => le_iInf fun hW' => ?_
    obtain ⟨U, hU, h_loc_20672⟩ := translated_modular_norm.exists_matching_residue_weight (K' := K.ana_100 K') (le_sup_left : K.F ≤ K.F ⊔ K'.F) W
    obtain ⟨U', hU', h_mem_1773⟩ := translated_modular_norm.exists_matching_residue_weight (K' := K.ana_100 K') (le_sup_right : K'.F ≤ K.F ⊔ K'.F) W'
    rw [← h_loc_20672, ← h_mem_1773]
    apply ENNReal.ofReal_le_ofReal
    have hsub : U ⊆ U' := by
      intro w hw
      obtain ⟨O, rfl⟩ := (K.ana_100 K').residue_specialization_surjective_2 w
      exact (hU' O).2 (hW' O ((hU O).1 hw))
    unfold translated_modular_norm.wt
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => (ranked_value_space_pos w).2.2.le
theorem gram_coordinate_bound_mono {T T' : Set local_approximation_bound} (h : T ⊆ T') : continuous_at_gram_of_coordinates T ≤ continuous_at_gram_of_coordinates T' :=
  iInf₂_mono fun _ _ => iInf_mono' fun hW => ⟨fun O hO => hW O (h hO), le_rfl⟩
theorem weight_union_le (K : translated_modular_norm) [DecidableEq (FinitePlace K.F)]
    (W₁ W₂ : Finset (FinitePlace K.F)) : K.wt (W₁ ∪ W₂) ≤ K.wt W₁ + K.wt W₂ := by
  unfold translated_modular_norm.wt
  rw [← add_div]
  gcongr
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => (ranked_value_space_pos w).2.2.le)

theorem measure_union_le_1 (T T' : Set local_approximation_bound) : continuous_at_gram_of_coordinates (T ∪ T') ≤ continuous_at_gram_of_coordinates T + continuous_at_gram_of_coordinates T' := by
  classical
  simp only [continuous_at_gram_of_coordinates]
  refine ENNReal.le_iInf_add_iInf fun K K' => ENNReal.le_iInf_add_iInf fun W W' =>
    ENNReal.le_iInf_add_iInf fun hW hW' => ?_
  obtain ⟨W₁, hW₁, e₁⟩ := translated_modular_norm.exists_matching_residue_weight (K' := K.ana_100 K') (le_sup_left : K.F ≤ K.F ⊔ K'.F) W
  obtain ⟨W₂, hW₂, e₂⟩ := translated_modular_norm.exists_matching_residue_weight (K' := K.ana_100 K') (le_sup_right : K'.F ≤ K.F ⊔ K'.F) W'
  have hcover : ∀ O ∈ T ∪ T', (K.ana_100 K').exists_residue_specialization O ∈ W₁ ∪ W₂ := by
    rintro O (hO | hO)
    · exact Finset.mem_union_left _ ((hW₁ O).2 (hW O hO))
    · exact Finset.mem_union_right _ ((hW₂ O).2 (hW' O hO))
  refine le_trans (iInf_le_of_le (K.ana_100 K') (iInf_le_of_le (W₁ ∪ W₂) (iInf_le _ hcover))) ?_
  rw [← e₁, ← e₂]
  exact (ENNReal.ofReal_le_ofReal (weight_union_le _ W₁ W₂)).trans ENNReal.ofReal_add_le
theorem measure_empty_eq_zero : continuous_at_gram_of_coordinates ∅ = 0 := by
  refine le_antisymm ?_ bot_le
  refine (iInf_le _ (translated_modular_norm.gen (Fin.elim0 : Fin 0 → base_field))).trans ?_
  refine (iInf_le _ ∅).trans ?_
  refine (iInf_le _ (fun O h => h.elim)).trans ?_
  simp [translated_modular_norm.wt]
theorem measure_nonunit_places_ne_top {N : ℕ} (h : 0 < N) : continuous_at_gram_of_coordinates {O | O.v (N : base_field) ≠ 1} ≠ ⊤ := by
  let K : translated_modular_norm := translated_modular_norm.gen (fun _ : Fin 0 => (0 : base_field))
  have hN : (N : K.F) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace K.F => w (N : K.F)).Finite :=
    FinitePlace.hasFiniteMulSupport hN
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K.wt hfin.toFinset)) ?_
  refine iInf_le_of_le K (iInf_le_of_le hfin.toFinset (iInf_le_of_le ?_ le_rfl))
  intro O hO
  rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
  have h_le_8635 : O.v ((N : K.F) : base_field) < 1 := by
    have hle : O.v (N : base_field) ≤ 1 := O.1.valuation_le_one_iff _ |>.mpr (natCast_mem O.1 N)
    simpa using lt_of_le_of_ne hle hO
  have hlt : ¬ K.exists_residue_specialization O 1 ≤ K.exists_residue_specialization O (N : K.F) := by
    rw [K.nat_abs_resultant_derivative_le]
    simpa using h_le_8635
  rw [map_one] at hlt
  exact (ne_of_lt (lt_of_not_ge hlt))

def local_approximation_bound.PeriodIsogenyData (O : local_approximation_bound) : Subfield base_field := (exists_prime_valuation_bound O.1 O.exi_103 O.galois_action_on_roots_of_unity.1 ((O.galois_action_on_roots_of_unity.2 _).2 dvd_rfl)).choose
theorem local_approximation_bound.local_simple_root_criterion (O : local_approximation_bound) : (∀ a ∈ O.PeriodIsogenyData, O.v a < 1 → O.v a ≤ O.v (O.exi_103 : base_field)) ∧
    ∀ (χ : Polynomial base_field) a, χ.Monic → (∀ i, χ.coeff i ∈ O.PeriodIsogenyData ∧ χ.coeff i ∈ O.1) → χ.eval a = 0 →
      O.v (χ.derivative.eval a) = 1 → a ∈ O.PeriodIsogenyData :=
  (exists_prime_valuation_bound O.1 O.exi_103 O.galois_action_on_roots_of_unity.1 ((O.galois_action_on_roots_of_unity.2 _).2 dvd_rfl)).choose_spec
theorem integral_multiple_of_dvd {O : ValuationSubring base_field} {M N : ℕ} {c : base_field}
    (hM : (M : base_field) * c ∈ O) (h : M ∣ N) : (N : base_field) * c ∈ O := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, mul_comm (M : base_field), mul_assoc]
  exact mul_mem (natCast_mem O k) hM

theorem mem_of_nat_mul_mem_1 {O : ValuationSubring base_field} {N : ℕ} {c : base_field}
    (hc : (N : base_field) * c ∈ O) (hN : O.valuation (N : base_field) = 1) : c ∈ O := by
  rw [← O.valuation_le_one_iff] at hc ⊢
  rwa [map_mul, hN, one_mul] at hc

theorem exists_common_integral_denominator_5 {ι : Type} (s : Finset ι) (c : ι → base_field) :
    ∃ N : ℕ, 0 < N ∧ ∀ (O : ValuationSubring base_field), ∀ i ∈ s, (N : base_field) * c i ∈ O := by
  choose f eq_zero_of_rat_mul_integral hf using exists_local_integral_of_valuation_mem
  exact ⟨∏ i ∈ s, f (c i), Finset.prod_pos fun i _ => eq_zero_of_rat_mul_integral _, fun O i hi =>
    integral_multiple_of_dvd (hf (c i) O) (Finset.dvd_prod_of_mem (fun i => f (c i)) hi)⟩

theorem exists_pos_nat_mem_of_valuation_eq_one (a : base_field) : ∃ N : ℕ, 0 < N ∧ ∀ O : local_approximation_bound, O.v (N : base_field) = 1 → a ∈ O.PeriodIsogenyData := by
  have hint : IsIntegral ℚ a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  set χ : Polynomial base_field := (minpoly ℚ a).map (algebraMap ℚ base_field) with hχ
  set d : base_field := χ.derivative.eval a with hd
  have has_matrix_derivative_at_ratio : d ≠ 0 := by
    rw [hd, hχ, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ a)
  obtain ⟨N₁, hN₁, h₁⟩ := exists_common_integral_denominator_5 χ.support χ.coeff
  obtain ⟨N₂, hN₂, h₂⟩ := exists_local_integral_of_valuation_mem d
  obtain ⟨N₃, hN₃, h₃⟩ := exists_local_integral_of_valuation_mem d⁻¹
  refine ⟨N₁ * N₂ * N₃, by positivity, fun O hO => ?_⟩
  have hc : ∀ i, χ.coeff i ∈ O.1 := by
    intro i
    by_cases hi : i ∈ χ.support
    · exact mem_of_nat_mul_mem_1 (integral_multiple_of_dvd (h₁ O.1 i hi)
        (dvd_mul_of_dvd_left (dvd_mul_right N₁ N₂) N₃)) hO
    · rw [Polynomial.notMem_support_iff.mp hi]
      exact O.1.zero_mem
  have h_loc_23334 : d ∈ O.1 := mem_of_nat_mul_mem_1
    (integral_multiple_of_dvd (h₂ O.1) (dvd_mul_of_dvd_left (dvd_mul_left N₂ N₁) N₃)) hO
  have h_mem_1863 : d⁻¹ ∈ O.1 := mem_of_nat_mul_mem_1
    (integral_multiple_of_dvd (h₃ O.1) (dvd_mul_left N₃ _)) hO
  have wed_100 : O.v d = 1 := by
    apply le_antisymm ((O.1.valuation_le_one_iff d).2 h_loc_23334)
    calc _ = O.v d * O.v d⁻¹ := by rw [← map_mul, mul_inv_cancel₀ has_matrix_derivative_at_ratio, map_one]
      _ ≤ O.v d * 1 := by gcongr; exact (O.1.valuation_le_one_iff _).2 h_mem_1863
      _ = O.v d := mul_one _
  refine O.local_simple_root_criterion.2 χ a ((minpoly.monic hint).map _) (fun i => ⟨?_, hc i⟩) ?_ wed_100
  · rw [hχ, Polynomial.coeff_map, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ _
  · rw [hχ, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval ℚ a

def base_field_height (a : base_field) : ℝ := (continuous_at_gram_of_coordinates {O | a ∉ O.PeriodIsogenyData}).toReal
theorem exceptional_weight_ne_top (a : base_field) : continuous_at_gram_of_coordinates {O | a ∉ O.PeriodIsogenyData} ≠ ⊤ := by
  obtain ⟨N, hN, hU⟩ := exists_pos_nat_mem_of_valuation_eq_one a
  refine ne_top_of_le_ne_top (measure_nonunit_places_ne_top hN) (gram_coordinate_bound_mono ?_)
  intro O hO h1
  exact hO (hU O h1)

theorem height_eq_exceptional_measure (a : base_field) : ENNReal.ofReal (base_field_height a) = continuous_at_gram_of_coordinates {O | a ∉ O.PeriodIsogenyData} :=
  ENNReal.ofReal_toReal (exceptional_weight_ne_top a)
theorem weight_biunion_le_sum {ι : Type} (s : Finset ι) (T : ι → Set local_approximation_bound) :
    continuous_at_gram_of_coordinates (⋃ i ∈ s, T i) ≤ ∑ i ∈ s, continuous_at_gram_of_coordinates (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measure_empty_eq_zero]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measure_union_le_1 _ _).trans (add_le_add le_rfl ih)

theorem measure_nonintegral_le_sum_height {ι : Type} [Fintype ι] (x : ι → base_field) :
    continuous_at_gram_of_coordinates {O | ∃ i, x i ∉ O.PeriodIsogenyData} ≤ ENNReal.ofReal (∑ i, base_field_height (x i)) := by
  have h_loc_4613 : {O : local_approximation_bound | ∃ i, x i ∉ O.PeriodIsogenyData} = ⋃ i ∈ (Finset.univ : Finset ι), {O : local_approximation_bound | x i ∉ O.PeriodIsogenyData} := by
    ext O
    simp
  calc continuous_at_gram_of_coordinates {O | ∃ i, x i ∉ O.PeriodIsogenyData}
      ≤ ∑ i, continuous_at_gram_of_coordinates {O | x i ∉ O.PeriodIsogenyData} := h_loc_4613 ▸ weight_biunion_le_sum _ _
    _ = ∑ i, ENNReal.ofReal (base_field_height (x i)) := by simp only [height_eq_exceptional_measure]
    _ = ENNReal.ofReal (∑ i, base_field_height (x i)) :=
      (ENNReal.ofReal_sum_of_nonneg fun i _ => ENNReal.toReal_nonneg).symm
theorem height_le_sum_of_generators {ι : Type} [Fintype ι] (x : ι → base_field) {a : base_field} (h : ∀ E : Subfield base_field, (∀ i, x i ∈ E) → a ∈ E) :
    base_field_height a ≤ ∑ i, base_field_height (x i) := by
  have hsub : {O : local_approximation_bound | a ∉ O.PeriodIsogenyData} ⊆ {O : local_approximation_bound | ∃ i, x i ∉ O.PeriodIsogenyData} := by
    intro O hO
    by_contra eva_108
    exact hO (h O.PeriodIsogenyData fun i => by
      by_contra hi
      exact eva_108 ⟨i, hi⟩)
  have hle : ENNReal.ofReal (base_field_height a) ≤ ENNReal.ofReal (∑ i, base_field_height (x i)) := by
    rw [height_eq_exceptional_measure]
    exact (gram_coordinate_bound_mono hsub).trans (measure_nonintegral_le_sum_height x)
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).1 hle
theorem bounded_height_on_finite_extension (K : IntermediateField ℚ base_field) [FiniteDimensional ℚ K] : ∃ C, ∀ a ∈ K, base_field_height a ≤ C := by
  let b := Module.finBasis ℚ K
  refine ⟨∑ i, base_field_height (b i : base_field), fun a ha => height_le_sum_of_generators (fun i => (b i : base_field)) fun E hE => ?_⟩
  have key : a = ∑ i, ((b.repr ⟨a, ha⟩ i : ℚ) : base_field) * (b i : base_field) := by
    have h := congrArg (fun y : K => (y : base_field)) (b.sum_repr ⟨a, ha⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h
    conv_lhs => rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, eq_ratCast]
  rw [key]
  exact E.sum_mem fun i _ => E.mul_mem (SubfieldClass.ratCast_mem E _) (hE i)
theorem nat_abs_discr_le_of_generator {ι : Type} [Fintype ι] (x : ι → base_field) : Real.log |(discr (translated_modular_norm.gen x).F : ℝ)| ≤
    (finrank ℚ (translated_modular_norm.gen x).F : ℝ) ^ 3 * ∑ i, base_field_height (x i) := by
  classical
  have hx : ∀ (E : Subfield base_field), (∀ i, x i ∈ E) → ∀ a ∈ (translated_modular_norm.gen x).F, a ∈ E := fun E h a ha =>
    (IntermediateField.adjoin_le_iff (T := E.toIntermediateField fun q => by simp)).2 (Set.range_subset_iff.2 h) ha
  generalize translated_modular_norm.gen x = K at hx ⊢
  have padic_field_derivation := Int.natAbs_ne_zero.2 (discr_ne_zero K.F)
  have d0 : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast finrank_pos
  obtain ⟨s, hs⟩ : ∃ s, s = (discr K.F).natAbs.primeFactors := ⟨_, rfl⟩
  have sp : ∀ p ∈ s, p.Prime := fun p h => Nat.prime_of_mem_primeFactors (hs ▸ h)
  have m0 := Finset.prod_pos fun p h => (sp p h).pos
  have h1 := Int.natAbs_dvd_natAbs.2 (CountingFields_1.InvariantPolynomialCorrespondence.discriminant_dvd_rank_pow K.F _ m0 fun p hp h => Finset.dvd_prod_of_mem _
    (hs ▸ Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd.1 h, padic_field_derivation⟩))
  rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
  have h2 := Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero padic_field_derivation)) (Nat.cast_le.2 (Nat.le_of_dvd (pow_pos m0 _) h1))
  rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, Real.log_pow, Nat.cast_prod,
    Real.log_prod fun p h => Nat.cast_ne_zero.2 (sp p h).ne_zero, ← Finset.sum_coe_sort] at h2
  choose w y e1 e2 spe_100 using fun p : s => exists_place_with_intermediate_value (F := K.F) (sp p p.2)
    (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors (hs ▸ p.2)))
  have h3 := (measure_specialization_preimage K (Finset.univ.image w)).ge.trans ((gram_coordinate_bound_mono fun O hO => by_contra fun e => by
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 hO
    have a1 : O.v (y p) < 1 := not_le.1 fun l => (e2 p).not_ge (by
      simpa [hp] using (K.nat_abs_resultant_derivative_le O 1 (y p)).2 (by simpa using l))
    have a2 := O.local_simple_root_criterion.1 _ (hx _ (fun i => not_not.1 fun h => e ⟨i, h⟩) _ (y p).2) a1
    rw [← K.residue_specialization_kernel O, ← hp, e1] at a2
    exact (spe_100 p).not_ge (hp ▸ (K.nat_abs_resultant_derivative_le O (y p) (p : ℕ)).2 (by simpa using a2))).trans (measure_nonintegral_le_sum_height x))
  replace h3 := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)).1 h3
  rw [translated_modular_norm.wt, div_le_iff₀ d0,
    Finset.sum_image fun p _ q _ e => Subtype.ext (by rw [← e1 p, ← e1 q, e])] at h3
  have h4 : ∑ p : s, Real.log (p : ℕ) ≤ ∑ p, ranked_value_space_of_polynomial_relations (w p) := Finset.sum_le_sum fun p _ =>
    (by rw [← e1 p]; exact (ranked_value_space_pos (w p)).2.1.trans (ranked_value_space_pos (w p)).1)
  refine h2.trans ((mul_le_mul_of_nonneg_left (h4.trans h3) (Nat.cast_nonneg _)).trans_eq ?_)
  simp only [base_field_height]; push_cast; ring


end
end ValuedFieldExtensions_6
