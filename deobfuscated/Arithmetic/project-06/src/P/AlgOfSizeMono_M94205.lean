module
public import P.NumberFieldLinearIndependenceBound_M66576
import P.FieldModuleCondition_M69953
import P.EffectiveFormBoundMono_M06258
import P.PolynomialParameterBoundOfPowLe_M22829

@[expose] public section

namespace w_arith.HeightOneArithmetic

open w_arith.V.SchemeSetting_1 w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1 w_arith.polynomial_submodule_integrality_condition w_arith.LogarithmicHeights_1 w_arith.HeightOneArithmetic.polynomial_system_and_hypothesis_reduction
open AlgebraicGeometry CategoryTheory NumberField Module MvPolynomial w_arith.V.SchemeSetting_1.ProperIntegralSchemeData AbcStatement_1

private theorem aeval_smul_of_is_homogeneous {σ F : Type} [Finite σ] [Field F]
    {g : MvPolynomial σ ℤ} {n : ℕ} (hg : g.IsHomogeneous n) (c : F) (y : σ → F) :
    aeval (c • y) g = c ^ n * aeval y g := by
  have := Fintype.ofFinite σ
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, e i = n := by
    rw [← hg (mem_support_iff.mp he), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private theorem projective_height_smul_1 (P : AbcStatement_1.Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) {c : F} (hc : c ≠ 0) :
    P.projective_height_1 (c • y) = P.projective_height_1 y := by
  unfold AbcStatement_1.Pair.projective_height_1
  congr 1
  refine finsum_congr fun v => ?_
  have wed_100 : (0 : WithZero (Multiplicative ℤ)) < v.valuation F c :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc)
  have key : (∀ j, ∃ b, v.valuation F (aeval (c • y) (P.g j)) <
      v.valuation F ((c • y) b) ^ P.deg j) ↔
      (∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j) := by
    refine forall_congr' fun j => exists_congr fun b => ?_
    rw [aeval_smul_of_is_homogeneous (P.homogeneous j), Pi.smul_apply, smul_eq_mul, map_mul,
      map_mul, map_pow, mul_pow]
    exact mul_lt_mul_iff_right₀ (pow_pos wed_100 _)
  rw [key]

private theorem map_germ_const {k : Type} [Field k] (V : ProperIntegralSchemeData k)
    (x : V.X) (c : k) :
    algebraMap (V.X.presheaf.stalk x) V.K (V.X.presheaf.germ ⊤ x trivial (V.const c)) =
      algebraMap k V.K c := by
  rw [V.algebraMap_eq, RingHom.algebraMap_toAlgebra]
  simp only [const]
  have h := V.X.presheaf.germ_stalkSpecializes_apply (U := ⊤) (y := x) trivial
    ((genericPoint_spec V.X).specializes trivial)
    (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom c)
  exact h.trans rfl

private theorem aeval_map_int {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (c : σ → A)
    (f : MvPolynomial σ ℤ) : aeval (fun j => ρ (c j)) f = ρ (aeval c f) := by
  induction f using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

private theorem alg_111 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : Alg_102 g y x) : Alg_102 g' y x :=
  exceptional_mono_1 h hx

private theorem pair_bound_mono {g g' : ℕ} {P : AbcStatement_1.Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : g ≤ g') (hP : height_index_condition g P T) : height_index_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => alg_111 h (hP.2.2.1 b),
    fun j => effective_form_bound_mono h (hP.2.2.2 j)⟩

private theorem paired_coordinate_eq_ratio_1 {k : Type} [Field k] [NumberField k]
    (V : ProperIntegralSchemeData k) (θ : 𝓞 k) (i : Fin (V.M + 1)) :
    V.exists_homogeneous_tensor_poly θ (paired_coordinate_index i) = V.coord i / V.coord 0 := by
  have e1 : (2 * i.val) / 2 = i.val := by omega
  have e2 : (2 * i.val) % 2 = 0 := by omega
  simp [exists_homogeneous_tensor_poly, integral_parameter_coordinate, paired_coordinate_index, e1, e2]

private theorem parameter_coordinate_eq_cast {k : Type} [Field k] [NumberField k]
    (V : ProperIntegralSchemeData k) (θ : 𝓞 k) :
    V.exists_homogeneous_tensor_poly θ ⟨1, by omega⟩ = algebraMap k V.K (θ : k) := by
  simp [exists_homogeneous_tensor_poly, integral_parameter_coordinate, div_self (V.diagonal_generator_ne_zero_1 0)]


private theorem exists_coordinates_of_first_ne_zero {k : Type} [Field k] [NumberField k] {V : ProperIntegralSchemeData k}
    {F : Type} [Field F] [Algebra k F] (θ : 𝓞 k) (P : V.FieldValuedPoint F) {y : Fin (V.M + 1) → F}
    (hy : point_relation P V.coord y) (hy0 : y 0 ≠ 0) :
    ∃ c : Fin (2 * V.M + 1 + 1) → V.X.presheaf.stalk P.pt,
      (∀ j, algebraMap _ V.K (c j) = V.exists_homogeneous_tensor_poly θ j) ∧
      ∀ j, P.iso ((V.X.residue P.pt).hom (c j)) = (y 0)⁻¹ * integral_parameter_coordinate V.M θ y j := by
  obtain ⟨w, b, hw, hb, -, hyb⟩ := hy
  have hunit : IsUnit (b 0) := by
    by_contra h
    apply hy0
    rw [hyb 0]
    have : (V.X.residue P.pt).hom (b 0) = 0 :=
      (IsLocalRing.residue_eq_zero_iff (b 0)).mpr ((IsLocalRing.mem_maximalIdeal _).mpr h)
    rw [this, map_zero]
  have analytic_polynomial_condition_of_special_linear : algebraMap _ V.K (b 0) ≠ 0 := (hunit.map _).ne_zero
  have h_loc_12721 : ∀ i, V.coord i / V.coord 0 =
      algebraMap _ V.K (b i) / algebraMap _ V.K (b 0) := by
    intro i; rw [hb i, hb 0, smul_eq_mul, smul_eq_mul, mul_div_mul_right _ _ hw]
  refine ⟨fun j => b ⟨j / 2, by have := j.isLt; omega⟩ * ↑hunit.unit⁻¹ *
      V.X.presheaf.germ ⊤ P.pt trivial (V.const (θ : k)) ^ (j.val % 2), fun j => ?_, fun j => ?_⟩
  · simp only [map_mul, map_pow, map_germ_const, exists_homogeneous_tensor_poly, integral_parameter_coordinate, h_loc_12721, map_units_inv,
      IsUnit.unit_spec]
    rw [div_eq_mul_inv]
  · have hρ : ∀ s, P.iso ((V.X.residue P.pt).hom s) =
        (P.iso.toRingHom.comp (V.X.residue P.pt).hom) s := fun s => rfl
    rw [hρ, map_mul, map_mul, map_pow, map_units_inv, IsUnit.unit_spec, ← hρ, ← hρ, ← hρ,
      P.residue_const, ← hyb, ← hyb, integral_parameter_coordinate]
    ring


private theorem projective_height_estimate (complex_function_pairing : number_field_extension_condition_11) (hoff : exists_integral_homogeneous_separator)
    (exh_100 : regular_differential_of_divisor_condition) (hconst : algebraic_parameter_bound) (house_zero_2 : specialization_complexity_bound) (hgen : extension_bound_for_linear_independence)
    (hcomp : intermediate_field_height_bound_4 fun g => g * number_field_linear_independence_bound_1 g) (g : ℕ) {k : Type} [Field k]
    [NumberField k] {V : ProperIntegralSchemeData k} {D : V.X.IdealSheafData} (d : V.PrimitiveElementDerivationData D)
    (T : Fin V.dim → Fin (V.M + 1)) {a N : ℕ} {ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]}
    (hD : ideal_sheaf_condition_2 D) (hω : ∀ i, V.differential_divisor_condition D a (ω i)) (ha : a ≤ g)
    (log_height_le_of_size_bound : differential_family_condition g d T ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (hP : P.pt ∉ D.support)
    {y : Fin (V.M + 1) → F} {z : Fin (N + 1) → F} (hy : point_relation P V.coord y)
    (hz : point_relation P ω z) (hy0 : y 0 ≠ 0) :
    ∃ (f : Fin (N + 1) → V.K) (p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ)
      (q : V.K) (y' : Fin (2 * V.M + 1 + 1) → F),
      NumberFieldProjectiveHeights.height_pair_condition_1 (4 * (g + 1) ^ 2) d.unit_torsion_decomposition (fun l => paired_coordinate_index (T l)) 1 a f ∧
      (∀ i, d.unit_torsion_decomposition.is_regular_differential 1 a (f i)) ∧ (∀ i, Bounded_1 (4 * (g + 1) ^ 2) (p i)) ∧
      (∀ i, q * f i = aeval d.unit_torsion_decomposition.x (p i)) ∧ Specialises_1 d.unit_torsion_decomposition.x y' ∧
      (y' ∘ fun l => paired_coordinate_index (T l)) = (fun l => y (T l) / y 0) ∧
      (Exceptional_1 (tower_1 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1))) (fun l => y (T l) / y 0) ∨
        Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z) ∧
      d.unit_torsion_decomposition.projective_height_1 y' = d.unit_torsion_decomposition.projective_height_1 (integral_parameter_coordinate V.M d.θ y) ∧
      Height.logHeight y' = Height.logHeight (integral_parameter_coordinate V.M d.θ y) ∧
      (finrank ℚ k : ℝ) * d.unit_torsion_decomposition.projective_height_1 (integral_parameter_coordinate V.M d.θ y) ≤
        V.ideal_sheaf_height D y + ((g * number_field_linear_independence_bound_1 g : ℕ) : ℝ) ∧
      Height.logHeight (integral_parameter_coordinate V.M d.θ y) ≤
        Height.logHeight y + ((g * number_field_linear_independence_bound_1 g : ℕ) : ℝ) * finrank k F ∧
      finrank ℚ k ≤ g ∧ |discr k| ≤ number_field_linear_independence_bound_1 g := by
  classical
  have h_loc_19305 : N + 1 ≤ g := log_height_le_of_size_bound.2.1
  have hM : 2 * V.M + 1 + d.r ≤ g := log_height_le_of_size_bound.1.1
  have hn : V.dim ≤ g + 1 := by
    have hinj := (log_height_le_of_size_bound.1.2.1.injective).of_comp
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    change V.dim ≤ 2 * V.M + 1 + 1 at this
    omega
  set x := V.exists_homogeneous_tensor_poly d.θ with hx
  obtain ⟨E, hE, h_inj_151⟩ := complex_function_pairing k V.K V.dim (field_module_condition_2 k V) d.aev_100
  choose h_arg_5187 h_mem_332 h_arg_3757 using log_height_le_of_size_bound.2.2
  choose nonarchimedean_sum_le_one_mul nb hna hnb h_ne_zero_1225 hnab using h_mem_332
  set W := exteriorPower.ιMulti V.K V.dim
    (fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)) with hW
  have h_loc_1008 : ∀ i, E (ω i) = h_arg_5187 i * E W := fun i => by rw [h_arg_3757 i, map_smul, smul_eq_mul]
  obtain ⟨w, α, hw, hα, ⟨i₁, hi₁⟩, h_loc_6159⟩ := hz
  have h_loc_17721 : ω i₁ ≠ 0 := by rw [hα i₁]; exact smul_ne_zero (hi₁.map _).ne_zero hw
  have h_ne_zero_396 : E (ω i₁) ≠ 0 := fun h => h_loc_17721 (h_inj_151 (h.trans (map_zero E).symm))
  have blo_104 : E W ≠ 0 := fun h => h_ne_zero_396 (by rw [h_loc_1008, h, mul_zero])
  have hu : ∀ l, x (paired_coordinate_index (T l)) ≠ 0 := fun l => V.homogeneous_tensor_poly_ne_zero d.θ d.theta_ne_zero _
  have h_loc_1625 : d.unit_torsion_decomposition.der_117 (d.unit_torsion_decomposition.x ∘ fun l => paired_coordinate_index (T l)) =
      (∏ l, x (paired_coordinate_index (T l)))⁻¹ * E W := by
    rw [hW, hE, ← Finset.prod_inv_distrib, ← Matrix.det_mul_column]
    change (Matrix.of fun i j => d.aev_100 j (x (paired_coordinate_index (T i))) / x (paired_coordinate_index (T i))).det = _
    congr 1
    ext i j
    simp only [Matrix.of_apply, hx, paired_coordinate_eq_ratio_1]
    rw [div_eq_inv_mul]
  set q := (∏ i, aeval x (nb i)) / E W with h_arg_1052
  have tan_101 : q ≠ 0 := div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => h_ne_zero_1225 i) blo_104
  set p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ :=
    fun i => nonarchimedean_sum_le_one_mul i * ∏ j ∈ Finset.univ.erase i, nb j with h_loc_5588
  have hq : ∀ i, q * E (ω i) = aeval x (p i) := by
    intro i
    have h1 : q * (h_arg_5187 i * E W) = (∏ j, aeval x (nb j)) * h_arg_5187 i := by
      rw [h_arg_1052]; field_simp
    rw [h_loc_1008, h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h_loc_5588]
    simp only [map_mul, map_prod]
    rw [← hnab i]
    ring
  have hp : ∀ i, Bounded_1 (4 * (g + 1) ^ 2) (p i) := by
    intro i
    refine effective_form_bound_mono ?_ (mv_polynomial_mul_bounded_add (hna i) (bounded_finset_prod _ nb fun j _ => hnb j))
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
    have : N * g ≤ g * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h_le_6850 : NumberFieldProjectiveHeights.height_pair_condition_1 (4 * (g + 1) ^ 2) d.unit_torsion_decomposition (fun l => paired_coordinate_index (T l)) 1 a
      fun i => E (ω i) := by
    refine ⟨pair_bound_mono (by nlinarith) log_height_le_of_size_bound.1, by nlinarith, fun i => ?_⟩
    refine ⟨nonarchimedean_sum_le_one_mul i * ∏ l, X (paired_coordinate_index (T l)), nb i,
      effective_form_bound_mono ?_ (mv_polynomial_mul_bounded_add (hna i) (bounded_finset_prod _ _ fun l _ => degree_coeff_bound_variable _)),
      effective_form_bound_mono (by nlinarith) (hnb i), h_ne_zero_1225 i, ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      nlinarith
    · have key : aeval x (nb i) * (E (ω i) / ((∏ l, x (paired_coordinate_index (T l)))⁻¹ * E W)) =
          aeval x (nonarchimedean_sum_le_one_mul i * ∏ l, X (paired_coordinate_index (T l))) := by
        rw [h_loc_1008, map_mul, map_prod]
        simp only [aeval_X]
        rw [← hnab i]
        have height_bound_prod : ∏ l, x (paired_coordinate_index (T l)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l _ => hu l
        field_simp
        exact mul_comm _ _
      rw [pow_one, h_loc_1625]
      exact key
  have h_le_5518 : ∀ i, d.unit_torsion_decomposition.is_regular_differential 1 a (E (ω i)) := fun i =>
    exh_100 k V D hD d E hE a (ω i) (hω i)
  obtain ⟨c, hc, h_loc_19504⟩ := exists_coordinates_of_first_ne_zero d.θ P hy hy0
  set ρ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom with hρ
  set y' : Fin (2 * V.M + 1 + 1) → F := fun j => ρ (c j) with h_arg_1939
  have hy' : y' = (y 0)⁻¹ • integral_parameter_coordinate V.M d.θ y := funext fun j => h_loc_19504 j
  have hcx : (fun j => algebraMap _ V.K (c j)) = x := funext hc
  have exi_115 : ∀ f : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ,
      algebraMap _ V.K (aeval c f) = aeval x f := fun f => by rw [← aeval_map_int, hcx]
  have h_loc_12067 : ∀ f : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, aeval x f = 0 →
      aeval y' f = 0 := by
    intro f hf
    have h0 : aeval c f = 0 :=
      IsFractionRing.injective _ V.K (by rw [exi_115, map_zero]; exact hf)
    rw [h_arg_1939, aeval_map_int, h0, map_zero]
  have hspec : Specialises_1 d.unit_torsion_decomposition.x y' := h_loc_12067
  have hyT : (y' ∘ fun l => paired_coordinate_index (T l)) = fun l => y (T l) / y 0 := by
    funext l
    have e1 : (2 * (T l).val) / 2 = (T l).val := by omega
    have e2 : (2 * (T l).val) % 2 = 0 := by omega
    simp only [Function.comp_apply, hy', Pi.smul_apply, smul_eq_mul, integral_parameter_coordinate, paired_coordinate_index, e1,
      e2, pow_zero, mul_one]
    rw [div_eq_inv_mul]
  set s := aeval c (p i₁) * ↑hi₁.unit⁻¹ with h_arg_579
  have hα0 : algebraMap _ V.K (α i₁) ≠ 0 := (hi₁.map _).ne_zero
  have hs : algebraMap _ V.K s = q * E w := by
    rw [h_arg_579, map_mul, map_units_inv, IsUnit.unit_spec, exi_115, ← hq, hα i₁, map_smul, smul_eq_mul]
    field_simp
  have hps : ∀ i, aeval c (p i) = α i * s := fun i =>
    IsFractionRing.injective _ V.K (by
      rw [exi_115, ← hq, map_mul, hs, hα i, map_smul, smul_eq_mul]
      ring)
  have hpz : (fun i => aeval y' (p i)) = ρ s • z := by
    funext i
    rw [h_arg_1939, aeval_map_int, hps, map_mul, Pi.smul_apply, smul_eq_mul, h_loc_6159 i, mul_comm]
    rfl
  have h_mem_2233 : Exceptional_1 (tower_1 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1))) (fun l => y (T l) / y 0) ∨
      Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z := by
    by_cases hlo_200 : ρ s = 0
    · left
      have hp1 : aeval x (p i₁) ≠ 0 := by rw [← hq]; exact mul_ne_zero tan_101 h_ne_zero_396
      have h0 : aeval y' (p i₁) = 0 := by
        have := congrFun hpz i₁
        rw [Pi.smul_apply, hlo_200, zero_smul] at this
        exact this
      rw [← hyT]
      exact house_zero_2 (4 * (g + 1) ^ 2) V.K F V.dim (2 * V.M + 1 + 1) x (fun l => paired_coordinate_index (T l)) (p i₁) y'
        (by nlinarith) d.unit_torsion_decomposition.integral_comparison_eq log_height_le_of_size_bound.1.2.1 (fun l => alg_111 (by nlinarith) (log_height_le_of_size_bound.1.2.2.1 l))
        (hp i₁) hp1 hspec h0
    · right
      rw [hpz, Height.logHeight_smul_eq_logHeight _ hlo_200]
  have h_loc_3681 : Exceptional_1 g (fun _ : Unit => algebraMap k V.K (d.θ : k)) := by
    refine hconst g V.K (Fin V.dim) (fun l => x (paired_coordinate_index (T l))) (algebraMap k V.K (d.θ : k)) log_height_le_of_size_bound.1.2.1
      (Algebra.IsAlgebraic.isAlgebraic (d.θ : k)).algebraMap ?_
    rw [← parameter_coordinate_eq_cast V d.θ]
    exact log_height_le_of_size_bound.1.2.2.1 ⟨1, by change 1 < 2 * V.M + 1 + 1; omega⟩
  have h_le_7363 : Exceptional_1 g (fun _ : Unit => (d.θ : k)) := by
    obtain ⟨H, h0, hb, h_loc_8439⟩ := h_loc_3681
    refine ⟨H, h0, hb, (algebraMap k V.K).injective ?_⟩
    rw [map_zero, ← aeval_map_int]
    exact h_loc_8439
  obtain ⟨hκ, hdisc, -⟩ := hgen g k d.θ d.theta_ne_zero d.adjoin_theta_eq_top h_le_7363
  obtain ⟨hc1, nor_101⟩ := hcomp g k V D d h_le_7363 F y (hoff k V D F P y hP hy)
    (fun h => hy0 (by rw [h]; rfl))
  refine ⟨fun i => E (ω i), p, q, y', h_le_6850, h_le_5518, hp, hq, hspec, hyT, h_mem_2233, ?_, ?_, hc1, nor_101,
    hκ, hdisc⟩
  · rw [hy']
    exact projective_height_smul_1 d.unit_torsion_decomposition (integral_parameter_coordinate V.M d.θ y) (inv_ne_zero hy0)
  · rw [hy', Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hy0)]


private theorem real_parameter_bound_2 {BoundedAlgebraicInteger finite_place_sum IrreducibleChartCriterion scaled_matrix_product_expansion packing_degree_bound_1 c X ε ε' a κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (h_loc_6186 : ε' ≤ ε) (congruent_one_pow : ε' ≤ 1) (ha : 0 ≤ a) (hε0 : 0 ≤ ε') (h_mem_1209 : 0 ≤ IrreducibleChartCriterion) (hc : 0 ≤ c)
    (htop : BoundedAlgebraicInteger / (κ * r) ≤ ((1 : ℕ) : ℝ) * scaled_matrix_product_expansion + (a + ε') * (finite_place_sum / (κ * r)) + X)
    (htc : κ * scaled_matrix_product_expansion ≤ packing_degree_bound_1 + c) (hHs : finite_place_sum ≤ IrreducibleChartCriterion + c * r) :
    BoundedAlgebraicInteger / r ≤ packing_degree_bound_1 + (a + ε) * (IrreducibleChartCriterion / r) + (κ * X + c + (a + 1) * c) := by
  have e1 : BoundedAlgebraicInteger / r = κ * (BoundedAlgebraicInteger / (κ * r)) := by field_simp
  have e2 : κ * (((1 : ℕ) : ℝ) * scaled_matrix_product_expansion + (a + ε') * (finite_place_sum / (κ * r)) + X) =
      κ * scaled_matrix_product_expansion + (a + ε') * (finite_place_sum / r) + κ * X := by
    field_simp
    ring
  have h1 := mul_le_mul_of_nonneg_left htop hκ.le
  rw [e2, ← e1] at h1
  have h3 : finite_place_sum / r ≤ IrreducibleChartCriterion / r + c := by
    rw [div_add' _ _ _ hr.ne', div_le_div_iff_of_pos_right hr]
    linarith
  have h_loc_24669 : (a + ε') * (finite_place_sum / r) ≤ (a + ε') * (IrreducibleChartCriterion / r) + (a + ε') * c := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have h4 : (a + ε') * (IrreducibleChartCriterion / r) ≤ (a + ε) * (IrreducibleChartCriterion / r) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg h_mem_1209 hr.le)
  have h5 : (a + ε') * c ≤ (a + 1) * c := mul_le_mul_of_nonneg_right (by linarith) hc
  linarith


private theorem bounded_degree_ramification_estimate {k : Type} [Field k] [NumberField k] {c : ℕ}
    (h : |discr k| ≤ c) : Real.log |(discr k : ℝ)| ≤ c := by
  have hpos : (0 : ℝ) < |(discr k : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero k)
  have hc : |(discr k : ℝ)| ≤ c := by exact_mod_cast h
  linarith [Real.log_le_sub_one_of_pos hpos]

private theorem log_abs_discr_nonneg_2 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| := by
  refine Real.log_nonneg ?_
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private theorem mul_rpow_neg_le (g : ℕ) : 1 / (((4 * (g + 1) ^ 2 : ℕ) : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
  have h : g ≤ 4 * (g + 1) ^ 2 := by nlinarith
  have h' : (g : ℝ) ≤ ((4 * (g + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
  gcongr

private theorem one_div_succ_le_one (g : ℕ) : 1 / (((4 * (g + 1) ^ 2 : ℕ) : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg (4 * (g + 1) ^ 2) : (0 : ℝ) ≤ _)]

private theorem log_pow_mono {κ g r B B' : ℕ} (hκ : 0 < κ) (h_loc_9537 : κ ≤ g) (hr : 1 ≤ r) (hB : B ≤ B') :
    (1 + Real.log ((κ : ℝ) * r)) ^ B ≤ (1 + Real.log ((g : ℝ) * r)) ^ B' := by
  have h_le_1469 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h_loc_7299 : (κ : ℝ) ≤ g := by exact_mod_cast h_loc_9537
  have h1 : (1 : ℝ) ≤ κ * r := by nlinarith
  have h2 : (κ : ℝ) * r ≤ g * r := by nlinarith
  have h0 : 0 ≤ Real.log ((κ : ℝ) * r) := Real.log_nonneg h1
  have h3 : Real.log ((κ : ℝ) * r) ≤ Real.log ((g : ℝ) * r) := Real.log_le_log (by linarith) h2
  calc (1 + Real.log ((κ : ℝ) * r)) ^ B ≤ (1 + Real.log ((g : ℝ) * r)) ^ B :=
        pow_le_pow_left₀ (by linarith) (by linarith) B
    _ ≤ (1 + Real.log ((g : ℝ) * r)) ^ B' := pow_le_pow_right₀ (by linarith) hB

private theorem valuation_estimate_of_specialization_bounds (complex_function_pairing : number_field_extension_condition_11) (hoff : exists_integral_homogeneous_separator) (exh_100 : regular_differential_of_divisor_condition)
    (height_ratio_le : ∀ (P : Pair) (k : ℕ) (f : P.K), P.is_regular_differential 1 k f → height_pair_condition P 1 k f) (hconst : algebraic_parameter_bound)
    (house_zero_2 : specialization_complexity_bound) (hgen : extension_bound_for_linear_independence) (hcomp : intermediate_field_height_bound_4 fun g => g * number_field_linear_independence_bound_1 g)
    {S E : ℕ → ℕ} (hSE : ∀ {g κ r : ℕ}, κ ≤ g → S (4 * (g + 1) ^ 2 + κ * r) ≤ E (g + r))
    (h_arg_8982 : ∀ g, S (4 * (g + 1) ^ 2) ≤ E g)
    (hC : ∀ {g a κ r : ℕ}, a ≤ g → κ ≤ g → κ * S (4 * (g + 1) ^ 2 + κ * r) +
      (g * number_field_linear_independence_bound_1 g + (a + 1) * (g * number_field_linear_independence_bound_1 g)) + number_field_linear_independence_bound_1 g ≤ E (g + r))
    (analytic_geometry : ∀ {g a κ : ℕ}, a ≤ g → κ ≤ g →
      κ * S (4 * (g + 1) ^ 2) + (g * number_field_linear_independence_bound_1 g + (a + 1) * (g * number_field_linear_independence_bound_1 g)) ≤ E g)
    (int_109 : ∀ g r, tower_1 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1)) ≤ E (g + r))
    (h_diff : ∀ g, tower_1 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1)) ≤ E g) :
    (polynomial_submodule_integrality_condition.degree_height_condition_1 S → coset_uniform_error_bound E) ∧
      (polynomial_submodule_integrality_condition.height_bound_with_error (fun g _ => S g) (fun g _ d L => logarithmic_degree_bound (S g) d L) →
        uniform_error_bound_1 (fun g _ => E g) fun g r L _ => E g * (L / r + (1 + Real.log (g * r)) ^ E g)) := by
  refine ⟨fun h_loc_19495 => ?_, fun h_loc_1188 => ?_⟩
  · intro g k _ _ V D d T a N ω hD hω ha log_height_le_of_size_bound F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', h_le_6850, h_le_5518, hp, hq, hspec, hyT, h_mem_2233, htc, hHs, hc1, nor_101, hκ, hdisc⟩ :=
      projective_height_estimate complex_function_pairing hoff exh_100 hconst house_zero_2 hgen hcomp g d T hD hω ha log_height_le_of_size_bound P hP hy hz hy0
    have exists_weighted_homogeneous_monic_relation : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have h_lt_659 : 0 < finrank ℚ k := Module.finrank_pos
    rcases h_loc_19495 (4 * (g + 1) ^ 2) d.unit_torsion_decomposition _ 1 a (N + 1) f p q h_le_6850 (fun i => height_ratio_le _ _ _ (h_le_5518 i)) hp hq F y'
      hspec with hex | hineq
    · left
      have hex' : Exceptional_1 (S (4 * (g + 1) ^ 2 + finrank ℚ F))
          (fun l => y' (paired_coordinate_index (T l))) := hex
      rw [show (fun l => y' (paired_coordinate_index (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      refine exceptional_mono_1 ?_ hex'
      change S _ ≤ E (g + finrank k F)
      rw [← exists_weighted_homogeneous_monic_relation]
      exact hSE hκ
    rcases h_mem_2233 with hex | hH
    · exact Or.inl (exceptional_mono_1 (int_109 g _) hex)
    right
    have h_loc_24613 : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.unit_torsion_decomposition.projective_height_1 y' +
          ((a : ℝ) + 1 / ((4 * (g + 1) ^ 2 : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
            ((S (4 * (g + 1) ^ 2 + finrank ℚ F) : ℕ) : ℝ)) := hineq
    rw [hH, htc, hHs] at h_loc_24613
    have h_loc_21288 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast exists_weighted_homogeneous_monic_relation.symm
    rw [h_loc_21288] at h_loc_24613
    have h_loc_3471 := real_parameter_bound_2 (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast h_lt_659)
      (by exact_mod_cast hr) (mul_rpow_neg_le g) (one_div_succ_le_one g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      h_loc_24613 hc1 nor_101
    refine h_loc_3471.trans ?_
    have h_lt_325 := bounded_degree_ramification_estimate hdisc
    have h_loc_2983 : (finrank ℚ k : ℝ) * ((S (4 * (g + 1) ^ 2 + finrank ℚ k * finrank k F) : ℕ) : ℝ) +
        (((g * number_field_linear_independence_bound_1 g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * number_field_linear_independence_bound_1 g : ℕ) : ℝ)) +
        ((number_field_linear_independence_bound_1 g : ℕ) : ℝ) ≤ ((E (g + finrank k F) : ℕ) : ℝ) := by
      exact_mod_cast hC ha hκ
    have h_loc_11654 : (finrank ℚ k : ℝ) ≠ 0 := by exact_mod_cast h_lt_659.ne'
    have hrR : (finrank k F : ℝ) ≠ 0 := by exact_mod_cast (by omega : finrank k F ≠ 0)
    have e : (finrank ℚ k : ℝ) * (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| /
        ((finrank ℚ k : ℝ) * finrank k F))) = Real.log |(discr F : ℝ)| / finrank k F := by
      rw [Nat.cast_one, one_mul]
      field_simp
    have e' : ((S (4 * (g + 1) ^ 2 + finrank ℚ k * finrank k F) : ℕ) : ℝ) =
        ((S (4 * (g + 1) ^ 2 + finrank ℚ F) : ℕ) : ℝ) := by rw [exists_weighted_homogeneous_monic_relation]
    rw [mul_add, e, ← e']
    linarith
  · intro g k _ _ V D d T a N ω hD hω ha log_height_le_of_size_bound F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', h_le_6850, h_le_5518, hp, hq, hspec, hyT, h_mem_2233, htc, hHs, hc1, nor_101, hκ, -⟩ :=
      projective_height_estimate complex_function_pairing hoff exh_100 hconst house_zero_2 hgen hcomp g d T hD hω ha log_height_le_of_size_bound P hP hy hz hy0
    have exists_weighted_homogeneous_monic_relation : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have h_lt_659 : 0 < finrank ℚ k := Module.finrank_pos
    rcases h_loc_1188 (4 * (g + 1) ^ 2) d.unit_torsion_decomposition _ 1 a (N + 1) f p q h_le_6850 (fun i => height_ratio_le _ _ _ (h_le_5518 i)) hp hq F y'
      hspec with hex | hineq
    · left
      have hex' : Exceptional_1 (S (4 * (g + 1) ^ 2)) (fun l => y' (paired_coordinate_index (T l))) := hex
      rw [show (fun l => y' (paired_coordinate_index (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      exact exceptional_mono_1 (h_arg_8982 g) hex'
    rcases h_mem_2233 with hex | hH
    · exact Or.inl (exceptional_mono_1 (h_diff g) hex)
    right
    have h_loc_24613 : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.unit_torsion_decomposition.projective_height_1 y' +
          ((a : ℝ) + 1 / ((4 * (g + 1) ^ 2 : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F +
            (1 + Real.log (finrank ℚ F)) ^ S (4 * (g + 1) ^ 2)) := hineq
    rw [hH, htc, hHs] at h_loc_24613
    have h_loc_21288 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast exists_weighted_homogeneous_monic_relation.symm
    rw [h_loc_21288] at h_loc_24613
    have h_loc_3471 := real_parameter_bound_2 (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast h_lt_659)
      (by exact_mod_cast hr) (mul_rpow_neg_le g) (one_div_succ_le_one g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      h_loc_24613 hc1 nor_101
    refine h_loc_3471.trans ?_
    beta_reduce
    have hL := log_abs_discr_nonneg_2 F
    have h_loc_14001 : ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) ≤ ((E g : ℕ) : ℝ) := by
      exact_mod_cast h_arg_8982 g
    have h_loc_15537 : (finrank ℚ k : ℝ) * ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) +
        (((g * number_field_linear_independence_bound_1 g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * number_field_linear_independence_bound_1 g : ℕ) : ℝ)) ≤
        ((E g : ℕ) : ℝ) := by
      exact_mod_cast analytic_geometry ha hκ
    have hP := log_pow_mono h_lt_659 hκ hr (h_arg_8982 g)
    have h_loc_12726 : (1 : ℝ) ≤ 1 + Real.log ((g : ℝ) * finrank k F) := by
      have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast h_lt_659.trans_le hκ
      have hr1 : (1 : ℝ) ≤ finrank k F := by exact_mod_cast hr
      linarith [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ (g : ℝ) * finrank k F)]
    have hP2 : (1 : ℝ) ≤ (1 + Real.log ((g : ℝ) * finrank k F)) ^ E g := one_le_pow₀ h_loc_12726
    have h_loc_11654 : (0 : ℝ) < finrank ℚ k := by exact_mod_cast h_lt_659
    have hrR : (0 : ℝ) < finrank k F := by exact_mod_cast hr
    have hc0 : (0 : ℝ) ≤ ((g * number_field_linear_independence_bound_1 g : ℕ) : ℝ) := Nat.cast_nonneg _
    have hB0 : (0 : ℝ) ≤ ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) := Nat.cast_nonneg _
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have h_loc_7502 : (finrank ℚ k : ℝ) ≠ 0 := h_loc_11654.ne'
    have h_loc_10698 : (finrank k F : ℝ) ≠ 0 := hrR.ne'
    have e0 : (finrank ℚ k : ℝ) * (Real.log |(discr F : ℝ)| / ((finrank ℚ k : ℝ) * finrank k F)) =
        Real.log |(discr F : ℝ)| / finrank k F := by field_simp
    have e : (finrank ℚ k : ℝ) * (((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| /
        ((finrank ℚ k : ℝ) * finrank k F) + (1 + Real.log ((finrank ℚ k : ℝ) * finrank k F)) ^
          S (4 * (g + 1) ^ 2))) =
        ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank k F) +
        (finrank ℚ k : ℝ) * ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) *
          (1 + Real.log ((finrank ℚ k : ℝ) * finrank k F)) ^ S (4 * (g + 1) ^ 2) := by
      rw [← e0]; ring
    rw [e]
    have hLr : 0 ≤ Real.log |(discr F : ℝ)| / finrank k F := div_nonneg hL hrR.le
    have h1 := mul_le_mul_of_nonneg_left hP (mul_nonneg h_loc_11654.le hB0)
    have h2 := mul_le_mul_of_nonneg_right h_loc_14001 hLr
    have h3 := mul_le_mul_of_nonneg_right h_loc_15537 (zero_le_one.trans hP2)
    have h4 : ((g * number_field_linear_independence_bound_1 g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * number_field_linear_independence_bound_1 g : ℕ) : ℝ) ≤
        (((g * number_field_linear_independence_bound_1 g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * number_field_linear_independence_bound_1 g : ℕ) : ℝ)) *
          (1 + Real.log ((g : ℝ) * finrank k F)) ^ E g :=
      le_mul_of_one_le_right (add_nonneg hc0 (mul_nonneg (by linarith) hc0)) hP2
    nlinarith

theorem polynomial_coefficient_estimate_5 : polynomial_system_and_hypothesis_reduction := fun complex_function_pairing hoff exh_100 height_ratio_le hconst house_zero_2 hgen hcomp =>
  valuation_estimate_of_specialization_bounds complex_function_pairing hoff exh_100 height_ratio_le hconst house_zero_2 hgen hcomp (fun hκ => genus_bound_le_combined hκ) genus_bound_le_field_bound
    (fun ha hκ => pol_103 ha hκ) (fun ha hκ => genus_linear_sum_le_field_bound ha hκ)
    (fun g r => (genus_tower_le_field_bound g).trans (field_bound_mono (Nat.le_add_right g r))) genus_tower_le_field_bound

end w_arith.HeightOneArithmetic
