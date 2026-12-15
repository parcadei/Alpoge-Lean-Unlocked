module
public import P.CosetUniformErrorBound_M37426
import P.FieldModuleCondition_M69953
import P.EffectiveFormBoundMono_M06258

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry CategoryTheory NumberField Module MvPolynomial ProperIntegralSchemeData
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1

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


private theorem four_mul_succ_sq_le_window {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) : 4 * (g + 1) ^ 2 ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · norm_num
  · calc 4 * (g + 1) ^ 2 ≤ (g + 2) ^ 3 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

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
    (exh_100 : regular_differential_of_divisor_condition) {G : ℕ → ℕ} (hG : Num_100 G) (h_loc_23921 : Pol_100.EquivariantRadialContraction G)
    (hgen : exceptional_generator_arithmetic_bounds G) (hcomp : intermediate_field_height_bound_4 G) (g : ℕ) {k : Type} [Field k]
    [NumberField k] {V : ProperIntegralSchemeData k} {D : V.X.IdealSheafData} (d : V.PrimitiveElementDerivationData D)
    (T : Fin V.dim → Fin (V.M + 1)) {a N : ℕ} {ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]}
    (hD : ideal_sheaf_condition_2 D) (hω : ∀ i, V.differential_divisor_condition D a (ω i)) (ha : a ≤ g)
    (log_height_le_of_size_bound : differential_family_condition g d T ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (hP : P.pt ∉ D.support)
    {y : Fin (V.M + 1) → F} {z : Fin (N + 1) → F} (hy : point_relation P V.coord y)
    (hz : point_relation P ω z) (hy0 : y 0 ≠ 0) :
    ∃ (f : Fin (N + 1) → V.K) (p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ)
      (q : V.K) (y' : Fin (2 * V.M + 1 + 1) → F),
      NumberFieldProjectiveHeights.height_pair_condition_1 (G g) d.unit_torsion_decomposition (fun l => paired_coordinate_index (T l)) 1 a f ∧
      (∀ i, d.unit_torsion_decomposition.is_regular_differential 1 a (f i)) ∧ (∀ i, Bounded_1 (G g) (p i)) ∧
      (∀ i, q * f i = aeval d.unit_torsion_decomposition.x (p i)) ∧ Specialises_1 d.unit_torsion_decomposition.x y' ∧
      (y' ∘ fun l => paired_coordinate_index (T l)) = (fun l => y (T l) / y 0) ∧
      (Exceptional_1 (G (G g)) (fun l => y (T l) / y 0) ∨
        Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z) ∧
      d.unit_torsion_decomposition.projective_height_1 y' = d.unit_torsion_decomposition.projective_height_1 (integral_parameter_coordinate V.M d.θ y) ∧
      Height.logHeight y' = Height.logHeight (integral_parameter_coordinate V.M d.θ y) ∧
      (finrank ℚ k : ℝ) * d.unit_torsion_decomposition.projective_height_1 (integral_parameter_coordinate V.M d.θ y) ≤
        V.ideal_sheaf_height D y + G (G (g + 1)) ∧
      Height.logHeight (integral_parameter_coordinate V.M d.θ y) ≤
        Height.logHeight y + G (G (g + 1)) * finrank k F ∧
      finrank ℚ k ≤ G (g + 1) ∧ |discr k| ≤ G (G (g + 1)) := by
  classical
  have h_le_7478 : 4 * (g + 1) ^ 2 ≤ G g := four_mul_succ_sq_le_window hG g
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
  have hp : ∀ i, Bounded_1 (G g) (p i) := by
    intro i
    refine effective_form_bound_mono ?_ (mv_polynomial_mul_bounded_add (hna i) (bounded_finset_prod _ nb fun j _ => hnb j))
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
    have : N * g ≤ g * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h_le_6850 : NumberFieldProjectiveHeights.height_pair_condition_1 (G g) d.unit_torsion_decomposition (fun l => paired_coordinate_index (T l)) 1 a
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
  let inverse_matrix_relations : FinitelyIndexedField :=
    { K := V.K, τ := Fin V.dim, y := (fun l => x (paired_coordinate_index (T l))), indep := log_height_le_of_size_bound.1.2.1 }
  have h_mem_2233 : Exceptional_1 (G (G g)) (fun l => y (T l) / y 0) ∨
      Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z := by
    by_cases hlo_200 : ρ s = 0
    · left
      have hp1 : aeval x (p i₁) ≠ 0 := by rw [← hq]; exact mul_ne_zero tan_101 h_ne_zero_396
      obtain ⟨H, h_ne_zero_173, h_loc_24104, hHs⟩ := h_loc_23921.2.2.2.2.2.2.2.2.1 inverse_matrix_relations (G g) (Fin (2 * V.M + 1 + 1)) x
        (fun l => paired_coordinate_index (T l)) (p i₁) rfl
        (fun l => alg_111 (by nlinarith) (log_height_le_of_size_bound.1.2.2.1 l)) (hp i₁) hp1
      refine ⟨H, h_ne_zero_173, h_loc_24104, ?_⟩
      have h0 : aeval y' (p i₁) = 0 := by
        have := congrFun hpz i₁
        rw [Pi.smul_apply, hlo_200, zero_smul] at this
        exact this
      rw [← hyT]
      exact hHs F y' h_loc_12067 h0
    · right
      rw [hpz, Height.logHeight_smul_eq_logHeight _ hlo_200]
  have h_loc_3681 : Exceptional_1 (G (g + 1)) (fun _ : Unit => algebraMap k V.K (d.θ : k)) := by
    refine h_loc_23921.2.2.1 inverse_matrix_relations (g + 1) Unit (fun _ => algebraMap k V.K (d.θ : k))
      ⟨by simp only [inverse_matrix_relations, Fintype.card_fin]; omega, by simp only [Fintype.card_unit]; omega,
        fun _ => ?_⟩ ?_
    · rw [← parameter_coordinate_eq_cast V d.θ]
      exact alg_111 (Nat.le_succ g) (log_height_le_of_size_bound.1.2.2.1 ⟨1, by change 1 < 2 * V.M + 1 + 1; omega⟩)
    · intro hind
      exact hind.transcendental () (Algebra.IsAlgebraic.isAlgebraic (d.θ : k)).algebraMap
  have h_le_7363 : Exceptional_1 (G (g + 1)) (fun _ : Unit => (d.θ : k)) := by
    obtain ⟨H, h0, hb, h_loc_8439⟩ := h_loc_3681
    refine ⟨H, h0, hb, (algebraMap k V.K).injective ?_⟩
    rw [map_zero, ← aeval_map_int]
    exact h_loc_8439
  obtain ⟨hκ, hdisc, -⟩ := hgen (G (g + 1)) k d.θ d.theta_ne_zero d.adjoin_theta_eq_top h_le_7363
  obtain ⟨hc1, nor_101⟩ := hcomp (G (g + 1)) k V D d h_le_7363 F y (hoff k V D F P y hP hy)
    (fun h => hy0 (by rw [h]; rfl))
  refine ⟨fun i => E (ω i), p, q, y', h_le_6850, h_le_5518, hp, hq, hspec, hyT, h_mem_2233, ?_, ?_, hc1, nor_101,
    hκ, hdisc⟩
  · rw [hy']
    exact projective_height_smul_1 d.unit_torsion_decomposition (integral_parameter_coordinate V.M d.θ y) (inv_ne_zero hy0)
  · rw [hy', Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hy0)]


private theorem pol_103 {G G' : ℕ → ℕ} (h_le_5658 : Lift G G') {g a r κ : ℕ} (ha : a ≤ g)
    (hr : 1 ≤ r) (hκ : κ ≤ G (g + 1)) :
    G (G g + κ * r) ≤ G' (g + r) ∧ G (G g) ≤ G' g ∧ G (G g) ≤ G' (g + r) ∧
      G (G (g + 1)) + (a + 1) * G (G (g + 1)) + κ * G (G g + κ * r) + G (G (g + 1)) ≤
        G' (g + r) := by
  have hG := h_le_5658.1
  have hmono : Monotone G := hG.1
  have hlt : ∀ c, c < G c := fun c =>
    lt_of_lt_of_le (lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (c + 2))) (hG.2 c)
  have hsq : ∀ c, (c + 2) ^ 2 ≤ G c := fun c =>
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 c)
  have exists_strip_exp_power : ∀ j i b, G^[i] b ≤ G^[i + j] b := by
    intro j
    induction j with
    | zero => intro i b; rfl
    | succ j ih =>
      intro i b
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact (ih i b).trans (hlt _).le
  have h2 : ∀ c, G (G c) ≤ G' c := fun c => (exists_strip_exp_power 97 2 c).trans (h_le_5658.2 c)
  have h4 : ∀ c, G (G (G (G c))) ≤ G' c := fun c => (exists_strip_exp_power 95 4 c).trans (h_le_5658.2 c)
  have abv_100 : ∀ c, G (G (G (G (G (G c))))) ≤ G' c := fun c => (exists_strip_exp_power 93 6 c).trans (h_le_5658.2 c)
  set b := g + r with hb
  set A := G (G b) with hA
  have h_loc_1919 : G (g + 1) ≤ G b := hmono (by omega)
  have hc1 : G (G (g + 1)) ≤ A := hmono h_loc_1919
  have h_loc_5200 : b ≤ A := ((hlt b).trans (hlt (G b))).le
  have h_mem_884 : κ ≤ A := hκ.trans (h_loc_1919.trans (hlt (G b)).le)
  have h_le_4411 : G g ≤ A := (hmono (by omega : g ≤ b)).trans (hlt (G b)).le
  have h_le_1793 : r ≤ A := (by omega : r ≤ b).trans h_loc_5200
  have h_loc_1230 : κ * r ≤ A * A := Nat.mul_le_mul h_mem_884 h_le_1793
  have complex_derivative_eq : G g + κ * r ≤ G A := by nlinarith [hsq A]
  have matrix_differential_eq : G (G g + κ * r) ≤ G (G A) := hmono complex_derivative_eq
  have h_le_5564 : A ≤ G (G A) := ((hlt A).trans (hlt (G A))).le
  have matrix_submodule_law : 2 * (G (G A) + 2) ^ 2 ≤ G (G (G A)) + G (G (G A)) := by
    nlinarith [hsq (G (G A))]
  refine ⟨matrix_differential_eq.trans (h4 b), h2 g, (hmono (hmono (by omega : g ≤ b))).trans (h2 b), ?_⟩
  have t1 : (a + 1) * G (G (g + 1)) ≤ G (G A) * G (G A) :=
    Nat.mul_le_mul ((by omega : a + 1 ≤ b).trans (h_loc_5200.trans h_le_5564)) (hc1.trans h_le_5564)
  have t2 : κ * G (G g + κ * r) ≤ G (G A) * G (G A) := Nat.mul_le_mul (h_mem_884.trans h_le_5564) matrix_differential_eq
  have matrix_submodule_bound_combined : G (G (G A)) + G (G (G A)) ≤ G (G (G (G A))) := by
    nlinarith [hsq (G (G (G A)))]
  have integral_base_of_positive_level := abv_100 b
  nlinarith [hc1.trans h_le_5564]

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

private theorem mul_rpow_neg_le {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) :
    1 / (((G g : ℕ) : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
  have h : g ≤ G g := (four_mul_succ_sq_le_window hG g).trans' (by nlinarith)
  have h' : (g : ℝ) ≤ G g := by exact_mod_cast h
  gcongr

private theorem one_div_succ_le_one {G : ℕ → ℕ} (g : ℕ) : 1 / (((G g : ℕ) : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ _)]

theorem number_field_geometry_criterion : arithmetic_geometry_condition_15 := by
  intro complex_function_pairing hoff exh_100 G G' h_le_5658 h_loc_23921 hgen hcomp
  refine ⟨fun h_loc_19495 => ?_, fun h_loc_1188 => ?_⟩
  · intro g k _ _ V D d T a N ω hD hω ha log_height_le_of_size_bound F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', h_le_6850, h_le_5518, hp, hq, hspec, hyT, h_mem_2233, htc, hHs, hc1, nor_101, hκ, hdisc⟩ :=
      projective_height_estimate complex_function_pairing hoff exh_100 h_le_5658.1 h_loc_23921 hgen hcomp g d T hD hω ha log_height_le_of_size_bound P hP hy hz hy0
    have exists_weighted_homogeneous_monic_relation : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have h_lt_659 : 0 < finrank ℚ k := Module.finrank_pos
    obtain ⟨hb1, -, h_mem_2364, h_loc_15306⟩ := pol_103 h_le_5658 ha hr hκ
    rcases h_loc_19495 (G g) d.unit_torsion_decomposition _ 1 a (N + 1) f p q h_le_6850 h_le_5518 hp hq F y' hspec with hex | hineq
    · left
      have hex' : Exceptional_1 (G (G g + finrank ℚ F)) (fun l => y' (paired_coordinate_index (T l))) := hex
      rw [show (fun l => y' (paired_coordinate_index (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      refine exceptional_mono_1 ?_ hex'
      simp only [faltings_coset_bound]
      rw [← exists_weighted_homogeneous_monic_relation]
      exact hb1
    rcases h_mem_2233 with hex | hH
    · exact Or.inl (exceptional_mono_1 h_mem_2364 hex)
    right
    have h_loc_24613 : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.unit_torsion_decomposition.projective_height_1 y' +
          ((a : ℝ) + 1 / ((G g : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
            ((G (G g + finrank ℚ F) : ℕ) : ℝ)) := hineq
    rw [hH, htc, hHs] at h_loc_24613
    have h_loc_21288 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast exists_weighted_homogeneous_monic_relation.symm
    rw [h_loc_21288] at h_loc_24613
    have h_loc_3471 := real_parameter_bound_2 (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast h_lt_659)
      (by exact_mod_cast hr) (mul_rpow_neg_le h_le_5658.1 g) (one_div_succ_le_one g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      h_loc_24613 hc1 nor_101
    refine h_loc_3471.trans ?_
    have h_lt_325 := bounded_degree_ramification_estimate hdisc
    have h_loc_2983 : ((G (G (g + 1)) + (a + 1) * G (G (g + 1)) +
        finrank ℚ k * G (G g + finrank ℚ k * finrank k F) + G (G (g + 1)) : ℕ) : ℝ) ≤
        G' (g + finrank k F) := by exact_mod_cast h_loc_15306
    push_cast at h_loc_2983
    have h_loc_11654 : (0 : ℝ) < finrank ℚ k := by exact_mod_cast h_lt_659
    have hrR : (0 : ℝ) < finrank k F := by exact_mod_cast hr
    have e : (finrank ℚ k : ℝ) * (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| /
        ((finrank ℚ k : ℝ) * finrank k F))) = Real.log |(discr F : ℝ)| / finrank k F := by
      rw [Nat.cast_one, one_mul]
      field_simp
    have e' : ((G (G g + finrank ℚ k * finrank k F) : ℕ) : ℝ) =
        ((G (G g + finrank ℚ F) : ℕ) : ℝ) := by rw [exists_weighted_homogeneous_monic_relation]
    rw [mul_add, e, ← e']
    linarith
  · intro g k _ _ V D d T a N ω hD hω ha log_height_le_of_size_bound F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', h_le_6850, h_le_5518, hp, hq, hspec, hyT, h_mem_2233, htc, hHs, hc1, nor_101, hκ, -⟩ :=
      projective_height_estimate complex_function_pairing hoff exh_100 h_le_5658.1 h_loc_23921 hgen hcomp g d T hD hω ha log_height_le_of_size_bound P hP hy hz hy0
    have exists_weighted_homogeneous_monic_relation : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have h_lt_659 : 0 < finrank ℚ k := Module.finrank_pos
    obtain ⟨-, hb2, -, h_loc_15306⟩ := pol_103 h_le_5658 ha hr hκ
    rcases h_loc_1188 (G g) d.unit_torsion_decomposition _ 1 a (N + 1) f p q h_le_6850 h_le_5518 hp hq F y' hspec with hex | hineq
    · left
      have hex' : Exceptional_1 (G (G g)) (fun l => y' (paired_coordinate_index (T l))) := hex
      rw [show (fun l => y' (paired_coordinate_index (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      exact exceptional_mono_1 hb2 hex'
    rcases h_mem_2233 with hex | hH
    · exact Or.inl (exceptional_mono_1 hb2 hex)
    right
    have h_loc_24613 : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.unit_torsion_decomposition.projective_height_1 y' +
          ((a : ℝ) + 1 / ((G g : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          ((G (G g + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := hineq
    rw [hH, htc, hHs] at h_loc_24613
    have h_loc_21288 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast exists_weighted_homogeneous_monic_relation.symm
    rw [h_loc_21288] at h_loc_24613
    have h_loc_3471 := real_parameter_bound_2 (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast h_lt_659)
      (by exact_mod_cast hr) (mul_rpow_neg_le h_le_5658.1 g) (one_div_succ_le_one g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      h_loc_24613 hc1 nor_101
    refine h_loc_3471.trans ?_
    have h_loc_2983 : ((G (G (g + 1)) + (a + 1) * G (G (g + 1)) +
        finrank ℚ k * G (G g + finrank ℚ k * finrank k F) + G (G (g + 1)) : ℕ) : ℝ) ≤
        G' (g + finrank k F) := by exact_mod_cast h_loc_15306
    push_cast at h_loc_2983
    have hL := log_abs_discr_nonneg_2 F
    have e' : ((G (G g + finrank ℚ k * finrank k F) : ℕ) : ℝ) =
        ((G (G g + finrank ℚ F) : ℕ) : ℝ) := by rw [exists_weighted_homogeneous_monic_relation]
    rw [← e'] at h_loc_3471 ⊢
    beta_reduce
    set c : ℝ := ((G (G (g + 1)) : ℕ) : ℝ)
    set SeparatedWeightHypotheses : ℝ := ((G (G g + finrank ℚ k * finrank k F) : ℕ) : ℝ)
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have h_ne_zero_1114 : 0 ≤ SeparatedWeightHypotheses := Nat.cast_nonneg _
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have hsum : c + (a + 1) * c + (finrank ℚ k : ℝ) * SeparatedWeightHypotheses ≤ G' (g + finrank k F) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hsum
      (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h2 : c + (a + 1) * c ≤ (c + (a + 1) * c) * (1 + Real.log |(discr F : ℝ)|) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    nlinarith

end w_arith.V.SchemeSetting_1
